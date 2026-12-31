import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallActualWeakJetsHaveSmoothCoreDensity

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

namespace KnotHolonomy.ProofExecution20261113.OriginalWeakHessianGluingOverActualFiniteOpenCover

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B974:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_c7261e6d4f86_B974_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open scoped Manifold

private abbrev E := S4StereographicMetric.E4
private abbrev B : Set E := Metric.ball 0 1
private abbrev m : Measure E := volume
private abbrev μ := m.restrict B
private abbrev b := S4StereographicMetric.basis
private abbrev d (f : E → ℝ) (k : Fin 4) (x : E) := fderiv ℝ f x (b k)
private abbrev F := Lp ℝ 2 μ
private abbrev localL2 (S : Set E) := Lp ℝ 2 (m.restrict S)

private def derivativeOn (S : Set E) (v g : E → ℝ) (k : Fin 4) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ S →
    (∫ x, g x * φ x ∂(m.restrict S)) = -(∫ x, v x * d φ k x ∂(m.restrict S))

private theorem test_pairing_restrict {S T : Set E} (hST : S ⊆ T)
    (v : E → ℝ) {φ : E → ℝ} (hφ : tsupport φ ⊆ S) :
    (∫ x, v x * φ x ∂(m.restrict S)) = ∫ x, v x * φ x ∂(m.restrict T) := by
  have hZero : ∀ x ∉ S, v x * φ x = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφ h)),mul_zero]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hZero).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => hZero x (fun h => hx (hST h)))).symm

private theorem derivative_restrict {S T : Set E} (hST : S ⊆ T) {v g : E → ℝ} {k : Fin 4}
    (h : derivativeOn T v g k) : derivativeOn S v g k := by
  intro φ hφ hK hSupp
  rw [test_pairing_restrict hST g hSupp,
    test_pairing_restrict hST v ((tsupport_fderiv_apply_subset ℝ (b k)).trans hSupp)]
  exact h φ hφ hK (hSupp.trans hST)

private theorem derivative_unique_ae {S : Set E} (hS : IsOpen S) (hSB : S ⊆ B)
    {v f g : E → ℝ} {k : Fin 4}
    (hf : MemLp f 2 (m.restrict S)) (hg : MemLp g 2 (m.restrict S))
    (hF : derivativeOn S v f k) (hG : derivativeOn S v g k) :
    f =ᵐ[m.restrict S] g := by
  let ν := m.restrict S
  let _ : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono hSB) measure_ball_lt_top⟩
  have hDiff : LocallyIntegrableOn (fun x => f x - g x) S ν :=
    ((hf.sub hg).integrable (by norm_num)).integrableOn.locallyIntegrableOn
  have hZero : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ S →
      (∫ x, φ x • (f x-g x) ∂ν) = 0 := by
    intro φ hφ hK hSupp
    have hm : MemLp φ 2 ν := (hφ.continuous.memLp_of_hasCompactSupport (μ := m) hK).restrict S
    have hfI : Integrable (fun x => f x * φ x) ν := hf.integrable_mul hm
    have hgI : Integrable (fun x => g x * φ x) ν := hg.integrable_mul hm
    have hPoint : (fun x => φ x • (f x-g x)) = fun x => f x * φ x - g x * φ x := by
      funext x
      change φ x * (f x - g x) = _
      ring
    rw [hPoint, integral_sub hfI hgI, hF φ hφ hK hSupp, hG φ hφ hK hSupp, sub_self]
  have hz := hS.ae_eq_zero_of_integral_contDiff_smul_eq_zero hDiff hZero
  filter_upwards [hz,ae_restrict_mem hS.measurableSet] with x hx hxS
  exact sub_eq_zero.mp (hx hxS)

run_cmd recordBoundary "ACTUAL_OVERLAP_WEAK_UNIQUENESS"

private def cell {N : ℕ} (O : Fin N → Set E) (i : Fin N) : Set E :=
  O i \ ⋃ j : Fin N, ⋃ (_ : j < i), O j

private theorem cell_open_cover {N : ℕ} {O : Fin N → Set E}
    (hCover : (⋃ i, O i) = B) {x : E} (hx : x ∈ B) :
    ∃ i : Fin N, x ∈ cell O i := by
  classical
  have hx' : x ∈ ⋃ i, O i := by rwa [hCover]
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx'
  let s := Finset.univ.filter (fun i : Fin N => x ∈ O i)
  have hs : s.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let i := s.min' hs
  have hi : i ∈ s := Finset.min'_mem s hs
  refine ⟨i,(Finset.mem_filter.mp hi).2,?_⟩
  intro hPrev
  obtain ⟨l,hl⟩ := mem_iUnion.mp hPrev
  obtain ⟨hlt,hlO⟩ := mem_iUnion.mp hl
  have hls : l ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlO⟩
  exact (not_lt_of_ge (Finset.min'_le s l hls)) hlt

private theorem cell_unique {N : ℕ} {O : Fin N → Set E} {i j : Fin N} {x : E}
    (hi : x ∈ cell O i) (hj : x ∈ cell O j) : i = j := by
  rcases lt_trichotomy i j with hij | heq | hji
  · exact (hj.2 (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hij,hi.1⟩⟩)).elim
  · exact heq
  · exact (hi.2 (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hji,hj.1⟩⟩)).elim

private theorem open_label_subset {N : ℕ} {O : Fin N → Set E}
    (hCover : (⋃ i, O i) = B) (i : Fin N) : O i ⊆ B := by
  rw [← hCover]
  exact subset_iUnion O i

private theorem glue_component {N : ℕ} (O : Fin N → Set E) (ho : ∀ i, IsOpen (O i))
    (hCover : (⋃ i, O i) = B) (v : F) (k : Fin 4)
    (H : ∀ i, localL2 (O i)) (hWeak : ∀ i, derivativeOn (O i) (v : E → ℝ) (H i) k) :
    ∃ g : F, (∀ i, (g : E → ℝ) =ᵐ[m.restrict (O i)] (H i : E → ℝ)) ∧
      ‖g‖ ≤ ∑ i, ‖H i‖ := by
  have hOverlap (i j : Fin N) :
      (H i : E → ℝ) =ᵐ[m.restrict (O i ∩ O j)] (H j : E → ℝ) := by
    have hi : O i ∩ O j ⊆ O i := inter_subset_left
    have hj : O i ∩ O j ⊆ O j := inter_subset_right
    exact derivative_unique_ae ((ho i).inter (ho j)) (hi.trans (open_label_subset hCover i))
      ((Lp.memLp (H i)).mono_measure (Measure.restrict_mono hi le_rfl))
      ((Lp.memLp (H j)).mono_measure (Measure.restrict_mono hj le_rfl))
      (derivative_restrict hi (hWeak i)) (derivative_restrict hj (hWeak j))
  have hMeas (i : Fin N) : MeasurableSet (cell O i) :=
    (ho i).measurableSet.diff (MeasurableSet.iUnion
      (fun j => MeasurableSet.iUnion (fun _ : j < i => (ho j).measurableSet)))
  have hCellMeasure (i : Fin N) : μ.restrict (cell O i) ≤ m.restrict (O i) :=
    Measure.restrict_mono (fun _ hx => hx.1) Measure.restrict_le_self
  have hLp (i : Fin N) : MemLp ((cell O i).indicator (H i : E → ℝ)) 2 μ :=
    (memLp_indicator_iff_restrict (hMeas i)).mpr ((Lp.memLp (H i)).mono_measure (hCellMeasure i))
  let piece (i : Fin N) : F := (hLp i).toLp _
  let g : F := ∑ i, piece i
  have hRead : (g : E → ℝ) =ᵐ[μ] fun x => ∑ i, (cell O i).indicator (H i : E → ℝ) x := by
    have h := Lp.coeFn_fun_finsetSum Finset.univ piece
    refine h.trans ?_
    filter_upwards [ae_all_iff.mpr (fun i => (hLp i).coeFn_toLp)] with x hx
    exact Finset.sum_congr rfl fun i _ => hx i
  refine ⟨g,?_,?_⟩
  · intro i
    have hμi : m.restrict (O i) ≤ μ := Measure.restrict_mono (open_label_subset hCover i) le_rfl
    have hOverlap' (j : Fin N) : ∀ᵐ x ∂(m.restrict (O i)), x ∈ O j → (H j : E → ℝ) x = (H i : E → ℝ) x := by
      apply (ae_restrict_iff' (ho j).measurableSet).mp
      rw [Measure.restrict_restrict (ho j).measurableSet]
      exact hOverlap j i
    filter_upwards [hRead.filter_mono (ae_mono hμi),ae_all_iff.mpr hOverlap',
      ae_restrict_mem (ho i).measurableSet] with x hSum hAt hx
    obtain ⟨j,hj⟩ := cell_open_cover hCover (open_label_subset hCover i hx)
    calc
      _ = ∑ l, (cell O l).indicator (H l : E → ℝ) x := hSum
      _ = (H j : E → ℝ) x := by
        rw [Finset.sum_eq_single j]
        · exact indicator_of_mem hj _
        · intro l _ hl
          exact indicator_of_notMem (fun hx' => hl (cell_unique hx' hj)) _
        · simp
      _ = _ := hAt j hj.1
  · have hNorm (i : Fin N) : ‖piece i‖ ≤ ‖H i‖ := by
      change ‖(hLp i).toLp ((cell O i).indicator (H i : E → ℝ))‖ ≤ ‖H i‖
      rw [Lp.norm_toLp,Lp.norm_def,eLpNorm_indicator_eq_eLpNorm_restrict (hMeas i)]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top (H i)) (eLpNorm_mono_measure _ (hCellMeasure i))
    exact (norm_sum_le Finset.univ piece).trans (Finset.sum_le_sum fun i _ => hNorm i)

run_cmd recordBoundary "ACTUAL_FINITE_CELL_GLUING_AND_L2_BOUND"

private theorem pairing_sum {N : ℕ} (v : E → ℝ) (φ : Fin N → E → ℝ) (ψ : E → ℝ)
    (hφ : ∀ i, Integrable (fun x => v x * φ i x) μ) (hSum : ∀ x, (∑ i, φ i x) = ψ x) :
    (∫ x, v x * ψ x ∂μ) = ∑ i, ∫ x, v x * φ i x ∂μ := by
  calc
    _ = ∫ x, ∑ i, v x * φ i x ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change v x * ψ x = ∑ i, v x * φ i x
        rw [← Finset.mul_sum,hSum]
    _ = _ := integral_finsetSum Finset.univ (fun i _ => hφ i)

private theorem global_test {N : ℕ} (O : Fin N → Set E) (ho : ∀ i, IsOpen (O i))
    (hCover : (⋃ i, O i) = B) (v g : F) (k : Fin 4) (H : ∀ i, localL2 (O i))
    (hWeak : ∀ i, derivativeOn (O i) (v : E → ℝ) (H i) k)
    (hRead : ∀ i, (g : E → ℝ) =ᵐ[m.restrict (O i)] (H i : E → ℝ)) :
    derivativeOn B (v : E → ℝ) (g : E → ℝ) k := by
  intro φ hφ hK hSupp
  have hSupp' : tsupport φ ⊆ ⋃ i, O i := by rwa [hCover]
  obtain ⟨ρ,hSub⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := 𝓘(ℝ,E)) (isClosed_tsupport φ) O ho hSupp'
  let ψ := fun i x => ρ i x * φ x
  have hD (i : Fin N) : ContDiff ℝ ∞ (ψ i) :=
    (contMDiff_iff_contDiff.mp (ρ i).contMDiff).mul hφ
  have hKψ (i : Fin N) : HasCompactSupport (ψ i) := hK.mul_left
  have hSψ (i : Fin N) : tsupport (ψ i) ⊆ O i :=
    (tsupport_mul_subset_left (f := fun x => ρ i x) (g := φ)).trans (hSub i)
  have hdS (i : Fin N) : tsupport (d (ψ i) k) ⊆ O i :=
    (tsupport_fderiv_apply_subset ℝ (b k)).trans (hSψ i)
  have hψ : ∀ x, (∑ i, ψ i x) = φ x := by
    intro x
    change (∑ i, ρ i x * φ x) = φ x
    rw [← Finset.sum_mul]
    by_cases hx : x ∈ tsupport φ
    · rw [← finsum_eq_sum_of_fintype,ρ.sum_eq_one hx,one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx,mul_zero]
  have hdψ : ∀ x, (∑ i, d (ψ i) k x) = d φ k x := by
    intro x
    have he : (fun y => ∑ i, ψ i y) = φ := funext hψ
    have hf : fderiv ℝ φ x = ∑ i, fderiv ℝ (ψ i) x := by
      rw [← he]
      exact (HasFDerivAt.fun_sum (fun i (_ : i ∈ Finset.univ) =>
        ((hD i).differentiable (by simp) x).hasFDerivAt)).fderiv
    change (∑ i, fderiv ℝ (ψ i) x (b k)) = fderiv ℝ φ x (b k)
    rw [hf,sum_apply]
  have hLocal (i : Fin N) :
      (∫ x, g x * ψ i x ∂μ) = -(∫ x, v x * d (ψ i) k x ∂μ) := by
    have hm := open_label_subset hCover i
    rw [← test_pairing_restrict hm (g : E → ℝ) (hSψ i),
      ← test_pairing_restrict hm (v : E → ℝ) (hdS i)]
    refine (integral_congr_ae ((hRead i).mono fun x hx => congrArg (· * ψ i x) hx)).trans ?_
    exact hWeak i (ψ i) (hD i) (hKψ i) (hSψ i)
  have hIL (i : Fin N) : Integrable (fun x => g x * ψ i x) μ :=
    (Lp.memLp g).integrable_mul (q := 2)
      (((hD i).continuous.memLp_of_hasCompactSupport (μ := m) (hKψ i)).restrict B)
  have hIR (i : Fin N) : Integrable (fun x => v x * d (ψ i) k x) μ := by
    have hdC : Continuous (d (ψ i) k) :=
      ((hD i).continuous_fderiv (by simp)).clm_apply continuous_const
    exact (Lp.memLp v).integrable_mul (q := 2)
      ((hdC.memLp_of_hasCompactSupport (μ := m) ((hKψ i).fderiv_apply ℝ (b k))).restrict B)
  calc
    _ = ∑ i, ∫ x, g x * ψ i x ∂μ := pairing_sum _ ψ φ hIL hψ
    _ = ∑ i, -(∫ x, v x * d (ψ i) k x ∂μ) := Finset.sum_congr rfl fun i _ => hLocal i
    _ = -(∫ x, v x * d φ k x ∂μ) := by
      rw [Finset.sum_neg_distrib, pairing_sum _ (fun i => d (ψ i) k) (d φ k) hIR hdψ]

run_cmd recordBoundary "ACTUAL_SMOOTH_PARTITION_TEST_DECOMPOSITION"

theorem the_same_local_weak_hessians_glue_with_exact_overlap_values_and_norm :
let E4 := S4StereographicMetric.E4;
  let B := Metric.ball (0 : E4) 1;
  let m : Measure E4 := volume;
  let μ := m.restrict B;
  let b := S4StereographicMetric.basis;
  let d := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (b i);
  let W := fun (O : Set E4) (v : E4 → ℝ) (g : Fin 4 → E4 → ℝ) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      ∀ k : Fin 4, (∫ x : E4, g k x * φ x ∂(m.restrict O)) =
        -(∫ x : E4, v x * d φ k x ∂(m.restrict O));
  ∀ (N : ℕ) (O : Fin N → Set E4),
    (∀ i, IsOpen (O i)) → (⋃ i, O i) = B →
    let F := Lp ℝ 2 μ;
    let L := fun i : Fin N => Lp ℝ 2 (m.restrict (O i));
    ∀ (g : Fin 4 → F) (H : ∀ i : Fin N, Fin 4 → Fin 4 → L i),
      (∀ i j, W (O i) (g j) (fun k x => H i k j x)) →
      ∃ Hglobal : Fin 4 → Fin 4 → F,
        (∀ i k j, (fun x => Hglobal k j x) =ᵐ[m.restrict (O i)] fun x => H i k j x) ∧
        (∀ j, W B (g j) (fun k x => Hglobal k j x)) ∧
        (∀ k j, ‖Hglobal k j‖ ≤ ∑ i : Fin N, ‖H i k j‖) ∧
        (∀ (K : Fin 4 → Fin 4 → F), (∀ j, W B (g j) (fun k x => K k j x)) → K = Hglobal) := by
  intro E4 B₀ m₀ μ₀ b₀ d₀ W₀ N O ho hCover F₀ L g H hLocal
  have hComponent (k j : Fin 4) :
      ∃ K : F, (∀ i, (K : E → ℝ) =ᵐ[m.restrict (O i)] (H i k j : E → ℝ)) ∧
        ‖K‖ ≤ ∑ i, ‖H i k j‖ :=
    glue_component O ho hCover (g j) k (fun i => H i k j)
      (fun i φ hφ hc hs => hLocal i j φ hφ hc hs k)
  choose K hRead hNorm using hComponent
  have hDeriv (k j : Fin 4) : derivativeOn B (g j : E → ℝ) (K k j : E → ℝ) k :=
    global_test O ho hCover (g j) (K k j) k (fun i => H i k j)
      (fun i φ hφ hc hs => hLocal i j φ hφ hc hs k) (hRead k j)
  refine ⟨K,fun i k j => hRead k j i,fun j φ hs hc hS k => hDeriv k j φ hs hc hS,hNorm,?_⟩
  intro K' hK'
  funext k j
  apply Lp.ext
  exact derivative_unique_ae Metric.isOpen_ball (subset_rfl) (Lp.memLp (K' k j)) (Lp.memLp (K k j))
    (fun φ hφ hc hs => hK' j φ hφ hc hs k) (hDeriv k j)

run_cmd recordBoundary "ACTUAL_GLOBAL_HESSIAN_AND_UNIQUENESS"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalWeakHessianGluingOverActualFiniteOpenCover
