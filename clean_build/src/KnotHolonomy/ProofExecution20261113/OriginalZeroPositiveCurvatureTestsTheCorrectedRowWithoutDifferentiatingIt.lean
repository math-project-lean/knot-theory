import KnotHolonomy.ProofExecution20261113.OriginalTheTrueAdjointCommutatorConvergesOnEachCompactTest
import KnotHolonomy.ProofExecution20261113.OriginalAWeakQuaternionRowTestsTheActualAdjointWithSmoothApproximants

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000000

open scoped ContDiff InnerProductSpace Classical Topology
open MeasureTheory Filter
open KnotHolonomy.ProofExecution20261113
open OriginalTheTrueAdjointCommutatorConvergesOnEachCompactTest
open OriginalAWeakQuaternionRowTestsTheActualAdjointWithSmoothApproximants

namespace KnotHolonomy.ProofExecution20261113.OriginalZeroPositiveCurvatureTestsTheCorrectedRowWithoutDifferentiatingIt

private abbrev X := EuclideanSpace ℝ (Fin 4)
private abbrev Q := Quaternion ℝ
private abbrev FieldQ := X → Q
private abbrev Conn := Fin 4 → FieldQ
private abbrev Weights := Fin 4 → Fin 4 → X → ℝ

private def d (i : Fin 4) (v : FieldQ) (x : X) : Q :=
  fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))

private def row (A B : Conn) (i : Fin 4) (v : FieldQ) (x : X) : Q :=
  d i v x + B i x * v x - v x * A i x

private def test (c : Weights) (φ : FieldQ) (i j : Fin 4) (x : X) : Q :=
  c i j x • φ x

private theorem row_bound (A B : Conn) (k : Fin 4) (v : FieldQ) (x : X)
    (L : ℝ) (hA : ‖A k x‖ ≤ L) (hB : ‖B k x‖ ≤ L) :
    ‖row A B k v x‖ ≤ ‖d k v x‖ + L * ‖v x‖ + ‖v x‖ * L := by
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hA (norm_nonneg _))

private theorem common_bound (An Bn : ℕ → Conn) (c : Weights) (φ : FieldQ)
    (hc : ∀ i j, ContDiff ℝ ∞ (c i j)) (hφ : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) (L : ℝ)
    (hL : ∀ n k, ∀ x ∈ tsupport φ, ‖An n k x‖ ≤ L ∧ ‖Bn n k x‖ ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ x ∈ tsupport φ, ‖φ x‖ ≤ C) ∧
      ∀ n i j k, ∀ x ∈ tsupport φ, ‖row (An n) (Bn n) k (test c φ i j) x‖ ≤ C := by
  let v := test c φ
  let cost := fun (p : Fin 4 × Fin 4 × Fin 4) x =>
    ‖d p.2.2 (v p.1 p.2.1) x‖ + L * ‖v p.1 p.2.1 x‖ + ‖v p.1 p.2.1 x‖ * L
  have hcont (p : Fin 4 × Fin 4 × Fin 4) : Continuous (cost p) := by
    have hv : ContDiff ℝ ∞ (v p.1 p.2.1) := (hc _ _).smul hφ
    have hf : ContDiff ℝ ∞ (fderiv ℝ (v p.1 p.2.1)) := hv.fderiv_right (by simp)
    have hd : Continuous (d p.2.2 (v p.1 p.2.1)) :=
      hf.continuous.clm_apply (continuous_const (y := EuclideanSpace.single p.2.2 (1 : ℝ)))
    exact (hd.norm.add (continuous_const.mul hv.continuous.norm)).add
      (hv.continuous.norm.mul continuous_const)
  have hK : IsCompact (tsupport φ) := hk
  choose b hb using fun p => hK.exists_bound_of_continuousOn (hcont p).continuousOn
  obtain ⟨M, hM⟩ := Finite.bddAbove_range b
  obtain ⟨H, hH⟩ := hK.exists_bound_of_continuousOn hφ.continuous.continuousOn
  refine ⟨max 0 (max H M), le_max_left _ _, fun x hx =>
    (hH x hx).trans ((le_max_left H M).trans (le_max_right _ _)), ?_⟩
  intro n i j k x hx
  obtain ⟨ha, hb'⟩ := hL n k x hx
  have hcost : cost (i, j, k) x ≤ M :=
    (le_abs_self _).trans (by
      rw [← Real.norm_eq_abs]
      exact (hb (i, j, k) x hx).trans (hM (Set.mem_range_self (i, j, k))))
  exact (row_bound (An n) (Bn n) k (v i j) x L ha hb').trans
    (hcost.trans ((le_max_right H M).trans (le_max_right _ _)))

private theorem pair_limit {μ : Measure X} (r v : FieldQ) (vn : ℕ → FieldQ)
    (hr : MemLp r 2 μ) (hi : ∀ n, Integrable (fun x => ⟪r x, vn n x⟫_ℝ) μ)
    (he : ∀ n, MemLp (fun x => vn n x - v x) 2 μ)
    (hl : Tendsto (fun n => eLpNorm (fun x => vn n x - v x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ⟪r x, vn n x⟫_ℝ ∂μ) atTop
      (𝓝 (∫ x, ⟪r x, v x⟫_ℝ ∂μ)) := by
  let e := fun n x => vn n x - v x
  have hi' (n : ℕ) : Integrable (fun x => ⟪r x, e n x⟫_ℝ) μ := by
    refine (L2.integrable_inner (𝕜 := ℝ) (hr.toLp r) ((he n).toLp (e n))).congr ?_
    filter_upwards [hr.coeFn_toLp, (he n).coeFn_toLp] with x hx hy
    exact congrArg₂ (inner ℝ) hx hy
  have h0 : Tendsto (fun n => (eLpNorm (e n) 2 μ).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff (fun n => (he n).ne)).2 hl
  have hlim : Tendsto (fun n => ∫ x, ⟪r x, e n x⟫_ℝ ∂μ) atTop (𝓝 0) := by
    have hbd := h0.const_mul (eLpNorm r 2 μ).toReal
    rw [mul_zero] at hbd
    refine squeeze_zero_norm (fun n => ?_) hbd
    have hinner : (∫ x, ⟪r x, e n x⟫_ℝ ∂μ) =
        ⟪hr.toLp r, (he n).toLp (e n)⟫_ℝ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hr.coeFn_toLp, (he n).coeFn_toLp] with x hx hy
      exact congrArg₂ (inner ℝ) hx.symm hy.symm
    rw [hinner, Real.norm_eq_abs, ← Lp.norm_toLp r hr, ← Lp.norm_toLp (e n) (he n)]
    exact abs_real_inner_le_norm _ _
  have hadd := hlim.add_const (∫ x, ⟪r x, v x⟫_ℝ ∂μ)
  rw [zero_add] at hadd
  refine hadd.congr' (Eventually.of_forall fun n => ?_)
  have hsub : (∫ x, ⟪r x, v x⟫_ℝ ∂μ) =
      (∫ x, ⟪r x, vn n x⟫_ℝ ∂μ) - (∫ x, ⟪r x, e n x⟫_ℝ ∂μ) := by
    rw [← integral_sub (hi n) (hi' n)]
    simp only [e, inner_sub_right, sub_sub_cancel]
  rw [hsub]
  abel

theorem zero_positive_curvature_tests_the_corrected_row_without_differentiating_it :
∀ (A B : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (An Bn : ℕ → Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (c : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ)
    (φ : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (U : Set (EuclideanSpace ℝ (Fin 4))),
  IsOpen U → tsupport φ ⊆ U →
  (∀ i, ContinuousOn (A i) U) → (∀ i, ContinuousOn (B i) U) →
  (∀ n i, ContDiff ℝ ∞ (An n i)) → (∀ n i, ContDiff ℝ ∞ (Bn n i)) →
  (∀ i j, ContDiff ℝ ∞ (c i j)) →
  ContDiff ℝ ∞ φ → HasCompactSupport φ →
  let d := fun (i : Fin 4) (v : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) =>
      fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
  let D := fun (C E : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (i : Fin 4) (v : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ) x =>
      d i v x + E i x * v x - v x * C i x
  let ψ := fun (i j : Fin 4) x => c i j x • φ x
  let F := fun (C : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (i j : Fin 4) =>
      d i (C j) x - d j (C i) x + C i x * C j x - C j x * C i x
  let P := fun (C : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ) x =>
    ∑ i, ∑ j, c i j x • F C x i j
  let μ := volume.restrict U
  let ν := volume.restrict (tsupport φ)
  let small := fun (f : ℕ → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ) =>
    (∀ n, MemLp (f n) 2 ν) ∧ Tendsto (fun n => eLpNorm (f n) 2 ν) atTop (𝓝 0)
  small (fun n => P (An n)) → small (fun n => P (Bn n)) →
  (∀ i, small (fun n x => An n i x - A i x)) →
  (∀ i, small (fun n x => Bn n i x - B i x)) →
  (∃ L : ℝ, ∀ n k, ∀ x ∈ tsupport φ, ‖An n k x‖ ≤ L ∧ ‖Bn n k x‖ ≤ L) →
  ∀ (w : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (r : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ),
  MemLp w 2 μ → (∀ i, MemLp (r i) 2 μ) →
  (∀ (i : Fin 4) (v : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ),
    ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ U →
      (∫ x, ⟪r i x, v x⟫_ℝ ∂μ) + (∫ x, ⟪w x, D A B i v x⟫_ℝ ∂μ) = 0) →
  ∑ i, ∑ j, ((∫ x, ⟪r i x, D A B j (ψ i j) x⟫_ℝ ∂μ) -
    ∫ x, ⟪r j x, D A B i (ψ i j) x⟫_ℝ ∂μ) = 0 := by
  intro A B An Bn c φ U ho hu hA hB ha hb hc hφ hk d D ψ F P μ ν small
    hpa hpb hda hdb hL w r hw hr hd
  obtain ⟨L, hL⟩ := hL
  obtain ⟨C, hC, h0, h1⟩ := common_bound An Bn c φ hc hφ hk L hL
  obtain ⟨ht, he⟩ := the_true_adjoint_commutator_converges_on_each_compact_test
    A B An Bn c φ U ho hu hA hB ha hb hc hφ hk hpa hpb hda hdb C hC h0 h1
  obtain ⟨hi, hz⟩ := a_weak_quaternion_row_tests_the_actual_adjoint_with_smooth_approximants
    U A B w r c φ ho hu hA hB hc hφ hk hw hr hd
  have hzero := hz An Bn ha hb
    ((ENNReal.tendsto_toReal_zero_iff (fun n => (ht.1 n).ne)).2 ht.2)
  have hpair (i j k l : Fin 4) :
      Tendsto (fun n => ∫ x, ⟪r k x, D (An n) (Bn n) l (ψ i j) x⟫_ℝ ∂μ) atTop
        (𝓝 (∫ x, ⟪r k x, D A B l (ψ i j) x⟫_ℝ ∂μ)) := by
    refine pair_limit (r k) (D A B l (ψ i j)) (fun n => D (An n) (Bn n) l (ψ i j))
      (hr k) ?_ (he i j l).1 (he i j l).2
    intro n
    exact ((hi (An n) (Bn n) (ha n) (hb n)).2.1 i j k l).1
  refine tendsto_nhds_unique ?_ hzero
  refine tendsto_finsetSum Finset.univ (fun i _ => ?_)
  refine tendsto_finsetSum Finset.univ (fun j _ => ?_)
  exact (hpair i j i j).sub (hpair i j j i)

private theorem checkedExpected :
  ∀ (A B : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (An Bn : ℕ → Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (c : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ)
    (φ : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (U : Set (EuclideanSpace ℝ (Fin 4))),
  IsOpen U → tsupport φ ⊆ U →
  (∀ i, ContinuousOn (A i) U) → (∀ i, ContinuousOn (B i) U) →
  (∀ n i, ContDiff ℝ ∞ (An n i)) → (∀ n i, ContDiff ℝ ∞ (Bn n i)) →
  (∀ i j, ContDiff ℝ ∞ (c i j)) →
  ContDiff ℝ ∞ φ → HasCompactSupport φ →
  let d := fun (i : Fin 4) (v : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) =>
      fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
  let D := fun (C E : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (i : Fin 4) (v : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ) x =>
      d i v x + E i x * v x - v x * C i x
  let ψ := fun (i j : Fin 4) x => c i j x • φ x
  let F := fun (C : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (i j : Fin 4) =>
      d i (C j) x - d j (C i) x + C i x * C j x - C j x * C i x
  let P := fun (C : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ) x =>
    ∑ i, ∑ j, c i j x • F C x i j
  let μ := volume.restrict U
  let ν := volume.restrict (tsupport φ)
  let small := fun (f : ℕ → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ) =>
    (∀ n, MemLp (f n) 2 ν) ∧ Tendsto (fun n => eLpNorm (f n) 2 ν) atTop (𝓝 0)
  small (fun n => P (An n)) → small (fun n => P (Bn n)) →
  (∀ i, small (fun n x => An n i x - A i x)) →
  (∀ i, small (fun n x => Bn n i x - B i x)) →
  (∃ L : ℝ, ∀ n k, ∀ x ∈ tsupport φ, ‖An n k x‖ ≤ L ∧ ‖Bn n k x‖ ≤ L) →
  ∀ (w : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (r : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ),
  MemLp w 2 μ → (∀ i, MemLp (r i) 2 μ) →
  (∀ (i : Fin 4) (v : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ),
    ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ U →
      (∫ x, ⟪r i x, v x⟫_ℝ ∂μ) + (∫ x, ⟪w x, D A B i v x⟫_ℝ ∂μ) = 0) →
  ∑ i, ∑ j, ((∫ x, ⟪r i x, D A B j (ψ i j) x⟫_ℝ ∂μ) -
    ∫ x, ⟪r j x, D A B i (ψ i j) x⟫_ℝ ∂μ) = 0 := zero_positive_curvature_tests_the_corrected_row_without_differentiating_it

end KnotHolonomy.ProofExecution20261113.OriginalZeroPositiveCurvatureTestsTheCorrectedRowWithoutDifferentiatingIt
