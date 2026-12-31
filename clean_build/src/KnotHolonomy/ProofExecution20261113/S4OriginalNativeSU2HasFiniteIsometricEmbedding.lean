import Mathlib.Geometry.Manifold.PartitionOfUnity
import KnotHolonomy.ProofExecution20261113.S4FundamentalUnitaryColumns

noncomputable section
open Set Manifold Bundle Filter InnerProductSpace KnotHolonomy.FullContracts20261013
open ASDSectors
open scoped Manifold ContDiff BigOperators InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.S4OriginalNativeSU2HasFiniteIsometricEmbedding

universe u


private abbrev S4 := S4StereographicMetric.S4

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B798:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_c77b61574dda_B798_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private theorem chart_weight_partition (E : NativeSU2Bundle.{u} S4) :
    ∃ t : Finset S4, ∃ weight : (↥(t : Set S4)) → S4 → ℝ,
      (∀ i, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (weight i)) ∧
      (∀ i, tsupport (weight i) ⊆ (S4LocalTwistedCharts.fundamentalChart E i.val).baseSet) ∧
      ∀ q, (∑ i, (weight i q) ^ 2) = 1 := by
  classical
  let U (a : S4) := (S4LocalTwistedCharts.fundamentalChart E a).baseSet
  have hOpen (a : S4) : IsOpen (U a) :=
    (S4LocalTwistedCharts.fundamentalChart E a).open_baseSet
  have hCover : (univ : Set S4) ⊆ ⋃ a, U a := by
    intro q _
    exact mem_iUnion.mpr ⟨q, FiberBundle.mem_baseSet_trivializationAt SU2Model E.Fiber q⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hOpen hCover
  let ι := ↥(t : Set S4)
  let U' (i : ι) := U i.val
  have hCover' : (univ : Set S4) ⊆ ⋃ i, U' i := by
    intro q hq
    obtain ⟨a, ha, haq⟩ := mem_iUnion₂.mp (ht hq)
    exact mem_iUnion.mpr ⟨⟨a, ha⟩, haq⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓡 4) isClosed_univ U' (fun i => hOpen i.val) hCover'
  let m (q : S4) := ∑ i, (ρ i q) ^ 2
  have hm (q : S4) : 0 < m q := by
    obtain ⟨i, hi⟩ := ρ.exists_pos_of_mem (mem_univ q)
    have hle : (ρ i q) ^ 2 ≤ m q := Finset.single_le_sum
      (fun j _ => sq_nonneg (ρ j q)) (Finset.mem_univ i)
    exact (sq_pos_of_ne_zero hi.ne').trans_le hle
  have hms : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ m := by
    rw [← contMDiffOn_univ]
    exact contMDiffOn_finsetSum fun i _ => (ρ i).contMDiff.contMDiffOn.pow 2
  have hsq : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun q => Real.sqrt (m q)) := by
    intro q
    exact (Real.contDiffAt_sqrt (hm q).ne').comp_contMDiffAt (hms q)
  have hinv : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun q => (Real.sqrt (m q))⁻¹) := by
    intro q
    have hne := (Real.sqrt_pos_of_pos (hm q)).ne'
    have hc : ContDiffAt ℝ ∞ (fun x : ℝ => x⁻¹) (Real.sqrt (m q)) :=
      contDiffAt_inv ℝ hne
    exact hc.comp_contMDiffAt (f := fun p : S4 => Real.sqrt (m p)) (hsq q)
  let weight (i : ι) (q : S4) := ρ i q / Real.sqrt (m q)
  refine ⟨t, weight, ?_, ?_, ?_⟩
  · intro i
    change ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun q => ρ i q / Real.sqrt (m q))
    rw [show (fun q => ρ i q / Real.sqrt (m q)) =
        (fun q => ρ i q * (Real.sqrt (m q))⁻¹) from funext fun _ => div_eq_mul_inv _ _]
    exact (ρ i).contMDiff.mul hinv
  · intro i
    apply (closure_mono ?_).trans (hρ i)
    intro q hq
    by_contra h
    have hz : ρ i q = 0 := Function.notMem_support.mp h
    exact (Function.mem_support.mp hq) (by simp [weight, hz])
  · intro q
    simp only [weight, div_pow, ← Finset.sum_div, Real.sq_sqrt (hm q).le]
    exact div_self (hm q).ne'

run_cmd recordBoundary "NORMALIZED_ACTUAL_PARTITION_END"

private theorem section_chart_coordinates_smooth (E : NativeSU2Bundle.{u} S4) (a : S4)
    (s : (q : S4) → E.Fiber q)
    (hs : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' SU2Model q (s q))) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞
      (fun q => (S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ q (s q))
      (S4LocalTwistedCharts.fundamentalChart E a).baseSet := by
  let e := S4LocalTwistedCharts.fundamentalChart E a
  have hs' := (e.contMDiffOn_iff
    (f := fun q => Bundle.TotalSpace.mk' SU2Model q (s q))
    (fun q hq => e.mem_source.mpr hq)).mp hs.contMDiffOn
  exact hs'.2.congr fun q hq => e.continuousLinearMapAt_apply_of_mem ℂ hq (s q)

private theorem complex_euclidean_coordinates_smooth {n : ℕ} {O : Set S4}
    (f : S4 → EuclideanSpace ℂ (Fin n))
    (hf : ∀ i, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun q => f q i) O) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ∞ f O := by
  let b := EuclideanSpace.basisFun (Fin n) ℂ
  have hSummand (i : Fin n) :
      ContMDiffOn (𝓡 4) 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ∞ (fun q => f q i • b i) O := by
    let l := ((ContinuousLinearMap.id ℂ ℂ).smulRight (b i)).restrictScalars ℝ
    exact l.contDiff.contMDiff.comp_contMDiffOn (hf i)
  exact (contMDiffOn_finsetSum fun i _ => hSummand i).congr fun q _ => (b.sum_repr (f q)).symm

private theorem complex_coordinate_operators_smooth {n : ℕ} {V : Type u}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    {O : Set S4} (f : S4 → EuclideanSpace ℂ (Fin n) →L[ℂ] V)
    (hf : ∀ v, ContMDiffOn (𝓡 4) 𝓘(ℝ, V) ∞ (fun q => f q v) O) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, EuclideanSpace ℂ (Fin n) →L[ℂ] V) ∞ f O := by
  let F := EuclideanSpace ℂ (Fin n)
  let b := EuclideanSpace.basisFun (Fin n) ℂ
  let πi (i : Fin n) : F →L[ℂ] ℂ := PiLp.proj 2 (fun _ : Fin n => ℂ) i
  have hs (i : Fin n) :
      ContMDiffOn (𝓡 4) 𝓘(ℝ, F →L[ℂ] V) ∞
        (fun q => (πi i).smulRight (f q (b i))) O := by
    let l := (ContinuousLinearMap.smulRightL ℂ F V (πi i)).restrictScalars ℝ
    exact l.contDiff.contMDiff.comp_contMDiffOn (hf (b i))
  apply (contMDiffOn_finsetSum fun i _ => hs i).congr
  intro q _
  ext v
  calc
    f q v = f q (∑ i, v i • b i) := congrArg (f q) (b.sum_repr v).symm
    _ = (∑ i, (πi i).smulRight (f q (b i))) v := by
      simp only [map_sum, map_smul, sum_apply, ContinuousLinearMap.smulRight_apply]
      rfl

run_cmd recordBoundary "FINITE_COORDINATE_SMOOTHNESS_END"

private theorem weighted_pair_reconstruction {V : Type u}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    (weight : ℝ) (f : Fin 2 → V) (v : V) :
    (∑ i, inner ℂ (weight • f i) v • (weight • f i)) =
      (weight ^ 2) • ∑ i, inner ℂ (f i) v • f i := by
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left, smul_smul]
  congr 1
  change (starRingEnd ℂ) (Complex.ofReal weight) * inner ℂ (f i) v * Complex.ofReal weight =
    Complex.ofReal (weight ^ 2) * inner ℂ (f i) v
  have hReal : (starRingEnd ℂ) (Complex.ofReal weight) = Complex.ofReal weight :=
    Complex.conj_ofReal _
  rw [hReal, Complex.ofReal_pow]
  ring

run_cmd recordBoundary "WEIGHTED_SYNTHESIS_END"

private theorem chart_inverse_smooth (E : NativeSU2Bundle.{u} S4) (a : S4)
    (z : S4 → SU2Model)
    (hz : ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞ z
      (S4LocalTwistedCharts.fundamentalChart E a).baseSet) :
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' SU2Model q
        ((S4LocalTwistedCharts.fundamentalChart E a).symmL ℂ q (z q)))
      (S4LocalTwistedCharts.fundamentalChart E a).baseSet := by
  let e := S4LocalTwistedCharts.fundamentalChart E a
  intro q hq
  apply ContMDiffAt.contMDiffWithinAt
  have hf := e.contMDiffAt_symmL (𝕜 := ℝ) (IB := 𝓡 4) (n := ∞) hq
  have hc : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x : S4 => Bundle.TotalSpace.mk' SU2Model x (z x)) q := by
    rw [Bundle.contMDiffAt_section]
    simpa using (hz q hq).contMDiffAt (e.open_baseSet.mem_nhds hq)
  have h := hf.clm_bundle_apply hc
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hq] with x hx
  congr 1
  rw [e.symmL_apply hx, e.symmL_apply hx]

private theorem squared_norm_smooth (E : NativeSU2Bundle.{u} S4) (a : S4)
    (z : S4 → SU2Model)
    (hz : ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞ z
      (S4LocalTwistedCharts.fundamentalChart E a).baseSet) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞
      (fun q => ‖(S4LocalTwistedCharts.fundamentalChart E a).symmL ℂ q (z q)‖ ^ 2)
      (S4LocalTwistedCharts.fundamentalChart E a).baseSet := by
  simpa only [Function.comp_def] using
    E.normSquare_smooth.comp_contMDiffOn (chart_inverse_smooth E a z hz)

private theorem squared_norm_complex_smooth (E : NativeSU2Bundle.{u} S4) (a : S4)
    (z : S4 → SU2Model)
    (hz : ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞ z
      (S4LocalTwistedCharts.fundamentalChart E a).baseSet) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (fun q => ((‖(S4LocalTwistedCharts.fundamentalChart E a).symmL ℂ q (z q)‖ ^ 2 : ℝ) : ℂ))
      (S4LocalTwistedCharts.fundamentalChart E a).baseSet := by
  simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
    Complex.ofRealCLM.contDiff.contMDiff.comp_contMDiffOn (squared_norm_smooth E a z hz)

local instance b798ComplexMul : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ where
  contMDiff_mul := by
    have h : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞
        (@id (ℂ × ℂ)) := by
      rw [contMDiff_prod_module_iff, ← contMDiff_prod_iff]
      exact contMDiff_id
    exact (show ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1 * p.2) from contDiff_mul).contMDiff.comp h

private theorem chart_pairing_smooth (E : NativeSU2Bundle.{u} S4) (a : S4)
    (v : S4 → SU2Model) (z : SU2Model)
    (hv : ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞ v
      (S4LocalTwistedCharts.fundamentalChart E a).baseSet) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (fun q => inner ℂ
        ((S4LocalTwistedCharts.fundamentalChart E a).symmL ℂ q (v q))
        ((S4LocalTwistedCharts.fundamentalChart E a).symmL ℂ q z))
      (S4LocalTwistedCharts.fundamentalChart E a).baseSet := by
  let e := S4LocalTwistedCharts.fundamentalChart E a
  have h1 := squared_norm_complex_smooth E a (fun q => v q + z) (hv.add contMDiffOn_const)
  have h2 := squared_norm_complex_smooth E a (fun q => v q - z) (hv.sub contMDiffOn_const)
  have h3 := squared_norm_complex_smooth E a (fun q => v q - Complex.I • z) (hv.sub contMDiffOn_const)
  have h4 := squared_norm_complex_smooth E a (fun q => v q + Complex.I • z) (hv.add contMDiffOn_const)
  have hpol : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (fun q => (((‖e.symmL ℂ q (v q + z)‖ ^ 2 : ℝ) : ℂ) -
          ((‖e.symmL ℂ q (v q - z)‖ ^ 2 : ℝ) : ℂ) +
        (((‖e.symmL ℂ q (v q - Complex.I • z)‖ ^ 2 : ℝ) : ℂ) -
          ((‖e.symmL ℂ q (v q + Complex.I • z)‖ ^ 2 : ℝ) : ℂ)) * Complex.I) / 4)
      e.baseSet :=
    ((h1.sub h2).add ((h3.sub h4).mul contMDiffOn_const)).div_const 4
  apply hpol.congr
  intro q _
  have h := inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (e.symmL ℂ q (v q)) (e.symmL ℂ q z)
  rw [show (RCLike.I : ℂ) = Complex.I from rfl] at h
  push_cast at h ⊢
  simpa only [e, map_add, map_sub, map_smul] using! h

run_cmd recordBoundary "ACTUAL_HERMITIAN_SMOOTHNESS_END"

theorem the_original_native_su2_has_its_smooth_finite_isometric_embedding :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4),
  let S := S4StereographicMetric.S4;
  ∃ n : ℕ,
    let F := EuclideanSpace ℂ (Fin n);
    ∃ (J : (q : S) → E.Fiber q →L[ℂ] F)
      (R : (q : S) → F →L[ℂ] E.Fiber q),
      (∀ (q : S) (v : E.Fiber q) (w : F),
        inner ℂ (J q v) w = inner ℂ v (R q w)) ∧
      (∀ (q : S) (v : E.Fiber q), R q (J q v) = v) ∧
      (∀ a : S,
        let e := S4LocalTwistedCharts.fundamentalChart E a;
        ContMDiffOn (𝓡 4) 𝓘(ℝ, ASDSectors.SU2Model →L[ℂ] F) ∞
          (fun q => (J q).comp (e.symmL ℂ q)) e.baseSet ∧
        ContMDiffOn (𝓡 4) 𝓘(ℝ, F →L[ℂ] ASDSectors.SU2Model) ∞
          (fun q => (e.continuousLinearMapAt ℂ q).comp (R q)) e.baseSet)
:= by
  classical
  intro E S
  obtain ⟨t, weight, hweightSmooth, hweightSupport, hweightSum⟩ := chart_weight_partition E
  let ι := ↥(t : Set S4)
  let I := ι × Fin 2
  let n := Fintype.card I
  let d : Fin n ≃ I := (Fintype.equivFin I).symm
  let F := EuclideanSpace ℂ (Fin n)
  let c (i : I) (q : S4) : E.Fiber q :=
    S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E i.1.val i.2 q
  let s (i : I) (q : S4) : E.Fiber q := weight i.1 q • c i q
  have hs (i : I) : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' SU2Model q (s i q)) := by
    have h := S4FundamentalUnitaryColumns.fundamentalUnitaryColumns_spec E i.1.val
    exact (hweightSmooth i.1).contMDiffOn.smul_section_of_tsupport
      (S4LocalTwistedCharts.fundamentalChart E i.1.val).open_baseSet (hweightSupport i.1) (h.1 i.2)
  let J (q : S4) : E.Fiber q →L[ℂ] F :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi (fun i => innerSL ℂ (s (d i) q)))
  let R (q : S4) : F →L[ℂ] E.Fiber q :=
    ∑ i : Fin n, (PiLp.proj 2 (fun _ : Fin n => ℂ) i).smulRight (s (d i) q)
  have hJ (q : S4) (v : E.Fiber q) (i : Fin n) :
      J q v i = inner ℂ (s (d i) q) v := rfl
  have hR (q : S4) (w : F) : R q w = ∑ i, w i • s (d i) q := by
    simp only [R, sum_apply, ContinuousLinearMap.smulRight_apply]
    rfl
  refine ⟨n, J, R, ?_, ?_, ?_⟩
  · intro q v w
    calc
      inner ℂ (J q v) w = ∑ i : Fin n, inner ℂ (J q v i) (w i) :=
        PiLp.inner_apply (J q v) w
      _ = inner ℂ v (R q w) := by
        rw [hR, inner_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hJ, inner_smul_right]
        change w i * (starRingEnd ℂ) (inner ℂ (s (d i) q) v) =
          w i * inner ℂ v (s (d i) q)
        exact congrArg (fun z : ℂ => w i * z) (inner_conj_symm v (s (d i) q))
  · intro q v
    rw [hR]
    change (∑ i : Fin n, inner ℂ (s (d i) q) v • s (d i) q) = v
    calc
      (∑ i : Fin n, inner ℂ (s (d i) q) v • s (d i) q) =
          ∑ i : I, inner ℂ (s i q) v • s i q := Fintype.sum_equiv d _ _ (fun _ => rfl)
      _ = ∑ i : ι, (weight i q) ^ 2 • v := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro i _
        simp only [s]
        refine (weighted_pair_reconstruction (weight i q) (fun j => c (i, j) q) v).trans ?_
        by_cases hi : weight i q = 0
        · simp [hi]
        · have hq : q ∈ (S4LocalTwistedCharts.fundamentalChart E i.val).baseSet :=
            hweightSupport i (subset_closure (show q ∈ Function.support (weight i) from hi))
          exact congrArg (fun z : E.Fiber q => (weight i q) ^ 2 • z)
            ((S4FundamentalUnitaryColumns.fundamentalUnitaryColumns_spec E i.val).2 q hq |>.2 v)
      _ = v := by rw [← Finset.sum_smul, hweightSum q, one_smul]
  · intro a e
    have hCoordinates (i : I) := section_chart_coordinates_smooth E a (s i) (hs i)
    constructor
    · apply complex_coordinate_operators_smooth
      intro v
      apply complex_euclidean_coordinates_smooth
      intro i
      apply (chart_pairing_smooth E a _ v (hCoordinates (d i))).congr
      intro q hq
      change J q (e.symmL ℂ q v) i =
        inner ℂ (e.symmL ℂ q (e.continuousLinearMapAt ℂ q (s (d i) q))) (e.symmL ℂ q v)
      rw [hJ, e.symmL_continuousLinearMapAt hq]
    · apply complex_coordinate_operators_smooth
      intro w
      have hTerm (i : Fin n) :
          ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞
            (fun q => w i • e.continuousLinearMapAt ℂ q (s (d i) q)) e.baseSet := by
        let l := ((w i) • ContinuousLinearMap.id ℂ SU2Model).restrictScalars ℝ
        exact l.contDiff.contMDiff.comp_contMDiffOn (hCoordinates (d i))
      apply (contMDiffOn_finsetSum (t := Finset.univ) fun i _ => hTerm i).congr
      intro q _
      change e.continuousLinearMapAt ℂ q (R q w) = _
      rw [hR, map_sum]
      simp only [map_smul]

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4OriginalNativeSU2HasFiniteIsometricEmbedding
