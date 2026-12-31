import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4ChartCompactlySupportedDivergence
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Const

noncomputable section

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Set
open scoped ContDiff MeasureTheory BigOperators InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateDiracFormalAdjoint

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B318:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_886a009f3fed_B318_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B318" then
    IO.FS.withFile "B318_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Coordinates := EuclideanSpace ℂ (Fin 2 × Fin 2)

private abbrev Operator := Coordinates →L[ℂ] Coordinates

private abbrev direction {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : E4 → F) (x : E4) : F :=
  fderiv ℝ f x (basis i)

private theorem direction_continuous {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) {f : E4 → F} (h : ContDiff ℝ ∞ f) : Continuous (direction i f) :=
  (h.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem compact_of_vanishing {F G : Type*} [Zero F] [Zero G]
    {f : E4 → F} {g : E4 → G} (hf : HasCompactSupport f)
    (hZero : ∀ x, x ∉ tsupport f → g x = 0) : HasCompactSupport g :=
  hf.of_isClosed_subset (isClosed_tsupport g) (closure_minimal (by
    intro x hx
    by_contra hm
    exact hx (hZero x hm)) (isClosed_tsupport f))

private theorem integral_real_direction_zero (f : E4 → ℝ) (hf : ContDiff ℝ ∞ f)
    (hCompact : HasCompactSupport f) (i : Fin 4) : (∫ x : E4, direction i f x) = 0 := by
  let W (x : E4) := f x • basis i
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hW : ContDiff ℝ 1 W := hf1.smul contDiff_const
  have hWC : HasCompactSupport W := hCompact.smul_right (f' := fun _ : E4 => basis i)
  have hBasis (j : Fin 4) : inner ℝ (basis i) (basis j) = if i = j then 1 else 0 := by
    simpa only [basis, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).inner_eq_ite i j
  have hTrace (x : E4) :
      (∑ j : Fin 4, inner ℝ (fderiv ℝ W x (basis j)) (basis j)) = direction i f x := by
    have hD : fderiv ℝ W x = (fderiv ℝ f x).smulRight (basis i) :=
      (((hf1.differentiable one_ne_zero x).hasFDerivAt).smul_const (basis i)).fderiv
    rw [hD]
    simp only [ContinuousLinearMap.smulRight_apply, real_inner_smul_left, hBasis, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, direction]
  calc
    _ = ∫ x : E4, ∑ j : Fin 4, inner ℝ (fderiv ℝ W x (basis j)) (basis j) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => (hTrace x).symm)
    _ = 0 := KnotHolonomy.ProofExecution20261113.S4ChartCompactlySupportedDivergence.chart_integral_divergence_eq_zero_of_compactSupport
      W hW hWC

private theorem integral_complex_direction_zero (q : E4 → ℂ) (hq : ContDiff ℝ ∞ q)
    (hCompact : HasCompactSupport q) (i : Fin 4) : (∫ x : E4, direction i q x) = 0 := by
  have hParts (L : ℂ →L[ℝ] ℝ) : (∫ x : E4, L (direction i q x)) = 0 := by
    let r (x : E4) := L (q x)
    have hr : ContDiff ℝ ∞ r := L.contDiff.comp hq
    have hrC : HasCompactSupport r :=
      compact_of_vanishing hCompact (fun x hx => by
        change L (q x) = 0
        rw [image_eq_zero_of_notMem_tsupport hx, map_zero])
    have hD (x : E4) : direction i r x = L (direction i q x) := by
      have hF : HasFDerivAt q (fderiv ℝ q x) x :=
        (hq.differentiable (by simp) x).hasFDerivAt
      have hG : HasFDerivAt r (L.comp (fderiv ℝ q x)) x := L.hasFDerivAt.comp x hF
      exact congrArg (fun K : E4 →L[ℝ] ℝ => K (basis i)) hG.fderiv
    calc
      _ = ∫ x : E4, direction i r x :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => (hD x).symm)
      _ = 0 := integral_real_direction_zero r hr hrC i
  have hInt : Integrable (direction i q) volume :=
    (direction_continuous i hq).integrable_of_hasCompactSupport
      (HasCompactSupport.fderiv_apply ℝ hCompact (basis i))
  apply Complex.ext
  · change Complex.re (∫ x : E4, direction i q x) = 0
    exact (Complex.reCLM.integral_comp_comm hInt).symm.trans (hParts Complex.reCLM)
  · change Complex.im (∫ x : E4, direction i q x) = 0
    exact (Complex.imCLM.integral_comp_comm hInt).symm.trans (hParts Complex.imCLM)

run_cmd recordBoundary "ACTUAL_REAL_AND_COMPLEX_DIRECTIONAL_INTEGRALS_END"

private theorem compact_inner_integrable {v s : E4 → Coordinates}
    (hv : Continuous v) (hs : Continuous s) (hC : HasCompactSupport v) :
    Integrable (fun x : E4 => inner ℂ (v x) (s x)) volume := by
  refine (hv.inner hs).integrable_of_hasCompactSupport ?_
  exact compact_of_vanishing hC (fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, inner_zero_left])

private theorem inner_directional_parts (v s : E4 → Coordinates)
    (hv : ContDiff ℝ ∞ v) (hs : ContDiff ℝ ∞ s) (hVC : HasCompactSupport v) (i : Fin 4) :
    (∫ x : E4, inner ℂ (v x) (direction i s x)) =
      -(∫ x : E4, inner ℂ (direction i v x) (s x)) := by
  let q (x : E4) := inner ℂ (v x) (s x)
  have hq : ContDiff ℝ ∞ q := hv.inner ℂ hs
  have hqC : HasCompactSupport q :=
    compact_of_vanishing hVC (fun x hx => by
      change inner ℂ (v x) (s x) = 0
      rw [image_eq_zero_of_notMem_tsupport hx, inner_zero_left])
  have hProduct (x : E4) : direction i q x =
      inner ℂ (v x) (direction i s x) + inner ℂ (direction i v x) (s x) := by
    have hvAt : HasFDerivAt v (fderiv ℝ v x) x := (hv.differentiable (by simp) x).hasFDerivAt
    have hsAt : HasFDerivAt s (fderiv ℝ s x) x := (hs.differentiable (by simp) x).hasFDerivAt
    have hqAt := hvAt.inner ℂ hsAt
    change HasFDerivAt q _ x at hqAt
    change fderiv ℝ q x (basis i) = _
    rw [hqAt.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, direction]
  have hInt1 : Integrable (fun x : E4 => inner ℂ (v x) (direction i s x)) volume :=
    compact_inner_integrable hv.continuous (direction_continuous i hs) hVC
  have hInt2 : Integrable (fun x : E4 => inner ℂ (direction i v x) (s x)) volume :=
    compact_inner_integrable (direction_continuous i hv) hs.continuous
      (HasCompactSupport.fderiv_apply ℝ hVC (basis i))
  have hZero : (∫ x : E4,
      inner ℂ (v x) (direction i s x) + inner ℂ (direction i v x) (s x)) = 0 := by
    calc
      _ = ∫ x : E4, direction i q x :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => (hProduct x).symm)
      _ = 0 := integral_complex_direction_zero q hq hqC i
  rw [integral_add hInt1 hInt2] at hZero
  exact eq_neg_iff_add_eq_zero.mpr hZero

run_cmd recordBoundary "COMPLEX_HERMITIAN_DIRECTIONAL_INTEGRATION_BY_PARTS_END"

private abbrev adjointApply (T : E4 → Operator) (φ : E4 → Coordinates) (x : E4) : Coordinates :=
  (T x).adjoint (φ x)

private theorem adjoint_apply_smooth {T : E4 → Operator} {φ : E4 → Coordinates}
    (hT : ContDiff ℝ ∞ T) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (adjointApply T φ) := by
  let adjointReal : Operator →L[ℝ] (Coordinates →L[ℝ] Coordinates) :=
    (ContinuousLinearMap.restrictScalarsL ℂ Coordinates Coordinates ℝ ℝ).comp
      (starL' ℝ : Operator ≃L[ℝ] Operator).toContinuousLinearMap
  exact (adjointReal.contDiff.comp hT).clm_apply hφ

private theorem adjoint_apply_compact (T : E4 → Operator) {φ : E4 → Coordinates}
    (hC : HasCompactSupport φ) : HasCompactSupport (adjointApply T φ) :=
  compact_of_vanishing hC (fun x hx => by
    change (T x).adjoint (φ x) = 0
    rw [image_eq_zero_of_notMem_tsupport hx, map_zero])

theorem original_euclidean_dirac_formal_adjoint :
    let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
      ∀ (A : Fin 4 → E4 → C →L[ℂ] C) (B : E4 → C →L[ℂ] C),
        (∀ i : Fin 4, ContDiff ℝ ∞ (A i)) → ContDiff ℝ ∞ B →
      ∀ (s φ : E4 → C), ContDiff ℝ ∞ s → ContDiff ℝ ∞ φ → HasCompactSupport φ →
        let ps := fun x : E4 => (∑ i : Fin 4, A i x (fderiv ℝ s x (basis i))) + B x (s x);
        let pstarφ := fun x : E4 =>
          -(∑ i : Fin 4, fderiv ℝ (fun y : E4 => (A i y).adjoint (φ y)) x (basis i)) +
            (B x).adjoint (φ x);
        Integrable (fun x : E4 => inner ℂ (φ x) (ps x)) volume ∧
        Integrable (fun x : E4 => inner ℂ (pstarφ x) (s x)) volume ∧
        (∫ x : E4, inner ℂ (φ x) (ps x)) = ∫ x : E4, inner ℂ (pstarφ x) (s x) := by
  intro C A B hA hB s φ hs hφ hCompact ps pstarφ
  let L (i : Fin 4) (x : E4) : ℂ := inner ℂ (φ x) (A i x (direction i s x))
  let R (i : Fin 4) (x : E4) : ℂ := inner ℂ (direction i (adjointApply (A i) φ) x) (s x)
  let Z (x : E4) : ℂ := inner ℂ (φ x) (B x (s x))
  have hLeft : ∀ i : Fin 4, Integrable (L i) volume := by
    intro i
    exact compact_inner_integrable hφ.continuous
      ((hA i).continuous.clm_apply (direction_continuous i hs)) hCompact
  have hRight : ∀ i : Fin 4, Integrable (R i) volume := by
    intro i
    have hAd := adjoint_apply_smooth (hA i) hφ
    have hAdC := adjoint_apply_compact (A i) hCompact
    exact compact_inner_integrable (direction_continuous i hAd) hs.continuous
      (HasCompactSupport.fderiv_apply ℝ hAdC (basis i))
  have hZero : Integrable Z volume :=
    compact_inner_integrable hφ.continuous (hB.continuous.clm_apply hs.continuous) hCompact
  have hLsum : Integrable (fun x : E4 => ∑ i : Fin 4, L i x) volume :=
    integrable_finsetSum Finset.univ (fun i _ => hLeft i)
  have hRsum : Integrable (fun x : E4 => ∑ i : Fin 4, R i x) volume :=
    integrable_finsetSum Finset.univ (fun i _ => hRight i)
  have hExpandL : (fun x : E4 => inner ℂ (φ x) (ps x)) =
      fun x => (∑ i : Fin 4, L i x) + Z x := by
    funext x
    simp only [ps, L, Z, direction, inner_add_right, inner_sum]
  have hExpandR : (fun x : E4 => inner ℂ (pstarφ x) (s x)) =
      fun x => -(∑ i : Fin 4, R i x) + Z x := by
    funext x
    simp only [pstarφ, R, Z, direction, inner_add_left, inner_neg_left, sum_inner,
      ContinuousLinearMap.adjoint_inner_left]
    change -(∑ i : Fin 4, R i x) + Z x = _
    rfl
  have hTerm (i : Fin 4) : (∫ x : E4, L i x) = -(∫ x : E4, R i x) := by
    calc
      _ = ∫ x : E4, inner ℂ (adjointApply (A i) φ x) (direction i s x) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x =>
          ((A i x).adjoint_inner_left (direction i s x) (φ x)).symm
      _ = _ := inner_directional_parts (adjointApply (A i) φ) s
        (adjoint_apply_smooth (hA i) hφ) hs (adjoint_apply_compact (A i) hCompact) i
  have hSum : (∑ i : Fin 4, ∫ x : E4, L i x) = -(∑ i : Fin 4, ∫ x : E4, R i x) := by
    simp only [hTerm, Finset.sum_neg_distrib]
  have hRneg : Integrable (fun x : E4 => -(∑ i : Fin 4, R i x)) volume := hRsum.neg
  rw [hExpandL, hExpandR]
  refine ⟨hLsum.add hZero, hRneg.add hZero, ?_⟩
  rw [integral_add hLsum hZero, integral_add hRneg hZero, integral_neg,
    integral_finsetSum Finset.univ (fun i _ => hLeft i),
    integral_finsetSum Finset.univ (fun i _ => hRight i), hSum]

run_cmd recordBoundary "FINITE_DIRAC_ADJOINT_INTEGRABLE_GREEN_IDENTITY_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateDiracFormalAdjoint
