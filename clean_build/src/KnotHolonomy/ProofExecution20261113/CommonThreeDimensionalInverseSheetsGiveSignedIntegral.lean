import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.ContDiff.Basic

noncomputable section
open Set MeasureTheory
open scoped BigOperators ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.CommonThreeDimensionalInverseSheetsGiveSignedIntegral

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B807:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "EXACT_HAAR_AND_JACOBIAN_IMPORTS"



set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem common_three_dimensional_inverse_sheets_give_their_signed_integral :
let X := EuclideanSpace ℝ (Fin 3);
let μ := (volume : Measure X);
∀ (n : ℕ) (W : Set X) (e : Fin n → OpenPartialHomeomorph X X)
  (f : Fin n → X → X) (center : Fin n → X),
  (∀ i : Fin n, (e i).target = W ∧ center i ∈ (e i).source ∧
    IsPreconnected (e i).source ∧ EqOn (e i) (f i) (e i).source ∧
    ContDiffOn ℝ 1 (f i) (e i).source ∧
    ∀ x ∈ (e i).source, (fderiv ℝ (f i) x).det ≠ 0) →
  let ε := fun i : Fin n =>
    if 0 < (fderiv ℝ (f i) (center i)).det then (1 : ℤ) else -1;
  (∀ i : Fin n, ∀ x ∈ (e i).source,
    (fderiv ℝ (f i) x).det = (ε i : ℝ) * |(fderiv ℝ (f i) x).det|) ∧
  ∀ (a : X → ℝ), IntegrableOn a W μ →
    (∀ i : Fin n, IntegrableOn
      (fun x => (fderiv ℝ (f i) x).det * a (f i x)) (e i).source μ) ∧
    (∑ i : Fin n, ∫ x in (e i).source, (fderiv ℝ (f i) x).det * a (f i x) ∂μ) =
      ((∑ i : Fin n, ε i : ℤ) : ℝ) * (∫ x in W, a x ∂μ) := by
  intro X μ n W e f center hSheets ε
  have hSign (i : Fin n) (x : X) (hx : x ∈ (e i).source) :
      (fderiv ℝ (f i) x).det = (ε i : ℝ) * |(fderiv ℝ (f i) x).det| := by
    obtain ⟨_,hCenter,hConnected,_,hDiff,hNonzero⟩ := hSheets i
    let J := fun t : X => (fderiv ℝ (f i) t).det
    have hJ : ContinuousOn J (e i).source :=
      ContinuousLinearMap.continuous_det.comp_continuousOn
        (hDiff.continuousOn_fderiv_of_isOpen (e i).open_source le_rfl)
    have hRange : J '' (e i).source ⊆ Ioi (0 : ℝ) ∪ Iio 0 := by
      rintro _ ⟨t,ht,rfl⟩
      rcases lt_or_gt_of_ne (hNonzero t ht) with h | h
      · exact Or.inr h
      · exact Or.inl h
    have hDisjoint : Disjoint (Ioi (0 : ℝ)) (Iio 0) :=
      Set.disjoint_left.2 fun t hp hn => lt_asymm (show 0 < t from hp) (show t < 0 from hn)
    rcases IsPreconnected.subset_or_subset isOpen_Ioi isOpen_Iio hDisjoint hRange
        (hConnected.image J hJ) with hPos | hNeg
    · have hc : 0 < J (center i) := hPos ⟨center i,hCenter,rfl⟩
      have hx' : 0 < J x := hPos ⟨x,hx,rfl⟩
      have hε : ε i = 1 := ite_eq_left hc
      change J x = (ε i : ℝ) * |J x|
      simp [hε, abs_of_pos hx']
    · have hc : J (center i) < 0 := hNeg ⟨center i,hCenter,rfl⟩
      have hx' : J x < 0 := hNeg ⟨x,hx,rfl⟩
      have hε : ε i = -1 := ite_eq_right hc.not_gt
      change J x = (ε i : ℝ) * |J x|
      simp [hε, abs_of_neg hx']
  run_tac do liftM (recordBoundary "ORIGINAL_JACOBIAN_SIGN_ON_EACH_SOURCE")
  refine ⟨hSign,?_⟩
  intro a ha
  have hSheet (i : Fin n) :
      IntegrableOn (fun x => (fderiv ℝ (f i) x).det * a (f i x)) (e i).source μ ∧
      (∫ x in (e i).source, (fderiv ℝ (f i) x).det * a (f i x) ∂μ) =
        (ε i : ℝ) * (∫ y in W, a y ∂μ) := by
    obtain ⟨hTarget,_,_,hAgree,hDiff,_⟩ := hSheets i
    have hOpen := (e i).open_source
    have hMeas := hOpen.measurableSet
    have hInj : InjOn (f i) (e i).source :=
      hAgree.injOn_iff.mp (e i).toPartialEquiv.injOn
    have hImage : (f i) '' (e i).source = W :=
      hAgree.image_eq.symm.trans ((e i).image_source_eq_target.trans hTarget)
    have hDeriv (x : X) (hx : x ∈ (e i).source) :
        HasFDerivWithinAt (f i) (fderiv ℝ (f i) x) (e i).source x := by
      have hAt : DifferentiableAt ℝ (f i) x :=
        ((hDiff x hx).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
      exact hAt.hasFDerivAt.hasFDerivWithinAt
    let weighted : X → ℝ := fun x => |(fderiv ℝ (f i) x).det| * a (f i x)
    have hA : IntegrableOn a ((f i) '' (e i).source) μ := hImage.symm ▸ ha
    have hInt : IntegrableOn weighted (e i).source μ :=
      (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hMeas hDeriv hInj a).1 hA
    have hIntegral : (∫ x in (e i).source, weighted x ∂μ) = ∫ y in W, a y ∂μ :=
      (integral_image_eq_integral_abs_det_fderiv_smul μ hMeas hDeriv hInj a).symm.trans
        (by rw [hImage])
    have hEq : EqOn (fun x => (fderiv ℝ (f i) x).det * a (f i x))
        (fun x => (ε i : ℝ) * weighted x) (e i).source := by
      intro x hx
      exact (congrArg (fun r => r * a (f i x)) (hSign i x hx)).trans (mul_assoc _ _ _)
    have hSigned : IntegrableOn (fun x => (ε i : ℝ) * weighted x) (e i).source μ :=
      hInt.const_mul (ε i : ℝ)
    refine ⟨hSigned.congr_fun hEq.symm hMeas,?_⟩
    calc
      _ = ∫ x in (e i).source, (ε i : ℝ) * weighted x ∂μ :=
        setIntegral_congr_fun hMeas hEq
      _ = (ε i : ℝ) * (∫ x in (e i).source, weighted x ∂μ) := integral_const_mul _ _
      _ = (ε i : ℝ) * (∫ y in W, a y ∂μ) := congrArg ((ε i : ℝ) * ·) hIntegral
  run_tac do liftM (recordBoundary "ACTUAL_INTEGRABILITY_AND_HAAR_CHANGE_OF_VARIABLES")
  refine ⟨fun i => (hSheet i).1,?_⟩
  calc
    _ = ∑ i : Fin n, (ε i : ℝ) * (∫ y in W, a y ∂μ) :=
      Finset.sum_congr rfl fun i _ => (hSheet i).2
    _ = _ := by rw [← Finset.sum_mul, Int.cast_sum]

run_cmd recordBoundary "SIGNED_INTEGER_SUM_SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.CommonThreeDimensionalInverseSheetsGiveSignedIntegral
