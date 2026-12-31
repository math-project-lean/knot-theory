import KnotHolonomy.ProofExecution20261113.OriginalGlobalSheetProductHasItsActualRimPeriods
import KnotHolonomy.ProofExecution20261113.OriginalDiskInverseDirectionsHaveTheirActualAngularPeriod
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
open Set Function Filter Manifold Topology MeasureTheory
open scoped Topology ContDiff Manifold unitInterval
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113.OriginalActualInverseNormalHasItsSignedRealAngularPeriod (angularRate)
open KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes (properSourceBoundaryCurve)
open KnotHolonomy.ProofExecution20261113.OriginalGlobalSheetProductHasItsActualRimPeriods

namespace KnotHolonomy.ProofExecution20261113.OriginalSheetAdjustedRimsHaveTheirExactRealPeriods

private theorem axis_smooth (Q : Circle → E2 →L[ℝ] E2)
    (hQS : ContMDiff (𝓡 1) 𝓘(ℝ,E2 →L[ℝ] E2) ∞ Q)
    (hQ : ∀ z : Circle, Bijective (Q z)) :
    let W := fun t => Complex.orthonormalBasisOneI.repr.symm ((Q (Circle.exp t)).inverse (basis2 0))
    ContDiff ℝ ∞ W ∧ ∀ t, W t ≠ 0 := by
  intro W
  let E := Complex.orthonormalBasisOneI.repr.symm
  let R := fun a : ℝ => Q (Circle.exp a)
  let e := fun a => (LinearEquiv.ofBijective (R a).toLinearMap (hQ (Circle.exp a))).toContinuousLinearEquiv
  let A := fun a : ℝ => E.toContinuousLinearEquiv.toContinuousLinearMap.comp (R a).inverse
  have hr : ContDiff ℝ ∞ R := contMDiff_iff_contDiff.mp (hQS.comp contMDiff_circleExp)
  have hr' : ContDiff ℝ ∞ (fun a => (R a).inverse) := by
    rw [contDiff_iff_contDiffAt]
    intro a
    exact (contDiffAt_map_inverse (e a)).comp a (hr.contDiffAt)
  have hs (u : E2) : ContDiff ℝ ∞ (fun a => A a u) :=
    E.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp (hr'.clm_apply contDiff_const)
  have hi (a : ℝ) : Injective (A a) := by
    have inv : (R a).inverse = (e a).symm.toContinuousLinearMap :=
      ContinuousLinearMap.inverse_equiv (e a)
    unfold A
    rw [inv]
    exact E.injective.comp (e a).symm.injective
  have hn (a : ℝ) (u : E2) (hu : u ≠ 0) : A a u ≠ 0 :=
    fun h => hu (hi a (h.trans (map_zero _).symm))
  have h0 : basis2 (0 : Fin 2) ≠ 0 := by
    intro h
    have bad := congrArg (fun v : E2 => v 0) h
    simp [basis2] at bad
  exact ⟨hs _, fun t => hn t _ h0⟩

private theorem corrected (r : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ)
    (hr : Continuous r) (hf : ContDiff ℝ ∞ f) (hn : ∀ t, f t ≠ 0) :
    Continuous (fun t => r t - x * angularRate f t) ∧
    IntervalIntegrable (fun t => r t - x * angularRate f t) volume 0 (2 * Real.pi) ∧
    (∫ t in (0 : ℝ)..(2 * Real.pi), r t - x * angularRate f t) =
      (∫ t in (0 : ℝ)..(2 * Real.pi), r t) - x * (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate f t) := by
  have ha : Continuous (angularRate f) :=
    Complex.continuous_im.comp ((hf.continuous.inv₀ hn).mul (hf.continuous_deriv (by simp)))
  have hx : Continuous (fun t => x * angularRate f t) := continuous_const.mul ha
  have hc := hr.sub hx
  refine ⟨hc, hc.intervalIntegrable _ _, ?_⟩
  rw [intervalIntegral.integral_sub (hr.intervalIntegrable _ _) (hx.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]

theorem the_sheet_adjusted_rims_have_their_exact_real_periods :
  ∀ {K : Representative} (d : ImmersedDisk K) (Q : Circle → E2 →L[ℝ] E2)
      (F₁ : ℝ → ℂ) (rim : Bool → ℝ → ℝ) (x : ℝ) (c : ℤ),
    let n : ℤ := 2 * ((positiveDoublePointCount d : ℤ) - (negativeDoublePointCount d : ℤ))
    ContMDiff (𝓡 1) 𝓘(ℝ,E2 →L[ℝ] E2) ∞ Q →
    (∀ z : Circle, Bijective (Q z)) →
    (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate (fun s =>
      Complex.orthonormalBasisOneI.repr.symm ((Q (Circle.exp s)).inverse (basis2 0))) t) =
      2 * Real.pi * ((n : ℝ) - (c : ℝ)) →
    ContDiff ℝ ∞ F₁ → (∀ t, F₁ t ≠ 0) →
    (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate F₁ t) = 0 →
    (∀ e, Continuous (rim e)) →
    (∫ t in (0 : ℝ)..(2 * Real.pi), rim true t) = -(x * (2 * Real.pi)) * (c : ℝ) →
    (∫ t in (0 : ℝ)..(2 * Real.pi), rim false t) = 0 →
    let U := fun p : PuncturedSource d =>
      ∏ a : ActualDoublePoint d × Bool, sourceSheetComplexChart d a.1 a.2 p
    let wOut := fun t => Complex.orthonormalBasisOneI.repr.symm ((Q (Circle.exp t)).inverse (basis2 0))
    let WOut := fun t => wOut t * U (properSourceBoundaryCurve d true t)
    let WIn := fun t => F₁ t * U (properSourceBoundaryCurve d false t)
    let COut := fun t => rim true t - x * angularRate WOut t
    let CIn := fun t => rim false t - x * angularRate WIn t
    ContDiff ℝ ∞ wOut ∧ (∀ t, wOut t ≠ 0) ∧
    ContDiff ℝ ∞ WOut ∧ (∀ t, WOut t ≠ 0) ∧
    ContDiff ℝ ∞ WIn ∧ (∀ t, WIn t ≠ 0) ∧
    (∀ t, angularRate WOut t = angularRate wOut t +
      angularRate (fun s => U (properSourceBoundaryCurve d true s)) t) ∧
    (∀ t, angularRate WIn t = angularRate F₁ t +
      angularRate (fun s => U (properSourceBoundaryCurve d false s)) t) ∧
    IntervalIntegrable (angularRate WOut) volume 0 (2 * Real.pi) ∧
    IntervalIntegrable (angularRate WIn) volume 0 (2 * Real.pi) ∧
    (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate WOut t) =
      2 * Real.pi * (4 * (positiveDoublePointCount d : ℝ) - (c : ℝ)) ∧
    (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate WIn t) = 0 ∧
    Continuous COut ∧ IntervalIntegrable COut volume 0 (2 * Real.pi) ∧
    Continuous CIn ∧ IntervalIntegrable CIn volume 0 (2 * Real.pi) ∧
    (∫ t in (0 : ℝ)..(2 * Real.pi), COut t) = -(8 * Real.pi) * x * (positiveDoublePointCount d : ℝ) ∧
    (∫ t in (0 : ℝ)..(2 * Real.pi), CIn t) = 0 ∧
    (∫ t in (0 : ℝ)..(2 * Real.pi), COut t) - (∫ t in (0 : ℝ)..(2 * Real.pi), CIn t) =
      -(8 * Real.pi) * x * (positiveDoublePointCount d : ℝ) ∧
    (∫ t in (0 : ℝ)..(2 * Real.pi), COut t - CIn t) =
      -(8 * Real.pi) * x * (positiveDoublePointCount d : ℝ) := by
  intro K d Q F₁ rim x c n hQS hQ haxis hs hn hp hr ho hi U wOut WOut WIn COut CIn
  obtain ⟨hw,hwz⟩ := axis_smooth Q hQS hQ
  obtain ⟨_,hprod⟩ := the_global_sheet_product_has_its_actual_rim_periods d
  obtain ⟨hso,hzo,hro,_,hio,hpo⟩ := (hprod true).2.2.2.2.2 wOut hw hwz
  obtain ⟨hsi,hzi,hri,_,hii,hpi⟩ := (hprod false).2.2.2.2.2 F₁ hs hn
  have hau : (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate WOut t) =
      2 * Real.pi * (4 * (positiveDoublePointCount d : ℝ) - (c : ℝ)) := by
    refine hpo.trans ?_
    change (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate wOut t) =
      2 * Real.pi * ((n : ℝ) - (c : ℝ)) at haxis
    rw [haxis]
    simp only [n, ite_true, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
      Int.cast_mul, Int.cast_sub, Int.cast_ofNat, Int.cast_natCast]
    ring
  have hai : (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate WIn t) = 0 := by
    refine hpi.trans ?_
    rw [hp]; simp
  obtain ⟨hco,hijo,hjo⟩ := corrected (rim true) WOut x (hr true) hso hzo
  obtain ⟨hci,hiji,hji⟩ := corrected (rim false) WIn x (hr false) hsi hzi
  have hOut : (∫ t in (0 : ℝ)..(2 * Real.pi), COut t) =
      -(8 * Real.pi) * x * (positiveDoublePointCount d : ℝ) := by
    refine hjo.trans ?_
    rw [ho, hau]
    ring
  have hIn : (∫ t in (0 : ℝ)..(2 * Real.pi), CIn t) = 0 := by
    refine hji.trans ?_
    rw [hi, hai, mul_zero, sub_zero]
  refine ⟨hw, hwz, hso, hzo, hsi, hzi, hro, hri, hio, hii, hau, hai, hco, hijo, hci, hiji,
    hOut, hIn, ?_, ?_⟩
  · rw [hIn, sub_zero, hOut]
  · exact (intervalIntegral.integral_sub (f := COut) (g := CIn) hijo hiji).trans
      (by rw [hIn, sub_zero, hOut])

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (Q : Circle → E2 →L[ℝ] E2)
      (F₁ : ℝ → ℂ) (rim : Bool → ℝ → ℝ) (x : ℝ) (c : ℤ),
    let n : ℤ := 2 * ((positiveDoublePointCount d : ℤ) - (negativeDoublePointCount d : ℤ))
    ContMDiff (𝓡 1) 𝓘(ℝ,E2 →L[ℝ] E2) ∞ Q →
    (∀ z : Circle, Bijective (Q z)) →
    (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate (fun s =>
      Complex.orthonormalBasisOneI.repr.symm ((Q (Circle.exp s)).inverse (basis2 0))) t) =
      2 * Real.pi * ((n : ℝ) - (c : ℝ)) →
    ContDiff ℝ ∞ F₁ → (∀ t, F₁ t ≠ 0) →
    (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate F₁ t) = 0 →
    (∀ e, Continuous (rim e)) →
    (∫ t in (0 : ℝ)..(2 * Real.pi), rim true t) = -(x * (2 * Real.pi)) * (c : ℝ) →
    (∫ t in (0 : ℝ)..(2 * Real.pi), rim false t) = 0 →
    let U := fun p : PuncturedSource d =>
      ∏ a : ActualDoublePoint d × Bool, sourceSheetComplexChart d a.1 a.2 p
    let wOut := fun t => Complex.orthonormalBasisOneI.repr.symm ((Q (Circle.exp t)).inverse (basis2 0))
    let WOut := fun t => wOut t * U (properSourceBoundaryCurve d true t)
    let WIn := fun t => F₁ t * U (properSourceBoundaryCurve d false t)
    let COut := fun t => rim true t - x * angularRate WOut t
    let CIn := fun t => rim false t - x * angularRate WIn t
    ContDiff ℝ ∞ wOut ∧ (∀ t, wOut t ≠ 0) ∧
    ContDiff ℝ ∞ WOut ∧ (∀ t, WOut t ≠ 0) ∧
    ContDiff ℝ ∞ WIn ∧ (∀ t, WIn t ≠ 0) ∧
    (∀ t, angularRate WOut t = angularRate wOut t +
      angularRate (fun s => U (properSourceBoundaryCurve d true s)) t) ∧
    (∀ t, angularRate WIn t = angularRate F₁ t +
      angularRate (fun s => U (properSourceBoundaryCurve d false s)) t) ∧
    IntervalIntegrable (angularRate WOut) volume 0 (2 * Real.pi) ∧
    IntervalIntegrable (angularRate WIn) volume 0 (2 * Real.pi) ∧
    (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate WOut t) =
      2 * Real.pi * (4 * (positiveDoublePointCount d : ℝ) - (c : ℝ)) ∧
    (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate WIn t) = 0 ∧
    Continuous COut ∧ IntervalIntegrable COut volume 0 (2 * Real.pi) ∧
    Continuous CIn ∧ IntervalIntegrable CIn volume 0 (2 * Real.pi) ∧
    (∫ t in (0 : ℝ)..(2 * Real.pi), COut t) = -(8 * Real.pi) * x * (positiveDoublePointCount d : ℝ) ∧
    (∫ t in (0 : ℝ)..(2 * Real.pi), CIn t) = 0 ∧
    (∫ t in (0 : ℝ)..(2 * Real.pi), COut t) - (∫ t in (0 : ℝ)..(2 * Real.pi), CIn t) =
      -(8 * Real.pi) * x * (positiveDoublePointCount d : ℝ) ∧
    (∫ t in (0 : ℝ)..(2 * Real.pi), COut t - CIn t) =
      -(8 * Real.pi) * x * (positiveDoublePointCount d : ℝ) := the_sheet_adjusted_rims_have_their_exact_real_periods

end KnotHolonomy.ProofExecution20261113.OriginalSheetAdjustedRimsHaveTheirExactRealPeriods
