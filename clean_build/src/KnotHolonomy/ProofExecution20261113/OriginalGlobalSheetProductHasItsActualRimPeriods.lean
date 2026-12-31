import KnotHolonomy.ProofExecution20261113.OriginalFiniteProductsHaveAdditiveAngularPeriods
import KnotHolonomy.ProofExecution20261113.OriginalSourceSheetCoordinatesHaveTheirActualRimPeriods
import KnotHolonomy.ProofExecution20261113.OriginalGlobalSheetProductHasItsExactSimpleZeros
import KnotHolonomy.Dots.Development.ImmersedCobordism.SignedCounts

noncomputable section
open MeasureTheory
open scoped ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113.OriginalActualInverseNormalHasItsSignedRealAngularPeriod (angularRate)
open KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes (properSourceBoundaryCurve)
open KnotHolonomy.ProofExecution20261113.OriginalFiniteProductsHaveAdditiveAngularPeriods
open KnotHolonomy.ProofExecution20261113.OriginalSourceSheetCoordinatesHaveTheirActualRimPeriods
open KnotHolonomy.ProofExecution20261113.OriginalGlobalSheetProductHasItsExactSimpleZeros

namespace KnotHolonomy.ProofExecution20261113.OriginalGlobalSheetProductHasItsActualRimPeriods

theorem the_global_sheet_product_has_its_actual_rim_periods :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let I := ActualDoublePoint d × Bool
    let u := fun (a : I) (p : PuncturedSource d) => sourceSheetComplexChart d a.1 a.2 p
    let U := fun p => ∏ a : I, u a p
    let n : ℕ := 2 * (positiveDoublePointCount d + negativeDoublePointCount d)
    Fintype.card (ActualDoublePoint d × Bool) = n ∧
    ∀ e : Bool,
      let γ := properSourceBoundaryCurve d e
      let f := fun t => U (γ t)
      let P : ℝ := if e then (2 * Real.pi) * (n : ℝ) else 0
      ContDiff ℝ ∞ f ∧ (∀ t, f t ≠ 0) ∧
      (∀ t, angularRate f t = ∑ a : I, angularRate (fun x => u a (γ x)) t) ∧
      IntervalIntegrable (angularRate f) volume 0 (2 * Real.pi) ∧
      (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate f t) = P ∧
      ∀ w : ℝ → ℂ, ContDiff ℝ ∞ w → (∀ t, w t ≠ 0) →
        let W := fun t => w t * f t
        ContDiff ℝ ∞ W ∧ (∀ t, W t ≠ 0) ∧
        (∀ t, angularRate W t = angularRate w t + angularRate f t) ∧
        IntervalIntegrable (angularRate w) volume 0 (2 * Real.pi) ∧
        IntervalIntegrable (angularRate W) volume 0 (2 * Real.pi) ∧
        (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate W t) =
          (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate w t) + P := by
  intro K d I u U n
  have hc : Fintype.card I = n := by
    unfold n
    rw [positive_add_negative_eq_total]
    exact (the_actual_global_sheet_product_has_its_exact_simple_zeros d).1
  refine ⟨hc, ?_⟩
  intro e γ f P
  let g := fun (a : I) (t : ℝ) => u a (γ t)
  have hg (a : I) : ContDiff ℝ ∞ (g a) ∧ (∀ t, g a t ≠ 0) ∧
      IntervalIntegrable (angularRate (g a)) volume 0 (2 * Real.pi) ∧
      (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate (g a) t) =
        if e then 2 * Real.pi else 0 :=
    the_actual_source_sheet_coordinates_have_their_rim_periods d a.1 a.2 e
  obtain ⟨hs, hz, hr, hi, hsum, hmul⟩ :=
    finite_products_have_additive_angular_periods Finset.univ g
      (fun a _ => (hg a).1) (fun a _ => (hg a).2.1)
  have hp : (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate f t) = P := by
    refine hsum.trans ?_
    calc
      _ = ∑ _a : I, (if e then 2 * Real.pi else 0) :=
        Finset.sum_congr rfl fun a _ => (hg a).2.2.2
      _ = P := by
        rw [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul]
        cases e <;> simp [P, mul_comm]
  refine ⟨hs, hz, hr, hi, hp, ?_⟩
  intro w hw hwn W
  obtain ⟨hs', hz', hr', hiw, hi', heq⟩ := hmul w hw hwn
  refine ⟨hs', hz', hr', hiw, hi', ?_⟩
  exact heq.trans (congrArg (fun x => (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate w t) + x) hp)

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let I := ActualDoublePoint d × Bool
    let u := fun (a : I) (p : PuncturedSource d) => sourceSheetComplexChart d a.1 a.2 p
    let U := fun p => ∏ a : I, u a p
    let n : ℕ := 2 * (positiveDoublePointCount d + negativeDoublePointCount d)
    Fintype.card (ActualDoublePoint d × Bool) = n ∧
    ∀ e : Bool,
      let γ := properSourceBoundaryCurve d e
      let f := fun t => U (γ t)
      let P : ℝ := if e then (2 * Real.pi) * (n : ℝ) else 0
      ContDiff ℝ ∞ f ∧ (∀ t, f t ≠ 0) ∧
      (∀ t, angularRate f t = ∑ a : I, angularRate (fun x => u a (γ x)) t) ∧
      IntervalIntegrable (angularRate f) volume 0 (2 * Real.pi) ∧
      (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate f t) = P ∧
      ∀ w : ℝ → ℂ, ContDiff ℝ ∞ w → (∀ t, w t ≠ 0) →
        let W := fun t => w t * f t
        ContDiff ℝ ∞ W ∧ (∀ t, W t ≠ 0) ∧
        (∀ t, angularRate W t = angularRate w t + angularRate f t) ∧
        IntervalIntegrable (angularRate w) volume 0 (2 * Real.pi) ∧
        IntervalIntegrable (angularRate W) volume 0 (2 * Real.pi) ∧
        (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate W t) =
          (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate w t) + P := the_global_sheet_product_has_its_actual_rim_periods

end KnotHolonomy.ProofExecution20261113.OriginalGlobalSheetProductHasItsActualRimPeriods
