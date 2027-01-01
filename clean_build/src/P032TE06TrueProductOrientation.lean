import P032TE06ChartProductMatching
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory DifferentialGeometry.Topology Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW PD04 PD05 PD06 DG01 DG01.RationalCap

/-- The fixed coefficient map is read outside the local-product operation. -/
theorem originalPointFromInteger_comparison (Z : TopCat.{0}) (p : Z) (r : ℕ)
    (z : integralLocalHomology r p) :
    originalPointFromInteger Z p r z =
      originalPointComparison Z p r ((integerToRationalRelativeH (puncture Z p) r).hom z) := rfl

theorem originalPointFromInteger_comparison_native (X : Type) [TopologicalSpace X]
    (p : X) (r : ℕ) (z : integralLocalHomology (X := X) r p) :
    originalPointFromInteger (TopCat.of X) p r z =
      originalPointComparison (TopCat.of X) p r
        ((integerToRationalRelativeH (X := X) ({p}ᶜ) r).hom z) := rfl

theorem original_primitive_orientation_integer_formula
    (X : Type) [TopologicalSpace X] [T2Space X] (k r : ℕ)
    (μ : integralLocalHomology r (0 : V k))
    (a : X → OpenPartialHomeomorph X (V k)) (ac : ∀ p, p ∈ (a p).source) :
    primitivePointOrientation (X := X) r μ a ac =
      fun p => (integerToRationalRelativeH (X := X) ({p}ᶜ) r).hom
        ((actualPhysicalChartNormalizingIso (X := X) r (a p) p (ac p)).inv.hom μ) := rfl

theorem original_primitive_point_from_integer
    (X : Type) [TopologicalSpace X] [T2Space X] (k r : ℕ)
    (μ : integralLocalHomology r (0 : V k))
    (a : X → OpenPartialHomeomorph X (V k)) (ac : ∀ p, p ∈ (a p).source) (p : X) :
    originalPointFromInteger (TopCat.of X) p r
      ((actualPhysicalChartNormalizingIso (X := X) r (a p) p (ac p)).inv.hom μ) =
    originalPointComparison (TopCat.of X) p r
      (primitivePointOrientation (X := X) r μ a ac p) := by
  have h := originalPointFromInteger_comparison_native X p r
    ((actualPhysicalChartNormalizingIso (X := X) r (a p) p (ac p)).inv.hom μ)
  have hp := congrFun (original_primitive_orientation_integer_formula X k r μ a ac) p
  have hq := congrArg (fun z : supportH r ({p} : Set X) =>
    originalPointComparison (TopCat.of X) p r z) hp
  exact h.trans hq.symm

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]

/-- Literal PD05 true-two and true-four orientations, through actual ordered charts. -/
theorem original_true_two_product_true_four
    (a : X → OpenPartialHomeomorph X (V 2)) (b : Y → OpenPartialHomeomorph Y (V 2))
    (ac : ∀ p, p ∈ (a p).source) (bc : ∀ q, q ∈ (b q).source) (p : X) (q : Y) :
    originalLocalProduct (TopCat.of X) (TopCat.of Y) p q
      (originalPointComparison (TopCat.of X) p 2 (trueTwoPointOrientation a ac p))
      (originalPointComparison (TopCat.of Y) q 2 (trueTwoPointOrientation b bc q)) =
    originalPointComparison (actualProduct (TopCat.of X) (TopCat.of Y)) (p,q) 4
      (trueFourPointOrientation (originalProductChartFamily a b)
        (originalProductChartFamily_source a b ac bc) (p,q)) := by
  have ha := original_primitive_point_from_integer X 2 2 literalPlaneTwo a ac p
  have hb := original_primitive_point_from_integer Y 2 2 literalPlaneTwo b bc q
  have hc := original_primitive_point_from_integer (X × Y)
    4 4 literalFourClass (originalProductChartFamily a b)
    (originalProductChartFamily_source a b ac bc) (p,q)
  have hp := congrArg₂ (originalLocalProduct (TopCat.of X) (TopCat.of Y) p q) ha hb
  have hn := original_chart_product_normalization (a p) (b q) p q (ac p) (bc q)
  have ht := hn.trans hc
  exact hp.symm.trans ht

#print axioms originalPointFromInteger_comparison
#print axioms original_primitive_point_from_integer
#print axioms original_true_two_product_true_four
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
