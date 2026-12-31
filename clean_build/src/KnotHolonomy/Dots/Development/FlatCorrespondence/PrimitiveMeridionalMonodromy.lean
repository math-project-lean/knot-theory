import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveMonodromyCohomology
import KnotHolonomy.Dots.Development.RepresentationDeformation.ParabolicNormalization

/-!
# The exact meridian-only primitive-cover constraint

For one supplied actual based loop mu, membership in the already existing
meridional cocycle submodule is equivalent to a fixed point of that loop's actual
affine covering monodromy. No condition is imposed on a longitude or on other loops.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Matrix Matrix.Norms.Elementwise
open Set Topology Bundle Filter
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.RepresentationDeformation
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] LieRing.ofAssociativeRing
local instance meridionalMonodromySu2Module : Module ℝ su2 := (inferInstance : NormedSpace ℝ su2).toModule

variable {X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X]
  {ι : Type*} {b : X} (C : SimplyConnectedOpenCover X ι)
  (p : (x : X) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup X b →* SU2)
  (q : ι → X → su2)
  (hshift : ∀ i j, IsLocallyConstant
    (fun x : ↥((adjointBundleCore C p ρ).baseSet i ∩ (adjointBundleCore C p ρ).baseSet j) =>
      primitiveShift (adjointBundleCore C p ρ) q i j x.val))

/-- Exact single-loop restriction, with Mathlib's actual coboundary sign. -/
theorem primitiveCocycle_meridional_iff_framed_fixed (μ : FundamentalGroup X b) :
    primitiveMonodromyCocycle C p ρ q hshift ∈ meridionalCocycles ρ μ ↔
      ∃ v : su2, framedPrimitiveMonodromy C p ρ q hshift μ v = v := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨-w, ?_⟩
    change adjointLinear (ρ μ) w - w = framedPrimitiveMonodromy C p ρ q hshift μ 0 at hw
    rw [framedPrimitiveMonodromy_affine, ← hw, map_neg]
    abel
  · rintro ⟨v, hv⟩
    refine ⟨-v, ?_⟩
    change adjointLinear (ρ μ) (-v) - (-v) = framedPrimitiveMonodromy C p ρ q hshift μ 0
    rw [map_neg]
    rw [framedPrimitiveMonodromy_affine] at hv
    calc
      -adjointLinear (ρ μ) v - -v = v - adjointLinear (ρ μ) v := by abel
      _ = framedPrimitiveMonodromy C p ρ q hshift μ 0 := (eq_sub_of_add_eq' hv).symm

/-- An actual native monodromy-fixed fiber point implies the exact meridional
constraint in the original representation framing. -/
theorem primitiveCocycle_meridional_of_cover_fixed (μ : FundamentalGroup X b)
    (e : (adjointPrimitiveCore C p ρ q hshift).proj ⁻¹' {b})
    (he : (discreteBundleCovering (adjointPrimitiveCore C p ρ q hshift)).monodromy μ e = e) :
    primitiveMonodromyCocycle C p ρ q hshift ∈ meridionalCocycles ρ μ := by
  apply (primitiveCocycle_meridional_iff_framed_fixed C p ρ q hshift μ).mpr
  refine ⟨adjointLinear (show SU2 from representationBaseFrame C p ρ)⁻¹
    (discreteBundleValue (adjointPrimitiveCore C p ρ q hshift) e.val), ?_⟩
  unfold framedPrimitiveMonodromy primitiveMonodromy discreteMonodromyValue
  rw [adjointLinear_apply_inv_cancel,
    discreteFiberPoint_value (adjointPrimitiveCore C p ρ q hshift) e, he]

/-- The native correction-cover formulation of the single-loop boundary restriction. -/
theorem primitiveCocycle_meridional_iff_cover_fixed (μ : FundamentalGroup X b) :
    primitiveMonodromyCocycle C p ρ q hshift ∈ meridionalCocycles ρ μ ↔
      ∃ e : (adjointPrimitiveCore C p ρ q hshift).proj ⁻¹' {b},
        (discreteBundleCovering (adjointPrimitiveCore C p ρ q hshift)).monodromy μ e = e := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := (primitiveCocycle_meridional_iff_framed_fixed C p ρ q hshift μ).mp h
    refine ⟨discreteFiberPoint (adjointPrimitiveCore C p ρ q hshift) b
      (adjointLinear (show SU2 from representationBaseFrame C p ρ) v), ?_⟩
    have he := congrArg (adjointLinear (show SU2 from representationBaseFrame C p ρ)) hv
    unfold framedPrimitiveMonodromy at he
    rw [adjointLinear_apply_inv_cancel] at he
    rw [← discreteFiberPoint_value (adjointPrimitiveCore C p ρ q hshift)
      ((discreteBundleCovering (adjointPrimitiveCore C p ρ q hshift)).monodromy μ
        (discreteFiberPoint (adjointPrimitiveCore C p ρ q hshift) b
          (adjointLinear (show SU2 from representationBaseFrame C p ρ) v)))]
    exact congrArg (discreteFiberPoint (adjointPrimitiveCore C p ρ q hshift) b) he
  · rintro ⟨e, he⟩
    exact primitiveCocycle_meridional_of_cover_fixed C p ρ q hshift μ e he

end KnotHolonomy.Dots.Development.FlatCorrespondence
