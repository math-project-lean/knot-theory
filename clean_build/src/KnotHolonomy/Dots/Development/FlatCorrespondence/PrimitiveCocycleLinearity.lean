import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveCombinationTransport
import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveMonodromyCohomology

/-! Genuine covering-lift linearity descends to the actual native group cocycle. -/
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
local instance cocycleLinearitySu2Module : Module ℝ su2 := (inferInstance : NormedSpace ℝ su2).toModule

variable {X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X]
  {ι : Type*} {b : X} (C : SimplyConnectedOpenCover X ι)
  (p : (x : X) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup X b →* SU2)
  (q₁ q₂ q₃ : ι → X → su2)
  (h₁ : ∀ i j, IsLocallyConstant
    (fun x : ↥((adjointBundleCore C p ρ).baseSet i ∩ (adjointBundleCore C p ρ).baseSet j) =>
      primitiveShift (adjointBundleCore C p ρ) q₁ i j x.val))
  (h₂ : ∀ i j, IsLocallyConstant
    (fun x : ↥((adjointBundleCore C p ρ).baseSet i ∩ (adjointBundleCore C p ρ).baseSet j) =>
      primitiveShift (adjointBundleCore C p ρ) q₂ i j x.val))
  (h₃ : ∀ i j, IsLocallyConstant
    (fun x : ↥((adjointBundleCore C p ρ).baseSet i ∩ (adjointBundleCore C p ρ).baseSet j) =>
      primitiveShift (adjointBundleCore C p ρ) q₃ i j x.val))
  (r s : ℝ)

/-- Local primitive linearity implies literal equality of the actual native cocycles,
not merely equality of their classes. No cover transport linearity is assumed. -/
theorem primitiveMonodromyCocycle_combination
    (hq : ∀ i x, x ∈ C.baseSet i → q₃ i x = r • q₁ i x + s • q₂ i x) :
    primitiveMonodromyCocycle C p ρ q₃ h₃ =
      r • primitiveMonodromyCocycle C p ρ q₁ h₁ + s • primitiveMonodromyCocycle C p ρ q₂ h₂ := by
  apply groupCohomology.cocycles₁_ext
  intro γ
  change framedPrimitiveMonodromy C p ρ q₃ h₃ γ 0 =
    r • framedPrimitiveMonodromy C p ρ q₁ h₁ γ 0 + s • framedPrimitiveMonodromy C p ρ q₂ h₂ γ 0
  unfold framedPrimitiveMonodromy primitiveMonodromy
  simp only [map_zero]
  have hc := primitiveMonodromy_combination (adjointBundleCore C p ρ)
    (adjointBundleCore_locallyConstant C p ρ) q₁ q₂ q₃ h₁ h₂ h₃ r s hq γ (0 : su2) 0
  simp only [smul_zero, add_zero] at hc
  change adjointLinear (show SU2 from representationBaseFrame C p ρ)⁻¹
    (discreteMonodromyValue (primitiveTorsorCore (adjointBundleCore C p ρ) q₃
      (adjointBundleCore_locallyConstant C p ρ) h₃) γ 0) = _
  rw [hc, map_add, map_smul, map_smul]
  rfl

/-- The actual native H1 obstruction inherits the proved geometric linearity. -/
theorem primitiveMonodromyH1_combination
    (hq : ∀ i x, x ∈ C.baseSet i → q₃ i x = r • q₁ i x + s • q₂ i x) :
    groupCohomology.H1π (adjointRep ρ) (primitiveMonodromyCocycle C p ρ q₃ h₃) =
      r • groupCohomology.H1π (adjointRep ρ) (primitiveMonodromyCocycle C p ρ q₁ h₁) +
      s • groupCohomology.H1π (adjointRep ρ) (primitiveMonodromyCocycle C p ρ q₂ h₂) := by
  rw [primitiveMonodromyCocycle_combination C p ρ q₁ q₂ q₃ h₁ h₂ h₃ r s hq,
    map_add, map_smul, map_smul]

end KnotHolonomy.Dots.Development.FlatCorrespondence
