import GP031056IncomingAllFrameSeamOrientationV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031056
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042RadialV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042Band
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043Outgoing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043OverlapV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031054
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031055

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open Geometry.GP01
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open SourceUnknotNormalCoordinates
open Geometry.GG01.IncomingSign
open KnotHolonomy.Dots.Development.FlatCorrespondence
local notation "J" => SurfaceAngleTimeModel
local notation "RP" => 𝓘(ℝ,ℝ×ℝ)

theorem ontoOfPositivePlaneFrame {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (hd : Module.finrank ℝ W = 2) (L : V →ₗ[ℝ] W) (b : Fin 2 → V)
    (A : W [⋀^Fin 2]→ₗ[ℝ] ℝ) (h : 0 < A (L ∘ b)) : Surjective L := by
  have hi : LinearIndependent ℝ (L ∘ b) := by
    by_contra hn
    exact h.ne' (A.map_linearDependent _ hn)
  let e := basisOfLinearIndependentOfCardEqFinrank hi (by simp [hd])
  have he : (e : Fin 2 → W) = L ∘ b := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← e.span_eq,he]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact ⟨b i,rfl⟩
theorem incomingAngleOnto (p : ℝ × capAttachmentTimeOpen x d) :
    letI := G.surfaceCharts
    Surjective (mfderiv J RP (diskXY x d) p) ∧
      Surjective (mfderiv J (𝓡 2) (incomingRetainedAngleParam x d G) p) := by
  let := G.surfaceCharts; let := G.surfaceManifold
  constructor
  · apply ontoOfPositivePlaneFrame (by simp) _ originalSurfaceTimeAngularFrame cartesianArea
    rw [cartesianArea_value]
    exact diskXY_originalFrame_positive x d p
  · apply ontoOfPositivePlaneFrame (W := EuclideanSpace ℝ (Fin 2)) (by simp) _ originalSurfaceTimeAngularFrame
      (G.surfaceOrientation.topForm _).toAlternatingMap
    exact incomingRetainedAngle_positive x d G p
#print axioms incomingAngleOnto
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031056
