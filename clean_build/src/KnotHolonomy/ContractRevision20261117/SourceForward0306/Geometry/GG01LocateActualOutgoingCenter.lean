import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01PhysicalCircleBoxPosting

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualIncomingAttachment001
open GG25Canonical GP01 GG13
open ASDNormalConventions GG21PositiveNormalDictionary
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110.SourceOriginalOutgoingNormalOrientation
open KnotHolonomy.ContractRevision20261031.ActualOriginalEndNormalBlock
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hPositive : PositiveNormalConvention S) (p : Completion.Surface d.disk)
set_option quotPrecheck false
local notation "C" => (S.atlas.charts p).chart
open KnotHolonomy.ContractRevision20261031.ActualOriginalEndTubeDerivative
open KnotHolonomy.ContractRevision20261029.ActualAxisCoordinateSplit
open KnotHolonomy.Family.KnotTubeMap
open scoped ContDiff Manifold
open GG21PositiveNormalWinding GG19 DifferentialGeometry.Topology
open SourceActualCapInteriorCollar
theorem locateActualOutgoingCenter (a : axisPlane) (ha : a.val∈(C).chart.source)
    (hp : (C).chart a.val∈range (originalCollarAmbient x d S.completion true)) :
    ∃ z : Model 2,0<z 1 ∧ originalEndTube (d:=d.disk) true z 0=(C).chart a.val := by
  obtain ⟨b,hb⟩ := hp
  have surf : (C).chart a.val∈range (Completion.surfaceMap d.disk) := by
    rw [(C).surface_iff _ ha,←normalProjection_eq_zero_iff]; exact a.property
  have so : originalCollarAmbient x d S.completion true b∈range (Completion.surfaceMap d.disk) := hb.symm ▸ surf
  have div := (actualCapAttachment_divisor_iff x d S.completion b).mpr so
  obtain ⟨s,hs⟩ := (capInteriorCollar_divisor_iff x d (capAttachmentParameter x d b)).mp div
  obtain ⟨θ,hθ⟩ : ∃ θ : ℝ,Circle.exp θ=s := Circle.exp_surjective s
  let t := capAttachmentShift x d b.2
  let z : Model 2 := WithLp.toLp 2 ![θ,t.val]
  have hz : 0<z 1 := t.property
  refine ⟨z,hz,?_⟩
  have ht : Completion.positiveTimeToEndTime t=(⟨max (z 1) 0,by change (0:ℝ)≤max (z 1) 0; exact le_max_right _ _⟩ : Completion.EndTime) :=
    Subtype.ext (max_eq_left hz.le).symm
  apply Eq.trans _ hb
  change originalEndTube (d:=d.disk) true z 0=openEndMap (d:=d.disk) true (b.1,t)
  simp only [openEndMap,endKnot,originalEndTube,ite_true,Completion.outerOpenEnd,ht,tubeMap_zero]
  change Completion.outerEnd d.disk (d.representative (Circle.exp θ),_)=_
  rw [hθ,hs]; rfl
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.locateActualOutgoingCenter
