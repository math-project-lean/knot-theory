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
include hS hPositive in
theorem actualPhysicalMeridian_punctBoxClass (z : Model 2) (hz : 0<z 1) (a : axisPlane) (ha : a.val∈(C).chart.source)
    (e : originalEndTube (d:=d.disk) true z 0=(C).chart a.val) (R : ℝ) (hR : 0<R) :
    ∃ ε>0,∀ r (hr : 0<r),r<ε → ∃ hrR : r<R,∃ W : C(Circle,punctBox (a:=a) (R:=R)),
      (∀ v,(C).chart (origPunctPos (W v))=originalEndTube (d:=d.disk) true z (nativeCircleVector r v)) ∧
      integralSingularHomologyMap 1 W positiveCircleClass =
        integralSingularHomologyMap 1 (((centerNative (a:=a) hR).comp (ballToNative R)).comp (positiveBallCircle R r hr hrR)) positiveCircleClass := by
  have hp : originalEndTube (d:=d.disk) true z 0∈(C).chart.target := e.symm ▸ (C).chart.map_source ha
  obtain ⟨ε,hε,hclass⟩ := literalPostedBoxMeridianClass x d n S hS hPositive p z hz hp a R hR
  obtain ⟨T,hT,V,hV⟩ := actualSliceBoxGerm x d n S p z hz a ha e R hR
  refine ⟨min ε T,lt_min hε hT,?_⟩
  intro r hr he
  obtain ⟨hc,hrR,hs,eq⟩ := hclass r hr (he.trans_le (min_le_left _ _))
  have bd (v : Circle) : nativeCircleVector r v ∈ Metric.ball (0:Model 2) T := by
    rw [Metric.mem_ball,dist_zero_right,nativeCircleVector_norm r hr];exact he.trans_le (min_le_right _ _)
  let U : C(Circle,Metric.ball (0:Model 2) T) :=
    ⟨fun v=>⟨nativeCircleVector r v,bd v⟩,((complexToNative.continuous.comp continuous_subtype_val).const_smul r).subtype_mk bd⟩
  let B := ContinuousMap.fst.comp (V.comp U)
  let F := actualMeridianSlice x d n S p true z
  let Z := (ballToNative R).comp (ballMap R (fun v=>nativeComplexMap F (circleVector r v)) hc hs)
  let W := nativeBoxCircle B Z
  refine ⟨hrR,W,?_,eq B⟩
  intro v
  have ev : origPunctPos (W v)=originalBoxPos (V (U v)) := by
    apply congrArg axisBoxJoin
    refine Prod.ext ?_ ?_
    · rfl
    exact (native_ball_curve_readback F R r hc hs v).trans (hV (U v)).2.symm
  rw [ev]; exact (hV (U v)).1
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualPhysicalMeridian_punctBoxClass
