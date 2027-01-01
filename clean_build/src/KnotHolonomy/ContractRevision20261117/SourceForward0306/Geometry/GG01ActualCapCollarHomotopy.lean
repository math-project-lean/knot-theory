import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24CapIntegerAllBase
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01OutgoingMeridianTest
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01OutgoingFilledNative
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01CapConvexLift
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
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (C : AdaptedNormalChart G)
open GG17 GG13CoverNative
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover SourceCapLocalNativeLift
variable (n : ℕ) (hn : 0<n)
open SourceActualSeifertCap SourceActualCapCyclicCover
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open SourceCapBranchedTopology
open SourceActualCapNormalCharts SourceActualCapLocalNativeTube SourceCapNativeTubeDiffeomorph
open SourceCapHalfspaceModel SourceActualCapContractibleCharts
open KnotHolonomy.Geometry.SurfaceLocalGeometry (Plane)
open SourceActualCapSphereCoordinates SourceActualCapSphereRegularity SourceActualCapInteriorCollar
open SourceCapPointMeridianCharacter SourcePositiveMeridianCharacter KnotHolonomy.Family.KnotComplement
open scoped Topology ContDiff
abbrev trueCapParam := Complement d.representative × capAttachmentTimeOpen x d
def actualCollarTraceValue (v : unitInterval × trueCapParam x d) : E4 :=
  capSphereTimeMap x d (v.2.1.val,(v.1:ℝ)*v.2.2.val)
theorem actualCollarTrace_cont : Continuous (actualCollarTraceValue x d) :=
  (capSphereTimeMap_contMDiff x d).continuous.comp
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
      ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))
theorem actualCollarTrace_zero (b : trueCapParam x d) :
    actualCollarTraceValue x d (0,b)=b.1.val.val := by
  change capSphereTimeMap x d (_, (0:ℝ)*_)=_
  rw [zero_mul]; change capFlow x d _ 0=_; exact?
theorem actualCollarTrace_member (v : unitInterval × trueCapParam x d) :
    actualCollarTraceValue x d v ∈ Metric.closedBall (0:E4) 1 ∧
    actualCollarTraceValue x d v ∉ sourceCapDivisor x d := by
  by_cases h : v.1=0
  · rw [show v=(0,v.2) from Prod.ext h rfl,actualCollarTrace_zero]
    exact ⟨(sourceCapBoundaryInclusion x d v.2.1).val.property,(sourceCapBoundaryInclusion x d v.2.1).property⟩
  · have pos : 0<(v.1:ℝ) := lt_of_le_of_ne v.1.property.1 (fun he=>h (Subtype.ext he.symm))
    let t : capAttachmentTimeOpen x d := ⟨(v.1:ℝ)*v.2.2.val,mul_pos pos v.2.2.property.1,
      (mul_le_of_le_one_left v.2.2.property.1.le v.1.property.2).trans_lt v.2.2.property.2⟩
    let b := (v.2.1.val,t)
    exact ⟨Metric.ball_subset_closedBall (show (capAttachmentCapPoint x d b).val∈Metric.ball (0:E4) 1 from (capAttachmentCapPoint x d b).property),
      fun hz=>v.2.1.property ((capInteriorCollar_divisor_iff x d (capAttachmentParameter x d b)).mp hz)⟩
def actualCollarTrace : C(unitInterval × trueCapParam x d,SourceCapComplement x d) :=
  ⟨fun v=>⟨⟨actualCollarTraceValue x d v,(actualCollarTrace_member x d v).1⟩,(actualCollarTrace_member x d v).2⟩,
    ((actualCollarTrace_cont x d).subtype_mk _).subtype_mk _⟩
def trueCapInterior : C(trueCapParam x d,SourceCapComplement x d) :=
  (actualCollarTrace x d).comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))
def actualCollarToBoundary : ((sourceCapBoundaryInclusion x d).comp (ContinuousMap.fst)).Homotopy (trueCapInterior x d) where
  toFun := actualCollarTrace x d
  continuous_toFun := (actualCollarTrace x d).continuous
  map_zero_left b := Subtype.ext (Subtype.ext (actualCollarTrace_zero x d b))
  map_one_left b := rfl
theorem actualInteriorPosting (b : trueCapParam x d) :
    (trueCapInterior x d b).val.val=(capAttachmentCapPoint x d (b.1.val,b.2)).val := by
  change capSphereTimeMap x d (_, (1:ℝ)*_)=_
  rw [one_mul]; rfl
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualCollarToBoundary
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualInteriorPosting
