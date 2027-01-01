import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01IncomingActualPhysicalClock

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
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Family.KnotBoundaryTorus
open GG20
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Topology.CircleFundamentalGroup
open GG20
def incomingSpatialComplex : C(Complement unknotRepresentative,PuncturedNormal) :=
  ⟨fun b=>⟨complexToNative.symm (unknotNormalReadout b.val.val),fun e=>unknotNormalReadout_complement_ne_zero b
    (complexToNative.symm.injective (e.trans (map_zero complexToNative.symm).symm))⟩,
   (complexToNative.symm.continuous.comp (unknotNormalReadout.continuous.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _⟩
def incomingSpatialPhase := normalPhase.comp incomingSpatialComplex
theorem incomingPhysicalRadiusPhase (r : ℝ) (hr : 0<r) (hrK : r<tubeRadius unknotRepresentative) :
    incomingSpatialPhase.comp (originalRadiusMeridian unknotRepresentative 1 r hr hrK)=ContinuousMap.id Circle := by
  apply ContinuousMap.ext; intro v; apply Subtype.ext
  let f := originalRadiusMeridian unknotRepresentative 1 r hr hrK
  have eq : unknotNormalReadout (f v).val.val=(scale (r • circleCoordinates v)) • (r • circleCoordinates v) := by
    rw [show (f v).val=tubeMap unknotRepresentative (1,r • circleCoordinates v) from originalRadiusMeridian_readback _ _ _ _ _ _]
    simp only [tubeMap_coe,ambientTube,map_smul,map_add,unknotNormalReadout_position,unknotNormalReadout_normal,zero_add]
  have ep : complexToNative.symm (unknotNormalReadout (f v).val.val)=
      (scale (r • circleCoordinates v)*r) • (v:ℂ) := by
    rw [eq,smul_smul,map_smul]; exact congrArg _ (complexToNative.symm_apply_apply (v:ℂ))
  change complexToNative.symm (unknotNormalReadout (f v).val.val) / ((‖complexToNative.symm (unknotNormalReadout (f v).val.val)‖:ℝ):ℂ)=_
  rw [ep,norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos (scale_pos _) hr),Circle.norm_coe,mul_one,Complex.real_smul]
  apply (div_eq_iff (by exact_mod_cast (mul_pos (scale_pos (r • circleCoordinates v)) hr).ne')).mpr
  exact mul_comm _ _
theorem incomingSpatialCharacter_positive (s : Circle) :
    integralSingularHomologyMap 1 incomingSpatialPhase (originalExteriorPositiveMeridianClass unknotRepresentative s)=positiveCircleClass := by
  let r := tubeRadius unknotRepresentative/2
  have hr : 0<r := half_pos (tubeRadius_pos _)
  have hrK : r<tubeRadius unknotRepresentative := half_lt_self (tubeRadius_pos _)
  let f := originalRadiusMeridian unknotRepresentative 1 r hr hrK
  have h := originalRadiusMeridian_homology_positive unknotRepresentative 1 r hr hrK
  have eq := integralSingularHomologyMap_comp 1 f incomingSpatialPhase
  have e : incomingSpatialPhase.comp f=ContinuousMap.id Circle := incomingPhysicalRadiusPhase r hr hrK
  rw [e,integralSingularHomologyMap_id] at eq
  have c := congrArg (fun L=>L positiveCircleClass) eq
  rw [originalPositiveMeridian_anchor_independent unknotRepresentative s 1,←h]
  exact c.symm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.incomingSpatialCharacter_positive
