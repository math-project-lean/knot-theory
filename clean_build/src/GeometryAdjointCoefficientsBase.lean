import GeometryAdjointSlots
import GeometryLocalizationFrames

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
open Set Function
open scoped ContDiff Topology BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction P030ExactHodge
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "A" => Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "H" => originalSelectedHodge x d n S hS hAb anchor hn Q
local notation "B" => (P).D28.native

local notation "C" => Analytic.W04.originalConnection x d n S hS hAb anchor hn Q

def coordinateFunctional (j : Fin 4) : E4 →L[ℝ] ℝ :=
  ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.coord j).toContinuousLinearMap

/-- The actual leading coefficient, with the same source and target frames. -/
def originalAdjointCoefficient (i : (A).Chart) (j : Fin 4) (z : E4) :
    EuclideanSpace ℝ (Fin 12) →L[ℝ] EuclideanSpace ℝ (Fin 12) :=
  (originalPhysicalSource x d n S hS hAb pos anchor hn Q hReduction i z).comp
    ((nativeAdjointFirstJet (V:=F) Q.D8.metric i z).comp
      ((ContinuousLinearMap.smulRightL ℝ E4 (F i × NativeAlternating 4 2 (F i))
        (coordinateFunctional j)).comp
          (originalPhysicalTargetInverse x d n S hS hAb pos anchor hn Q hReduction i z)))

/-- Exact zero-order coefficient: the inverse frame and half-density are
DIFFERENTIATED here, then the original colour and ALL LC terms are added. -/
def originalAdjointZeroCoefficient (i : (A).Chart) (z : E4) :
    EuclideanSpace ℝ (Fin 12) →L[ℝ] EuclideanSpace ℝ (Fin 12) :=
  (originalPhysicalSource x d n S hS hAb pos anchor hn Q hReduction i z).comp
    (((nativeAdjointFirstJet (V:=F) Q.D8.metric i z).comp
      (fderiv ℝ (originalPhysicalTargetInverse x d n S hS hAb pos anchor hn Q hReduction i) z).flip) +
      ((nativeAdjointZeroJet B Q.D8.metric C i z).comp
        (originalPhysicalTargetInverse x d n S hS hAb pos anchor hn Q hReduction i z)))

/-- Same original covariant expression transported by the proved actual
physical I06 maps, with no new connection or coefficient witness. -/
def originalLocalizedAdjoint (i : (A).Chart)
    (u : E4 → EuclideanSpace ℝ (Fin 12)) (z : E4) : EuclideanSpace ℝ (Fin 12) :=
  originalPhysicalSource x d n S hS hAb pos anchor hn Q hReduction i z
    (nativeNormalizedAdjoint Q.D8.metric C i
      (fun y => originalPhysicalTargetInverse x d n S hS hAb pos anchor hn Q hReduction i y (u y)) z)

private theorem derivative_coordinate_expansion {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : E4 →L[ℝ] W) :
    L = ∑ j : Fin 4, (coordinateFunctional j).smulRight
      (L (EuclideanSpace.basisFun (Fin 4) ℝ j)) := by
  ext v
  rw [ContinuousLinearMap.sum_apply]
  change L v = ∑ j : Fin 4,
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.repr v j •
      L (EuclideanSpace.basisFun (Fin 4) ℝ j)
  simp_rw [← map_smul]
  rw [← map_sum]
  exact congrArg L ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.sum_repr v).symm

private theorem inverseFrame_firstJet_formula
    {Y Z W X : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : E4 → W →L[ℝ] Y) (L : Z →L[ℝ] X)
    (J : (E4 →L[ℝ] Y) →L[ℝ] Z) (Z0 : Y →L[ℝ] Z)
    (u : E4 → W) (z : E4) (ht : DifferentiableAt ℝ T z) (hu : DifferentiableAt ℝ u z) :
    L (J (fderiv ℝ (fun y => T y (u y)) z) + Z0 (T z (u z))) =
      (∑ j : Fin 4, L (J ((coordinateFunctional j).smulRight
        (T z (fderiv ℝ u z (EuclideanSpace.basisFun (Fin 4) ℝ j)))))) +
      L (J ((fderiv ℝ T z).flip (u z)) + Z0 (T z (u z))) := by
  rw [fderiv_clm_apply ht hu]
  have he := derivative_coordinate_expansion ((T z).comp (fderiv ℝ u z))
  rw [map_add,map_add,map_add,he,map_sum,map_sum]
  rw [map_add,add_assoc]
  rfl

/-- Literal first-order expression on every smooth original compact test.
The coefficient equality is derived from the actual inverse-frame derivative. -/
theorem originalLocalizedAdjoint_coefficients (i : (A).Chart)
    (u : E4 → EuclideanSpace ℝ (Fin 12)) (z : E4) (hz : z ∈ (A).domain i)
    (hu : DifferentiableAt ℝ u z) :
    originalLocalizedAdjoint x d n S hS hAb pos anchor hn Q hReduction i u z =
      (∑ j : Fin 4, originalAdjointCoefficient x d n S hS hAb pos anchor hn Q hReduction i j z
        (fderiv ℝ u z (EuclideanSpace.basisFun (Fin 4) ℝ j))) +
      originalAdjointZeroCoefficient x d n S hS hAb pos anchor hn Q hReduction i z (u z) := by
  let T := originalPhysicalTargetInverse x d n S hS hAb pos anchor hn Q hReduction i
  let L := originalPhysicalSource x d n S hS hAb pos anchor hn Q hReduction i z
  let J := nativeAdjointFirstJet (V:=F) Q.D8.metric i z
  let Z := nativeAdjointZeroJet B Q.D8.metric C i z
  have ht : DifferentiableAt ℝ T z :=
    ((originalPhysicalTargetInverse_smooth x d n S hS hAb pos anchor hn Q hReduction i).contDiffAt
      (((A).domain_open i).mem_nhds hz)).differentiableAt (by simp)
  have hj := nativeNormalizedAdjoint_firstJet B Q.D8.metric C i
    (fun y => T y (u y)) z (ht.clm_apply hu)
  calc
    originalLocalizedAdjoint x d n S hS hAb pos anchor hn Q hReduction i u z =
        L (J (fderiv ℝ (fun y => T y (u y)) z) + Z (T z (u z))) :=
      congrArg L hj
    _ = _ := inverseFrame_firstJet_formula T L J Z u z ht hu


end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
