import GeometrySelfDualAlgebra
import GeometryNativeHodge

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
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
open KnotHolonomy.ContractRevision20261109.SourceActualEndHodgeTransport
open KnotHolonomy.ContractRevision20261109.SourceOrientedHodgeModel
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

abbrev OriginalSD (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i) :=
  Geometry.GG37.GenuineSDMetric A F H i z
    (Geometry.GG37.nativeMetricFrameCLE A Q.D8.metric i z hz)
    (Geometry.GG37.nativeColour A F B i)

/-- Actual rank-nine self-dual coordinates in the constructed positively
oriented orthonormal frame, with the original six-pair order. -/
def originalSelfDualCoordinates (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i) :
    OriginalSD x d n S hS hAb pos anchor hn Q hReduction i z hz ≃ₗ[ℝ] (Fin 3 → F i) where
  toFun T := firstThree (actualTwoFormFrameCoefficient T.val (actualTangentBasis Q.D8.metric i z))
  invFun a := ⟨formOfCoefficients (actualTangentBasis Q.D8.metric i z) (plusCoefficients a), by
    change (H).star i z (formOfCoefficients (actualTangentBasis Q.D8.metric i z) (plusCoefficients a)) = _
    apply actualTwoFormFrameCoefficient_injective (actualTangentBasis Q.D8.metric i z)
    erw [originalHodge_smoothFrame x d n S hS hAb anchor hn Q i z hz,
      formOfCoefficients_readback]
    exact plusCoefficients_hodge a⟩
  left_inv T := by
    apply Subtype.ext
    apply actualTwoFormFrameCoefficient_injective (actualTangentBasis Q.D8.metric i z)
    erw [formOfCoefficients_readback]
    apply plusCoefficients_firstThree
    erw [← originalHodge_smoothFrame x d n S hS hAb anchor hn Q i z hz]
    have hT := T.property
    change (H).star i z T.val = T.val at hT
    erw [hT]
  right_inv a := by
    change firstThree (actualTwoFormFrameCoefficient
      (formOfCoefficients (actualTangentBasis Q.D8.metric i z) (plusCoefficients a))
        (actualTangentBasis Q.D8.metric i z)) = a
    erw [formOfCoefficients_readback, firstThree_plusCoefficients]
  map_add' := by intro T U; funext j; fin_cases j <;> rfl
  map_smul' := by intro t T; funext j; fin_cases j <;> rfl

def originalTargetLinearEquiv (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i) :
    NativeChartLocalization.genuineTargetFibre H Q.D8.metric B i ⟨z,hz⟩ ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin 12) := by
  letI : FiniteDimensional ℝ (F i) := FiniteDimensional.of_injective
    (Geometry.GG37.nativeColour A F B i).toLinearMap (Geometry.GG37.nativeColour A F B i).injective
  exact ((LinearEquiv.refl ℝ (F i)).prodCongr
    (originalSelfDualCoordinates x d n S hS hAb pos anchor hn Q hReduction i z hz)).trans
      (normalizedTargetComponents (Geometry.GG37.nativeColour A F B i)).toLinearEquiv

/-- The true I06 target fibre (scalar plus genuine half-ordered SD), rank12. -/
def originalTargetFrame (i : (A).Chart) (z : (A).domain i) :
    NativeChartLocalization.genuineTargetFibre H Q.D8.metric B i z ≃L[ℝ]
      EuclideanSpace ℝ (Fin 12) := by
  let L := originalTargetLinearEquiv x d n S hS hAb pos anchor hn Q hReduction i z.val z.property
  letI : FiniteDimensional ℝ (NativeChartLocalization.genuineTargetFibre H Q.D8.metric B i z) :=
    FiniteDimensional.of_injective L.toLinearMap L.injective
  exact L.toContinuousLinearEquiv

/-- Same metric, same D28 and actual source/genuine target frames passed
literally into the accepted I06 constructor. -/
def originalI06 : I06Data A F B H Q.D8.metric :=
  I06.actual (fun _ => 12) (fun _ => 12)
    (fun i z => actualSourceFrame Q.D8.metric B i z)
    (originalTargetFrame x d n S hS hAb pos anchor hn Q hReduction)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
