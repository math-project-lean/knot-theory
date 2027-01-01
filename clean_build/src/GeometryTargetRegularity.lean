import GeometryOriginalTarget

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

def originalTwoFormFrame (i : (A).Chart) (z : E4) :
    NativeAlternating 4 2 (F i) ≃L[ℝ] (Fin 6 → F i) := by
  letI : FiniteDimensional ℝ (F i) := FiniteDimensional.of_injective
    (Geometry.GG37.nativeColour A F B i).toLinearMap (Geometry.GG37.nativeColour A F B i).injective
  exact twoFormFrameField (V:=F i) (actualTangentFrameCLE Q.D8.metric i) z

theorem originalTwoFormFrame_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞
      (fun z => (originalTwoFormFrame x d n S hS hAb pos anchor hn Q hReduction i z).toContinuousLinearMap)
      ((A).domain i) := by
  letI : FiniteDimensional ℝ (F i) := FiniteDimensional.of_injective
    (Geometry.GG37.nativeColour A F B i).toLinearMap (Geometry.GG37.nativeColour A F B i).injective
  exact twoFormFrameField_smooth ((A).domain i) (actualTangentFrameCLE Q.D8.metric i)
    (coframeField_inverse_smooth ((A).domain i) (Q.D8.metric.tensor i)
      (Q.D8.metric.symmetric i) (Q.D8.metric.positive i)
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (Q.D8.metric.smooth i))

theorem originalTwoFormFrame_inverse_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞
      (fun z => (originalTwoFormFrame x d n S hS hAb pos anchor hn Q hReduction i z).symm.toContinuousLinearMap)
      ((A).domain i) := by
  letI : FiniteDimensional ℝ (F i) := FiniteDimensional.of_injective
    (Geometry.GG37.nativeColour A F B i).toLinearMap (Geometry.GG37.nativeColour A F B i).injective
  exact twoFormFrameField_inverse_smooth ((A).domain i) (actualTangentFrameCLE Q.D8.metric i)
    (coframeField_inverse_smooth ((A).domain i) (Q.D8.metric.tensor i)
      (Q.D8.metric.symmetric i) (Q.D8.metric.positive i)
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (Q.D8.metric.smooth i))

/-- Six-slot ambient readout; the genuine readout below includes the
actual positive Hodge projection before it is evaluated. -/
def originalAmbientTargetFrame (i : (A).Chart) (z : E4) :
    (F i × NativeAlternating 4 2 (F i)) →L[ℝ] EuclideanSpace ℝ (Fin 12) := by
  letI : FiniteDimensional ℝ (F i) := FiniteDimensional.of_injective
    (Geometry.GG37.nativeColour A F B i).toLinearMap (Geometry.GG37.nativeColour A F B i).injective
  exact (normalizedTargetComponents (Geometry.GG37.nativeColour A F B i)).toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ℝ (F i) (NativeAlternating 4 2 (F i))).prod
      ((firstThreeCLM (V:=F i)).comp
        ((originalTwoFormFrame x d n S hS hAb pos anchor hn Q hReduction i z).toContinuousLinearMap.comp
          (ContinuousLinearMap.snd ℝ (F i) (NativeAlternating 4 2 (F i))))))

def originalTargetReadout (i : (A).Chart) (z : E4) :
    (F i × NativeAlternating 4 2 (F i)) →L[ℝ] EuclideanSpace ℝ (Fin 12) :=
  (originalAmbientTargetFrame x d n S hS hAb pos anchor hn Q hReduction i z).comp
    ((ContinuousLinearMap.fst ℝ (F i) (NativeAlternating 4 2 (F i))).prod
      ((I06956.positiveProjection H i z).comp
        (ContinuousLinearMap.snd ℝ (F i) (NativeAlternating 4 2 (F i)))))

/-- Actual inverse, valued in the fixed scalar/alternating ambient bundle.
Its image is exactly the genuine star-fixed fibre on the original domain. -/
def originalTargetInverse (i : (A).Chart) (z : E4) :
    EuclideanSpace ℝ (Fin 12) →L[ℝ] (F i × NativeAlternating 4 2 (F i)) := by
  letI : FiniteDimensional ℝ (F i) := FiniteDimensional.of_injective
    (Geometry.GG37.nativeColour A F B i).toLinearMap (Geometry.GG37.nativeColour A F B i).injective
  let L := (normalizedTargetComponents (Geometry.GG37.nativeColour A F B i)).symm.toContinuousLinearMap
  exact ((ContinuousLinearMap.fst ℝ (F i) (Fin 3 → F i)).comp L).prod
    ((originalTwoFormFrame x d n S hS hAb pos anchor hn Q hReduction i z).symm.toContinuousLinearMap.comp
      ((plusCoefficientsCLM (V:=F i)).comp ((ContinuousLinearMap.snd ℝ (F i) (Fin 3 → F i)).comp L)))

theorem originalAmbientTargetFrame_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ (originalAmbientTargetFrame x d n S hS hAb pos anchor hn Q hReduction i)
      ((A).domain i) := by
  letI : FiniteDimensional ℝ (F i) := FiniteDimensional.of_injective
    (Geometry.GG37.nativeColour A F B i).toLinearMap (Geometry.GG37.nativeColour A F B i).injective
  letI : FiniteDimensional ℝ (NativeAlternating 4 2 (F i)) :=
    FiniteDimensional.of_injective
      (originalTwoFormFrame x d n S hS hAb pos anchor hn Q hReduction i 0).toLinearMap
      (originalTwoFormFrame x d n S hS hAb pos anchor hn Q hReduction i 0).injective
  apply contDiffOn_clm_apply.mpr
  intro p
  exact (normalizedTargetComponents (Geometry.GG37.nativeColour A F B i)).contDiff.comp_contDiffOn
    (contDiffOn_const.prodMk ((firstThreeCLM (V:=F i)).contDiff.comp_contDiffOn
      ((originalTwoFormFrame_smooth x d n S hS hAb pos anchor hn Q hReduction i).clm_apply contDiffOn_const)))

theorem originalTargetReadout_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ (originalTargetReadout x d n S hS hAb pos anchor hn Q hReduction i)
      ((A).domain i) := by
  letI : FiniteDimensional ℝ (F i) := FiniteDimensional.of_injective
    (Geometry.GG37.nativeColour A F B i).toLinearMap (Geometry.GG37.nativeColour A F B i).injective
  letI : FiniteDimensional ℝ (NativeAlternating 4 2 (F i)) :=
    FiniteDimensional.of_injective
      (originalTwoFormFrame x d n S hS hAb pos anchor hn Q hReduction i 0).toLinearMap
      (originalTwoFormFrame x d n S hS hAb pos anchor hn Q hReduction i 0).injective
  apply contDiffOn_clm_apply.mpr
  intro p
  exact (originalAmbientTargetFrame_smooth x d n S hS hAb pos anchor hn Q hReduction i).clm_apply
    (contDiffOn_const.prodMk ((I06956.positiveProjection_smooth H i).clm_apply contDiffOn_const))

theorem originalTargetInverse_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ (originalTargetInverse x d n S hS hAb pos anchor hn Q hReduction i)
      ((A).domain i) := by
  letI : FiniteDimensional ℝ (F i) := FiniteDimensional.of_injective
    (Geometry.GG37.nativeColour A F B i).toLinearMap (Geometry.GG37.nativeColour A F B i).injective
  apply contDiffOn_clm_apply.mpr
  intro w
  exact contDiffOn_const.prodMk
    ((originalTwoFormFrame_inverse_smooth x d n S hS hAb pos anchor hn Q hReduction i).clm_apply contDiffOn_const)

theorem originalTargetFrame_inverse_value (i : (A).Chart) (z : (A).domain i)
    (w : EuclideanSpace ℝ (Fin 12)) :
    (((originalTargetFrame x d n S hS hAb pos anchor hn Q hReduction i z).symm w).1,
      ((originalTargetFrame x d n S hS hAb pos anchor hn Q hReduction i z).symm w).2.val) =
      originalTargetInverse x d n S hS hAb pos anchor hn Q hReduction i z.val w := rfl

theorem originalTargetFrame_readout (i : (A).Chart) (z : (A).domain i)
    (p : NativeChartLocalization.genuineTargetFibre H Q.D8.metric B i z) :
    originalTargetFrame x d n S hS hAb pos anchor hn Q hReduction i z p =
      originalTargetReadout x d n S hS hAb pos anchor hn Q hReduction i z.val (p.1,p.2.val) := by
  change _ = originalAmbientTargetFrame x d n S hS hAb pos anchor hn Q hReduction i z.val
    (p.1,I06956.positiveProjection H i z p.2.val)
  have hp := p.2.property
  change (H).star i z p.2.val = p.2.val at hp
  erw [I06956.positiveProjection_readback H i z p.2.val hp]
  rfl

theorem originalTargetReadout_finiteJetBound (i : (A).Chart)
    (K : Set E4) (hK : IsCompact K) (hKU : K ⊆ (A).domain i) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ m, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ k (originalTargetReadout x d n S hS hAb pos anchor hn Q hReduction i) z‖ ≤ C :=
  smooth_compact_finiteJetBound ((A).domain_open i) hK hKU
    (originalTargetReadout_smooth x d n S hS hAb pos anchor hn Q hReduction i) m

theorem originalTargetInverse_finiteJetBound (i : (A).Chart)
    (K : Set E4) (hK : IsCompact K) (hKU : K ⊆ (A).domain i) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ m, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ k (originalTargetInverse x d n S hS hAb pos anchor hn Q hReduction i) z‖ ≤ C :=
  smooth_compact_finiteJetBound ((A).domain_open i) hK hKU
    (originalTargetInverse_smooth x d n S hS hAb pos anchor hn Q hReduction i) m

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
