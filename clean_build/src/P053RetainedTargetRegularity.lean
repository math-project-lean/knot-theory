import P053RetainedTargetFrame
import P053RetainedHodgeSignSmooth

/-! Exact signed coefficient readback for the actual retained full-axis Hodge.
The smooth orthonormal frame is positively oriented, while the original
ambient orientation sign stays in the six-slot Hodge formula. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4096
open Set Function Bundle Manifold
open scoped ContDiff Topology BigOperators Matrix Manifold
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets P026Hodge P038Geometry P030ExactHodge
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceOrientedHodgeModel SourceActualEndHodgeTransport
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeNormalFullCoverOrientation NativeNormalCoverHodge
open NativeNormalCoverMetricGram NativeNormalCoverSignedDensity
open KnotHolonomy.ContractRevision20261114.IntrinsicHodgeCoefficients067
open KnotHolonomy.P002I02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry
namespace P053.RetainedFrame
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
  [T2Space (Completion.Ambient d)]
local instance regularityColourNorm : NormedAddCommGroup AdjointModel := inferInstance
local instance regularityColourInner : InnerProductSpace ℝ AdjointModel := inferInstance
local instance regularityColourSpace : NormedSpace ℝ AdjointModel :=
  (inferInstance : InnerProductSpace ℝ AdjointModel).toNormedSpace
local instance regularityFormNorm : NormedAddCommGroup (P053CalibratedHodge.FourForm AdjointModel) :=
  ContinuousAlternatingMap.instNormedAddCommGroup
local instance regularityFormSeminorm : SeminormedAddCommGroup (P053CalibratedHodge.FourForm AdjointModel) :=
  regularityFormNorm.toSeminormedAddCommGroup
local instance : NormedSpace ℝ (P053CalibratedHodge.FourForm AdjointModel) :=
  ContinuousAlternatingMap.instNormedSpace

def originalTwoFormFrame (i : ((originalNativeAtlas S)).Chart) (z : NativeE 4) :
    NativeAlternating 4 2 ((OriginalNativeColour S) i) ≃L[ℝ] (Fin 6 → (OriginalNativeColour S) i) := by
  letI : FiniteDimensional ℝ ((OriginalNativeColour S) i) := FiniteDimensional.of_injective
    (Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) i).toLinearMap (Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) i).injective
  exact twoFormFrameField (V:=(OriginalNativeColour S) i) (actualTangentFrameCLE (originalNativeMetric S hS) i) z

theorem originalTwoFormFrame_smooth (i : ((originalNativeAtlas S)).Chart) :
    ContDiffOn ℝ ∞
      (fun z => (originalTwoFormFrame S hS i z).toContinuousLinearMap)
      (((originalNativeAtlas S)).domain i) := by
  letI : FiniteDimensional ℝ ((OriginalNativeColour S) i) := FiniteDimensional.of_injective
    (Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) i).toLinearMap (Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) i).injective
  exact twoFormFrameField_smooth (((originalNativeAtlas S)).domain i) (actualTangentFrameCLE (originalNativeMetric S hS) i)
    (coframeField_inverse_smooth (((originalNativeAtlas S)).domain i) ((originalNativeMetric S hS).tensor i)
      ((originalNativeMetric S hS).symmetric i) ((originalNativeMetric S hS).positive i)
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis ((originalNativeMetric S hS).smooth i))

theorem originalTwoFormFrame_inverse_smooth (i : ((originalNativeAtlas S)).Chart) :
    ContDiffOn ℝ ∞
      (fun z => (originalTwoFormFrame S hS i z).symm.toContinuousLinearMap)
      (((originalNativeAtlas S)).domain i) := by
  letI : FiniteDimensional ℝ ((OriginalNativeColour S) i) := FiniteDimensional.of_injective
    (Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) i).toLinearMap (Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) i).injective
  exact twoFormFrameField_inverse_smooth (((originalNativeAtlas S)).domain i) (actualTangentFrameCLE (originalNativeMetric S hS) i)
    (coframeField_inverse_smooth (((originalNativeAtlas S)).domain i) ((originalNativeMetric S hS).tensor i)
      ((originalNativeMetric S hS).symmetric i) ((originalNativeMetric S hS).positive i)
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis ((originalNativeMetric S hS).smooth i))

/-- Six-slot ambient readout; the genuine readout below includes the
actual positive Hodge projection before it is evaluated. -/
def originalAmbientTargetFrame (i : ((originalNativeAtlas S)).Chart) (z : NativeE 4) :
    ((OriginalNativeColour S) i × NativeAlternating 4 2 ((OriginalNativeColour S) i)) →L[ℝ] EuclideanSpace ℝ (Fin 12) := by
  letI : FiniteDimensional ℝ ((OriginalNativeColour S) i) := FiniteDimensional.of_injective
    (Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) i).toLinearMap (Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) i).injective
  exact (normalizedTargetComponents (Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) i)).toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ℝ ((OriginalNativeColour S) i) (NativeAlternating 4 2 ((OriginalNativeColour S) i))).prod
      ((firstThreeCLM (V:=(OriginalNativeColour S) i)).comp
        ((originalTwoFormFrame S hS i z).toContinuousLinearMap.comp
          (ContinuousLinearMap.snd ℝ ((OriginalNativeColour S) i) (NativeAlternating 4 2 ((OriginalNativeColour S) i))))))

def originalTargetReadout (i : ((originalNativeAtlas S)).Chart) (z : NativeE 4) :
    ((OriginalNativeColour S) i × NativeAlternating 4 2 ((OriginalNativeColour S) i)) →L[ℝ] EuclideanSpace ℝ (Fin 12) :=
  (originalAmbientTargetFrame S hS i z).comp
    ((ContinuousLinearMap.fst ℝ ((OriginalNativeColour S) i) (NativeAlternating 4 2 ((OriginalNativeColour S) i))).prod
      ((I06956.positiveProjection (RetainedHodge.hodgeTwo S hS) i z).comp
        (ContinuousLinearMap.snd ℝ ((OriginalNativeColour S) i) (NativeAlternating 4 2 ((OriginalNativeColour S) i)))))

/-- Actual inverse, valued in the fixed scalar/alternating ambient bundle.
Its image is exactly the genuine star-fixed fibre on the original domain. -/
def originalTargetInverse (i : ((originalNativeAtlas S)).Chart) (z : NativeE 4) :
    EuclideanSpace ℝ (Fin 12) →L[ℝ] ((OriginalNativeColour S) i × NativeAlternating 4 2 ((OriginalNativeColour S) i)) := by
  letI : FiniteDimensional ℝ ((OriginalNativeColour S) i) := FiniteDimensional.of_injective
    (Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) i).toLinearMap (Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) i).injective
  let L := (normalizedTargetComponents (Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) i)).symm.toContinuousLinearMap
  exact ((ContinuousLinearMap.fst ℝ ((OriginalNativeColour S) i) (Fin 3 → (OriginalNativeColour S) i)).comp L).prod
    ((originalTwoFormFrame S hS i z).symm.toContinuousLinearMap.comp
      ((SignedSelfDual.coefficientsCLM (V:=(OriginalNativeColour S) i) (RetainedHodge.sign S i z)).comp ((ContinuousLinearMap.snd ℝ ((OriginalNativeColour S) i) (Fin 3 → (OriginalNativeColour S) i)).comp L)))

theorem originalAmbientTargetFrame_smooth (i : ((originalNativeAtlas S)).Chart) :
    ContDiffOn ℝ ∞ (originalAmbientTargetFrame S hS i)
      (((originalNativeAtlas S)).domain i) := by
  letI : FiniteDimensional ℝ ((OriginalNativeColour S) i) := FiniteDimensional.of_injective
    (Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) i).toLinearMap (Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) i).injective
  letI : FiniteDimensional ℝ (NativeAlternating 4 2 ((OriginalNativeColour S) i)) :=
    FiniteDimensional.of_injective
      (originalTwoFormFrame S hS i 0).toLinearMap
      (originalTwoFormFrame S hS i 0).injective
  apply contDiffOn_clm_apply.mpr
  intro p
  exact (normalizedTargetComponents (Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) i)).contDiff.comp_contDiffOn
    (contDiffOn_const.prodMk ((firstThreeCLM (V:=(OriginalNativeColour S) i)).contDiff.comp_contDiffOn
      ((originalTwoFormFrame_smooth S hS i).clm_apply contDiffOn_const)))

theorem originalTargetReadout_smooth (i : ((originalNativeAtlas S)).Chart) :
    ContDiffOn ℝ ∞ (originalTargetReadout S hS i)
      (((originalNativeAtlas S)).domain i) := by
  letI : FiniteDimensional ℝ ((OriginalNativeColour S) i) := FiniteDimensional.of_injective
    (Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) i).toLinearMap (Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) i).injective
  letI : FiniteDimensional ℝ (NativeAlternating 4 2 ((OriginalNativeColour S) i)) :=
    FiniteDimensional.of_injective
      (originalTwoFormFrame S hS i 0).toLinearMap
      (originalTwoFormFrame S hS i 0).injective
  apply contDiffOn_clm_apply.mpr
  intro p
  exact (originalAmbientTargetFrame_smooth S hS i).clm_apply
    (contDiffOn_const.prodMk ((I06956.positiveProjection_smooth (RetainedHodge.hodgeTwo S hS) i).clm_apply contDiffOn_const))

theorem originalTargetInverse_smooth (i : ((originalNativeAtlas S)).Chart) :
    ContDiffOn ℝ ∞ (originalTargetInverse S hS i)
      (((originalNativeAtlas S)).domain i) := by
  letI : FiniteDimensional ℝ ((OriginalNativeColour S) i) := FiniteDimensional.of_injective
    (Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) i).toLinearMap (Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) i).injective
  apply contDiffOn_clm_apply.mpr
  intro w
  have hs (c : Fin 3 → (OriginalNativeColour S) i) :
      ContDiffOn ℝ ∞ (fun z => SignedSelfDual.coefficients (RetainedHodge.sign S i z) c)
        ((originalNativeAtlas S).domain i) := by
    apply contDiffOn_pi.mpr
    intro k
    fin_cases k <;> first
      | exact contDiffOn_const
      | exact (RetainedHodge.sign_smooth S i).smul contDiffOn_const
  exact contDiffOn_const.prodMk
    ((originalTwoFormFrame_inverse_smooth S hS i).clm_apply (hs _))

theorem originalTargetFrame_inverse_value (i : ((originalNativeAtlas S)).Chart) (z : ((originalNativeAtlas S)).domain i)
    (w : EuclideanSpace ℝ (Fin 12)) :
    (((originalTargetFrame S hS i z).symm w).1,
      ((originalTargetFrame S hS i z).symm w).2.val) =
      originalTargetInverse S hS i z.val w := rfl

theorem originalTargetFrame_readout (i : ((originalNativeAtlas S)).Chart) (z : ((originalNativeAtlas S)).domain i)
    (p : NativeChartLocalization.genuineTargetFibre (RetainedHodge.hodgeTwo S hS) (originalNativeMetric S hS) (originalNativeAdjoint S) i z) :
    originalTargetFrame S hS i z p =
      originalTargetReadout S hS i z.val (p.1,p.2.val) := by
  change _ = originalAmbientTargetFrame S hS i z.val
    (p.1,I06956.positiveProjection (RetainedHodge.hodgeTwo S hS) i z p.2.val)
  have hp := p.2.property
  change ((RetainedHodge.hodgeTwo S hS)).star i z p.2.val = p.2.val at hp
  erw [I06956.positiveProjection_readback (RetainedHodge.hodgeTwo S hS) i z p.2.val hp]
  rfl

theorem originalTargetReadout_finiteJetBound (i : ((originalNativeAtlas S)).Chart)
    (K : Set (NativeE 4)) (hK : IsCompact K) (hKU : K ⊆ ((originalNativeAtlas S)).domain i) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ m, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ k (originalTargetReadout S hS i) z‖ ≤ C :=
  smooth_compact_finiteJetBound (((originalNativeAtlas S)).domain_open i) hK hKU
    (originalTargetReadout_smooth S hS i) m

theorem originalTargetInverse_finiteJetBound (i : ((originalNativeAtlas S)).Chart)
    (K : Set (NativeE 4)) (hK : IsCompact K) (hKU : K ⊆ ((originalNativeAtlas S)).domain i) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ m, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ k (originalTargetInverse S hS i) z‖ ≤ C :=
  smooth_compact_finiteJetBound (((originalNativeAtlas S)).domain_open i) hK hKU
    (originalTargetInverse_smooth S hS i) m


#print axioms originalTargetInverse_smooth
#print axioms originalTargetFrame_readout
#print axioms originalTargetInverse_finiteJetBound
end P053.RetainedFrame
