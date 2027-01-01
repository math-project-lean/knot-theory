import P036ExactOriginalCutoff
import P036OriginalPhysicalFiniteCore
import P053N12RawTargetOriginalNativeHodgeData
import P036OriginalGlobalNormalization

/-! Original P036 / A07: the actual original full-native scalar and
genuinely alternating self-dual core maps into the literal old F_orig.
The accepted inverse GG37 normalization acts once on the native core.
The original raw cutoffJetMap, reference, metric, measure and order are
unchanged. The witnesses below are produced, not assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 4096
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.A07
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.P002I02
open KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeData
open KnotHolonomy.P036OriginalPhysicalFiniteCore
open KnotHolonomy.P036OriginalGlobalNormalization
open KnotHolonomy.ContractRevision20261109.SourceNativeCutoffCompletion
open KnotHolonomy.ContractRevision20261030.ActualRegularBackgroundDifference
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 0)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)

abbrev targetCore := OriginalActualQuotients.targetCore S R0 Ra (hodge S hS)
local notation "T" => targetCore S hS R0 Ra
local notation "H" => hodge S hS
local notation "raw" => toRaw S R0 Ra H
local notation "orderedSD" => OriginalActualQuotients.orderedSelfDualInclusion S Ra R2 H

def scalarCore (s : T) : CutoffCoreInput S 0 (S.order-1) :=
  physicalCore S hS R0 (S.order-1) (raw s).1

def twoCore (s : T) : CutoffCoreInput S 2 (S.order-1) :=
  physicalCore S hS R2 (S.order-1) (orderedSD (raw s).2)

def alternatingWitness (s : T) := physicalAlternating S Ra (raw s).2.val

def rawJetMap : T →ₗ[ℝ] ContractRevision20261021.ASDLinearization.TargetSpace S.measure S.order :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toLinearMap.comp
    (((physicalJetMapLinear S hS R0 (S.order-1)).comp (LinearMap.fst ℝ _ _)).prod
      ((physicalJetMapLinear S hS R2 (S.order-1)).comp
        ((orderedSD).comp (LinearMap.snd ℝ _ _))))).comp (raw).toLinearMap

/-- Literal old scalar and rank-two jet tuple at the original order. -/
theorem rawJetMap_original_tuple (s : T) :
    rawJetMap S hS R0 Ra R2 s = WithLp.toLp 2
      (cutoffJetMap S 0 (S.order-1) (scalarCore S hS R0 Ra s),
       cutoffJetMap S 2 (S.order-1) (twoCore S hS R0 Ra R2 s)) := rfl

/-- The physical rank-two output is the actual multilinear value of a
genuine alternating form, fixed by the original Hodge at every q. -/
theorem physical_witness (s : T) (q : ASDGeometry.Complement S.completion) :
    (twoCore S hS R0 Ra R2 s).val.val q =
        (alternatingWitness S hS R0 Ra s q).toContinuousMultilinearMap ∧
      ASDGeometry.hodgeAt S.completion S.metricData.metric q
        (alternatingWitness S hS R0 Ra s q) = alternatingWitness S hS R0 Ra s q := by
  exact physicalSelfDual_ordered_values S hS Ra R2 (raw s).2 q

theorem rawJetMap_mem_original_core (s : T) :
    rawJetMap S hS R0 Ra R2 s ∈
      ContractRevision20261021.ASDLinearization.TargetCoreSet
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint S.order :=
  ⟨scalarCore S hS R0 Ra s, twoCore S hS R0 Ra R2 s,
    alternatingWitness S hS R0 Ra s, rawJetMap_original_tuple S hS R0 Ra R2 s,
    physical_witness S hS R0 Ra R2 s⟩

/-- The A07 map into the unchanged original closed target. -/
def coreMap : T →ₗ[ℝ] actualGraphTarget S where
  toFun s := ⟨rawJetMap S hS R0 Ra R2 s,
    subset_closure (rawJetMap_mem_original_core S hS R0 Ra R2 s)⟩
  map_add' s t := Subtype.ext ((rawJetMap S hS R0 Ra R2).map_add s t)
  map_smul' c s := Subtype.ext ((rawJetMap S hS R0 Ra R2).map_smul c s)

@[simp] theorem coreMap_val (s : T) :
    (coreMap S hS R0 Ra R2 s).val = rawJetMap S hS R0 Ra R2 s := rfl

theorem coreMap_original_cutoff_tuple (s : T) :
    (coreMap S hS R0 Ra R2 s).val = WithLp.toLp 2
      (cutoffJetMap S 0 (S.order-1) (scalarCore S hS R0 Ra s),
       cutoffJetMap S 2 (S.order-1) (twoCore S hS R0 Ra R2 s)) := rfl

#print axioms scalarCore
#print axioms twoCore
#print axioms physical_witness
#print axioms rawJetMap_mem_original_core
#print axioms coreMap
#print axioms coreMap_original_cutoff_tuple
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.A07
