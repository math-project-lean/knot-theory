import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.A07
import P036OriginalTargetDensityCutoffConvergence
import P036OriginalGenuineCutoffCore
import P036OriginalTargetClosure

/-! Actual original TargetCoreSet generators are approximated by the
same full-native genuine core used by A07. Every finite jet converges in
the literal old target norm. This does not assume A09 or native density. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 300000
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetCoreDensity
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02
open KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeData
open KnotHolonomy.P036OriginalPhysicalFiniteCore
open KnotHolonomy.P036OriginalGlobalNormalization
open KnotHolonomy.P036OriginalGenuineCutoffCore
open KnotHolonomy.ContractRevision20261109.SourceNativeCutoffCompletion
open KnotHolonomy.ContractRevision20261030.ActualRegularBackgroundDifference
open P036OriginalTargetDensity
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 0)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
local instance : FiberBundle ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ ASDAdjoint.AdjointModel
    (ASDAdjoint.Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
local notation "T" => Analytic.A07.targetCore S hS R0 Ra
local notation "H" => hodge S hS
local notation "raw" => toRaw S R0 Ra H
local notation "map" => Analytic.A07.coreMap S hS R0 Ra R2

variable (b0 : CutoffCoreInput S 0 (S.order-1))
  (b2 : CutoffCoreInput S 2 (S.order-1)) (F : ASDClosedGraph.TwoForm S.bundle)
  (hF : ∀ q, b2.val.val q = (F q).toContinuousMultilinearMap ∧
    ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q) = F q)

include b2 hF in
private theorem generator_form_smooth :
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel
      (fun q => (F q).toContinuousMultilinearMap) := by
  have he : b2.val.val = (fun q => (F q).toContinuousMultilinearMap) :=
    funext (fun q => (hF q).1)
  exact Eq.mp (congrArg (fun a : ASDAdjoint.CovariantTensor S.bundle 2 =>
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a) he) b2.val.property.1

include b2 hF in
private theorem generator_form_orbifold :
    ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2
      (fun q => (F q).toContinuousMultilinearMap) := by
  have he : b2.val.val = (fun q => (F q).toContinuousMultilinearMap) :=
    funext (fun q => (hF q).1)
  exact Eq.mp (congrArg (ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2) he) b2.property

/-- Actual compact scalar and genuine SD native witnesses at radius 2+n. -/
def rawApprox (n : ℕ) : T :=
  (originalTensorCutoffCore S hS (2+(n:ℝ)) (le_add_of_nonneg_right (Nat.cast_nonneg n))
    b0.val.val b0.val.property.1 b0.property R0,
   genuineCutoff S hS Ra R2 (2+(n:ℝ)) (le_add_of_nonneg_right (Nat.cast_nonneg n)) F
     (generator_form_smooth S b2 F hF) (generator_form_orbifold S b2 F hF))

/-- Apply the accepted forward normalization to the produced raw witnesses.
A07 then applies its fixed inverse exactly once. -/
def nativeApprox (n : ℕ) : T := (raw).symm (rawApprox S hS R0 Ra R2 b0 b2 F hF n)

theorem nativeApprox_toRaw (n : ℕ) :
    raw (nativeApprox S hS R0 Ra R2 b0 b2 F hF n) = rawApprox S hS R0 Ra R2 b0 b2 F hF n :=
  (raw).apply_symm_apply _

theorem nativeApprox_scalar (n : ℕ) :
    Analytic.A07.scalarCore S hS R0 Ra (nativeApprox S hS R0 Ra R2 b0 b2 F hF n) =
      originalCutoffSequence S hS 0 (S.order-1) R0 b0 n := by
  unfold Analytic.A07.scalarCore
  rw [nativeApprox_toRaw]
  rfl

theorem nativeApprox_two (n : ℕ) :
    Analytic.A07.twoCore S hS R0 Ra R2 (nativeApprox S hS R0 Ra R2 b0 b2 F hF n) =
      originalCutoffSequence S hS 2 (S.order-1) R2 b2 n := by
  apply Subtype.ext
  apply Subtype.ext
  funext q
  change physicalTensor S R2
      (OriginalActualQuotients.orderedSelfDualInclusion S Ra R2 H
        (raw (nativeApprox S hS R0 Ra R2 b0 b2 F hF n)).2) q = _
  rw [nativeApprox_toRaw]
  change physicalTensor S R2
    (OriginalActualQuotients.orderedSelfDualInclusion S Ra R2 H
      (genuineCutoff S hS Ra R2 (2+(n:ℝ)) (le_add_of_nonneg_right (Nat.cast_nonneg n)) F
        (generator_form_smooth S b2 F hF) (generator_form_orbifold S b2 F hF))) q = _
  have hphys := (physicalSelfDual_ordered_values S hS Ra R2
    (genuineCutoff S hS Ra R2 (2+(n:ℝ)) (le_add_of_nonneg_right (Nat.cast_nonneg n)) F
      (generator_form_smooth S b2 F hF) (generator_form_orbifold S b2 F hF)) q).1
  have hform := genuineCutoff_physical S hS Ra R2 (2+(n:ℝ))
    (le_add_of_nonneg_right (Nat.cast_nonneg n)) F
    (generator_form_smooth S b2 F hF) (generator_form_orbifold S b2 F hF)
    (fun q => (hF q).2) q
  have hcut := congrFun (originalCutoffOldCore_value S hS 2 (S.order-1) R2 (2+(n:ℝ))
    (le_add_of_nonneg_right (Nat.cast_nonneg n)) b2) q
  have hcut' : (originalCutoffSequence S hS 2 (S.order-1) R2 b2 n).val.val q =
      (originalTimeCutoffScalar S (2+(n:ℝ)) q • F q).toContinuousMultilinearMap := by
    apply hcut.trans
    change originalTimeCutoffScalar S (2+(n:ℝ)) q • b2.val.val q = _
    rw [(hF q).1]
    rfl
  exact hphys.trans ((congrArg ContinuousAlternatingMap.toContinuousMultilinearMap hform).trans hcut'.symm)

theorem nativeApprox_rawJet_tendsto :
    Tendsto (fun n => (map (nativeApprox S hS R0 Ra R2 b0 b2 F hF n)).val) atTop
      (𝓝 (WithLp.toLp 2
        (cutoffJetMap S 0 (S.order-1) b0, cutoffJetMap S 2 (S.order-1) b2))) := by
  have h0 := originalCutoffSequence_jetMap_tendsto S hS 0 (S.order-1) R0 b0
  have h2 := originalCutoffSequence_jetMap_tendsto S hS 2 (S.order-1) R2 b2
  have hp := ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.tendsto _).comp
    (h0.prodMk_nhds h2)
  convert hp using 1
  · funext n
    rw [Analytic.A07.coreMap_original_cutoff_tuple,
      nativeApprox_scalar, nativeApprox_two]
    rfl
  · rfl

/-- Every literal old target generator is in the closure of the actual
A07 range, by the produced compact native sequence. -/
theorem original_generator_in_range_closure (z : P036OriginalTargetClosure.core S) :
    P036OriginalTargetClosure.coreInclusion S z ∈ closure (Set.range (map)) := by
  obtain ⟨a,b,F,hv,hF⟩ := z.property
  have hl := nativeApprox_rawJet_tendsto S hS R0 Ra R2 a b F hF
  have hval : z.val = WithLp.toLp 2
      (cutoffJetMap S 0 (S.order-1) a, cutoffJetMap S 2 (S.order-1) b) := hv
  rw [← hval] at hl
  have hl' : Tendsto (fun n => map (nativeApprox S hS R0 Ra R2 a b F hF n))
      atTop (𝓝 (P036OriginalTargetClosure.coreInclusion S z)) := tendsto_subtype_rng.mpr hl
  exact isClosed_closure.mem_of_tendsto hl'
    (Eventually.of_forall (fun n => subset_closure (mem_range_self _)))

/-- Density in the unchanged original closure, with no onto premise. -/
theorem coreMap_denseRange : DenseRange (map) := by
  intro y
  have hsub : Set.range (P036OriginalTargetClosure.coreInclusion S) ⊆ closure (Set.range (map)) := by
    rintro z ⟨a,rfl⟩
    exact original_generator_in_range_closure S hS R0 Ra R2 a
  exact (closure_minimal hsub isClosed_closure) (P036OriginalTargetClosure.coreInclusion_denseRange S y)

#print axioms rawApprox
#print axioms nativeApprox_two
#print axioms nativeApprox_rawJet_tendsto
#print axioms original_generator_in_range_closure
#print axioms coreMap_denseRange
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetCoreDensity
