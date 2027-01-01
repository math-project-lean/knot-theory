import P036OriginalGlobalSmoothing
import P036OriginalTargetCoreDensity

/-! Original P036 A11. Actual full-chart E03 coefficient smoothing,
genuine self-dual E07 projection/deck averaging, finite full-native
partition assembly, and the original compact-tail cutoff are joined
inside the unchanged H^(S.order-1) target. No A09 or density premise is
an input. The produced approximation is consumed by A09 and N11. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.A11
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeData
open KnotHolonomy.P036OriginalGlobalSmoothing
open KnotHolonomy.ContractRevision20261030.ActualRegularBackgroundDifference
open KnotHolonomy.ContractRevision20261109.SourceNativeCutoffCompletion
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
variable (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 0)
variable (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 2)
variable (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 2)
local instance : FiberBundle ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ ASDAdjoint.AdjointModel
  (ASDAdjoint.Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
local notation "T" => A07.targetCore S hS R0 Ra
local notation "map" => A07.coreMap S hS R0 Ra R2

/-- The actual globally assembled E03/E07 approximant enters the same A07 map. -/
def smoothedCoreMap (a : T × ℕ) : actualGraphTarget S :=
  map (targetApprox S hS R0 Ra R2 a.1 a.2)

theorem compact_core_smoothing_tendsto (s : T) :
    Tendsto (fun n => smoothedCoreMap S hS R0 Ra R2 (s,n)) atTop (𝓝 (map s)) :=
  targetApprox_coreMap_tendsto S hS R0 Ra R2 s

theorem compact_core_in_smoothed_closure (s : T) :
    map s ∈ closure (Set.range (smoothedCoreMap S hS R0 Ra R2)) := by
  apply isClosed_closure.mem_of_tendsto (compact_core_smoothing_tendsto S hS R0 Ra R2 s)
  exact Eventually.of_forall (fun n => subset_closure (mem_range_self (s,n)))

/-- The same literal old generator is first cut off in all original jets.
Each compact cutoff is then approximated by the actual full-native
smoothing above. Closedness joins both limits without changing F_orig. -/
theorem original_generator_in_smoothed_closure (z : P036OriginalTargetClosure.core S) :
    P036OriginalTargetClosure.coreInclusion S z ∈
      closure (Set.range (smoothedCoreMap S hS R0 Ra R2)) := by
  obtain ⟨a,b,F,hv,hF⟩ := z.property
  have hl := P036OriginalTargetCoreDensity.nativeApprox_rawJet_tendsto
    S hS R0 Ra R2 a b F hF
  have hval : z.val = WithLp.toLp 2
      (cutoffJetMap S 0 (S.order-1) a, cutoffJetMap S 2 (S.order-1) b) := hv
  rw [← hval] at hl
  have hl' : Tendsto (fun n => map
      (P036OriginalTargetCoreDensity.nativeApprox S hS R0 Ra R2 a b F hF n))
      atTop (𝓝 (P036OriginalTargetClosure.coreInclusion S z)) := tendsto_subtype_rng.mpr hl
  apply isClosed_closure.mem_of_tendsto hl'
  exact Eventually.of_forall (fun n => compact_core_in_smoothed_closure S hS R0 Ra R2
    (P036OriginalTargetCoreDensity.nativeApprox S hS R0 Ra R2 a b F hF n))

/-- The range consists of produced full-native E03/E07 approximants,
including all axes, and is dense in the entire original target. -/
theorem smoothedCoreMap_denseRange : DenseRange (smoothedCoreMap S hS R0 Ra R2) := by
  intro y
  have hsub : Set.range (P036OriginalTargetClosure.coreInclusion S) ⊆
      closure (Set.range (smoothedCoreMap S hS R0 Ra R2)) := by
    rintro z ⟨a,rfl⟩
    exact original_generator_in_smoothed_closure S hS R0 Ra R2 a
  exact (closure_minimal hsub isClosed_closure)
    (P036OriginalTargetClosure.coreInclusion_denseRange S y)

/-- The actual density used by A09 and the original N11 weak consumer. -/
theorem coreMap_denseRange : DenseRange (map) := by
  intro y
  have hsub : Set.range (smoothedCoreMap S hS R0 Ra R2) ⊆ closure (Set.range (map)) := by
    rintro z ⟨a,rfl⟩
    exact subset_closure ⟨targetApprox S hS R0 Ra R2 a.1 a.2,rfl⟩
  exact (closure_minimal hsub isClosed_closure) (smoothedCoreMap_denseRange S hS R0 Ra R2 y)

/-- A diagonal sequence of the actual produced full-chart approximants
for every point of the original H^(k-1) target, including absorbed A10's
later completion use. The conclusion is proved from the two actual limits. -/
theorem exists_smoothed_native_sequence (y : actualGraphTarget S) :
    ∃ a : ℕ → T × ℕ,
      Tendsto (fun n => map (targetApprox S hS R0 Ra R2 (a n).1 (a n).2))
        atTop (𝓝 y) := by
  obtain ⟨v,hv,hlim⟩ := mem_closure_iff_seq_limit.mp
    (smoothedCoreMap_denseRange S hS R0 Ra R2 y)
  choose a ha using hv
  exact ⟨a,hlim.congr (fun n => (ha n).symm)⟩

theorem exists_native_sequence (y : actualGraphTarget S) :
    ∃ s : ℕ → T, Tendsto (fun n => map (s n)) atTop (𝓝 y) := by
  obtain ⟨a,ha⟩ := exists_smoothed_native_sequence S hS R0 Ra R2 y
  exact ⟨fun n => targetApprox S hS R0 Ra R2 (a n).1 (a n).2,ha⟩

#print axioms compact_core_smoothing_tendsto
#print axioms original_generator_in_smoothed_closure
#print axioms smoothedCoreMap_denseRange
#print axioms coreMap_denseRange
#print axioms exists_smoothed_native_sequence
#print axioms exists_native_sequence
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.A11
