import I13OriginalGlobalTransport

/-! Native geometric channel data used for the original N11 interface.
The analytic carriers below are constructed from the literal I13 global
physical forms. The record is data of the existing native geometry and
reference producer, not an arbitrary source or target Banach space. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 300000
open Set Function MeasureTheory
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
open NativeFiniteJets NativeSobolevCompletion NativeExteriorJets NativeExteriorCompletion
open NativeTargetJets NativePositiveWeights NativePhysicalWeakAction NativeSobolevInclusions
open NativeCompactTestStages I13OriginalGlobalPairing I13OriginalGlobalTransport

universe u v w z
/-- Native geometry/reference/measure of a single actual external channel.
The original GG40/GG41/GG43 roles supply these fields before N10/N11.
No density, completed equivalence, or N11 defect equality is a field. -/
structure OriginalNativeAnalyticChannel where
  Base : Type u
  [topology : TopologicalSpace Base]
  [t2 : T2Space Base]
  [measurable : MeasurableSpace Base]
  [borel : BorelSpace Base]
  atlas : NativeAtlasData Base
  dimension_four : atlas.dimension = 4
  atlasLaws : NativeAtlasLaws atlas
  colour : atlas.Chart → Type v
  [colourNormed : ∀ i, NormedAddCommGroup (colour i)]
  [colourInner : ∀ i, InnerProductSpace ℝ (colour i)]
  adjoint : NativeAdjointData atlas colour
  connection : LocalConnectionCoefficients atlas colour
  metric : NativeMetricData atlas
  reference_smooth : ∀ i, ContDiffOn ℝ ∞ (connection.coefficient i) (atlas.domain i)
  lc_smooth : ∀ i, ContDiffOn ℝ ∞ (connection.christoffel i) (atlas.domain i)
  actual_first_covariant : ActualFirstCovariantArrowLaw adjoint connection
  measure : Measure Base
  [finite_on_compacts : IsFiniteMeasureOnCompacts measure]
  ordered : ∀ p, NativeOrderedTensorData atlas colour adjoint p
  alternating2 : NativeAlternatingTensorData atlas colour adjoint 2
  hodge : NativeHodgeTwoData atlas colour
  hodgeLaws : NativeHodgeTwoLaws atlas colour adjoint alternating2 hodge
  weight : BaseWeight atlas

attribute [instance] OriginalNativeAnalyticChannel.topology OriginalNativeAnalyticChannel.t2
  OriginalNativeAnalyticChannel.measurable OriginalNativeAnalyticChannel.borel
  OriginalNativeAnalyticChannel.colourNormed OriginalNativeAnalyticChannel.colourInner
  OriginalNativeAnalyticChannel.finite_on_compacts

namespace OriginalNativeAnalyticChannel
variable (D : OriginalNativeAnalyticChannel.{u,v})

abbrev SourceCore := ActualNativeCores.Source D.atlas D.colour D.adjoint (D.ordered 1)
abbrev TargetCore := ActualNativeCores.Target D.atlas D.colour D.adjoint D.alternating2 D.hodge (D.ordered 0)

abbrev SourceSpace (m : ℕ) :=
  SourceWeightedSpace D.atlasLaws D.connection D.metric D.reference_smooth D.lc_smooth
    D.actual_first_covariant D.measure (D.ordered 1) D.weight m

abbrev TargetSpace (m : ℕ) :=
  TargetWeightedSpace D.atlasLaws D.connection D.metric D.reference_smooth D.lc_smooth
    D.actual_first_covariant D.measure (D.ordered 0) D.alternating2 (D.ordered 2) D.hodge D.weight m

/-- The existing I13 physical distribution coordinate, tested on a true
full-native scalar/genuine-SD core. -/
def targetTest (m : ℕ) (y : D.TargetSpace m) (t : D.TargetCore) : ℝ :=
  y.val.2.val t

def sourceInsertion (m : ℕ) (s : D.SourceCore) : D.SourceSpace m :=
  sourceTransport D.atlasLaws D.connection D.metric D.reference_smooth D.lc_smooth
    D.actual_first_covariant D.measure (D.ordered 1) D.weight m
    (coreInsertion (globalFiniteJetPreInner (R := D.ordered 1) D.atlasLaws D.connection D.metric
      D.reference_smooth D.lc_smooth D.actual_first_covariant m D.measure) s)

def targetInsertion (m : ℕ) (s : D.TargetCore) : D.TargetSpace m :=
  targetTransport D.atlasLaws D.connection D.metric D.reference_smooth D.lc_smooth
    D.actual_first_covariant D.measure (D.ordered 0) D.alternating2 (D.ordered 2) D.hodge D.weight m
    (coreInsertion (globalExteriorFiniteJetPreInner D.atlasLaws D.connection D.metric
      D.reference_smooth D.lc_smooth D.actual_first_covariant m D.measure
      (D.ordered 0) D.alternating2 (D.ordered 2) D.hodge) s)

/-- Exact physical pairing, with I13's same weight and genuine target form. -/
theorem targetTest_insertion (m : ℕ) (s t : D.TargetCore) :
    D.targetTest m (D.targetInsertion m s) t =
      (globalExteriorFiniteJetPreInner D.atlasLaws D.connection D.metric
        D.reference_smooth D.lc_smooth D.actual_first_covariant 0 D.measure
        (D.ordered 0) D.alternating2 (D.ordered 2) D.hodge).inner
        (targetEquiv (D.ordered 0) D.alternating2 D.hodge D.weight s) t := by
  unfold targetTest targetInsertion
  rw [target_core_weight]
  exact targetRealization_core D.atlasLaws D.connection D.metric D.reference_smooth D.lc_smooth
    D.actual_first_covariant D.measure (D.ordered 0) D.alternating2 (D.ordered 2) D.hodge m _ t

end OriginalNativeAnalyticChannel

/-- The actual N-channel plus source: compact C and its two distinct cylinders. -/
abbrev originalN11PlusSource (C : OriginalNativeAnalyticChannel.{u,v})
    (D : Bool → OriginalNativeAnalyticChannel.{w,z}) (m : ℕ) :=
  WithLp 2 (C.SourceSpace m × PiLp 2 (fun side => (D side).SourceSpace m))

/-- The plus target uses the same three genuine I13 targets. -/
abbrev originalN11PlusTarget (C : OriginalNativeAnalyticChannel.{u,v})
    (D : Bool → OriginalNativeAnalyticChannel.{w,z}) (m : ℕ) :=
  WithLp 2 (C.TargetSpace m × PiLp 2 (fun side => (D side).TargetSpace m))

/-- Physical distribution testing on C and the two separate cylinder channels. -/
def originalN11PlusTest (C : OriginalNativeAnalyticChannel.{u,v})
    (D : Bool → OriginalNativeAnalyticChannel.{w,z}) (m : ℕ)
    (y : originalN11PlusTarget C D m) (tC : C.TargetCore)
    (tD : ∀ side, (D side).TargetCore) : ℝ :=
  C.targetTest m y.fst tC + ∑ side, (D side).targetTest m (y.snd side) (tD side)

#print axioms OriginalNativeAnalyticChannel.targetTest_insertion
#print axioms originalN11PlusSource
#print axioms originalN11PlusTarget
#print axioms originalN11PlusTest
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
