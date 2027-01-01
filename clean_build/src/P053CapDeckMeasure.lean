import P053CoverCornerMeasure
import P053E29AuxiliaryNativeMeasure
import P037AuxiliaryDeckMetric

/-! The actual finite deck preserves each unchanged full native cap
measure, including both seam sides and every tail height. The global
measure follows from its original raw chart densities on a Lindelöf cover. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
open Set Function Manifold MeasureTheory
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053CapDeckMeasure
open P037ActualNative P037OriginalFlat P037IncomingAuxiliary P037IncomingGeometry
open P037AuxiliaryGlobalMetric GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open Geometry.GG41Original Geometry.GG41Product
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingMetricDeck001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (G : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ActualIncomingNativeCap x d) := borel _
local instance : BorelSpace (ActualIncomingNativeCap x d) := ⟨rfl⟩
local notation "b" => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
local notation "muIn" => P037IncomingMeasure.nativeMeasure x d n hn S hS
include anchor G hS

theorem incoming_generator_measurePreserving :
    MeasurePreserving (positiveDeck x d n) muIn muIn := by
  letI := P037IncomingShort.chartedSpace x d G.gamma G.gamma_pos G.gamma_lt_width.le
  letI := P037IncomingShort.smoothManifold x d G.gamma G.gamma_pos G.gamma_lt_width.le
  let C := incomingMatchedCharts x d S anchor hn G
  let cov := P037IncomingShort.charts_cover x d G.gamma G.gamma_pos G.gamma_lt_width.le
  let g := P037IncomingMetric.nativeMetric x d n hn S anchor G hS
  have hchart (p : ActualIncomingNativeCap x d) :
      ∃ i, (C i).toOpenPartialHomeomorph = chartAt E4 p :=
    ⟨Classical.choose (cov p),rfl⟩
  have hmu := P053.CoverCornerMeasure.measure_readback C cov g hchart muIn
    (P053E29Cap.nativeChart_measure x d S hS anchor hn G .incomingCap)
  have hrho := P053.CoverCornerMeasure.density_continuous C cov g hchart
  refine ⟨(positiveDeck x d n).measurable,?_⟩
  exact P053.NoncompactMetricMeasureIsometry.global_chart_density_map_isometry (𝓡 4) volume b
    (positiveDeck x d n)
    (nativeRotation_short_smooth x d G.gamma G.gamma_pos G.gamma_lt_width.le (deckCircle n 1))
    (incomingTensor x d n hn S anchor G hS)
    (P037AuxiliaryDeckMetric.incoming_generator x d n hn S anchor G hS)
    hrho muIn hmu

theorem incoming_cap_measurePreserving (k : ZMod n) :
    MeasurePreserving (finiteDeck x d k) muIn muIn := by
  have he : (finiteDeck x d k : ActualIncomingNativeCap x d → ActualIncomingNativeCap x d) =
      (positiveDeck x d n)^[k.val] :=
    funext (nativeIterateHomeomorph_apply (positiveDeck x d n) k.val)
  rw [he]
  exact (incoming_generator_measurePreserving x d n hn S anchor G hS).iterate k.val

local instance : MeasurableSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := borel _
local instance : BorelSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := ⟨rfl⟩
local notation "muOut" => actualGG40NativeSeamMeasure x d n hn S anchor G

theorem outgoing_generator_measurePreserving :
    MeasurePreserving (outgoingActualPositiveDeckHomeomorph x d n hn) muOut muOut := by
  letI := outgoingNativeAuxiliary_hausdorff x d n hn
  letI : SigmaCompactSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := by
    apply SigmaCompactSpace_iff_exists_compact_covering.mpr
    refine ⟨fun k : ℕ => (actualOutgoingNativeEndHeight x d n hn) ⁻¹' Iic (k : ℝ),
      fun k => actualOutgoingNativeEndHeight_sublevel_compact x d n hn (k : ℝ), ?_⟩
    apply Set.Subset.antisymm (subset_univ _)
    intro z _
    obtain ⟨k,hk⟩ := exists_nat_gt (actualOutgoingNativeEndHeight x d n hn z)
    exact mem_iUnion.mpr ⟨k,hk.le⟩
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor G
  letI := P037OutgoingAtlas.smoothManifold x d n hn S anchor G hS
  let C := outgoingMatchedCharts x d S hS anchor hn G
  let cov := P037OutgoingAtlas.charts_cover x d n hn S anchor G
  let g := P037OutgoingMetric.nativeMetric x d n hn S anchor G hS
  have hchart (p : ActualOutgoingAuxiliaryNativeCap x d n hn) :
      ∃ i, (C i).toOpenPartialHomeomorph = chartAt E4 p :=
    ⟨Classical.choose (cov p),rfl⟩
  have hmu := P053.CoverCornerMeasure.measure_readback C cov g hchart muOut
    (P053E29Cap.nativeChart_measure x d S hS anchor hn G .outgoingCap)
  have hrho := P053.CoverCornerMeasure.density_continuous C cov g hchart
  refine ⟨(outgoingActualPositiveDeckHomeomorph x d n hn).measurable,?_⟩
  exact P053.NoncompactMetricMeasureIsometry.global_chart_density_map_isometry (𝓡 4) volume b
    (outgoingActualPositiveDeckHomeomorph x d n hn)
    (P037OutgoingDeck.positiveDeck_smooth x d n hn S anchor G hS)
    (outgoingTensor x d n hn S anchor G hS)
    (P037AuxiliaryDeckMetric.outgoing_generator x d n hn S anchor G hS)
    hrho muOut hmu

theorem outgoing_cap_measurePreserving (k : ZMod n) :
    MeasurePreserving (nativeFiniteDeck (outgoingActualPositiveDeckHomeomorph x d n hn) k) muOut muOut := by
  have he : (nativeFiniteDeck (outgoingActualPositiveDeckHomeomorph x d n hn) k :
      ActualOutgoingAuxiliaryNativeCap x d n hn → ActualOutgoingAuxiliaryNativeCap x d n hn) =
      (outgoingActualPositiveDeckHomeomorph x d n hn)^[k.val] :=
    funext (nativeIterateHomeomorph_apply (outgoingActualPositiveDeckHomeomorph x d n hn) k.val)
  rw [he]
  exact (outgoing_generator_measurePreserving x d n hn S anchor G hS).iterate k.val

#print axioms incoming_generator_measurePreserving
#print axioms incoming_cap_measurePreserving
#print axioms outgoing_generator_measurePreserving
#print axioms outgoing_cap_measurePreserving
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053CapDeckMeasure
