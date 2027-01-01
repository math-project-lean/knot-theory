import GG39bActualPositiveDeck

/-! Smoothness of the original positive boundary deck in the unchanged P015
finite boundary atlas. It is derived from the genuine smooth cap deck and the
literal tangential readback of GC01's boundary charts. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open Set Function Topology Filter
open scoped ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bActualDeck
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG41Original Geometry.GG41Product
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledDeckSmooth SourceCapFilledSmoothManifold SourceCapFilledChartedSpace

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

theorem outgoingToNativeBoundary_smooth :
    letI := outgoingBoundaryChartedSpace x d n hn
    letI := GC01.actualBoundaryChartedSpace x d n hn
    ContMDiff 𝓘(ℝ,BoundaryCoord) 𝓘(ℝ,BoundaryCoord) ∞
      (outgoingBoundaryHomeomorph x d n hn).symm := by
  letI := outgoingBoundaryChartedSpace x d n hn
  letI := GC01.actualBoundaryChartedSpace x d n hn
  intro y
  apply contMDiffAt_iff_target.mpr
  refine ⟨(outgoingBoundaryHomeomorph x d n hn).symm.continuous.continuousAt,?_⟩
  exact (contMDiffAt_extChartAt (I := 𝓘(ℝ,BoundaryCoord)) (x := y))

theorem outgoingBoundaryCapInclusion_smooth :
    letI := outgoingBoundaryChartedSpace x d n hn
    letI := capFilledChartedSpace x d n hn
    ContMDiff 𝓘(ℝ,BoundaryCoord) (modelWithCornersEuclideanHalfSpace 4) ∞
      (fun y : OutgoingBoundary x d n => y.val.1) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  letI := GC01.actualBoundaryChartedSpace x d n hn
  letI := capFilledChartedSpace x d n hn
  exact (GC01.actualBoundary_inclusion_smooth x d n hn).comp
    (outgoingToNativeBoundary_smooth x d n hn)

theorem outgoingPositive_smooth :
    letI := outgoingBoundaryChartedSpace x d n hn
    ContMDiff 𝓘(ℝ,BoundaryCoord) 𝓘(ℝ,BoundaryCoord) ∞ (outgoingPositive x d n hn) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  letI := GC01.actualBoundaryChartedSpace x d n hn
  letI := capFilledChartedSpace x d n hn
  have hDcont : Continuous (outgoingPositive x d n hn) :=
    (GG25Canonical.originalFullBoundaryDeck x d n hn).continuous
  have hamb : ContMDiff 𝓘(ℝ,BoundaryCoord) (modelWithCornersEuclideanHalfSpace 4) ∞
      (fun y : OutgoingBoundary x d n => (outgoingPositive x d n hn y).val.1) :=
    (capFilledPositiveDeck_smooth x d n hn).comp (outgoingBoundaryCapInclusion_smooth x d n hn)
  intro y
  apply contMDiffAt_iff_target.mpr
  refine ⟨hDcont.continuousAt,?_⟩
  have hcoord : ContMDiffAt 𝓘(ℝ,BoundaryCoord) 𝓘(ℝ,BoundaryCoord) ∞
      (fun z : OutgoingBoundary x d n => GC01.tangentialProjectCLM4
        (extChartAt (modelWithCornersEuclideanHalfSpace 4)
          (outgoingPositive x d n hn y).val.1 (outgoingPositive x d n hn z).val.1)) y :=
    GC01.tangentialProjectCLM4.contMDiff.contMDiffAt.comp y
      (contMDiffAt_extChartAt.comp y (hamb y))
  apply hcoord.congr_of_eventuallyEq
  have hs := Filter.Tendsto.eventually hDcont.continuousAt
    ((chartAt BoundaryCoord (outgoingPositive x d n hn y)).open_source.mem_nhds
      (mem_chart_source BoundaryCoord (outgoingPositive x d n hn y)))
  filter_upwards [hs] with z hz
  ext i
  exact GC01.actualBoundaryPartialChart_forward x d n hn
    ((outgoingBoundaryHomeomorph x d n hn).symm (outgoingPositive x d n hn y))
    ((outgoingBoundaryHomeomorph x d n hn).symm (outgoingPositive x d n hn z)) hz.2 i

#print axioms outgoingPositive_smooth
#print axioms outgoingBoundaryCapInclusion_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bActualDeck
