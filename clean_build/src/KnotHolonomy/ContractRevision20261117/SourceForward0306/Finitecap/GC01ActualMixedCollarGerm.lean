import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualMixedCollarFactorization
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualLocalCollarInteriorImage
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 300000
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel SourceCapFullModelDiffeomorph
open SourceCapFilledChartedSpace SourceCapSmoothChartReadback
open SourceCapNativeChartSmoothTransition SourceCapAxisChartCompatibility


open SourceCapAxisCoverCompatibility

open SourceActualCapCyclicCover SourceCapCoverChartReadback SourceActualBallSmoothAtlas








theorem actualMixedCollar_threeMap_germ (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p k : actualBoundary x d n hn) (q : CapFilledCarrier x d n)
    (γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n) :
    letI := capFilledChartedSpace x d n hn
    ∀ C : LocalBoundaryFlowChart (actualBoundary x d n hn) γ k.val,
    ∀ z : EuclideanSpace ℝ (Fin 4),
      tangentialProjectCLM4 z ∈ ((actualBoundaryPartialChart x d n hn p).symm.trans
        (actualBoundaryPartialChart x d n hn k)).source →
      ((actualBoundaryPartialChart x d n hn p).symm (tangentialProjectCLM4 z)).val ∈ C.domain →
      z.ofLp 0 ∈ Set.Ioo 0 C.time →
      actualMixedCollarFullCoordinateMap x d n hn p q γ =ᶠ[𝓝 z]
        (fun v => actualOriginalEuclideanTransition x d n hn k.val q
          (actualCollarFullCoordinateMap x d n hn k γ (actualBoundaryChangeFull x d n hn p k v))) := by
  letI := capFilledChartedSpace x d n hn
  intro C z hz hb ht
  let bc := actualBoundaryPartialChart x d n hn p
  let B := bc.symm.trans (actualBoundaryPartialChart x d n hn k)
  have hzE := tangentialProjectCLM4.continuous.continuousAt.eventually (B.open_source.mem_nhds hz)
  have hbcont : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 4) => (bc.symm (tangentialProjectCLM4 w)).val) z :=
    continuous_subtype_val.continuousAt.comp
      ((bc.symm.continuousOn.continuousAt (bc.open_target.mem_nhds hz.1)).comp
        tangentialProjectCLM4.continuous.continuousAt)
  have hbE := hbcont.eventually (C.domain_open.mem_nhds hb)
  have htE := (EuclideanSpace.proj (0 : Fin 4)).continuous.continuousAt.eventually
    (isOpen_Ioo.mem_nhds ht)
  filter_upwards [hzE,hbE,htE] with w hwB hwb hwt
  let b := bc.symm (tangentialProjectCLM4 w)
  have hy := actualLocalCollar_image_originalInterior x d n hn k.val γ C b.val ⟨hwb,b.property⟩ (w.ofLp 0) hwt
  exact actualMixedCollar_threeMap_readback x d n hn p k q γ w hwB hy.1

#print axioms actualMixedCollar_threeMap_germ
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
