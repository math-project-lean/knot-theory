import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualMixedCollarGerm
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualCollarCoordinateHasDerivative
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualBoundaryLiftDerivative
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









theorem actualMixedCollar_threeMap_hasFDerivAt (x : TargetSpectralPoint)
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
      γ (((actualBoundaryPartialChart x d n hn p).symm (tangentialProjectCLM4 z)).val,z.ofLp 0) ∈
        (capFilledChartAt x d n hn q).source →
      let b := ((actualBoundaryPartialChart x d n hn p).symm (tangentialProjectCLM4 z)).val
      let y := actualBoundaryChangeFull x d n hn p k z
      let T := (capFilledChartAt x d n hn k.val).symm.trans (capFilledChartAt x d n hn q)
      HasFDerivAt (actualMixedCollarFullCoordinateMap x d n hn p q γ)
        ((mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4)
          T (capFilledChartAt x d n hn k.val (γ (b,z.ofLp 0)))).comp
            ((fderiv ℝ (C.chart : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) y).comp
              (fderiv ℝ (actualBoundaryChangeFull x d n hn p k) z))) z := by
  letI := capFilledChartedSpace x d n hn
  dsimp only
  intro C z hz hb ht hq
  let bcP := actualBoundaryPartialChart x d n hn p
  let bcK := actualBoundaryPartialChart x d n hn k
  let B := bcP.symm.trans bcK
  let b := bcP.symm (tangentialProjectCLM4 z)
  let y := actualBoundaryChangeFull x d n hn p k z
  have hyU : tangentialProjectCLM4 y ∈ bcK.target := by
    rw [(actualBoundaryChangeFull_components x d n hn p k z).1]
    exact bcK.map_source hz.2
  have hyB : (bcK.symm (tangentialProjectCLM4 y)).val ∈ C.domain := by
    rw [actualBoundaryChangeFull_sameBase x d n hn p k z hz]
    exact hb
  have hyT : y.ofLp 0 ∈ Set.Ioo 0 C.time := by
    rw [(actualBoundaryChangeFull_components x d n hn p k z).2]
    exact ht
  have hi := actualLocalCollar_image_originalInterior x d n hn k.val γ C b.val ⟨hb,b.property⟩ (z.ofLp 0) ht
  let ck := capFilledChartAt x d n hn k.val
  let cq := capFilledChartAt x d n hn q
  let T := ck.symm.trans cq
  let v := γ (b.val,z.ofLp 0)
  have hleft : ck.symm (ck v) = v := ck.left_inv hi.1
  have hs : ck v ∈ T.source := ⟨ck.map_source hi.1,(congrArg (fun a => a ∈ cq.source) hleft).mpr hq⟩
  have ho := actualOriginalInteriorTransition_hasFDerivAt x d n hn k.val q (ck v) hs hi.2
  have hread := actualCollar_coordinate_change_readback x d n hn p k γ z hz
  have ho' : HasFDerivAt (actualOriginalEuclideanTransition x d n hn k.val q)
      (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) T (ck v))
      (actualCollarFullCoordinateMap x d n hn k γ y) := hread.symm ▸ ho
  have hl := actualCollarFullCoordinateMap_hasFDerivAt x d n hn k γ C y hyU hyB hyT
  have hbD := (actualBoundaryChangeFull_hasFDerivAt x d n hn p k z hz).differentiableAt.hasFDerivAt
  have hd := (ho'.comp y hl).comp z hbD
  exact hd.congr_of_eventuallyEq (actualMixedCollar_threeMap_germ x d n hn p k q γ C z hz hb ht)

#print axioms actualMixedCollar_threeMap_hasFDerivAt
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
