import P029SC28FixedAxisGeometry
import P029SC28PositiveFixedLocal

/-! The literal positive deck has local degree +1 at a fixed interior
branch-axis point. The original SC02 chart is lifted along the actual open
copy inclusion, so its transition is exactly the native SC03 transition. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open Set Function CategoryTheory Topology Manifold DifferentialGeometry.Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029SC28.DoubleDeck
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open SourceCapBranchedCarrier SourceCapFullDiskTransition
open KnotHolonomy.ContractRevision20261114 SourceCapInteriorPositiveDeckHomeomorphism074
open ActualCapInteriorProductForms075 GC01 SC02

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- Original first-copy interior inclusion, with its literal open embedding. -/
theorem interiorInclusion_isOpenEmbedding :
    IsOpenEmbedding (actualInteriorInclusion x d n hn) := by
  let B := actualBoundary x d n hn
  let S := (capInteriorOpen x d n hn : Set (CapFilledCarrier x d n))
  have hS : IsOpen (inclusion B true '' S) :=
    inclusion_image_open B S (capInteriorOpen x d n hn).isOpen
      (fun _ hp hb => hb hp) true
  exact hS.isOpenEmbedding_subtypeVal.comp
    (doubleInteriorSubsetHomeomorph B S true).isOpenEmbedding

def fixedInteriorPoint : ActualCapInterior x d n hn :=
  ⟨fixedCapPoint x d n, by
    change fixedCapPoint x d n ∈ capInteriorOpen x d n hn
    have h := fixedCapPoint_interior x d n hn
    change ¬¬(fixedCapPoint x d n ∈ capInteriorOpen x d n hn) at h
    exact not_not.mp h⟩

theorem fixedInteriorPoint_fixed :
    capInteriorPositiveDeckHomeomorph x d n hn (fixedInteriorPoint x d n hn) =
      fixedInteriorPoint x d n hn := by
  apply Subtype.ext
  exact fixedCapPoint_fixed x d n

theorem interiorInclusion_deck (p : ActualCapInterior x d n hn) :
    homeomorph x d n hn (actualInteriorInclusion x d n hn p) =
      actualInteriorInclusion x d n hn (capInteriorPositiveDeckHomeomorph x d n hn p) := rfl

def fixedLiftedChart : OpenPartialHomeomorph (ActualAuxiliaryDouble x d n hn) E4 :=
  (sc02Chart x d n hn (fixedInteriorPoint x d n hn)).lift_openEmbedding
    (interiorInclusion_isOpenEmbedding x d n hn)

theorem fixedNativeChart_source : fixedInteriorPoint x d n hn ∈
    (sc02Chart x d n hn (fixedInteriorPoint x d n hn)).source := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  exact mem_chart_source E4 _

theorem fixedLiftedChart_source : fixedDoublePoint x d n hn ∈
    (fixedLiftedChart x d n hn).source := by
  change actualInteriorInclusion x d n hn (fixedInteriorPoint x d n hn) ∈
    (fixedLiftedChart x d n hn).source
  rw [fixedLiftedChart, OpenPartialHomeomorph.lift_openEmbedding_source]
  exact ⟨fixedInteriorPoint x d n hn, fixedNativeChart_source x d n hn, rfl⟩

theorem fixedLiftedChart_center :
    fixedLiftedChart x d n hn (fixedDoublePoint x d n hn) =
      sc02Chart x d n hn (fixedInteriorPoint x d n hn) (fixedInteriorPoint x d n hn) := by
  exact OpenPartialHomeomorph.lift_openEmbedding_apply (x := fixedInteriorPoint x d n hn)
    (sc02Chart x d n hn (fixedInteriorPoint x d n hn))
    (interiorInclusion_isOpenEmbedding x d n hn)

theorem fixedLiftedChart_transition :
    (PD05.actualRelativeChartOverlap (fixedLiftedChart x d n hn)
      ((homeomorph x d n hn).toOpenPartialHomeomorph.trans (fixedLiftedChart x d n hn)) : E4 → E4) =
    SC03.nativeDeckTransition x d n hn (capInteriorPositiveDeckHomeomorph x d n hn)
      (fixedInteriorPoint x d n hn) (fixedInteriorPoint x d n hn) := by
  funext z
  change fixedLiftedChart x d n hn (homeomorph x d n hn
    ((fixedLiftedChart x d n hn).symm z)) = _
  have hs := congrFun (OpenPartialHomeomorph.lift_openEmbedding_symm
    (sc02Chart x d n hn (fixedInteriorPoint x d n hn))
      (interiorInclusion_isOpenEmbedding x d n hn)) z
  change (fixedLiftedChart x d n hn).symm z =
    actualInteriorInclusion x d n hn
      ((sc02Chart x d n hn (fixedInteriorPoint x d n hn)).symm z) at hs
  rw [hs, interiorInclusion_deck]
  exact OpenPartialHomeomorph.lift_openEmbedding_apply
    (sc02Chart x d n hn (fixedInteriorPoint x d n hn))
    (interiorInclusion_isOpenEmbedding x d n hn)

theorem fixedNativeTransition_source :
    sc02Chart x d n hn (fixedInteriorPoint x d n hn) (fixedInteriorPoint x d n hn) ∈
      (SC03.nativeDeckTransition x d n hn (capInteriorPositiveDeckHomeomorph x d n hn)
        (fixedInteriorPoint x d n hn) (fixedInteriorPoint x d n hn)).source := by
  let p := fixedInteriorPoint x d n hn
  let e := sc02Chart x d n hn p
  have he : p ∈ e.source := fixedNativeChart_source x d n hn
  rw [SC03.nativeDeckTransition_source]
  refine ⟨e.map_source he, ?_⟩
  change capInteriorPositiveDeckHomeomorph x d n hn (e.symm (e p)) ∈ e.source
  rw [e.left_inv he, fixedInteriorPoint_fixed]
  exact he

theorem fixedNativeTransition_fixed :
    SC03.nativeDeckTransition x d n hn (capInteriorPositiveDeckHomeomorph x d n hn)
      (fixedInteriorPoint x d n hn) (fixedInteriorPoint x d n hn)
      (sc02Chart x d n hn (fixedInteriorPoint x d n hn) (fixedInteriorPoint x d n hn)) =
    sc02Chart x d n hn (fixedInteriorPoint x d n hn) (fixedInteriorPoint x d n hn) := by
  let p := fixedInteriorPoint x d n hn
  let e := sc02Chart x d n hn p
  change e (capInteriorPositiveDeckHomeomorph x d n hn (e.symm (e p))) = e p
  rw [e.left_inv (fixedNativeChart_source x d n hn), fixedInteriorPoint_fixed]

theorem fixedNativeTransition_positive :
    0 < (fderiv ℝ
      (SC03.nativeDeckTransition x d n hn (capInteriorPositiveDeckHomeomorph x d n hn)
        (fixedInteriorPoint x d n hn) (fixedInteriorPoint x d n hn))
      (sc02Chart x d n hn (fixedInteriorPoint x d n hn) (fixedInteriorPoint x d n hn))).det := by
  have h := SC03.actualDeckTransition_signedJacobian_positive x d n hn
    (fixedInteriorPoint x d n hn) (fixedInteriorPoint x d n hn) _
    (fixedNativeTransition_source x d n hn)
  rw [fixedNativeTransition_fixed] at h
  have hs := sc02ChartSign_square x d n hn (fixedInteriorPoint x d n hn)
    (sc02Chart x d n hn (fixedInteriorPoint x d n hn) (fixedInteriorPoint x d n hn))
  have hm (s t : ℝ) (hh : s^2=1) : s*t*s=t := by calc
    s*t*s = s^2*t := by ring
    _ = t := by rw [hh, one_mul]
  rw [hm _ _ hs] at h
  exact h

theorem originalFixedPoint_integral_deck :
    ∀ z : integralLocalHomology 4 (fixedDoublePoint x d n hn),
      LocalDegree.localIntegralEnd (homeomorph x d n hn) (fixedDoublePoint x d n hn)
        (fixedDoublePoint_fixed x d n hn) 4 z = z := by
  letI := actualAuxiliaryDouble_hausdorff x d n hn
  apply LocalDegree.integral_fixed_of_positive_chart (homeomorph x d n hn)
    (fixedDoublePoint x d n hn) (fixedDoublePoint_fixed x d n hn)
    (fixedLiftedChart x d n hn) (fixedLiftedChart_source x d n hn) _ _ 3
  · simp [E4]
  · rw [fixedLiftedChart_transition, fixedLiftedChart_center]
    exact ((SC03.actualDeckTransition_smooth x d n hn
      (fixedInteriorPoint x d n hn) (fixedInteriorPoint x d n hn)).contDiffAt
        ((SC03.nativeDeckTransition x d n hn (capInteriorPositiveDeckHomeomorph x d n hn)
          (fixedInteriorPoint x d n hn) (fixedInteriorPoint x d n hn)).open_source.mem_nhds
            (fixedNativeTransition_source x d n hn))).differentiableAt (by simp)
  · rw [fixedLiftedChart_transition, fixedLiftedChart_center]
    exact fixedNativeTransition_positive x d n hn

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029SC28.DoubleDeck
