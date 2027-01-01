import KnotHolonomy.ContractRevision20261114.ActualFilledCapPositiveDeckSmooth075
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC02ActualCalibratedInteriorTransfers
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapCoverChartReadback
open SourceActualCapCyclicCover SourceActualCapPositiveDeck SourceCapFullDiskTransition
open KnotHolonomy.ContractRevision20261114 SourceCapInteriorPositiveDeckHomeomorphism074 ActualCapInteriorProductForms075
open SC02 GC01

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "M" => ActualCapInterior x d n hn
local notation "C" => sc02Chart x d n hn
local notation "sgn" => sc02ChartSign x d n hn
local notation "Ih" => modelWithCornersEuclideanHalfSpace 4

theorem actualPositiveDeck_project (r : CapFilledCarrier x d n) :
    capBranchedProjection x d n (capFilledPositiveDeck x d n r) =
      capBranchedProjection x d n r := by
  cases r with
  | inl a => exact congrArg Subtype.val (capPositiveDeck_projection x d n a)
  | inr b => rfl

theorem actualDeck_cover_chart_and_sign (p q r s : M)
    (e : CapCyclicComplementCover x d n)
    (hp : p.val = .inl e) (hq : q.val = .inl (capPositiveDeck x d n e))
    (hr : r ∈ (C p).source) (hs : s ∈ (C q).source)
    (hmap : s.val = capFilledPositiveDeck x d n r.val) :
    C q s = C p r ∧ sgn q (C q s) = sgn p (C p r) := by
  let f := capPositiveDeck x d n e
  have hB : capCoverBallProjection x d n f = capCoverBallProjection x d n e :=
    congrArg Subtype.val (capPositiveDeck_projection x d n e)
  have hBase : capCoverBaseChart x d n f = capCoverBaseChart x d n e := by
    change chartAt (EuclideanHalfSpace 4) (capCoverBallProjection x d n f) = _
    rw [hB]
    rfl
  have hr' : r.val ∈ (capFilledCoverChart x d n e).source := by
    have h := sc02Chart_mem_original_source x d n hn p r hr
    rwa [hp] at h
  have hs' : s.val ∈ (capFilledCoverChart x d n f).source := by
    have h := sc02Chart_mem_original_source x d n hn q s hs
    rwa [hq] at h
  have hv : capFilledCoverChart x d n f s.val = capFilledCoverChart x d n e r.val := by
    rw [capFilledCoverChart_projection_value x d n f _ hs',
      capFilledCoverChart_projection_value x d n e _ hr', hBase,hmap,
      actualPositiveDeck_project]
  have hC : C q s = C p r := by
    simp only [sc02Chart_val,hp,hq]
    exact congrArg Ih hv
  refine ⟨hC,?_⟩
  simp only [sc02ChartSign,sc02Chart_val,(Ih).left_inv,hp,hq]
  change actualCoverChartCalibration x d n f
      ((capFilledCoverChart x d n f).symm (capFilledCoverChart x d n f s.val)) =
    actualCoverChartCalibration x d n e
      ((capFilledCoverChart x d n e).symm (capFilledCoverChart x d n e r.val))
  rw [actualCoverChartCalibration_inverse_readback x d n f _
      ((capFilledCoverChart x d n f).map_source hs'),
    actualCoverChartCalibration_inverse_readback x d n e _
      ((capFilledCoverChart x d n e).map_source hr'), hB,hBase,hv]

#print axioms actualDeck_cover_chart_and_sign
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
