import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03RetainedExteriorDerivative
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03CalibratedEuclideanStokes
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114
open ActualCapInteriorProductForms075 ActualCapComplexGlobalD029 ActualCapComplexLinearDifferential030
open SC02

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "M" => ActualCapInterior x d n hn
local notation "I4" => 𝓘(ℝ,E4)
local notation "Forms" => capComplexSmoothSubmodule x d n hn
local notation "C" => sc02Chart x d n hn

open Filter MeasureTheory GC01

theorem nativeCalibration_germ (p : M) (z : E4) (hz : z ∈ (C p).target) :
    sc02ChartSign x d n hn p =ᶠ[𝓝 z] (fun _ => sc02ChartSign x d n hn p z) := by
  let I := modelWithCornersEuclideanHalfSpace 4
  let e := C p
  have hnloc := actualFilledCoordinateCalibration_locallyConstant x d n hn p.val
    (I.symm z) (sc02Chart_original_half_target x d n hn p z hz)
  have ht : e.target ⊆ range I := by
    intro y hy
    exact ⟨SourceCapFilledChartedSpace.capFilledChartAt x d n hn p.val (e.symm y).val,
      (sc02Chart_val x d n hn p (e.symm y)).symm.trans (e.right_inv hy)⟩
  have hc : ContinuousWithinAt I.symm e.target z :=
    (I.continuousOn_symm z (ht hz)).mono ht
  have H := hc.eventually hnloc
  rw [nhdsWithin_eq_nhds.2 (e.open_target.mem_nhds hz)] at H
  exact H

/-- Actual retained exterior differential on a compact original chart
support has zero trace, computed by the canonical SC02 data. -/
theorem actualLocalNativeStokes (a : Forms 3) (p : M)
    (ha : IsCompact (retainedSupport x d n hn 3 a))
    (hsub : retainedSupport x d n hn 3 a ⊆ (C p).source)
    (hD : IsCompact (actualTopFormSupport x d n hn (capComplexDLinear x d n hn 3 a)))
    (hDsub : actualTopFormSupport x d n hn (capComplexDLinear x d n hn 3 a) ⊆ (C p).source) :
    (actualSC02 x d n hn).Tplus ⟨capComplexDLinear x d n hn 3 a,hD⟩ = 0 := by
  let e := C p
  let K := retainedSupport x d n hn 3 a
  let A := retainedCoordinate x d n hn 3 a p
  have hK : IsCompact (e '' K) := ha.image_of_continuousOn (e.continuousOn.mono hsub)
  have hKU : e '' K ⊆ e.target := by
    rintro _ ⟨q,hq,rfl⟩
    exact e.map_source (hsub hq)
  have hzero (z : E4) (hz : z ∈ e.target) (hnz : z ∉ e '' K) : A z = 0 := by
    apply retainedCoordinate_eq_zero
    by_contra h
    exact hnz ⟨e.symm z,subset_closure h,e.right_inv hz⟩
  have H := signedCompactChartStokes e.target (e '' K) e.open_target hK hKU A
    (retainedCoordinate_smooth x d n hn 3 a p) hzero
    (sc02ChartSign x d n hn p) (nativeCalibration_germ x d n hn p)
  rw [SC03_local_actual_D_uses_SC02 x d n hn a hD p hDsub]
  refine (setIntegral_congr_fun e.open_target.measurableSet ?_).trans H
  intro z hz
  unfold signedTopCoefficient
  rw [retainedTopCoefficient_eq_eval,retainedD_coordinate x d n hn 3 a p z hz]

#print axioms actualLocalNativeStokes
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
