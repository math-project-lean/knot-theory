import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03RetainedExteriorDerivative
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01LinearQuotients
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114
open ActualCapInteriorProductForms075 ActualCapComplexLinearDifferential030
open SC02 SC03
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
abbrev OmegaO := capComplexSmoothSubmodule x d n hn
abbrev dOrdinary := capComplexDLinear x d n hn
local notation "M" => ActualCapInterior x d n hn
local notation "I4" => 𝓘(ℝ,E4)
local notation "C" => sc02Chart x d n hn

theorem ordinary_D_squared_coordinate (k : ℕ) (a : OmegaO x d n hn k) (p : M)
    (z : E4) (hz : z ∈ (C p).target) :
    retainedCoordinate x d n hn (k+2)
      (dOrdinary x d n hn (k+1) (dOrdinary x d n hn k a)) p z = 0 := by
  let s := (C p).target
  let f := retainedCoordinate x d n hn k a p
  have hs : IsOpen s := (C p).open_target
  have he : EqOn (retainedCoordinate x d n hn (k+1) (dOrdinary x d n hn k a) p)
      (extDerivWithin f s) s := fun y hy => retainedD_coordinate x d n hn k a p y hy
  rw [retainedD_coordinate x d n hn (k+1) _ p z hz, extDerivWithin_congr he (he hz)]
  exact extDerivWithin_extDerivWithin_apply
    (retainedCoordinate_smooth x d n hn k a p z hz)
    (by simp) hs.uniqueDiffOn (subset_closure (by rwa [hs.interior_eq])) hz

theorem ordinary_coordinate_zero_at_center (k : ℕ) (a : OmegaO x d n hn k) (p : M)
    (ha : retainedCoordinate x d n hn k a p ((C p) p) = 0) : a.val p = 0 := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  let c := chartAt E4 p
  let e := extChartAt I4 p
  have hp : p ∈ c.source := mem_chart_source E4 p
  have hcp : c p ∈ c.target := c.map_source hp
  have hc : c.symm (c p) = p := c.left_inv hp
  have hcp' : c p ∈ e.target := by simpa [e, extChartAt, c] using hcp
  have hid := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt
    (I := I4) (x := p) hcp'
  have he : mfderiv I4 I4 c.symm (c p) ∘SL mfderiv I4 I4 c p =
      ContinuousLinearMap.id ℝ E4 := by
    change mfderivWithin I4 I4 c.symm (range I4) (c p) ∘SL mfderiv I4 I4 c (c.symm (c p)) =
      ContinuousLinearMap.id ℝ (TangentSpace I4 (c.symm (c p))) at hid
    rw [show range I4 = univ by simp, mfderivWithin_univ] at hid
    rw [hc] at hid
    exact hid
  change (a.val (c.symm (c p))).compContinuousLinearMap
    (mfderiv I4 I4 c.symm (c p) ∘SL
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c p)).symm.toContinuousLinearMap) = 0 at ha
  rw [hc] at ha
  ext v
  have h := congrArg (fun L : E4 [⋀^Fin k]→L[ℝ] ℂ =>
    L (fun i => NormedSpace.fromTangentSpace (𝕜 := ℝ) (c p) (mfderiv I4 I4 c p (v i)))) ha
  have hv : (fun i : Fin k => (mfderiv I4 I4 c.symm (c p) ∘SL
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c p)).symm.toContinuousLinearMap)
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c p) (mfderiv I4 I4 c p (v i)))) = v := by
    funext i
    change mfderiv I4 I4 c.symm (c p)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (c p)).symm
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c p) (mfderiv I4 I4 c p (v i)))) = v i
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact congrArg (fun L : E4 →L[ℝ] E4 => L (v i)) he
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply] at h
  have hpv := congrArg (fun w => a.val p w) hv
  exact hpv.symm.trans h

theorem ordinary_D_squared (k : ℕ) :
    (dOrdinary x d n hn (k+1)).comp (dOrdinary x d n hn k) = 0 := by
  ext a : 1
  apply Subtype.ext
  funext p
  apply ordinary_coordinate_zero_at_center x d n hn _ _ p
  letI := capInteriorEuclideanChartedSpace x d n hn
  exact ordinary_D_squared_coordinate x d n hn k a p ((C p) p)
    ((C p).map_source (mem_chart_source E4 p))

#print axioms ordinary_D_squared
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
