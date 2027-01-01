import FrameJacobian036
import SpinRay036

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Knot036.Chart

open Gaussian

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

theorem axis_restrict_integrable {U : Set Plane} {b f : Plane → ℝ} (hu : IsOpen U)
    (hb : Continuous b) (hk : HasCompactSupport b) (hK : tsupport b ⊆ U)
    (hf : ContinuousOn f (U ∩ Set.range axisBase)) :
    Integrable (fun x : Axis2 => b (axisBase x) ^ 2 * f (axisBase x)) volume := by
  let G : Axis2 → ℝ := fun x => b (axisBase x) ^ 2 * f (axisBase x)
  let V : Set Axis2 := axisBase ⁻¹' U
  have hOff (x : Axis2) (hx : axisBase x ∉ tsupport b) : G x = 0 := by
    have hbx : b (axisBase x) = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [G, hbx]
  have hMap : MapsTo axisBase V (U ∩ Set.range axisBase) := fun x hx =>
    ⟨hx, mem_range_self x⟩
  have hOn : ContinuousOn G V :=
    ((hb.comp axisBase_continuous).pow 2).continuousOn.mul
      (hf.comp axisBase_continuous.continuousOn hMap)
  have hCont : Continuous G := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : axisBase x ∈ U
    · exact hOn.continuousAt ((hu.preimage axisBase_continuous).mem_nhds hx)
    · have hx' : x ∈ axisBase ⁻¹' (tsupport b)ᶜ := fun h => hx (hK h)
      have hOpen : IsOpen (axisBase ⁻¹' (tsupport b)ᶜ) :=
        ((isClosed_tsupport b).isOpen_compl).preimage axisBase_continuous
      refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hOpen.mem_nhds hx'] with y hy
      exact hOff y hy
  have hSupp : tsupport G ⊆ axisBase ⁻¹' tsupport b := by
    apply closure_minimal _ ((isClosed_tsupport b).preimage axisBase_continuous)
    intro x hx
    by_contra hout
    exact hx (hOff x hout)
  obtain ⟨M, hM⟩ := (show IsCompact (tsupport b) from hk).exists_bound_of_continuousOn
    (f := fun y : Plane => y) continuous_id.continuousOn
  have hBall : tsupport G ⊆ Metric.closedBall (0 : Axis2) M := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, ← axisBase_norm x]
    exact hM (axisBase x) (hSupp hx)
  exact hCont.integrable_of_hasCompactSupport
    ((isCompact_closedBall (0 : Axis2) M).of_isClosed_subset (isClosed_tsupport G) hBall)

variable {U : Set Plane} {R : Plane → Frame4} {Γ : TangentConn} {h : Plane → ℝ}

private theorem frame_column_continuous (d : FrameFacts U R Γ h) (i : Fin 4) :
    ContinuousOn (fun y => (R y) (unit i)) U :=
  d.fr.continuousOn.clm_apply continuousOn_const

theorem FrameFacts.axis_component (d : FrameFacts U R Γ h) (j k : Fin 6) :
    ContinuousOn (fun y => axisR R Γ y j k) U := by
  let B := frameConn Γ R
  let e (i : Fin 4) (y : Plane) := (R y) (unit i)
  have hE (i : Fin 4) : ContinuousOn (e i) U := frame_column_continuous d i
  have hB : ContinuousOn B U := d.smooth.continuousOn
  have hDB : ContinuousOn (fderiv ℝ B) U :=
    (d.smooth.fderiv_of_isOpen (m := 0) d.domain (by simp)).continuousOn
  have hCurv (i l : Fin 4) : ContinuousOn (fun y => connectionField B y (e i y) (e l y)) U := by
    unfold connectionField
    exact (((hDB.clm_apply (hE i)).clm_apply (hE l)).sub
      ((hDB.clm_apply (hE l)).clm_apply (hE i))).add
        (((hB.clm_apply (hE i)).mul (hB.clm_apply (hE l))).sub
          ((hB.clm_apply (hE l)).mul (hB.clm_apply (hE i))))
  let Q : Plane →L[ℝ] ℝ := EuclideanSpace.proj (diracPairSecond k)
  change ContinuousOn (fun y => Q
    (connectionField B y (e (diracPairFirst j) y) (e (diracPairSecond j) y) (unit (diracPairFirst k)))) U
  exact Q.continuous.comp_continuousOn
    ((hCurv (diracPairFirst j) (diracPairSecond j)).clm_apply continuousOn_const)

theorem FrameFacts.axis_det_continuous (d : FrameFacts U R Γ h) :
    ContinuousOn (fun y => axisDet (R y)) U := by
  have hEntry (i j : Fin 4) : ContinuousOn (fun y => (R y) (unit j) i) U :=
    (EuclideanSpace.proj i).continuous.comp_continuousOn (frame_column_continuous d j)
  unfold axisDet
  exact ((hEntry 0 0).mul (hEntry 1 1)).sub ((hEntry 1 0).mul (hEntry 0 1))

#print axioms Knot036.Chart.axis_restrict_integrable
#print axioms Knot036.Chart.FrameFacts.axis_component
#print axioms Knot036.Chart.FrameFacts.axis_det_continuous

end Knot036.Chart
