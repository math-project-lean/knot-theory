import TargetRealize
import AxisIntegrable036
import RawDensity036
import AxisContinuity036

noncomputable section

open Set MeasureTheory

namespace Knot036.Chart

open Gaussian

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

theorem rows_integrable {U : Set Plane} {b : Plane → ℝ} {R : Plane → Frame4}
    {Γ : TangentConn} {h : Plane → ℝ} (n : ℕ) [NeZero n] (d : FrameFacts U R Γ h)
    (hu : IsOpen U) (hb : Continuous b) (hk : HasCompactSupport b) (hK : tsupport b ⊆ U)
    (hj : ∀ u : Axis2, axisBase u ∈ U → 0 < axisDet (R (axisBase u)))
    (c : Plane → ℝ) (hc : ContinuousOn c U) :
    Integrable (fun u : Axis2 =>
      let y := axisBase u
      rowBase n (axisR R Γ y) (b y) (axisDet (R y))) volume ∧
    Integrable (fun u : Axis2 =>
      let y := axisBase u
      rowEuler (axisR R Γ y) (b y) (axisDet (R y))) volume ∧
    Integrable (fun u : Axis2 =>
      let y := axisBase u
      rowNormal n (axisR R Γ y) (b y) (axisDet (R y))) volume ∧
    Integrable (fun u : Axis2 =>
      let y := axisBase u
      rowColour (c y) (b y)) volume := by
  let J : Plane → ℝ := fun y => axisDet (R y)
  have hJ : ContinuousOn J (U ∩ range axisBase) := d.axis_det_continuous.mono inter_subset_left
  have hJ₀ (y : Plane) (hy : y ∈ U ∩ range axisBase) : J y ≠ 0 := by
    rcases hy with ⟨hy, u, rfl⟩
    exact (hj u hy).ne'
  have weighted (F : Plane → ℝ) (hF : ContinuousOn F U) :
      Integrable (fun u : Axis2 => b (axisBase u) ^ 2 / J (axisBase u) * F (axisBase u)) volume := by
    have hDiv : ContinuousOn (fun y => F y / J y) (U ∩ range axisBase) :=
      (hF.mono inter_subset_left).div hJ hJ₀
    have hI := axis_restrict_integrable hu hb hk hK hDiv
    have he : (fun u : Axis2 => b (axisBase u) ^ 2 * (F (axisBase u) / J (axisBase u))) =
        (fun u : Axis2 => b (axisBase u) ^ 2 / J (axisBase u) * F (axisBase u)) := by
      funext u
      simp only [div_eq_mul_inv]
      ring
    exact he ▸ hI
  have hBase : ContinuousOn (fun y => clearAverage n (axisR R Γ y)) U :=
    clear_continuous n (axisR R Γ) d.axis_component
  have hEuler : ContinuousOn (fun y => tangentValue (axisR R Γ y)) U := by
    unfold tangentValue
    exact (d.axis_component 0 0).div_const _
  have hNormal : ContinuousOn (fun y => (n : ℝ) * normalValue (axisR R Γ y)) U := by
    unfold normalValue
    exact continuousOn_const.mul ((d.axis_component 0 3).div_const _)
  exact ⟨weighted _ hBase, weighted _ hEuler, weighted _ hNormal,
    axis_restrict_integrable hu hb hk hK (hc.mono inter_subset_left)⟩

#print axioms Knot036.Chart.rows_integrable

end Knot036.Chart
