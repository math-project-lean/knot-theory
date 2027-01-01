import DampedRows036
import AxisInput036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


variable {U : Set Plane} {R : Plane → Frame4} {b : Plane → ℝ}
  {A : FirstMatrix} {B : ZeroMatrix} {α : ℝ} {δ : TangentMat}
  {C D : FibreConn} {H Z : ZeroMatrix} {σ τ : Fin 4 → FlatOp}

variable {r : GaussianAtlas U R b A B} {e : Plane → Plane}

theorem AxisInput.continuity (d : AxisInput r α e δ C D H Z)
    (x z : Axis2) (hy : axisBase x ∈ tsupport b) :
    let y := axisBase x
    let n := axisNorm z
    let s := δ n - n
    Tendsto (fun h : ℝ => pairedTurn R H Z (packedRows r.p) (packedRows r.q) s h
      (ray036 y n h)) (𝓝[>] (0:ℝ))
      (𝓝 (α * (rayValue C H R primary secondary y n s -
        rayValue D Z R secondary primary y n s))) := by
  let y := axisBase x
  let n := axisNorm z
  let s := δ n - n
  have hv := r.win.inV hy
  have hu := r.win.inU hv
  have hV := r.win.opened.mem_nhds hv
  have hU := r.win.domain.mem_nhds hu
  have hr := r.win.inverse.continuousOn.mono r.win.inU
  obtain ⟨hfirst,hrow⟩ := damped_continuous R C H r.p α hr (d.source.continuousOn.mono r.win.inU)
    (d.rotate.continuousOn.mono r.win.inU) r.p_continuous s
  obtain ⟨_,hrow'⟩ := damped_continuous R D Z r.q α hr (d.target.continuousOn.mono r.win.inU)
    (d.turn.continuousOn.mono r.win.inU) r.q_continuous s
  exact paired_turn_limit (σ := primary) (τ := secondary) (n := n) (m := δ n)
    (P := packedRows r.p) (Q := packedRows r.q) (R := R)
    (d.source.contDiffAt hU) (d.target.contDiffAt hU)
    (d.rotate.contDiffAt hU) (d.turn.contDiffAt hU) (hfirst.continuousAt hV)
    (fun j => (hrow j).continuousAt hV) (fun j => (hrow' j).continuousAt hV)
    (triangle_of_linear r.win.domain δ H C y n hu (d.fixed x) d.sourceLaw)
    (triangle_of_linear r.win.domain δ Z D y n hu (d.fixed x) d.targetLaw)
    (d.equal x hu) ((r.win.domain.eventually_mem hu).mono d.travel)

theorem AxisInput.point (d : AxisInput r α e δ C D H Z)
    (p : Axis2 × Axis2) :
    Tendsto (fun h : ℝ => h^2 * offEntry r e H Z h (join2 p.1 (h • p.2))) (𝓝[>] 0)
      (𝓝 (offLimit R b α δ C D H Z p)) := by
  let y := axisBase p.1
  let n := axisNorm p.2
  let s := δ n - n
  let u (z : Plane) := (R z).symm s
  let path := ray036 y n
  have hx : Tendsto path (𝓝[>] (0:ℝ)) (𝓝 y) := by
    simpa only [path,ray036,zero_smul,add_zero] using!
      ((ray036_deriv y n 0).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
  by_cases hy : y ∈ tsupport b
  · have hU := r.win.domain.mem_nhds (r.win.inU (r.win.inV hy))
    have hv := (volumeFactor_continuous R U r.win.direct.continuousOn).continuousAt hU
    have hu : ContinuousAt u y :=
      (r.win.inverse.continuousOn.continuousAt hU).clm_apply continuousAt_const
    have hi : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hη : Tendsto (fun h : ℝ => r.win.η (h • u (path h))) (𝓝[>] 0) (𝓝 1) := by
      have h := ((r.win.smooth.continuous.tendsto ((0:ℝ) • u y))).comp
        (hi.smul (hu.tendsto.comp hx))
      rw [zero_smul, r.win.one (Metric.mem_ball_self r.win.positive)] at h
      exact h
    have hgauss : ContinuousAt (fun z => gauss4 (u z)) y :=
      ((hu.norm.pow 2).neg.div_const 4).rexp
    have h₁ := ((((r.win.weight.continuous.tendsto y).comp hx).pow 2).mul
      (hv.tendsto.comp hx)).mul hη
    have h₂ := (hgauss.tendsto.comp hx).mul (d.continuity p.1 p.2 hy)
    have h₀ := h₁.mul h₂
    rw [mul_one] at h₀
    refine h₀.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [d.read p.1 p.2 h hh]
    simp only [Function.comp_apply,join_decomp]
    <;> rfl
  · have hv : offLimit R b α δ C D H Z p = 0 := by
      have h₀ : b (axisBase p.1) = 0 := image_eq_zero_of_notMem_tsupport hy
      simp only [offLimit, h₀, zero_pow (by decide : 2 ≠ 0),zero_mul]
    rw [hv]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx.eventually ((isClosed_tsupport b).isOpen_compl.eventually_mem hy)] with h hmem
    rw [join_decomp,offEntry_vanish _ _ _ _ _ _ hmem,mul_zero]

#print axioms AxisInput.continuity
#print axioms AxisInput.point
end Knot036.Chart
end
