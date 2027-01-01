import AxisInput036
import UniformPair036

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

theorem AxisInput.integrable (d : AxisInput r α e δ C D H Z) (h : ℝ) (hh : 0 < h) :
    Integrable (offEntry r e H Z h) volume ∧
    r.sector e H Z h = ∫ y, offEntry r e H Z h y := by
  have hd : ContinuousOn e U := δ.continuous.continuousOn.congr d.localEq
  have hf := sector_integrable r.win e H r.F hd d.rotate.continuousOn
    (fun k => (r.tests d.direct d.zeroth k).1.value) (h^2) (sq_pos_of_pos hh)
  have hg := sector_integrable r.win e Z r.G hd d.turn.continuousOn
    (fun k => (r.tests d.direct d.zeroth k).2.value) (h^2) (sq_pos_of_pos hh)
  exact ⟨hf.sub hg, (integral_sub hf hg).symm⟩

theorem AxisInput.dominate (d : AxisInput r α e δ C D H Z) :
    ∃ M B₀ c : ℝ, 0 < c ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ p : Axis2 × Axis2,
      |h^2 * offEntry r e H Z h (join2 p.1 (h • p.2))| ≤ axisMajorant M B₀ c p := by
  obtain ⟨B₁,hB,hb⟩ := uniform_pair r d.source d.target d.rotate d.turn
    d.sourceLaw d.targetLaw d.travel
  obtain ⟨a,ha,hgap⟩ := d.gap
  obtain ⟨M,_,B₂,hB₂,c,hc,hr⟩ := axis_envelope r.win a ha
  refine ⟨M,B₂*B₁,c,hc,?_⟩
  intro h hh p
  let y := join2 p.1 (h • p.2)
  let n := axisNorm p.2
  let s := δ n - n
  let u := (R y).symm s
  by_cases hy : y ∈ tsupport b
  · obtain ⟨hm,hF,hG⟩ := hr p.1 p.2 s h hy (hgap p.2)
    have hzy : ray036 (axisBase p.1) n h ∈ tsupport b := by
      rw [← join_decomp]
      exact hy
    have he := hb (axisBase p.1) n (d.fixed p.1) (d.equal p.1) h hh hzy
    dsimp only at he
    rw [d.read p.1 p.2 h hh.1, axisMajorant, ite_eq_left hm]
    rw [abs_mul]
    have hB₃ : 0 ≤ B₂ := hB₂.le
    have ht := mul_le_mul hF he (abs_nonneg _) hB₃
    unfold n at ht
    rw [axisNorm_norm, ← join_decomp] at ht
    refine ht.trans ?_
    rw [← mul_assoc B₂, ← mul_assoc B₂]
    exact mul_le_mul_of_nonneg_left hG (by positivity)
  · rw [offEntry_vanish _ _ _ _ _ _ hy, mul_zero,abs_zero]
    unfold axisMajorant
    split <;> positivity

#print axioms AxisInput.integrable
#print axioms AxisInput.dominate
end Knot036.Chart
end
