import AxisBlocks036
import PhaseGauge036
import PairMotion036

noncomputable section

open scoped BigOperators Matrix

namespace Knot036.Chart

open Gaussian
open private commuting_skew_blocks skewAxisBlocks from SheetAbelian036
open private linear_axial_expansion from PairMotion036

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

private theorem base_entries (z : Axis2) :
    axisBase z 0 = z 0 ∧ axisBase z 1 = z 1 ∧ axisBase z 2 = 0 ∧ axisBase z 3 = 0 := by
  refine ⟨join2_left z 0 0, join2_left z 0 1, ?_, ?_⟩
  · exact join2_right z 0 0
  · exact join2_right z 0 1

private theorem norm_entries (z : Axis2) :
    axisNorm z 0 = 0 ∧ axisNorm z 1 = 0 ∧ axisNorm z 2 = z 0 ∧ axisNorm z 3 = z 1 := by
  refine ⟨?_, ?_, join2_right 0 z 0, join2_right 0 z 1⟩
  · exact join2_left 0 z 0
  · exact join2_left 0 z 1

private theorem skew_block_turns (M : TangentMat) (p q : ℝ)
    (hM : planeMatrix M = skewAxisBlocks p q) (z : Axis2) :
    M (axisBase z) = axisBase ((-p) • planeTurn z) ∧
      M (axisNorm z) = axisNorm ((-q) • planeTurn z) := by
  obtain ⟨h₀, h₁⟩ := planeTurn_coord z
  constructor
  · obtain ⟨u₀, u₁, u₂, u₃⟩ := base_entries z
    obtain ⟨v₀, v₁, v₂, v₃⟩ := base_entries ((-p) • planeTurn z)
    apply PiLp.ext
    intro i
    change M (axisBase z) i = axisBase ((-p) • planeTurn z) i
    rw [planeMatrix_action, hM, Fin.sum_univ_four]
    fin_cases i <;> simp only [v₀,v₁,v₂,v₃] <;>
      norm_num [-neg_smul, skewAxisBlocks, u₀, u₁, u₂, u₃, v₀, v₁, v₂, v₃,
        PiLp.smul_apply, smul_eq_mul, h₀, h₁] <;> ring
  · obtain ⟨u₀, u₁, u₂, u₃⟩ := norm_entries z
    obtain ⟨v₀, v₁, v₂, v₃⟩ := norm_entries ((-q) • planeTurn z)
    apply PiLp.ext
    intro i
    change M (axisNorm z) i = axisNorm ((-q) • planeTurn z) i
    rw [planeMatrix_action, hM, Fin.sum_univ_four]
    fin_cases i <;> simp only [v₀,v₁,v₂,v₃] <;>
      norm_num [-neg_smul, skewAxisBlocks, u₀, u₁, u₂, u₃, v₀, v₁, v₂, v₃,
        PiLp.smul_apply, smul_eq_mul, h₀, h₁] <;> ring

private theorem axial_slots_pair (B : Connection Plane) (i j : Fin 4) (x v : Axis2) :
    pairRead (axialSlot B i j 0) (axialSlot B i j 1) x v =
      planeMatrix (B (axisBase x) (axisBase v)) i j := by
  have hV : axisBase v = v 0 • unit 0 + v 1 • unit 1 := by
    change inclAxis v = _
    rw [linear_axial_expansion inclAxis v, inclAxis_unit, inclAxis_unit] <;> rfl
  change B (axisBase x) (unit 0) (unit j) i * v 0 +
    B (axisBase x) (unit 1) (unit j) i * v 1 = B (axisBase x) (axisBase v) (unit j) i
  rw [hV, map_add, map_smul, map_smul]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem spin_turns (B : Connection Plane) (D : TangentMat) (c s : ℝ)
    (hd : planeMatrix D = rot c s) (hc : c < 1) (x v : Axis2)
    (hB : (B (axisBase x) (axisBase v)).adjoint = -B (axisBase x) (axisBase v))
    (hm : D * B (axisBase x) (axisBase v) = B (axisBase x) (axisBase v) * D) (z : Axis2) :
    B (axisBase x) (axisBase v) (axisBase z) =
      axisBase (pairRead (axialSlot B 1 0 0) (axialSlot B 1 0 1) x v • planeTurn z) ∧
    B (axisBase x) (axisBase v) (axisNorm z) =
      axisNorm (pairRead (axialSlot B 3 2 0) (axialSlot B 3 2 1) x v • planeTurn z) := by
  let M : TangentMat := B (axisBase x) (axisBase v)
  let p := planeMatrix M 0 1
  let q := planeMatrix M 2 3
  have hMat : planeMatrix M = skewAxisBlocks p q :=
    commuting_skew_blocks D M c s hd hc hB hm
  have h₀ : planeMatrix M 1 0 = -p := by
    calc
      _ = skewAxisBlocks p q 1 0 := congrArg (fun K : Spin => K 1 0) hMat
      _ = _ := by norm_num [skewAxisBlocks]
  have h₁ : planeMatrix M 3 2 = -q := by
    calc
      _ = skewAxisBlocks p q 3 2 := congrArg (fun K : Spin => K 3 2) hMat
      _ = _ := by norm_num [skewAxisBlocks]
  rw [axial_slots_pair, axial_slots_pair]
  change M (axisBase z) = axisBase (planeMatrix M 1 0 • planeTurn z) ∧
    M (axisNorm z) = axisNorm (planeMatrix M 3 2 • planeTurn z)
  rw [h₀, h₁]
  exact skew_block_turns M p q hMat z

#print axioms spin_turns

end Knot036.Chart
end
