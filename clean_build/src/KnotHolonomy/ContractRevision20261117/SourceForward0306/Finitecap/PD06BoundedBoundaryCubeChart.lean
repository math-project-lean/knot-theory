import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06OriginalCubeWallLift
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11OriginalCapNoExtraPoint
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04
abbrev Raw3 := Fin 3 → ℝ
def unitClamp (s : ℝ) := max (-1) (min 1 s)
theorem unitClamp_bounds (s : ℝ) : -1 ≤ unitClamp s ∧ unitClamp s ≤ 1 := by unfold unitClamp;constructor <;> grind
theorem unitClamp_eq (s : ℝ) (h : s ∈ Icc (-1:ℝ) 1) : unitClamp s = s := by simp [unitClamp,min_eq_right h.2,max_eq_right h.1]
def tanCube (y : V 3) : Raw3 := fun i => unitClamp (y i)
theorem tanCube_norm (y : V 3) : ‖tanCube y‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
  intro i;exact abs_le.mpr (unitClamp_bounds _)
theorem boundedBoundaryCube {B : Type} [TopologicalSpace B] (e : OpenPartialHomeomorph B Raw3)
    (p : B) (hp : p ∈ e.source) :
    ∃ (r : ℝ),0 < r ∧ ∃ f : C(V 3,B), f 0 = p ∧
      (∀ y, f y ∈ e.source) ∧ (∀ y, e (f y) = e p + r • tanCube y) := by
  obtain ⟨ε,he,sub⟩ := Metric.isOpen_iff.mp e.open_target (e p) (e.map_source hp)
  let r := ε/2
  have hr : 0 < r := by dsimp [r];linarith
  let g := fun y : V 3 => e p + r • tanCube y
  have hG : Continuous g := by unfold g tanCube unitClamp;fun_prop
  have tg (y : V 3) : g y ∈ e.target := by
    apply sub
    rw [mem_ball,dist_eq_norm]
    simp only [g,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    have hh := mul_le_mul_of_nonneg_left (tanCube_norm y) hr.le
    dsimp [r] at *;linarith
  let f : C(V 3,B) := ⟨e.symm ∘ g,e.continuousOn_symm.comp_continuous hG tg⟩
  refine ⟨r,hr,f,?_,fun y => e.map_target (tg y),fun y => e.right_inv (tg y)⟩
  have eq : g 0 = e p := by ext i;simp [g,tanCube,unitClamp]
  change e.symm (g 0) = p;rw [eq,e.left_inv hp]
#print axioms boundedBoundaryCube
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
