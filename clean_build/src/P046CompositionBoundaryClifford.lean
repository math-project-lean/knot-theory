import P046CompositionBoundaryCoordinates
import Mathlib.Tactic.Module

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open scoped BigOperators

namespace P046.BoundaryExteriorCoordinates
open P046.ExteriorSymbol
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Literal wedge-minus-contraction in the degree 0,1,2,3 slots. -/
def cliffordSlots (t : Fin 3 → ℝ) (a : Slots V) : Slots V :=
  ![-(t 0 • a 1 + t 1 • a 2 + t 2 • a 3),
    t 0 • a 0 + t 1 • a 6 - t 2 • a 5,
    t 1 • a 0 - t 0 • a 6 + t 2 • a 4,
    t 2 • a 0 + t 0 • a 5 - t 1 • a 4,
    t 1 • a 3 - t 2 • a 2 - t 0 • a 7,
    t 2 • a 1 - t 0 • a 3 - t 1 • a 7,
    t 0 • a 2 - t 1 • a 1 - t 2 • a 7,
    t 0 • a 4 + t 1 • a 5 + t 2 • a 6]

theorem cliffordSlots_add (t : Fin 3 → ℝ) (a b : Slots V) :
    cliffordSlots t (a+b) = cliffordSlots t a + cliffordSlots t b := by
  funext j
  fin_cases j <;> simp [cliffordSlots, smul_add] <;> abel

theorem cliffordSlots_smul (t : Fin 3 → ℝ) (r : ℝ) (a : Slots V) :
    cliffordSlots t (r • a) = r • cliffordSlots t a := by
  funext j
  fin_cases j <;> simp [cliffordSlots, smul_add, smul_sub, smul_neg,
    smul_comm (t 0) r, smul_comm (t 1) r, smul_comm (t 2) r]

def cliffordSlotsLinear (t : Fin 3 → ℝ) : Slots V →ₗ[ℝ] Slots V where
  toFun := cliffordSlots t
  map_add' := cliffordSlots_add t
  map_smul' := cliffordSlots_smul t

@[simp] theorem coord_frameDual (b : Module.Basis (Fin 3) ℝ E)
    (ξ : E →L[ℝ] ℝ) (j : Fin 3) : coord b j (frameDual b ξ) = ξ (b j) := by
  simp [frameDual, coord_basis]

/-- The explicit 8-slot formula is derived from the original continuous
alternating wedge and contraction, rather than a replacement algebra. -/
theorem readout_clifford_encode (b : Module.Basis (Fin 3) ℝ E)
    (ξ : E →L[ℝ] ℝ) (a : Slots V) :
    readout b (clifford ξ (frameDual b ξ) (encode b a)) =
      cliffordSlots (fun j => ξ (b j)) a := by
  funext k
  fin_cases k <;>
    simp [readout, clifford, encode, cliffordSlots, zeroForm, wedge_apply,
      contract_apply, Fin.sum_univ_succ, coord_basis, Fin.removeNth, Fin.tail,
      Fin.succAbove, coord_frameDual] <;> module

theorem readout_clifford (b : Module.Basis (Fin 3) ℝ E)
    (ξ : E →L[ℝ] ℝ) (ω : Graded (E := E) (V := V)) :
    readout b (clifford ξ (frameDual b ξ) ω) =
      cliffordSlots (fun j => ξ (b j)) (readout b ω) := by
  have h := readout_clifford_encode b ξ (readout b ω)
  rw [encode_readout] at h
  exact h

theorem cliffordSlots_square (b : Module.Basis (Fin 3) ℝ E)
    (ξ : E →L[ℝ] ℝ) (a : Slots V) :
    cliffordSlots (fun j => ξ (b j)) (cliffordSlots (fun j => ξ (b j)) a) =
      -frameCovectorSquare b ξ • a := by
  have h := congrArg (readout b)
    (clifford_frame_square b ξ (encode b a))
  simpa only [readout_clifford, readout_smul, readout_encode] using h

end P046.BoundaryExteriorCoordinates
