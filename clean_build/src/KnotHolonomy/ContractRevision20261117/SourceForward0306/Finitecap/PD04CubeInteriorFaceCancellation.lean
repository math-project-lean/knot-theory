import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04SignedCubeAffineFaces
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Set Function DifferentialGeometry.Topology Convexity
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped BigOperators Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
variable {n : ℕ}
def leftStep (i : Fin (n+1)) (ip : 0 < i.val) (il : i.val < n) : Fin n := ⟨i.val-1,by omega⟩
variable (i : Fin (n+1)) (ip : 0 < i.val) (il : i.val < n)
def rightStep : Fin n := ⟨i.val,il⟩
def faceSwap : Equiv.Perm (Fin n) := Equiv.swap (leftStep i ip il) (rightStep i il)
theorem distinct_steps : leftStep i ip il ≠ rightStep i il := by
  intro h; have hh := congrArg Fin.val h; change i.val-1 = i.val at hh; omega
theorem swap_cut_order (a : Fin n) (j : Fin (n+1)) (hj : j ≠ i) :
    (faceSwap i ip il a).val < j.val ↔ a.val < j.val := by
  have ji : j.val ≠ i.val := fun h => hj (Fin.ext h)
  by_cases h : a = leftStep i ip il
  · subst a; rw [faceSwap,Equiv.swap_apply_left]; change i.val < j.val ↔ i.val-1 < j.val; omega
  by_cases g : a = rightStep i il
  · subst a; rw [faceSwap,Equiv.swap_apply_right]; change i.val-1 < j.val ↔ i.val < j.val; omega
  rw [faceSwap,Equiv.swap_apply_of_ne_of_ne h g]
theorem cubeVertex_swap_off (π : Equiv.Perm (Fin n)) (j : Fin (n+1)) (hj : j ≠ i) :
    cubeVertex n (π * faceSwap i ip il) j = cubeVertex n π j := by
  ext a
  change (if ((faceSwap i ip il).symm (π.symm a)).val < j.val then (1:ℝ) else -1) = _
  have h : (faceSwap i ip il).symm = faceSwap i ip il := Equiv.symm_swap _ _
  rw [h]
  change (if _ then (1:ℝ) else -1) = (if (π.symm a).val < j.val then 1 else -1)
  by_cases hlt : (π.symm a).val < j.val
  · simp [hlt,(swap_cut_order i ip il _ j hj).2 hlt]
  · simp [hlt,mt (swap_cut_order i ip il _ j hj).1 hlt]
theorem cube_face_swapped {d : ℕ} (i : Fin (d+2)) (ip : 0 < i.val) (il : i.val < d+1) (π : Equiv.Perm (Fin (d+1))) :
    ((TopCat.toSSet.obj (TopCat.of (V (d+1)))).δ i) (simplexOfVertices (cubeVertex _ (π * faceSwap i ip il))) =
    ((TopCat.toSSet.obj (TopCat.of (V (d+1)))).δ i) (simplexOfVertices (cubeVertex _ π)) := by
  rw [simplexOfVertices_face,simplexOfVertices_face]
  apply congrArg simplexOfVertices
  funext j
  exact cubeVertex_swap_off i ip il π (i.succAbove j) (Fin.succAbove_ne _ _)
theorem cube_sign_swapped (π : Equiv.Perm (Fin n)) :
    (Equiv.Perm.sign (π * faceSwap i ip il) : ℤˣ) = -Equiv.Perm.sign π := by
  simp [faceSwap,Equiv.Perm.sign_swap (distinct_steps i ip il)]
#print axioms cube_face_swapped
#print axioms cube_sign_swapped
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
