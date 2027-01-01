import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07GlobalNativeCover
import Mathlib.Analysis.Convex.Star
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC11
open GC03
def fourPair : (Coord 4 × Coord 4) ≃ₗ[ℝ] Coord 8 where
  toFun p := Fin.append p.1 p.2
  invFun u := (fun i => u (Fin.castAdd 4 i),fun i => u (Fin.natAdd 4 i))
  left_inv p := by ext i <;> fin_cases i <;> rfl
  right_inv u := by ext i; fin_cases i <;> rfl
  map_add' u v := by ext i; fin_cases i <;> rfl
  map_smul' c v := by ext i; fin_cases i <;> rfl
def eightCoordinates : (Coord 4 × Coord 4) ≃L[ℝ] Coord 8 := fourPair.toContinuousLinearEquiv

theorem rectangle_iInter {J X Y : Type*} (S : J → Set X) (T : J → Set Y) (A : Set J) :
    (⋂ j ∈ A,S j ×ˢ T j) = (⋂ j ∈ A,S j) ×ˢ (⋂ j ∈ A,T j) := by
  ext x
  exact ⟨fun h => ⟨mem_iInter₂.mpr (fun j hj => (mem_iInter₂.mp h j hj).1),
    mem_iInter₂.mpr (fun j hj => (mem_iInter₂.mp h j hj).2)⟩,
    fun h => mem_iInter₂.mpr (fun j hj => ⟨mem_iInter₂.mp h.1 j hj,mem_iInter₂.mp h.2 j hj⟩)⟩
theorem eight_star_product {S T : Set (Coord 4)} {p q : Coord 4} (hS : StarConvex ℝ p S) (hT : StarConvex ℝ q T) :
    StarConvex ℝ (eightCoordinates (p,q)) (eightCoordinates '' (S ×ˢ T)) := by
  intro y hy a b ha hb hab
  obtain ⟨z,hz,rfl⟩ := hy
  refine ⟨a • (p,q) + b • z,⟨hS hz.1 ha hb hab,hT hz.2 ha hb hab⟩,?_⟩
  rw [map_add,map_smul,map_smul]
theorem eight_shared_intersection {J : Type*} (S T : J → Set (Coord 4)) (A : Set J) {p q : Coord 4}
    (hS : StarConvex ℝ p (⋂ j ∈ A,S j)) (hT : StarConvex ℝ q (⋂ j ∈ A,T j)) :
    StarConvex ℝ (eightCoordinates (p,q)) (eightCoordinates '' (⋂ j ∈ A,S j ×ˢ T j)) := by
  rw [rectangle_iInter]; exact eight_star_product hS hT
#print axioms eight_shared_intersection
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC11
