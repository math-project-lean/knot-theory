import SC221030ActualAffineSimplexV2
import Mathlib.Analysis.Convex.Topology
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set
open scoped BigOperators Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
/-- Literal dimension zero of the original coefficient simplex. -/
theorem affine_simplex_zero : IF01.coordinateSimplex 0 = univ := by
 ext x
 simp [IF01.coordinateSimplex]

theorem affine_simplex_convex (m : ℕ) : Convex ℝ (IF01.coordinateSimplex m) := by
 intro x hx y hy a b ha hb hab
 constructor
 · intro i
   change 0 ≤ a*x i+b*y i
   exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
 · change (∑ i, (a*x i+b*y i)) ≤ 1
   rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
   nlinarith [mul_le_mul_of_nonneg_left hx.2 ha,mul_le_mul_of_nonneg_left hy.2 hb]

theorem affine_simplex_interior_nonempty (m : ℕ) :
 (interior (IF01.coordinateSimplex m)).Nonempty := by
 let b : IF01.Coordinates m := fun _ => 1/((m:ℝ)+1)
 let S : Set (IF01.Coordinates m) := {x | (∀ i, 0<x i) ∧ (∑ i,x i)<1}
 have hp : IsOpen {x : IF01.Coordinates m | ∀ i, 0<x i} := by
   simpa only [Set.ofPred_forall] using isOpen_iInter_of_finite (fun i : Fin m =>
     isOpen_lt (continuous_const : Continuous (fun _ : IF01.Coordinates m => (0:ℝ))) (continuous_apply i))
 have hsum : Continuous (fun x : IF01.Coordinates m => ∑ i,x i) :=
   continuous_finsetSum Finset.univ (fun i _ => continuous_apply i)
 have hS : IsOpen S := hp.inter (isOpen_lt hsum continuous_const)
 have hb : b ∈ S := by
   constructor
   · intro i
     dsimp [b]
     positivity
   · change (∑ _i : Fin m, 1/((m:ℝ)+1))<1
     simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
     rw [mul_one_div]
     exact (div_lt_one (by positivity : (0:ℝ)<(m:ℝ)+1)).mpr (by linarith)
 have hsub : S ⊆ IF01.coordinateSimplex m := fun _ h =>
   ⟨fun i => le_of_lt (h.1 i),le_of_lt h.2⟩
 refine ⟨b,interior_mono hsub ?_⟩
 rwa [hS.interior_eq]

theorem affine_simplex_closure_interior (m : ℕ) :
 closure (interior (IF01.coordinateSimplex m)) = IF01.coordinateSimplex m := by
 rw [(affine_simplex_convex m).closure_interior_eq_closure_of_nonempty_interior
   (affine_simplex_interior_nonempty m)]
 exact (IF01.coordinateSimplex_isCompact m).isClosed.closure_eq
#print axioms affine_simplex_zero
#print axioms affine_simplex_convex
#print axioms affine_simplex_interior_nonempty
#print axioms affine_simplex_closure_interior
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
