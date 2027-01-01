import CorePiece

noncomputable section

open scoped ENNReal BigOperators

set_option autoImplicit false

namespace Knot036.Excision.Piece

universe u v w u' v' w' u₁

variable {ι κ : Type*} [AddCommGroup ι] [Module ℝ ι] [AddCommGroup κ] [Module ℝ κ]

structure Restriction (A : Piece.{u,v,w} ι κ) where
  Z : Type u₁
  [nz : NormedAddCommGroup Z]
  [iz : InnerProductSpace ℝ Z]
  [cz : CompleteSpace Z]
  map : A.X →L[ℝ] Z
  compact : IsCompactOperator map
  contract : ∀ x, ‖map x‖ ≤ ‖A.J x‖

attribute [instance] Restriction.nz Restriction.iz Restriction.cz

variable {I K : Bool → Type*} [∀ s, AddCommGroup (I s)] [∀ s, Module ℝ (I s)]
  [∀ s, AddCommGroup (K s)] [∀ s, Module ℝ (K s)]
  (A : Piece.{u,v,w} ι κ) (B : ∀ s, Piece.{u',v',w'} (I s) (K s))

def combine (f : Restriction A) (g : ∀ s, Restriction (B s)) : Restriction (assemble A B) where
  Z := Triple f.Z (fun s => (g s).Z)
  map := block f.map (block (g false).map (g true).map)
  compact := block_compact _ _ f.compact
    (block_compact _ _ (g false).compact (g true).compact)
  contract x := block_mono _ _ _ _ x (f.contract _)
    (block_mono _ _ _ _ _ ((g false).contract _) ((g true).contract _))

private theorem triple_value_norm_sq {P : Type*} {Q : Bool → Type*}
    [NormedAddCommGroup P] [∀ s, NormedAddCommGroup (Q s)] (x : P) (y : ∀ s, Q s) :
    ‖WithLp.toLp 2 (x, WithLp.toLp 2 (y false, y true))‖ ^ 2 =
      ‖x‖ ^ 2 + ∑ s, ‖y s‖ ^ 2 := by
  let inner := WithLp.toLp 2 (y false, y true)
  calc
    _ = ‖x‖ ^ 2 + ‖inner‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _
    _ = ‖x‖ ^ 2 + (‖y false‖ ^ 2 + ‖y true‖ ^ 2) :=
      congrArg (fun r : ℝ => ‖x‖ ^ 2 + r) (WithLp.prod_norm_sq_eq_of_L2 inner)
    _ = _ := by rw [Fintype.sum_bool, add_comm (‖y false‖ ^ 2) (‖y true‖ ^ 2)]

theorem combine_norm_sq (f : Restriction A) (g : ∀ s, Restriction (B s))
    (a : ι × (∀ s, I s)) :
    ‖(combine A B f g).map ((assemble A B).src a)‖ ^ 2 =
      ‖f.map (A.src a.1)‖ ^ 2 + ∑ s, ‖(g s).map ((B s).src (a.2 s))‖ ^ 2 := by
  exact triple_value_norm_sq (f.map (A.src a.1))
    (fun s => (g s).map ((B s).src (a.2 s)))

theorem value_norm_sq (a : ι × (∀ s, I s)) :
    ‖(assemble A B).J ((assemble A B).src a)‖ ^ 2 =
      ‖A.J (A.src a.1)‖ ^ 2 + ∑ s, ‖(B s).J ((B s).src (a.2 s))‖ ^ 2 := by
  exact triple_value_norm_sq (A.J (A.src a.1))
    (fun s => (B s).J ((B s).src (a.2 s)))

#print axioms Restriction
#print axioms combine
#print axioms combine_norm_sq
#print axioms value_norm_sq

end Knot036.Excision.Piece

end
