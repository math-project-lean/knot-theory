import EndBijection

/-! Continuous intertwiners modulo compact maps, with exact inclusions
and projections on the Hilbert sums used by the six pieces. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1030000
open ContinuousLinearMap Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace Knot036.Excision

variable {X Y Z W : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

set_option linter.unusedSectionVars false
variable {E F G H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

structure Link (A : X →L[ℝ] Y) (B : Z →L[ℝ] W) where
  src : X →L[ℝ] Z
  tgt : Y →L[ℝ] W
  compact : IsCompactOperator (B.comp src - tgt.comp A)

structure IsoLink (A : X →L[ℝ] Y) (B : Z →L[ℝ] W) where
  src : X ≃L[ℝ] Z
  tgt : Y ≃L[ℝ] W
  compact : IsCompactOperator (B.comp src.toContinuousLinearMap - tgt.toContinuousLinearMap.comp A)

variable {A : X →L[ℝ] Y} {B : Z →L[ℝ] W} {D : E →L[ℝ] F}

def Link.mkExact (p : X →L[ℝ] Z) (q : Y →L[ℝ] W) (h : ∀ x, B (p x) = q (A x)) :
    Link A B := by
  refine ⟨p,q,?_⟩
  rw [show B.comp p = q.comp A from ContinuousLinearMap.ext h,sub_self]
  exact isCompactOperator_zero

def Link.thenMap (m : Link A B) (n : Link B D) : Link A D := by
  refine ⟨n.src.comp m.src,n.tgt.comp m.tgt,?_⟩
  have he : D.comp (n.src.comp m.src) - (n.tgt.comp m.tgt).comp A =
      (D.comp n.src - n.tgt.comp B).comp m.src + n.tgt.comp (B.comp m.src - m.tgt.comp A) := by
    ext x
    simp only [comp_apply,sub_apply,add_apply,map_sub]
    abel
  rw [he]
  exact (n.compact.comp_clm m.src).add (m.compact.clm_comp n.tgt)

def IsoLink.link (U : IsoLink A B) : Link A B :=
  ⟨U.src.toContinuousLinearMap,U.tgt.toContinuousLinearMap,U.compact⟩

def IsoLink.symm (U : IsoLink A B) : IsoLink B A := by
  refine ⟨U.src.symm,U.tgt.symm,?_⟩
  let L := B.comp U.src.toContinuousLinearMap - U.tgt.toContinuousLinearMap.comp A
  have he : A.comp U.src.symm.toContinuousLinearMap - U.tgt.symm.toContinuousLinearMap.comp B =
      -(U.tgt.symm.toContinuousLinearMap.comp (L.comp U.src.symm.toContinuousLinearMap)) := by
    ext x
    change A (U.src.symm x) - U.tgt.symm (B x) =
      -U.tgt.symm (B (U.src (U.src.symm x)) - U.tgt (A (U.src.symm x)))
    rw [U.src.apply_symm_apply,map_sub,U.tgt.symm_apply_apply,neg_sub]
  rw [he]
  exact ((U.compact.comp_clm U.src.symm.toContinuousLinearMap).clm_comp
    U.tgt.symm.toContinuousLinearMap).neg

theorem IsoLink.result (U : IsoLink A B) (ha : A.IsFredholm) :
    B.IsFredholm ∧ B.index = A.index :=
  index_excision_equiv A B ha U.src U.tgt U.compact

theorem Link.split_end (p : Link A B) (q : Link B A) (ha : A.IsFredholm)
    {U : ℕ → Z ≃L[ℝ] Z} {V : ℕ → W ≃L[ℝ] W}
    {M N : ℝ} (hu : Escape U M) (hv : Escape V N)
    (h : ∀ n x, B (U n x) = V n (B x))
    (hs : weak_limit_id U (p.src.comp q.src)) (ht : weak_limit_id V (p.tgt.comp q.tgt)) :
    Function.Bijective B ∧ B.index = 0 := by
  have hc : IsCompactOperator (q.tgt.comp B - A.comp q.src) := by
    rw [← neg_sub]
    exact q.compact.neg
  exact end_bijective A B p.src p.tgt q.src q.tgt ha p.compact hc U V hu hv h hs ht

#print axioms Link.mkExact
#print axioms Link.thenMap
#print axioms IsoLink.symm
#print axioms IsoLink.result
#print axioms Link.split_end
end Knot036.Excision
end
