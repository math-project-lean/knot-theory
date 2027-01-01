import TE06OriginalShuffleRelativeCycle

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW TE04.NormalizedProduct
open KnotHolonomy.Topology.SingularLoopClass

theorem originalShuffle22_puncture_relativeCongruent_left (X Y : TopCat.{0}) (x : X) (y : Y)
    (a a' : (chainComplexQ X).X 2) (b : (chainComplexQ Y).X 2)
    (ha : originalPunctureRelativeCongruent X x 2 a a')
    (hb : originalPunctureRelativeCycle Y y 1 b) :
    originalPunctureRelativeCongruent (actualProduct X Y) (x,y) 4
      (original22ShuffleCycleChain X Y a b) (original22ShuffleCycleChain X Y a' b) := by
  rcases ha with ⟨u,hu⟩
  let I := originalPunctureSupports (actualProduct X Y) (x,y) 4
  let L := originalShufflePure X Y 4 2 2 rfl ((chainComplexQ X).d 3 2 u) b
  let R := originalShufflePure X Y 4 3 1 rfl u ((chainComplexQ Y).d 2 1 b)
  let t := originalShufflePure X Y 5 3 2 rfl u b
  let e : ℤ := (-1)^3
  have hd : (chainComplexQ (actualProduct X Y)).d 5 4 t = L + e • R :=
    originalShufflePure_boundary X Y 2 1 u b
  have hp : originalShufflePure X Y 4 2 2 rfl (a-a'-(chainComplexQ X).d 3 2 u) b ∈ I :=
    originalShufflePure_left_puncture X Y x y 4 2 2 rfl _ b hu
  have hR : R ∈ I := originalShufflePure_right_puncture X Y x y 4 3 1 rfl u _ hb
  rw [originalShufflePure_sub_left, originalShufflePure_sub_left] at hp
  refine ⟨t,?_⟩
  change originalShufflePure X Y 4 2 2 rfl a b - originalShufflePure X Y 4 2 2 rfl a' b -
    (chainComplexQ (actualProduct X Y)).d 5 4 t ∈ I
  rw [hd, ← sub_sub]
  have hs : e • R ∈ I := by
    rw [show e = (-1 : ℤ) by norm_num [e], neg_one_zsmul]
    exact I.neg_mem hR
  exact I.sub_mem hp hs

theorem originalShuffle22_puncture_relativeCongruent_right (X Y : TopCat.{0}) (x : X) (y : Y)
    (a : (chainComplexQ X).X 2) (b b' : (chainComplexQ Y).X 2)
    (ha : originalPunctureRelativeCycle X x 1 a)
    (hb : originalPunctureRelativeCongruent Y y 2 b b') :
    originalPunctureRelativeCongruent (actualProduct X Y) (x,y) 4
      (original22ShuffleCycleChain X Y a b) (original22ShuffleCycleChain X Y a b') := by
  rcases hb with ⟨v,hv⟩
  let I := originalPunctureSupports (actualProduct X Y) (x,y) 4
  let L := originalShufflePure X Y 4 1 3 rfl ((chainComplexQ X).d 2 1 a) v
  let R := originalShufflePure X Y 4 2 2 rfl a ((chainComplexQ Y).d 3 2 v)
  let t := originalShufflePure X Y 5 2 3 rfl a v
  have hd : (chainComplexQ (actualProduct X Y)).d 5 4 t = R + L := by
    have h : (chainComplexQ (actualProduct X Y)).d 5 4 t = L + ((-1 : ℤ)^2) • R :=
      originalShufflePure_boundary X Y 1 2 a v
    exact (h.trans (congrArg (fun u => L + u)
      (show ((-1 : ℤ)^2) • R = R by norm_num))).trans (add_comm L R)
  have hp : originalShufflePure X Y 4 2 2 rfl a (b-b'-(chainComplexQ Y).d 3 2 v) ∈ I :=
    originalShufflePure_right_puncture X Y x y 4 2 2 rfl a _ hv
  have hL : L ∈ I := originalShufflePure_left_puncture X Y x y 4 1 3 rfl _ v ha
  rw [originalShufflePure_sub_right, originalShufflePure_sub_right] at hp
  refine ⟨t,?_⟩
  change originalShufflePure X Y 4 2 2 rfl a b - originalShufflePure X Y 4 2 2 rfl a b' -
    (chainComplexQ (actualProduct X Y)).d 5 4 t ∈ I
  rw [hd, ← sub_sub]
  exact I.sub_mem hp hL

theorem originalPunctureRelativeCongruent_trans (X : TopCat.{0}) (x : X) (r : ℕ)
    (a b c : (chainComplexQ X).X r) (h : originalPunctureRelativeCongruent X x r a b)
    (k : originalPunctureRelativeCongruent X x r b c) :
    originalPunctureRelativeCongruent X x r a c := by
  rcases h with ⟨u,hu⟩
  rcases k with ⟨v,hv⟩
  let D := ((chainComplexQ X).d (r+1) r).hom
  refine ⟨u+v, ?_⟩
  change a-c-D (u+v) ∈ originalPunctureSupports X x r
  rw [map_add]
  have he : a-c-(D u+D v) = (a-b-D u)+(b-c-D v) := by abel
  rw [he]
  exact (originalPunctureSupports X x r).add_mem hu hv

theorem originalShuffle22_puncture_relativeCongruent (X Y : TopCat.{0}) (x : X) (y : Y)
    (a a' : (chainComplexQ X).X 2) (b b' : (chainComplexQ Y).X 2)
    (ha : originalPunctureRelativeCongruent X x 2 a a')
    (hb : originalPunctureRelativeCongruent Y y 2 b b')
    (ha' : originalPunctureRelativeCycle X x 1 a') (hb' : originalPunctureRelativeCycle Y y 1 b) :
    originalPunctureRelativeCongruent (actualProduct X Y) (x,y) 4
      (original22ShuffleCycleChain X Y a b) (original22ShuffleCycleChain X Y a' b') :=
  originalPunctureRelativeCongruent_trans (actualProduct X Y) (x,y) 4 _ _ _
    (originalShuffle22_puncture_relativeCongruent_left X Y x y a a' b ha hb')
    (originalShuffle22_puncture_relativeCongruent_right X Y x y a' b b' ha' hb)

#print axioms originalShuffle22_puncture_relativeCongruent_left
#print axioms originalShuffle22_puncture_relativeCongruent_right
#print axioms originalShuffle22_puncture_relativeCongruent

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
