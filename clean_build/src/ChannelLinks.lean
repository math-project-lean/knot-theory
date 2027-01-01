import OperatorLinks

/-! Inclusions and projections of the actual Hilbert direct sums. -/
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
namespace Link
variable (A : X →L[ℝ] Y) (B : Z →L[ℝ] W)

def left : Link A (block A B) := by
  refine mkExact
    ((WithLp.prodContinuousLinearEquiv 2 ℝ X Z).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ X Z))
    ((WithLp.prodContinuousLinearEquiv 2 ℝ Y W).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ Y W)) ?_
  intro x
  change WithLp.toLp 2 (A x,B 0) = WithLp.toLp 2 (A x,0)
  rw [map_zero]

def right : Link B (block A B) := by
  refine mkExact
    ((WithLp.prodContinuousLinearEquiv 2 ℝ X Z).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ X Z))
    ((WithLp.prodContinuousLinearEquiv 2 ℝ Y W).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ Y W)) ?_
  intro z
  change WithLp.toLp 2 (A 0,B z) = WithLp.toLp 2 (0,B z)
  rw [map_zero]

def first : Link (block A B) A :=
  mkExact
    ((ContinuousLinearMap.fst ℝ X Z).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ X Z).toContinuousLinearMap)
    ((ContinuousLinearMap.fst ℝ Y W).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ Y W).toContinuousLinearMap) (fun _ => rfl)

def lastMap : Link (block A B) B :=
  mkExact
    ((ContinuousLinearMap.snd ℝ X Z).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ X Z).toContinuousLinearMap)
    ((ContinuousLinearMap.snd ℝ Y W).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ Y W).toContinuousLinearMap) (fun _ => rfl)

theorem left_first (x : X) : (first A B).src ((left A B).src x) = x := rfl

theorem split_tgt (y : WithLp 2 (Y × W)) :
    (left A B).tgt ((first A B).tgt y) - y =
      (right A B).tgt (-(lastMap A B).tgt y) := by
  apply (WithLp.ext_iff 2).mpr
  change (y.ofLp.1,(0:W)) - y.ofLp = (0,-y.ofLp.2)
  exact Prod.ext (sub_self _) (zero_sub _)

end Link

namespace Piece
variable {ι κ : Type*} [AddCommGroup ι] [Module ℝ ι] [AddCommGroup κ] [Module ℝ κ]
  {I K : Bool → Type*}
  [∀ s, AddCommGroup (I s)] [∀ s, Module ℝ (I s)]
  [∀ s, AddCommGroup (K s)] [∀ s, Module ℝ (K s)]
  (A : Piece ι κ) (C : ∀ i, Piece (I i) (K i))

def includeMain : Link A.D (assemble A C).D :=
  Link.left A.D (block (C false).D (C true).D)

def projectMain : Link (assemble A C).D A.D :=
  Link.first A.D (block (C false).D (C true).D)

def includeTail : Link (block (C false).D (C true).D) (assemble A C).D :=
  Link.right A.D (block (C false).D (C true).D)

def includeSide : ∀ i, Link (C i).D (assemble A C).D
  | false => (Link.left (C false).D (C true).D).thenMap (includeTail A C)
  | true => (Link.right (C false).D (C true).D).thenMap (includeTail A C)

def projectSide : ∀ i, Link (assemble A C).D (C i).D
  | false => (Link.lastMap A.D (block (C false).D (C true).D)).thenMap
      (Link.first (C false).D (C true).D)
  | true => (Link.lastMap A.D (block (C false).D (C true).D)).thenMap
      (Link.lastMap (C false).D (C true).D)

theorem side_first (i : Bool) (x : (C i).X) :
    (projectSide A C i).src ((includeSide A C i).src x) = x := by cases i <;> rfl

theorem side_last (i : Bool) (y : (C i).Y) :
    (projectSide A C i).tgt ((includeSide A C i).tgt y) = y := by cases i <;> rfl

theorem main_read (a : ι) :
    (includeMain A C).src (A.src a) = (assemble A C).src (a,0) := by
  change WithLp.toLp 2 (A.src a,(0 : WithLp 2 ((C false).X × (C true).X))) =
    WithLp.toLp 2 (A.src a,WithLp.toLp 2 ((C false).src 0,(C true).src 0))
  rw [map_zero,map_zero]
  rfl

theorem side_read (i : Bool) (a : I i) :
    (includeSide A C i).src ((C i).src a) = (assemble A C).src (0,Pi.single i a) := by
  cases i
  · change WithLp.toLp 2 ((0 : A.X),WithLp.toLp 2 ((C false).src a,(0:(C true).X))) =
      WithLp.toLp 2 (A.src 0,WithLp.toLp 2 ((C false).src (Pi.single false a false),
        (C true).src (Pi.single false a true)))
    simp
  · change WithLp.toLp 2 ((0 : A.X),WithLp.toLp 2 ((0 : (C false).X),(C true).src a)) =
      WithLp.toLp 2 (A.src 0,WithLp.toLp 2 ((C false).src (Pi.single true a false),
        (C true).src (Pi.single true a true)))
    simp

#print axioms includeSide
#print axioms projectSide
#print axioms side_first
#print axioms side_last
#print axioms main_read
#print axioms side_read
end Piece
end Knot036.Excision
end
