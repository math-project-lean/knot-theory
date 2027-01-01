import TE03PureShuffleBoundaryPartition

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped Simplicial BigOperators TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass

/-- The ordinary differential of the original signed shuffle on
an actual unit pair is the sum of exactly its two surviving classes. -/
theorem actualShuffleBidegree_boundary_original_units_XY (X Y : TopCat.{0})
    {p q k : ℕ} (e : p+q=k+1)
    (a : originalSimplex X p) (b : originalSimplex Y q) :
    (chainComplexQ (actualProduct X Y)).d (k+1) k
        ((eqToHom (congrArg (chainComplexQ (actualProduct X Y)).X e))
          (actualShuffleBidegree X Y p q (originalUnit X a ⊗ₜ[ℚ] originalUnit Y b))) =
      (∑ x : ShuffleXBoundaryLabel e, shuffleRawBoundaryTerm X Y e a b x.val) +
      (∑ y : ShuffleYBoundaryLabel e, shuffleRawBoundaryTerm X Y e a b y.val) := by
  refine (actualShuffleBidegree_boundary_original_units X Y e a b).trans ?_
  simpa only [Finset.smul_sum, shuffleRawBoundaryTerm] using
    (shuffleRawBoundary_partition_sum_no_unlike X Y e a b)

theorem shuffleRawXLabel_zero_left {q k : ℕ} (e : 0+q=k+1)
    (u : ShuffleXBoundaryLabel e) : False := by
  have hs : u.val.1.val = ∅ := Finset.card_eq_zero.mp u.val.1.property
  have hmem := u.property.1
  change shuffleRawBoundaryBefore e u.val.2 ∈ u.val.1.val at hmem
  exact Finset.notMem_empty _ (hs ▸ hmem)

theorem shuffleRawYLabel_zero_right {p k : ℕ} (e : p+0=k+1)
    (u : ShuffleYBoundaryLabel e) : False := by
  have hs : shuffleYPositions (p := p) (q := 0) u.val.1 = ∅ :=
    Finset.card_eq_zero.mp (shuffleYPositions_card (p := p) (q := 0) u.val.1)
  have hmem : shuffleRawBoundaryBefore e u.val.2 ∈
      shuffleYPositions (p := p) (q := 0) u.val.1 :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, u.property.1⟩
  exact Finset.notMem_empty _ (hs ▸ hmem)

theorem shuffleRawXBoundarySum_zero_left (X Y : TopCat.{0}) {q k : ℕ}
    (e : 0+q=k+1) (a : originalSimplex X 0) (b : originalSimplex Y q) :
    (∑ x : ShuffleXBoundaryLabel e, shuffleRawBoundaryTerm X Y e a b x.val) = 0 :=
  Finset.sum_eq_zero (fun x _ => (shuffleRawXLabel_zero_left e x).elim)

theorem shuffleRawYBoundarySum_zero_right (X Y : TopCat.{0}) {p k : ℕ}
    (e : p+0=k+1) (a : originalSimplex X p) (b : originalSimplex Y 0) :
    (∑ y : ShuffleYBoundaryLabel e, shuffleRawBoundaryTerm X Y e a b y.val) = 0 :=
  Finset.sum_eq_zero (fun y _ => (shuffleRawYLabel_zero_right e y).elim)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
