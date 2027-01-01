import I07OriginalAdjointIsotropy

/-! Actual adjoint data on the original one-chart uniformizer. Its colour
space, commutator and cyclic action are the original AdjointModel data. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalLocalAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open I07OriginalLocalAtlas I07OriginalAdjointAlgebra
open I07OriginalAdjointOrientation I07OriginalAdjointIsotropy

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (s : Completion.Surface disk)

def adjoint : NativeAdjointData (atlas S s) (fun _ => AdjointModel) where
  finiteDimensional _ := inferInstance
  dimension _ := colour_finrank
  bracket _ := actualBracketCLM
  bracket_skew _ := actualModelBracket_antisymm
  bracket_jacobi _ := actualModelBracket_jacobi
  deck _ a := (originalFiniteIsometry S.bundle (S.atlas.charts s) a).toContinuousLinearEquiv
  deck_zero _ v := by
    change originalFiniteIsometry S.bundle (S.atlas.charts s) 0 v = v
    rw [originalFiniteIsometry_zero]
    rfl
  deck_add _ := originalFiniteIsometry_add S.bundle (S.atlas.charts s)
  deck_inner _ := originalFiniteIsometry_metric S.bundle (S.atlas.charts s)
  deck_bracket _ := originalFiniteIsometry_bracket S.bundle (S.atlas.charts s)
  orientationForm _ := orientation
  orientation_nonzero _ := orientation_nonzero
  deck_orientation _ := originalFiniteIsometry_orientation S.bundle (S.atlas.charts s)
  transition a _ := (originalFiniteIsometry S.bundle (S.atlas.charts s) a).toContinuousLinearEquiv
  transition_smooth _ := contDiffOn_const
  transition_inner a _ _ := originalFiniteIsometry_metric S.bundle (S.atlas.charts s) a
  transition_bracket a _ _ := originalFiniteIsometry_bracket S.bundle (S.atlas.charts s) a

theorem adjoint_bracket (i : (atlas S s).Chart) (a b : AdjointModel) :
    (adjoint S s).bracket i a b = actualModelBracket a b := rfl

theorem adjoint_bracket_toEnd (i : (atlas S s).Chart) (a b : AdjointModel) :
    AdjointFiber.toEnd SU2Model ((adjoint S s).bracket i a b) =
      (AdjointFiber.toEnd SU2Model a).comp (AdjointFiber.toEnd SU2Model b) -
      (AdjointFiber.toEnd SU2Model b).comp (AdjointFiber.toEnd SU2Model a) := rfl

theorem adjoint_deck (i : (atlas S s).Chart) (a : ZMod nu) (v : AdjointModel) :
    (adjoint S s).deck i a v = (S.atlas.charts s).isotropy (a.val : ℤ) v := by
  change originalFiniteIsometry S.bundle (S.atlas.charts s) a v = _
  rw [originalFiniteIsometry_val]

theorem adjoint_transition (a : (atlas S s).Arrow) (z : (atlas S s).Model)
    (v : AdjointModel) :
    (adjoint S s).transition a z v = (S.atlas.charts s).isotropy (a.val : ℤ) v := by
  change originalFiniteIsometry S.bundle (S.atlas.charts s) a v = _
  rw [originalFiniteIsometry_val]

theorem adjoint_physical_deck_fibres (i : (atlas S s).Chart) (a : ZMod nu)
    (z w : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hw : w.val = (atlas S s).deck i a z.val)
    (hbase : coverPoint nu (S.atlas.charts s).chart w =
      coverPoint nu (S.atlas.charts s).chart z)
    (T : Fiber S.bundle (coverPoint nu (S.atlas.charts s).chart z)) :
    (S.atlas.charts s).fiberIsometry w (hbase.symm ▸ T) =
      (adjoint S s).deck i a ((S.atlas.charts s).fiberIsometry z T) := by
  rw [adjoint_deck]
  exact (S.atlas.charts s).deck_fibers (a.val : ℤ) z w hw hbase T

theorem adjoint_orientation (i : (atlas S s).Chart) (v : Fin 3 → AdjointModel) :
    2 * (adjoint S s).orientationForm i v =
      inner ℝ (actualModelBracket (v 0) (v 1)) (v 2) := orientation_bracket v

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalLocalAdjoint

open KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalLocalAdjoint
#print axioms adjoint
#print axioms adjoint_deck
