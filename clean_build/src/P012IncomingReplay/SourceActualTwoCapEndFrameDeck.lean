import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapEndFrameSmooth
import KnotHolonomy.ContractRevision20261020.NativeOrbifoldDeckDifferential

/-! The actual end-to-original frame obeys the original chart's fibre
deck identity.  This is a consequence of C.deck_fibers at the SAME
physical point, not of equality of isotropy characters. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261110.SourceActualTwoCapEndFrameDeck
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeOrbifoldDeckDifferential
open SourceActualTwoCapEndFrame SourceActualTwoCapEndFrameSmooth

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

theorem actualEndAdjointFrame_symm_transport (side : Bool)
    {p q : ASDGeometry.Complement G}
    (hp : p.val ∈ actualEndOpen G side) (hq : q.val ∈ actualEndOpen G side)
    (he : p = q) (A : AdjointModel) :
    he ▸ (actualEndAdjointFrame E side p hp).symm A =
      (actualEndAdjointFrame E side q hq).symm A := by
  subst q
  rfl

theorem actualEndAdjointFrame_transport (side : Bool)
    {p q : ASDGeometry.Complement G}
    (hp : p.val ∈ actualEndOpen G side) (hq : q.val ∈ actualEndOpen G side)
    (he : p = q) (A : Fiber E p) :
    actualEndAdjointFrame E side q hq (he ▸ A) =
      actualEndAdjointFrame E side p hp A := by
  subst q
  rfl

variable {nu : ℕ} {omega : ℝ} (C : OrbifoldChart E nu omega)

theorem actualEndToOriginalModelField_deck (side : Bool) (k : ℤ)
    (z : ActualOriginalOffAxis E C)
    (hz : (coverPoint nu C.chart z).val ∈ actualEndOpen G side) (A : AdjointModel) :
    actualEndToOriginalModelField E C side (deckCoordinates nu k z.val) A =
      C.isotropy k (actualEndToOriginalModelField E C side z.val A) := by
  let w := actualDeckOffAxis E C k z
  have hbase : coverPoint nu C.chart w = coverPoint nu C.chart z :=
    actualDeckOffAxis_base E C k z
  have hw : (coverPoint nu C.chart w).val ∈ actualEndOpen G side := by
    rw [hbase]
    exact hz
  let v := (actualEndAdjointFrame E side (coverPoint nu C.chart z) hz).symm A
  have hcast : (hbase.symm ▸ v) =
      (actualEndAdjointFrame E side (coverPoint nu C.chart w) hw).symm A :=
    actualEndAdjointFrame_symm_transport E side hz hw hbase.symm A
  have hdeck := C.deck_fibers k z w rfl hbase v
  rw [hcast] at hdeck
  have hzread : actualEndToOriginalModelField E C side z.val A = C.fiberIsometry z v := by
    have hv : actualEndAdjointFrame E side (coverPoint nu C.chart z) hz v = A :=
      (actualEndAdjointFrame E side (coverPoint nu C.chart z) hz).apply_symm_apply A
    rw [← hv]
    exact actualEndToOriginalModelField_physical E C side z hz v
  have hwread : actualEndToOriginalModelField E C side w.val A =
      C.fiberIsometry w ((actualEndAdjointFrame E side (coverPoint nu C.chart w) hw).symm A) := by
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      actualEndToOriginalModelField_physical E C side w hw
        ((actualEndAdjointFrame E side (coverPoint nu C.chart w) hw).symm A)
  exact hwread.trans (hdeck.trans (congrArg (C.isotropy k) hzread.symm))

theorem actualOriginalToEndModelField_deck (side : Bool) (k : ℤ)
    (z : ActualOriginalOffAxis E C)
    (hz : (coverPoint nu C.chart z).val ∈ actualEndOpen G side) (A : AdjointModel) :
    actualOriginalToEndModelField E C side (deckCoordinates nu k z.val) (C.isotropy k A) =
      actualOriginalToEndModelField E C side z.val A := by
  let w := actualDeckOffAxis E C k z
  have hw : (coverPoint nu C.chart w).val ∈ actualEndOpen G side := by
    rw [actualDeckOffAxis_base E C k z]
    exact hz
  have hd := actualEndToOriginalModelField_deck E C side k z hz
    (actualOriginalToEndModelField E C side z.val A)
  rw [actualEndToOriginalModelField_left_inverse E C side z hz] at hd
  have hwval : w.val = deckCoordinates nu k z.val := rfl
  rw [← hwval] at hd ⊢
  have h := congrArg (actualOriginalToEndModelField E C side w.val) hd
  rw [actualEndToOriginalModelField_right_inverse E C side w hw] at h
  exact h.symm

#print axioms actualEndToOriginalModelField_deck
#print axioms actualOriginalToEndModelField_deck
end KnotHolonomy.ContractRevision20261110.SourceActualTwoCapEndFrameDeck
