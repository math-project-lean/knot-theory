import PD081057OrdinaryTargetJoint
import PD081057FourCellSumMap

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set CategoryTheory CategoryTheory.Limits

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024

abbrev exactOrdinaryLeftInclusion (Y : TopCat.{0}) (U V : Set Y) :
    awQChains (subsetPair Y (U ∩ V)).left ⟶ awQChains (subsetPair Y U).left :=
  qPush (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left : U ∩ V ⊆ U)))

abbrev exactOrdinaryRightInclusion (Y : TopCat.{0}) (U V : Set Y) :
    awQChains (subsetPair Y (U ∩ V)).left ⟶ awQChains (subsetPair Y V).left :=
  qPush (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right : U ∩ V ⊆ V)))

abbrev exactOrdinaryMiddleLeft (Y : TopCat.{0}) (U V : Set Y) :
    awQChains (subsetPair Y U).left ⟶ (actualOrdinarySmallRow Y U V).X₂ := biprod.inl

abbrev exactOrdinaryMiddleRight (Y : TopCat.{0}) (U V : Set Y) :
    awQChains (subsetPair Y V).left ⟶ (actualOrdinarySmallRow Y U V).X₂ := biprod.inr

/-- Literal middle lift for the original (+,-)/(+,+) DG08 signed row. -/
def actualOrdinarySignedMiddleChain (Y : TopCat.{0}) (U V : Set Y) (n : ℕ)
    (u : (awQChains (subsetPair Y U).left).X n)
    (v : (awQChains (subsetPair Y V).left).X n) :
    (actualOrdinarySmallRow Y U V).X₂.X n :=
  ((exactOrdinaryMiddleLeft Y U V).f n).hom u -
    ((exactOrdinaryMiddleRight Y U V).f n).hom v

/-- Exact representative equation in the degree of the original DG08 short
complex. Its two premises are the literal two local signed four-cell
equalities; b here already carries the original unit sign. -/
theorem actual_ordinary_signed_middle_boundary
    (Y : TopCat.{0}) (U V : Set Y) (q : ℕ)
    (u : (awQChains (subsetPair Y U).left).X (q+1))
    (v : (awQChains (subsetPair Y V).left).X (q+1))
    (b : (awQChains (subsetPair Y (U ∩ V)).left).X q)
    (hU : ((awQChains (subsetPair Y U).left).d (q+1) q).hom u =
      ((exactOrdinaryLeftInclusion Y U V).f q).hom b)
    (hV : ((awQChains (subsetPair Y V).left).d (q+1) q).hom v =
      ((exactOrdinaryRightInclusion Y U V).f q).hom b) :
    ((actualOrdinarySmallRow Y U V).f.f q).hom b =
      ((actualOrdinarySmallRow Y U V).X₂.d (q+1) q).hom
        (actualOrdinarySignedMiddleChain Y U V (q+1) u v) := by
  let jU := exactOrdinaryLeftInclusion Y U V
  let jV := exactOrdinaryRightInclusion Y U V
  let iU := exactOrdinaryMiddleLeft Y U V
  let iV := exactOrdinaryMiddleRight Y U V
  let S := actualOrdinarySmallRow Y U V
  have hshape : S.f =
      (show S.X₁ ⟶ S.X₂ from jU ≫ iU) - (show S.X₁ ⟶ S.X₂ from jV ≫ iV) := by
    let A := awQChains (subsetPair Y (U ∩ V)).left
    let B := awQChains (subsetPair Y U).left
    let D := awQChains (subsetPair Y V).left
    change (biprod.lift jU (-jV) : A ⟶ B ⊞ D) =
      (show A ⟶ B ⊞ D from jU ≫ (biprod.inl : B ⟶ B ⊞ D)) -
      (show A ⟶ B ⊞ D from jV ≫ (biprod.inr : D ⟶ B ⊞ D))
    rw [biprod.lift_eq, Preadditive.neg_comp, sub_eq_add_neg]
  have hF := ConcreteCategory.congr_hom (congrArg (fun f => f.f q) hshape) b
  change (S.f.f q).hom b =
    (iU.f q).hom ((jU.f q).hom b) - (iV.f q).hom ((jV.f q).hom b) at hF
  have h₁ := ConcreteCategory.congr_hom (iU.comm (q+1) q) u
  have h₂ := ConcreteCategory.congr_hom (iV.comm (q+1) q) v
  change (S.X₂.d (q+1) q).hom ((iU.f (q+1)).hom u) =
    (iU.f q).hom (((awQChains (subsetPair Y U).left).d (q+1) q).hom u) at h₁
  change (S.X₂.d (q+1) q).hom ((iV.f (q+1)).hom v) =
    (iV.f q).hom (((awQChains (subsetPair Y V).left).d (q+1) q).hom v) at h₂
  change ((awQChains (subsetPair Y U).left).d (q+1) q).hom u = (jU.f q).hom b at hU
  change ((awQChains (subsetPair Y V).left).d (q+1) q).hom v = (jV.f q).hom b at hV
  change (S.f.f q).hom b = (S.X₂.d (q+1) q).hom
    ((iU.f (q+1)).hom u - (iV.f (q+1)).hom v)
  calc
    (S.f.f q).hom b = (iU.f q).hom ((jU.f q).hom b) -
      (iV.f q).hom ((jV.f q).hom b) := hF
    _ = (S.X₂.d (q+1) q).hom ((iU.f (q+1)).hom u - (iV.f (q+1)).hom v) := by
      rw [map_sub, h₁, h₂, hU, hV]

#print axioms actual_ordinary_signed_middle_boundary

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
