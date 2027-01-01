import ChannelLinks
import EscapeCore
import LinkRotation

/-! Extract one complete end using only the original Fredholm input.
The first escape test moves a source vector into the retained summand.
The second tests the projected image of the auxiliary targets and never
invokes a formula for an inverse target on compact cores. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1540000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
open ContinuousLinearMap Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace Knot036.Excision
open Piece

variable {ι κ ι' κ' : Type*}
  [AddCommGroup ι] [Module ℝ ι] [AddCommGroup κ] [Module ℝ κ]
  [AddCommGroup ι'] [Module ℝ ι'] [AddCommGroup κ'] [Module ℝ κ']

variable {I K I' K' : Bool → Type*}
  [∀ s, AddCommGroup (I s)] [∀ s, Module ℝ (I s)]
  [∀ s, AddCommGroup (K s)] [∀ s, Module ℝ (K s)]
  [∀ s, AddCommGroup (I' s)] [∀ s, Module ℝ (I' s)]
  [∀ s, AddCommGroup (K' s)] [∀ s, Module ℝ (K' s)]
   (A : Piece ι κ) (B : Piece ι' κ') (Cap : ∀ s, Piece (I s) (K s))
    (Cyl : ∀ s, Piece (I' s) (K' s))
local notation "P" => assemble A Cap
local notation "Q" => assemble B Cyl

def toSide (R : IsoLink (P).D (Q).D) (i : Bool) : Link A.D (Cyl i).D :=
  ((includeMain A Cap).thenMap R.link).thenMap (projectSide B Cyl i)

def fromSide (R : IsoLink (P).D (Q).D) (i : Bool) : Link (Cyl i).D A.D :=
  ((includeSide B Cyl i).thenMap R.symm.link).thenMap (projectMain A Cap)

def capSide (R : IsoLink (P).D (Q).D) (i : Bool) :
    Link (block (Cap false).D (Cap true).D) (Cyl i).D :=
  ((includeTail A Cap).thenMap R.link).thenMap (projectSide B Cyl i)

theorem capSide_error (R : IsoLink (P).D (Q).D) (i : Bool) (y : (Cyl i).Y) :
    ∃ z, (toSide A B Cap Cyl R i).tgt ((fromSide A B Cap Cyl R i).tgt y) - y =
      (capSide A B Cap Cyl R i).tgt z := by
  let b := (includeSide B Cyl i).tgt y
  let v := R.tgt.symm b
  let L := (projectSide B Cyl i).tgt.comp R.tgt.toContinuousLinearMap
  have he : L v = y := by
    change (projectSide B Cyl i).tgt (R.tgt (R.tgt.symm b)) = y
    rw [R.tgt.apply_symm_apply]
    exact side_last B Cyl i y
  refine ⟨-(Link.lastMap A.D (block (Cap false).D (Cap true).D)).tgt v, ?_⟩
  change L ((includeMain A Cap).tgt ((projectMain A Cap).tgt v)) - y =
    L ((includeTail A Cap).tgt _)
  have H := congrArg L (Link.split_tgt A.D (block (Cap false).D (Cap true).D) v)
  let t := (includeMain A Cap).tgt ((projectMain A Cap).tgt v)
  exact (congrArg (fun z => L t - z) he.symm).trans ((map_sub L t v).symm.trans H)

theorem side_bijective (R : IsoLink (P).D (Q).D) (i : Bool) (ha : A.D.IsFredholm)
    {U : ℕ → (Cyl i).X ≃L[ℝ] (Cyl i).X} {V : ℕ → (Cyl i).Y ≃L[ℝ] (Cyl i).Y}
    {M N : ℝ} (hu : Escape U M) (hv : Escape V N)
    (h : ∀ n x, (Cyl i).D (U n x) = V n ((Cyl i).D x))
    (hs : ∀ a, ∀ᶠ n : ℕ in atTop, ∃ x,
      R.src ((includeMain A Cap).src x) = (includeSide B Cyl i).src (U n ((Cyl i).src a)))
    (ht : ∀ b, ∀ᶠ n : ℕ in atTop, ∀ z,
      ⟪(V n).symm ((capSide A B Cap Cyl R i).tgt z), (Cyl i).tgt b⟫_ℝ = 0) :
    Function.Bijective (Cyl i).D ∧ (Cyl i).D.index = 0 := by
  refine Link.split_end (toSide A B Cap Cyl R i) (fromSide A B Cap Cyl R i) ha hu hv h ?_ ?_
  · apply hu.into_range (Cyl i).src (Cyl i).source_dense
    intro a
    filter_upwards [hs a] with n hn
    obtain ⟨x,hx⟩ := hn
    let w := U n ((Cyl i).src a)
    change (projectSide B Cyl i).src
      (R.src ((includeMain A Cap).src ((projectMain A Cap).src
        (R.src.symm ((includeSide B Cyl i).src w))))) = w
    change R.src ((includeMain A Cap).src x) = (includeSide B Cyl i).src w at hx
    rw [← hx,R.src.symm_apply_apply]
    have hh : (projectMain A Cap).src ((includeMain A Cap).src x) = x := rfl
    rw [hh,hx]
    exact side_first B Cyl i w
  · exact hv.away_from (Cyl i).tgt (Cyl i).target_dense _ _
      (capSide A B Cap Cyl R i).tgt (capSide_error A B Cap Cyl R i) ht

#print axioms capSide_error
#print axioms side_bijective
end Knot036.Excision
end
