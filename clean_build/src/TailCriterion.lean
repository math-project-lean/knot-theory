import SideParametrix
import CoreEscape

/-! Recover the two cylinders and both cap Fredholm statements from
the retained and closed operators, before computing the cap index. -/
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
  {A : Piece ι κ} {B : Piece ι' κ'} {Cap : ∀ s, Piece (I s) (K s)}
  {Cyl : ∀ s, Piece (I' s) (K' s)}
variable (T : Surgery A B Cap Cyl)
local notation "P" => assemble A Cap
local notation "Q" => assemble B Cyl

def tailCore (Cap : ∀ s, Piece (I s) (K s)) (a : ∀ i, K i) :
    WithLp 2 ((Cap false).Y × (Cap true).Y) :=
  WithLp.toLp 2 ((Cap false).tgt (a false), (Cap true).tgt (a true))

theorem tailCore_dense (Cap : ∀ s, Piece (I s) (K s)) :
    DenseRange (tailCore Cap) := by
  let e := (WithLp.homeomorphProd 2 (Cap false).Y (Cap true).Y).symm
  let g : K false × K true → ∀ i, K i := fun p i => Bool.rec (motive := K) p.1 p.2 i
  have he : DenseRange (tailCore Cap ∘ g) :=
    e.surjective.denseRange.comp ((Cap false).target_dense.prodMap (Cap true).target_dense)
      e.continuous
  exact he.of_comp

theorem capSide_core (R : IsoLink (P).D (Q).D)
    (hr : ∀ y, R.tgt ((P).tgt y) = (Q).tgt (T.V y))
    (i : Bool) (a : ∀ j, K j) :
    (capSide A B Cap Cyl R i).tgt (tailCore Cap a) =
      (Cyl i).tgt ((T.V (0,a)).2 i) := by
  have he : (includeTail A Cap).tgt (tailCore Cap a) = (P).tgt (0,a) := by
    change WithLp.toLp 2 ((0 : A.Y),tailCore Cap a) =
      WithLp.toLp 2 (A.tgt 0,tailCore Cap a)
    rw [map_zero]
  change (projectSide B Cyl i).tgt (R.tgt ((includeTail A Cap).tgt (tailCore Cap a))) = _
  rw [he,hr]
  cases i <;> rfl

def Surgery.Escapes (i : Bool) : Prop :=
  ∃ (C : ℝ) (W : Travels (Cyl i) C),
    (∀ a, ∀ᶠ n : ℕ in atTop, ∃ x, T.U (x,0) = (0,Pi.single i ((W.R n).u a))) ∧
    (∀ b, ∀ᶠ n : ℕ in atTop, ∀ a : ∀ j, K j,
      ⟪(Cyl i).tgt (W.undoT n ((T.V (0,a)).2 i)),(Cyl i).tgt b⟫_ℝ = 0)

theorem Surgery.escapes_bijective (R : IsoLink (P).D (Q).D)
    (hs : ∀ a, R.src ((P).src a) = (Q).src (T.U a))
    (ht : ∀ y, R.tgt ((P).tgt y) = (Q).tgt (T.V y))
    (ha : A.D.IsFredholm) (i : Bool) (h : T.Escapes i) :
    Function.Bijective (Cyl i).D ∧ (Cyl i).D.index = 0 := by
  obtain ⟨C,W,hleft,hright⟩ := h
  obtain ⟨U,V,hu,hv,hD,hU,hV⟩ := W.escape (Cyl i)
  refine side_bijective A B Cap Cyl R i ha hu hv hD ?_ ?_
  · intro a
    filter_upwards [hleft a] with n hn
    obtain ⟨x,hx⟩ := hn
    refine ⟨A.src x,?_⟩
    rw [main_read,hs,hx,hU,side_read]
  · intro b
    filter_upwards [hright b] with n hn
    intro z
    refine (tailCore_dense Cap).induction_on z ?_ ?_
    · refine isClosed_eq ?_ continuous_const
      exact ((V n).symm.continuous.comp (capSide A B Cap Cyl R i).tgt.continuous).inner
        continuous_const
    · intro a
      change ⟪(V n).symm ((capSide A B Cap Cyl R i).tgt (tailCore Cap a)),(Cyl i).tgt b⟫_ℝ = 0
      rw [capSide_core T R ht,hV]
      exact hn a

#print axioms tailCore_dense
#print axioms capSide_core
#print axioms Surgery.Escapes
#print axioms Surgery.escapes_bijective
end Knot036.Excision
end
