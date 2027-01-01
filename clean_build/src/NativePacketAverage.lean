import NativePacketGlue
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E01NativeReadout

/-! Actual finite deck averaging, followed by the canonical zero extension.
The support remains in the same invariant compact subset of the full chart. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P038NativePacket
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
variable (A : NativeAtlasData M) (L : NativeAtlasLaws A)
variable (F : A.Chart → Type v) [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
variable (R : NativeLinearTransport A F) (RL : GG29Construction.TransportLaws A L F R)

def averageRaw (i : A.Chart) (f : A.Model → F i) (x : A.Model) : F i := by
  letI : NeZero (A.order i) := ⟨(A.order_pos i).ne'⟩
  exact (A.order i : ℝ)⁻¹ • ∑ g : ZMod (A.order i),
    R.deck i (-g) (A.deck i g x) (f (A.deck i g x))

def average (i : A.Chart) (f : A.Model → F i) (x : A.Model) : F i := by
  classical
  exact if x ∈ A.domain i then averageRaw A F R i f x else 0

def averageLinear (i : A.Chart) : (A.Model → F i) →ₗ[ℝ] (A.Model → F i) where
  toFun := average A F R i
  map_add' f g := by
    classical
    letI : NeZero (A.order i) := ⟨(A.order_pos i).ne'⟩
    funext x
    by_cases hx : x ∈ A.domain i
    · simp only [average,if_pos hx,averageRaw,Pi.add_apply,map_add,Finset.sum_add_distrib,smul_add]
    · simp only [average,if_neg hx,Pi.add_apply,add_zero]
  map_smul' c f := by
    classical
    letI : NeZero (A.order i) := ⟨(A.order_pos i).ne'⟩
    funext x
    by_cases hx : x ∈ A.domain i
    · simp only [average,if_pos hx,averageRaw,Pi.smul_apply,map_smul,← Finset.smul_sum]
      exact smul_comm _ _ _
    · simp only [average,if_neg hx,Pi.smul_apply,smul_zero]

include RL in
theorem averageRaw_deck (i : A.Chart) (f : A.Model → F i)
    (h : ZMod (A.order i)) (x : A.Model) (hx : x ∈ A.domain i) :
    averageRaw A F R i f (A.deck i h x) = R.deck i h x (averageRaw A F R i f x) := by
  letI : NeZero (A.order i) := ⟨(A.order_pos i).ne'⟩
  have hs : (∑ g : ZMod (A.order i),
      R.deck i (-g) (A.deck i g (A.deck i h x)) (f (A.deck i g (A.deck i h x)))) =
      ∑ k : ZMod (A.order i), R.deck i h x (R.deck i (-k) (A.deck i k x) (f (A.deck i k x))) := by
    apply Fintype.sum_equiv (Equiv.addRight h)
    intro g
    change R.deck i (-g) (A.deck i g (A.deck i h x)) (f (A.deck i g (A.deck i h x))) =
      R.deck i h x (R.deck i (-(g+h)) (A.deck i (g+h) x) (f (A.deck i (g+h) x)))
    rw [← A.deck_add i g h x hx]
    have hh := RL.deck_add i h (-(g+h)) (A.deck i (g+h) x)
      (A.deck_mem i (g+h) x hx) (f (A.deck i (g+h) x))
    have hk : h + -(g+h) = -g := by abel
    rw [hk,← A.deck_add i (-(g+h)) (g+h) x hx,neg_add_cancel,A.deck_zero i x hx] at hh
    exact hh
  change (A.order i : ℝ)⁻¹ • _ = R.deck i h x ((A.order i : ℝ)⁻¹ • _)
  rw [hs]
  simp only [map_smul,map_sum]

include RL in
theorem average_deck (i : A.Chart) (f : A.Model → F i)
    (h : ZMod (A.order i)) (x : A.Model) (hx : x ∈ A.domain i) :
    average A F R i f (A.deck i h x) = R.deck i h x (average A F R i f x) := by
  rw [average,if_pos (A.deck_mem i h x hx),average,if_pos hx]
  exact averageRaw_deck A L F R RL i f h x hx

include RL in
theorem average_fixed (i : A.Chart) (f : A.Model → F i)
    (hDeck : ∀ g x, x ∈ A.domain i → f (A.deck i g x) = R.deck i g x (f x))
    (hzero : ∀ x ∉ A.domain i, f x = 0) : average A F R i f = f := by
  letI : NeZero (A.order i) := ⟨(A.order_pos i).ne'⟩
  funext x
  by_cases hx : x ∈ A.domain i
  · rw [average,if_pos hx]
    have hh (g : ZMod (A.order i)) : R.deck i (-g) (A.deck i g x) (f (A.deck i g x)) = f x := by
      have h := hDeck (-g) (A.deck i g x) (A.deck_mem i g x hx)
      rw [← A.deck_add i (-g) g x hx,neg_add_cancel,A.deck_zero i x hx] at h
      exact h.symm
    unfold averageRaw
    simp only [hh,Finset.sum_const,Finset.card_univ,ZMod.card]
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (A.order_pos i).ne'),one_smul]
  · rw [average,if_neg hx,hzero x hx]

theorem average_zeroOutside (i : A.Chart) (Q : Set A.Model)
    (hSat : ∀ g : ZMod (A.order i), A.deck i g '' Q = Q)
    (f : A.Model → F i) (hf : ∀ x ∉ Q, f x = 0) :
    ∀ x ∉ Q, average A F R i f x = 0 := by
  letI : NeZero (A.order i) := ⟨(A.order_pos i).ne'⟩
  intro x hx
  by_cases hU : x ∈ A.domain i
  · rw [average,if_pos hU]
    have hout (g : ZMod (A.order i)) : A.deck i g x ∉ Q := by
      intro hg
      have hm : A.deck i (-g) (A.deck i g x) ∈ Q := by
        rw [← hSat (-g)]
        exact ⟨A.deck i g x,hg,rfl⟩
      rw [← A.deck_add i (-g) g x hU,neg_add_cancel,A.deck_zero i x hU] at hm
      exact hx hm
    unfold averageRaw
    simp only [hf _ (hout _),map_zero,Finset.sum_const_zero,smul_zero]
  · exact if_neg hU

variable (hSmooth : ∀ a : A.Arrow, ContDiffOn ℝ ∞ (R.overlap a) (A.arrowDomain a))
include RL hSmooth in
theorem deckTransport_smooth (i : A.Chart) (g : ZMod (A.order i)) :
    ContDiffOn ℝ ∞ (R.deck i g) (A.domain i) := by
  have h := hom_smooth A F R hSmooth (Arrow.deck (L := L) i g)
  change ContDiffOn ℝ ∞ _ (A.arrowDomain (L.deckArrow i g)) at h
  rw [L.deckArrow_domain] at h
  apply h.congr
  intro x hx
  ext v
  exact (Arrow.hom_deck R RL i g x hx v).symm

include RL hSmooth in
theorem average_contDiff (i : A.Chart) (Q : Set A.Model) (hQ : IsCompact Q)
    (hQU : Q ⊆ A.domain i) (hSat : ∀ g : ZMod (A.order i), A.deck i g '' Q = Q)
    (f : A.Model → F i) (hf : ContDiff ℝ ∞ f) (hs : ∀ x ∉ Q, f x = 0) :
    ContDiff ℝ ∞ (average A F R i f) := by
  letI : NeZero (A.order i) := ⟨(A.order_pos i).ne'⟩
  apply NativeCompactTestStages.contDiff_of_compact_inside (A.domain_open i) hQ hQU
    (average A F R i f) _ (average_zeroOutside A F R i Q hSat f hs)
  have hraw : ContDiffOn ℝ ∞ (averageRaw A F R i f) (A.domain i) := by
    apply ContDiffOn.const_smul
    apply ContDiffOn.sum
    intro g _hg
    exact ((deckTransport_smooth A L F R RL hSmooth i (-g)).comp (A.deck_smooth i g)
      (A.deck_mem i g)).clm_apply (hf.comp_contDiffOn (A.deck_smooth i g))
  apply hraw.congr
  intro x hx
  exact if_pos hx

#print axioms average_deck
#print axioms average_contDiff
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038NativePacket
