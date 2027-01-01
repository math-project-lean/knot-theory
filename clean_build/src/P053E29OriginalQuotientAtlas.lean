import KnotHolonomy.ContractRevision20261117.SourceForward0306.Common.CommonSchema0
import Mathlib.Analysis.Calculus.FDeriv.Equiv
/-! Mechanical native presentation of an existing global linear finite
cover. All pointmaps, finite actions and quotient-fibre statements are
supplied by geometry; this construction changes none of them. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192

open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationQuotientAtlas

structure LinearCover (M : Type) [TopologicalSpace M] (m n : ℕ) where
  positive : 0<n
  projection : NativeE m → M
  deck : ZMod n → NativeE m ≃L[ℝ] NativeE m
  projection_continuous : Continuous projection
  projection_open : IsOpenMap projection
  covers : Surjective projection
  deck_zero : ∀ z, deck 0 z=z
  deck_add : ∀ k l z, deck (k+l) z=deck k (deck l z)
  projection_deck : ∀ k z, projection (deck k z)=projection z
  fibres : ∀ z w, projection z=projection w ↔ ∃k,deck k z=w
  orientation : ∀ k, 0<LinearMap.det (deck k).toLinearMap

variable {M : Type} [TopologicalSpace M] {m n : ℕ} (D : LinearCover M m n)

abbrev atlas : NativeAtlasData M where
  dimension := m
  Chart := Unit
  domain _ := univ
  domain_open _ := isOpen_univ
  projection _ := D.projection
  projection_continuous _ := D.projection_continuous.continuousOn
  projection_open _ U hU _ := D.projection_open U hU
  covers p := by obtain ⟨z,hz⟩ := D.covers p; exact ⟨(),z,mem_univ z,hz⟩
  order _ := n
  order_pos _ := D.positive
  deck _ k := D.deck k
  deck_mem _ _ _ _ := mem_univ _
  deck_zero _ z _ := D.deck_zero z
  deck_add _ k l z _ := D.deck_add k l z
  deck_projection _ k z _ := D.projection_deck k z
  projection_fibres _ z w _ _ := D.fibres z w
  deck_smooth _ k := (D.deck k).contDiff.contDiffOn
  deckDerivative _ k _ := D.deck k
  deckDerivative_eq _ k z _ := by
    rw [fderivWithin_univ]
    exact (D.deck k).toContinuousLinearMap.fderiv.symm
  Arrow := ZMod n
  sourceChart _ := ()
  targetChart _ := ()
  arrowDomain _ := univ
  arrowDomain_open _ := isOpen_univ
  arrowDomain_subset _ := subset_rfl
  arrow k := D.deck k
  arrow_mem _ _ _ := mem_univ _
  arrow_projection k z _ := D.projection_deck k z
  arrow_smooth k := (D.deck k).contDiff.contDiffOn
  derivative k _ := D.deck k
  derivative_eq k z _ := by
    rw [fderivWithin_univ]
    exact (D.deck k).toContinuousLinearMap.fderiv.symm

theorem deck_neg_apply (k : ZMod n) (z : NativeE m) :
    D.deck (-k) (D.deck k z)=z := by
  rw [←D.deck_add,neg_add_cancel,D.deck_zero]

def laws : NativeAtlasLaws (atlas D) where
  identity _ := (0 : ZMod n)
  identity_source i := by cases i; rfl
  identity_target i := by cases i; rfl
  identity_domain _ := rfl
  identity_apply _ z _ := D.deck_zero z
  inverse k := -(k : ZMod n)
  inverse_source _ := rfl
  inverse_target _ := rfl
  inverse_involutive k := neg_neg (k : ZMod n)
  inverse_mem _ _ _ := mem_univ _
  inverse_apply k z _ := deck_neg_apply D k z
  compose k l _ := (l : ZMod n)+(k : ZMod n)
  compose_source _ _ _ := rfl
  compose_target _ _ _ := rfl
  compose_mem _ _ _ _ _ _ := mem_univ _
  compose_apply k l _ z _ _ := D.deck_add l k z
  deckArrow _ k := k
  deckArrow_source i _ := by cases i; rfl
  deckArrow_target i _ := by cases i; rfl
  deckArrow_domain _ _ := rfl
  deckArrow_apply _ _ _ _ := rfl
  lift_complete i j z w _ _ hp := by
    obtain ⟨k,hk⟩ := (D.fibres z w).mp hp
    refine ⟨k,?_,?_,mem_univ z,hk⟩
    · cases i; rfl
    · cases j; rfl
  arrow_orientation k _ _ := D.orientation k
  deck_orientation _ k _ _ := D.orientation k

theorem domain_read (i : (atlas D).Chart) : (atlas D).domain i=univ := rfl
theorem projection_read (i : (atlas D).Chart) (z : NativeE m) :
    (atlas D).projection i z=D.projection z := rfl
theorem deck_read (i : (atlas D).Chart) (k : ZMod n) (z : NativeE m) :
    (atlas D).deck i k z=D.deck k z := rfl
theorem derivative_read (k : (atlas D).Arrow) (z : NativeE m) :
    (atlas D).derivative k z=D.deck k := rfl

def metric (g : NativeE m → NativeE m →L[ℝ] NativeE m →L[ℝ] ℝ)
    (hsm : ContDiff ℝ ∞ g)
    (hsymm : ∀ z v w, g z v w=g z w v)
    (hpos : ∀ z v, v≠0 → 0<g z v v)
    (hdeck : ∀ k z v w, g (D.deck k z) (D.deck k v) (D.deck k w)=g z v w) :
    NativeMetricData (atlas D) where
  tensor _ := g
  smooth _ := hsm.contDiffOn
  symmetric _ z _ := hsymm z
  positive _ z _ := hpos z
  deck_covariant _ k z _ := hdeck k z
  arrow_covariant k z _ := hdeck k z

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationQuotientAtlas
