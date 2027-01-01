import P026TensorLaws
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.LinearAlgebra.Alternating.Basic

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG29Construction
universe u v
variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)
  (L : NativeAtlasLaws A) (F : A.Chart → Type v)
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  (B : NativeAdjointData A F) (BL : NativeAdjointLaws A L F B)

/-- Exact groupoid and finite cyclic equations for one concrete tensor transport. -/
structure TransportLaws (H : A.Chart → Type v)
    [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℝ (H i)]
    (R : NativeLinearTransport A H) : Prop where
  identity : ∀ i x, x ∈ A.domain i → ∀ T : H i,
    R.overlap (L.identity i) x (nativeFibreCast H (L.identity_source i).symm T) =
      nativeFibreCast H (L.identity_target i).symm T
  inverse : ∀ a x, x ∈ A.arrowDomain a → ∀ T : H (A.sourceChart a),
    R.overlap (L.inverse a) (A.arrow a x)
      (nativeFibreCast H (L.inverse_source a).symm (R.overlap a x T)) =
      nativeFibreCast H (L.inverse_target a).symm T
  compose : ∀ a b h x, x ∈ A.arrowDomain a → A.arrow a x ∈ A.arrowDomain b →
    ∀ T : H (A.sourceChart a),
    R.overlap (L.compose a b h) x (nativeFibreCast H (L.compose_source a b h).symm T) =
      nativeFibreCast H (L.compose_target a b h).symm
        (R.overlap b (A.arrow a x) (nativeFibreCast H h (R.overlap a x T)))
  deckArrow : ∀ i g x, x ∈ A.domain i → ∀ T : H i,
    R.overlap (L.deckArrow i g) x (nativeFibreCast H (L.deckArrow_source i g).symm T) =
      nativeFibreCast H (L.deckArrow_target i g).symm (R.deck i g x T)
  deck_zero : ∀ i x, x ∈ A.domain i → ∀ T : H i, R.deck i 0 x T = T
  deck_add : ∀ i g h x, x ∈ A.domain i → ∀ T : H i,
    R.deck i (g+h) x T = R.deck i g (A.deck i h x) (R.deck i h x T)

include BL in
theorem orderedLaws (r : ℕ) : TransportLaws A L
    (fun i => NativeOrdered A.dimension r (F i)) (orderedData A F B r).toNativeLinearTransport where
  identity := ordered_identity A L F B BL r
  inverse := ordered_inverse A L F B BL r
  compose := ordered_compose A L F B BL r
  deckArrow := ordered_deckArrow A L F B BL r
  deck_zero := ordered_deck_zero A F B r
  deck_add := ordered_deck_add A F B r

include BL in
theorem alternatingLaws (r : ℕ) : TransportLaws A L
    (fun i => NativeAlternating A.dimension r (F i)) (alternatingData A F B r).toNativeLinearTransport where
  identity := alternating_identity A L F B BL r
  inverse := alternating_inverse A L F B BL r
  compose := alternating_compose A L F B BL r
  deckArrow := alternating_deckArrow A L F B BL r
  deck_zero := alternating_deck_zero A F B r
  deck_add := alternating_deck_add A F B r

/-- These are the actual Fréchet derivatives of the unchanged arrow,
not independent slot maps.  Every covariant argument is transported. -/
theorem ordered_true_slots (r : ℕ) (a : A.Arrow) (x : A.Model)
    (hx : x ∈ A.arrowDomain a)
    (T : NativeOrdered A.dimension r (F (A.sourceChart a))) (v : Fin r → A.Model) :
    (orderedData A F B r).overlap a x T (fun j => fderiv ℝ (A.arrow a) x (v j)) =
      B.transition a x (T v) := by
  rw [← arrowDerivative_eq_fderiv A a x hx]
  exact ordered_forward_slots A F B r a x T v

theorem alternating_true_slots (r : ℕ) (a : A.Arrow) (x : A.Model)
    (hx : x ∈ A.arrowDomain a)
    (T : NativeAlternating A.dimension r (F (A.sourceChart a))) (v : Fin r → A.Model) :
    (alternatingData A F B r).overlap a x T (fun j => fderiv ℝ (A.arrow a) x (v j)) =
      B.transition a x (T v) := by
  rw [← arrowDerivative_eq_fderiv A a x hx]
  exact alternating_forward_slots A F B r a x T v

theorem ordered_deck_true_slots (r : ℕ) (i : A.Chart) (g : ZMod (A.order i))
    (x : A.Model) (hx : x ∈ A.domain i) (T : NativeOrdered A.dimension r (F i))
    (v : Fin r → A.Model) :
    (orderedData A F B r).deck i g x T (fun j => fderiv ℝ (A.deck i g) x (v j)) =
      B.deck i g (T v) := by
  rw [← deckDerivative_eq_fderiv A i g x hx]
  simp only [orderedData, ContinuousLinearEquiv.coe_coe, orderedTransport_apply,
    ContinuousLinearEquiv.symm_apply_apply]

theorem alternating_deck_true_slots (r : ℕ) (i : A.Chart) (g : ZMod (A.order i))
    (x : A.Model) (hx : x ∈ A.domain i) (T : NativeAlternating A.dimension r (F i))
    (v : Fin r → A.Model) :
    (alternatingData A F B r).deck i g x T (fun j => fderiv ℝ (A.deck i g) x (v j)) =
      B.deck i g (T v) := by
  rw [← deckDerivative_eq_fderiv A i g x hx]
  simp only [alternatingData, alternatingTransport_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

theorem ordered_deck_inner (r s : ℕ) (i : A.Chart) (g : ZMod (A.order i))
    (x : A.Model) (hx : x ∈ A.domain i) (T : NativeOrdered A.dimension r (F i))
    (U : NativeOrdered A.dimension s (F i)) (v : Fin r → A.Model) (w : Fin s → A.Model) :
    inner ℝ ((orderedData A F B r).deck i g x T (fun j => fderiv ℝ (A.deck i g) x (v j)))
      ((orderedData A F B s).deck i g x U (fun j => fderiv ℝ (A.deck i g) x (w j))) =
      inner ℝ (T v) (U w) := by
  rw [ordered_deck_true_slots A F B r i g x hx, ordered_deck_true_slots A F B s i g x hx]
  exact B.deck_inner i g _ _

theorem alternating_deck_inner (r s : ℕ) (i : A.Chart) (g : ZMod (A.order i))
    (x : A.Model) (hx : x ∈ A.domain i) (T : NativeAlternating A.dimension r (F i))
    (U : NativeAlternating A.dimension s (F i)) (v : Fin r → A.Model) (w : Fin s → A.Model) :
    inner ℝ ((alternatingData A F B r).deck i g x T (fun j => fderiv ℝ (A.deck i g) x (v j)))
      ((alternatingData A F B s).deck i g x U (fun j => fderiv ℝ (A.deck i g) x (w j))) =
      inner ℝ (T v) (U w) := by
  rw [alternating_deck_true_slots A F B r i g x hx, alternating_deck_true_slots A F B s i g x hx]
  exact B.deck_inner i g _ _

theorem ordered_deck_bracket (r s : ℕ) (i : A.Chart) (g : ZMod (A.order i))
    (x : A.Model) (hx : x ∈ A.domain i) (T : NativeOrdered A.dimension r (F i))
    (U : NativeOrdered A.dimension s (F i)) (v : Fin r → A.Model) (w : Fin s → A.Model) :
    B.bracket i ((orderedData A F B r).deck i g x T (fun j => fderiv ℝ (A.deck i g) x (v j)))
      ((orderedData A F B s).deck i g x U (fun j => fderiv ℝ (A.deck i g) x (w j))) =
      B.deck i g (B.bracket i (T v) (U w)) := by
  rw [ordered_deck_true_slots A F B r i g x hx, ordered_deck_true_slots A F B s i g x hx]
  exact (B.deck_bracket i g _ _).symm

theorem alternating_deck_bracket (r s : ℕ) (i : A.Chart) (g : ZMod (A.order i))
    (x : A.Model) (hx : x ∈ A.domain i) (T : NativeAlternating A.dimension r (F i))
    (U : NativeAlternating A.dimension s (F i)) (v : Fin r → A.Model) (w : Fin s → A.Model) :
    B.bracket i ((alternatingData A F B r).deck i g x T (fun j => fderiv ℝ (A.deck i g) x (v j)))
      ((alternatingData A F B s).deck i g x U (fun j => fderiv ℝ (A.deck i g) x (w j))) =
      B.deck i g (B.bracket i (T v) (U w)) := by
  rw [alternating_deck_true_slots A F B r i g x hx, alternating_deck_true_slots A F B s i g x hx]
  exact (B.deck_bracket i g _ _).symm

include B in
theorem ordered_finiteDimensional (r : ℕ) (i : A.Chart) :
    FiniteDimensional ℝ (NativeOrdered A.dimension r (F i)) := by
  letI := B.finiteDimensional i
  exact FiniteDimensional.of_injective
    (ContinuousMultilinearMap.toMultilinearMapLinear (R' := ℝ))
    ContinuousMultilinearMap.toMultilinearMap_injective

include B in
theorem alternating_finiteDimensional (r : ℕ) (i : A.Chart) :
    FiniteDimensional ℝ (NativeAlternating A.dimension r (F i)) := by
  letI := B.finiteDimensional i
  letI := ordered_finiteDimensional A F B r i
  exact FiniteDimensional.of_injective
    (ContinuousAlternatingMap.toContinuousMultilinearMapLinear (R := ℝ))
    ContinuousAlternatingMap.toContinuousMultilinearMap_injective

#print axioms orderedLaws
#print axioms alternatingLaws
#print axioms ordered_true_slots
#print axioms alternating_finiteDimensional
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG29Construction
