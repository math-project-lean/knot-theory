import ValueTravels

/-! Transport core symmetries through concrete isomorphisms while preserving
the two separate physical measurements and the off-support tests. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1330000
open scoped RealInnerProductSpace InnerProductSpace
open Filter
namespace Knot036.Excision.Piece
variable {E T ι κ : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup T] [Module ℝ T]
  [AddCommGroup ι] [Module ℝ ι] [AddCommGroup κ] [Module ℝ κ]

def moved (L : E ≃ₗ[ℝ] ι) (U : ℝ → E ≃ₗ[ℝ] E) (r : ℝ) : ι →ₗ[ℝ] ι :=
  (L.symm.trans ((U r).trans L)).toLinearMap

theorem moved_core (L : E ≃ₗ[ℝ] ι) (U : ℝ → E ≃ₗ[ℝ] E) (r : ℝ) (a : E) :
    moved L U r (L a) = L (U r a) := by
  change L (U r (L.symm (L a))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem moved_cancel (L : E ≃ₗ[ℝ] ι) (U : ℝ → E ≃ₗ[ℝ] E)
    (h : ∀ r x, U r (U (-r) x) = x) (r : ℝ) (a : ι) :
    moved L U r (moved L U (-r) a) = a := by
  obtain ⟨x,rfl⟩ := L.surjective a
  rw [moved_core,moved_core,h]

variable (A : Piece ι κ) (L : E ≃ₗ[ℝ] ι) (K : T ≃ₗ[ℝ] κ)
  (U : ℝ → E ≃ₗ[ℝ] E) (V : ℝ → T ≃ₗ[ℝ] T)
  (M : E → E → ℝ) (N : T → T → ℝ)
  (C : ℝ) (hC : 0 ≤ C)
  (hU : ∀ r x, U r (U (-r) x) = x)
  (hV : ∀ r x, V r (V (-r) x) = x)
  (hD : ∀ r x, A.d (L (U r x)) = moved K V r (A.d (L x)))
  (hGraph : ∀ a, ‖A.src a‖ ^ 2 = ‖A.J (A.src a)‖ ^ 2 + ‖A.tgt (A.d a)‖ ^ 2)
  (hM : ∀ x y, ⟪A.J (A.src (L x)), A.J (A.src (L y))⟫_ℝ = M x y)
  (hN : ∀ x y, ⟪A.tgt (K x), A.tgt (K y)⟫_ℝ = N x y)
  (hs : ∀ r x, M (U r x) (U r x) ≤ C ^ 2 * M x x)
  (ht : ∀ r x, N (V r x) (V r x) ≤ C ^ 2 * N x x)
  (has : ∀ x y, ∀ᶠ n : ℕ in atTop, M (U (n:ℝ) x) y = 0)
  (hat : ∀ x y, ∀ᶠ n : ℕ in atTop, N (V (n:ℝ) x) y = 0)

def travelsOfCore : Travels A C := by
  refine travelsOfValues A C hC (moved L U) (moved K V) (moved_cancel L U hU)
    (moved_cancel K V hV) ?_ hGraph ?_ ?_ ?_ ?_
  · intro r a
    obtain ⟨x,rfl⟩ := L.surjective a
    rw [moved_core,hD]
  · intro r a
    obtain ⟨x,rfl⟩ := L.surjective a
    rw [moved_core, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq (x := A.J (A.src (L x))),
      hM,hM]
    exact hs r x
  · intro r a
    obtain ⟨x,rfl⟩ := K.surjective a
    rw [moved_core, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq (x := A.tgt (K x)),
      hN,hN]
    exact ht r x
  · intro a b
    obtain ⟨x,rfl⟩ := L.surjective a
    obtain ⟨y,rfl⟩ := L.surjective b
    filter_upwards [has x y] with n hn
    rw [moved_core,hM,hn]
  · intro a b
    obtain ⟨x,rfl⟩ := K.surjective a
    obtain ⟨y,rfl⟩ := K.surjective b
    filter_upwards [hat x y] with n hn
    rw [moved_core,hN,hn]

include hC hU hV hD hGraph hM hN hs ht has hat
local notation "W" => travelsOfCore A L K U V M N C hC hU hV hD hGraph hM hN hs ht has hat

theorem travelsOfCore_source (n : ℕ) (x : E) :
    ((W).R n).u (L x) = L (U (-(n:ℝ)) x) :=
  moved_core L U _ _

theorem travelsOfCore_target (n : ℕ) (x : T) :
    (W).undoT n (K x) = K (V (n:ℝ) x) :=
  moved_core K V _ _

#print axioms moved
#print axioms travelsOfCore
#print axioms travelsOfCore_source
#print axioms travelsOfCore_target
end Knot036.Excision.Piece
end
