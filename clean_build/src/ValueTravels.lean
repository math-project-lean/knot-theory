import CoreEscape

noncomputable section

open Filter
open scoped RealInnerProductSpace InnerProductSpace

namespace Knot036.Excision.Piece

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1200000

variable {ι κ : Type*} [AddCommGroup ι] [Module ℝ ι] [AddCommGroup κ] [Module ℝ κ]

private theorem source_inner (A : Piece ι κ)
    (hGraph : ∀ a, ‖A.src a‖ ^ 2 = ‖A.J (A.src a)‖ ^ 2 + ‖A.tgt (A.d a)‖ ^ 2)
    (a b : ι) :
    ⟪A.src a, A.src b⟫_ℝ =
      ⟪A.J (A.src a), A.J (A.src b)⟫_ℝ + ⟪A.tgt (A.d a), A.tgt (A.d b)⟫_ℝ := by
  have h := hGraph (a + b)
  simp only [map_add, norm_add_sq_real] at h
  linarith only [h, hGraph a, hGraph b]

private theorem le_mul_of_squared {x y C : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hC : 0 ≤ C) (h : x ^ 2 ≤ C ^ 2 * y ^ 2) : x ≤ C * y :=
  (sq_le_sq₀ hx (mul_nonneg hC hy)).mp (h.trans_eq (mul_pow C y 2).symm)

variable (A : Piece ι κ) (C : ℝ) (hC : 0 ≤ C)
  (u : ℝ → ι →ₗ[ℝ] ι) (v : ℝ → κ →ₗ[ℝ] κ)
  (hu : ∀ (r : ℝ) (a : ι), u r (u (-r) a) = a)
  (hv : ∀ (r : ℝ) (b : κ), v r (v (-r) b) = b)
  (hD : ∀ (r : ℝ) (a : ι), A.d (u r a) = v r (A.d a))
  (hGraph : ∀ a, ‖A.src a‖ ^ 2 = ‖A.J (A.src a)‖ ^ 2 + ‖A.tgt (A.d a)‖ ^ 2)
  (hSource : ∀ r a, ‖A.J (A.src (u r a))‖ ^ 2 ≤ C ^ 2 * ‖A.J (A.src a)‖ ^ 2)
  (hTarget : ∀ r b, ‖A.tgt (v r b)‖ ^ 2 ≤ C ^ 2 * ‖A.tgt b‖ ^ 2)
  (hAwaySource : ∀ a b, ∀ᶠ n : ℕ in atTop, ⟪A.J (A.src (u (n : ℝ) a)), A.J (A.src b)⟫_ℝ = 0)
  (hAwayTarget : ∀ a b, ∀ᶠ n : ℕ in atTop, ⟪A.tgt (v (n : ℝ) a), A.tgt b⟫_ℝ = 0)

include hC hu hv hD hGraph hSource hTarget hAwaySource hAwayTarget in
def travelsOfValues : Travels A C := by
  have hSourceNorm (r : ℝ) (a : ι) : ‖A.J (A.src (u r a))‖ ≤ C * ‖A.J (A.src a)‖ :=
    le_mul_of_squared (norm_nonneg _) (norm_nonneg _) hC (hSource r a)
  have hTargetNorm (r : ℝ) (b : κ) : ‖A.tgt (v r b)‖ ≤ C * ‖A.tgt b‖ :=
    le_mul_of_squared (norm_nonneg _) (norm_nonneg _) hC (hTarget r b)
  let R (n : ℕ) : Motion A C :=
    { u := u (-(n : ℝ))
      v := v (-(n : ℝ))
      onto_u := fun a => ⟨u (n : ℝ) a, by simpa only [neg_neg] using hu (-(n : ℝ)) a⟩
      onto_v := fun b => ⟨v (n : ℝ) b, by simpa only [neg_neg] using hv (-(n : ℝ)) b⟩
      intertwine := hD (-(n : ℝ))
      first := hSourceNorm (-(n : ℝ))
      first_back := fun a => by
        simpa only [hu (n : ℝ) a] using hSourceNorm (n : ℝ) (u (-(n : ℝ)) a)
      second := hTargetNorm (-(n : ℝ))
      second_back := fun b => by
        simpa only [hv (n : ℝ) b] using hTargetNorm (n : ℝ) (v (-(n : ℝ)) b) }
  exact
    { hc := hC
      R := R
      undo := fun n a => u (n : ℝ) a
      undoT := fun n b => v (n : ℝ) b
      right := fun n a => by
        change u (-(n : ℝ)) (u (n : ℝ) a) = a
        simpa only [neg_neg] using hu (-(n : ℝ)) a
      rightT := fun n b => by
        change v (-(n : ℝ)) (v (n : ℝ) b) = b
        simpa only [neg_neg] using hv (-(n : ℝ)) b
      away := fun a b => by
        filter_upwards [hAwaySource a b, hAwayTarget (A.d a) (A.d b)] with n hn hn'
        change ⟪A.src (u (n : ℝ) a), A.src b⟫_ℝ = 0
        rw [source_inner A hGraph, hD, hn, hn', add_zero]
      awayT := hAwayTarget }

theorem travelsOfValues_u (n : ℕ) (a : ι) :
    ((travelsOfValues A C hC u v hu hv hD hGraph hSource hTarget hAwaySource hAwayTarget).R n).u a =
      u (-(n : ℝ)) a := rfl

theorem travelsOfValues_undoT (n : ℕ) (b : κ) :
    (travelsOfValues A C hC u v hu hv hD hGraph hSource hTarget hAwaySource hAwayTarget).undoT n b =
      v (n : ℝ) b := rfl

#print axioms travelsOfValues
#print axioms travelsOfValues_u
#print axioms travelsOfValues_undoT

end Knot036.Excision.Piece
end
