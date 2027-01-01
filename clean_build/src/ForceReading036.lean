import ForceFloor036
import ForceIndex036
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 10500
set_option maxHeartbeats 2400000
open Set Filter Topology
namespace Knot036.Tail


section Shift
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (a : ℕ → H) (shift : ∀ i j, inner ℝ (a (i+1)) (a j) = inner ℝ (a i) (a (j+1)))

include shift in
theorem reflect_norm (i j n : ℕ) (h : i + j = n + n) :
    inner ℝ (a i) (a j) = ‖a n‖ ^ 2 := by
  have h0 (p q : ℕ) : inner ℝ (a p) (a q) = inner ℝ (a 0) (a (p+q)) := by
    induction p generalizing q with
    | zero => rw [Nat.zero_add]
    | succ p ih => rw [shift, ih, show p+(q+1) = p+1+q by omega]
  exact (h0 i j).trans (by rw [h, ← h0 n n, real_inner_self_eq_norm_sq])
end Shift

variable {ι κ : Type*} [AddCommGroup ι] [Module ℝ ι] [AddCommGroup κ] [Module ℝ κ]
  (P : ℝ → Excision.Piece ι κ)
  {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
  (C : ∀ t, U →ₗ[ℝ] (P t).Y)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (A : ∀ t, ℕ → (P t).X →L[ℝ] H)

theorem index_from_reading
    (hg : ∀ t, 0 < t → ∃ L : ℝ, ∀ n s, ‖A t n ((P t).src s)‖ ≤
      L * Real.exp (t*(n:ℝ)) * ‖(P t).J ((P t).src s)‖)
    (hm : ∀ t b, 0 < t → t ≤ b →
      ∃ F : (P t).X →L[ℝ] (P b).X,
        (∀ x u, (P t).D x = C t u → (P b).D (F x) = C b u) ∧
        ∀ n s, A b n (F ((P t).src s)) = A t n ((P t).src s))
    (hs : ∀ t, 0 < t → ∀ x u, (P t).D x = C t u → ∀ i j,
      inner ℝ (A t (i+1) x) (A t j x) = inner ℝ (A t i x) (A t (j+1) x))
    (hk : ∀ t, 0 < t → ∀ x u, (P t).D x = C t u →
      (∀ n, ‖A t n x‖ ≤ ‖A t 0 x‖) → x = 0 ∧ u = 0)
    (hc : ∀ t, 0 < t → ∀ y, (∀ s, inner ℝ y ((P t).tgt ((P t).d s)) = 0) →
      (∀ u, inner ℝ y (C t u) = 0) → y = 0) :
    ∃ e : ℝ, 0 < e ∧ ∀ t, 0 < t → t < e → (P t).D.IsFredholm →
      (P t).D.toLinearMap.index = -(Module.finrank ℝ U : ℤ) := by
  let B : ∀ t, ℕ → (P t).X →ₗ[ℝ] H := fun t n => (A t n).toLinearMap
  have hg0 (t : ℝ) (ht : 0 < t) (x : (P t).X) : x ∈ growth (B t) t := by
    obtain ⟨L,hL⟩ := hg t ht
    refine mem_growth.mpr ⟨L * ‖(P t).J x‖,fun n => ?_⟩
    rw [mul_right_comm]
    have hh : range (P t).src ⊆ {y | ‖A t n y‖ ≤
        L * Real.exp (t*(n:ℝ)) * ‖(P t).J y‖} := by
      rintro _ ⟨s,rfl⟩
      exact hL n s
    exact closure_minimal hh
      (isClosed_le (A t n).continuous.norm (continuous_const.mul (P t).J.continuous.norm))
      ((P t).source_dense x)
  have hm0 (t b : ℝ) (ht : 0 < t) (hb : t ≤ b) (x : (P t).X) (u : U)
      (he : (P t).D x = C t u) :
      ∃ y, (P b).D y = C b u ∧ ∀ n, ‖B b n y‖ = ‖B t n x‖ := by
    obtain ⟨F,hF,hA⟩ := hm t b ht hb
    refine ⟨F x,hF x u he,fun n => congrArg norm ?_⟩
    have hh : range (P t).src ⊆ {y | A b n (F y) = A t n y} := by
      rintro _ ⟨s,rfl⟩
      exact hA n s
    exact closure_minimal hh (isClosed_eq ((A b n).continuous.comp F.continuous) (A t n).continuous)
      ((P t).source_dense x)
  obtain ⟨e,he,hl⟩ := force_bounded P C (H := fun _ => H) B hg0 hm0
    (fun t ht x u he i j =>
      ⟨reflect_norm (fun n => A t n x) (hs t ht x u he) _ _ _ (by omega),
       reflect_norm (fun n => A t n x) (hs t ht x u he) _ _ _ (by omega)⟩)
  exact ⟨e,he,fun t ht ht' hf => force_index_piece (P t) hf (C t)
    (fun x u hu => hk t ht x u hu (hl t ht ht' hf x u hu)) (hc t ht)⟩

#print axioms reflect_norm
#print axioms index_from_reading
end Knot036.Tail
end
