import ByColumns

/-! The reverse comparison from separate estimates on the main and cap columns. -/
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 3700000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false

open ContinuousLinearMap Filter Topology
open scoped RealInnerProductSpace InnerProductSpace BigOperators

namespace Knot036.Excision
open Piece

variable {ι κ ι' κ' : Type*}
  [AddCommGroup ι] [Module ℝ ι] [AddCommGroup κ] [Module ℝ κ]
  [AddCommGroup ι'] [Module ℝ ι'] [AddCommGroup κ'] [Module ℝ κ']
  {I K I' K' : Bool → Type*}
  [∀ s, AddCommGroup (I s)] [∀ s, Module ℝ (I s)]
  [∀ s, AddCommGroup (K s)] [∀ s, Module ℝ (K s)]
  [∀ s, AddCommGroup (I' s)] [∀ s, Module ℝ (I' s)]
  [∀ s, AddCommGroup (K' s)] [∀ s, Module ℝ (K' s)]
  {A : Piece ι κ} {B : Piece ι' κ'}
  {Cap : ∀ s, Piece (I s) (K s)} {Cyl : ∀ s, Piece (I' s) (K' s)}

local notation "P" => assemble A Cap
local notation "Q" => assemble B Cyl


/-- The inserted difference at a single source and a single target. -/
def GapBound (A : Piece ι κ) (B : Piece ι' κ') (U : ι → ι') (V : κ → κ') (m : ι → ℝ) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ a, ‖B.tgt (B.d (U a) - V (A.d a))‖ ^ 2 ≤ c * m a

private theorem add_three {a b c p q r m x y C : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : a ≤ p * m) (hb : b ≤ q * m) (hc : c ≤ r * m)
    (hm : m ≤ x * y) (hC : p+q+r ≤ C) :
    a + (b + c) ≤ C * x * y := by
  calc
    _ ≤ p*m + (q*m + r*m) := add_le_add ha (add_le_add hb hc)
    _ = (p+q+r)*m := by ring
    _ ≤ (p+q+r)*(x*y) :=
      mul_le_mul_of_nonneg_left hm (add_nonneg (add_nonneg hp hq) hr)
    _ ≤ C*(x*y) := mul_le_mul_of_nonneg_right hC (mul_nonneg hx hy)
    _ = _ := (mul_assoc _ _ _).symm

theorem Surgery.seven_gaps (T : Surgery A B Cap Cyl)
    (F : ι →ₗ[ℝ] ι') (G : I false × I true →ₗ[ℝ] ι')
    (H₀ : ι →ₗ[ℝ] I' false) (H₁ : ι →ₗ[ℝ] I' true)
    (K₀ : I false →ₗ[ℝ] I' false) (K₁ : I true →ₗ[ℝ] I' true)
    (f : κ →ₗ[ℝ] κ') (g : K false × K true →ₗ[ℝ] κ')
    (h₀ : κ →ₗ[ℝ] K' false) (h₁ : κ →ₗ[ℝ] K' true)
    (k₀ : K false →ₗ[ℝ] K' false) (k₁ : K true →ₗ[ℝ] K' true)
    (u₁ : ∀ x, (T.U x).1 = F x.1 + G (x.2 false,x.2 true))
    (u₂ : ∀ x, (T.U x).2 false = -(H₀ x.1) + K₀ (x.2 false))
    (u₃ : ∀ x, (T.U x).2 true = -(H₁ x.1) + K₁ (x.2 true))
    (v₁ : ∀ x, (T.V x).1 = f x.1 + g (x.2 false,x.2 true))
    (v₂ : ∀ x, (T.V x).2 false = -(h₀ x.1) + k₀ (x.2 false))
    (v₃ : ∀ x, (T.V x).2 true = -(h₁ x.1) + k₁ (x.2 true))
    (m : ι → ℝ) (l : I false → ℝ) (r : I true → ℝ)
    (hm : ∀ a, m a ≤ ‖A.J (A.src a)‖ * ‖B.J (B.src (F a))‖)
    (hl : ∀ a b, l a ≤ ‖(Cap false).J ((Cap false).src a)‖ * ‖B.J (B.src (G (a,b)))‖)
    (hr : ∀ a b, r b ≤ ‖(Cap true).J ((Cap true).src b)‖ * ‖B.J (B.src (G (a,b)))‖)
    (eF : GapBound A B F f m)
    (eH₀ : GapBound A (Cyl false) H₀ h₀ m)
    (eH₁ : GapBound A (Cyl true) H₁ h₁ m)
    (eG₀ : GapBound (Cap false) B (fun a => G (a,0)) (fun a => g (a,0)) l)
    (eG₁ : GapBound (Cap true) B (fun a => G (0,a)) (fun a => g (0,a)) r)
    (eK₀ : GapBound (Cap false) (Cyl false) K₀ k₀ l)
    (eK₁ : GapBound (Cap true) (Cyl true) K₁ k₁ r) : T.SingleEstimate := by
  obtain ⟨b,hb,eb⟩ := eF
  obtain ⟨p,hp,ep⟩ := eH₀
  obtain ⟨q,hq,eq⟩ := eH₁
  obtain ⟨c,hc,ec⟩ := eG₀
  obtain ⟨d,hd,ed⟩ := eG₁
  obtain ⟨u,hu,eu⟩ := eK₀
  obtain ⟨v,hv,ev⟩ := eK₁
  let total := b+p+q+c+d+u+v
  refine ⟨total, by dsimp [total]; positivity, ?_⟩
  intro a h
  let X := ‖(P).J ((P).src a)‖
  have hA : ‖A.J (A.src a.1)‖ ≤ X := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [value_norm_sq A Cap]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hN (i : Bool) : ‖(Cap i).J ((Cap i).src (a.2 i))‖ ≤ X := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [value_norm_sq A Cap]
    refine le_trans ?_ (le_add_of_nonneg_left (sq_nonneg _))
    exact Finset.single_le_sum (f:=fun j => ‖(Cap j).J ((Cap j).src (a.2 j))‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hnorm : ‖(Q).tgt (T.E a)‖^2 =
      ‖B.tgt ((T.E a).1)‖^2 +
        ∑ j, ‖(Cyl j).tgt ((T.E a).2 j)‖^2 :=
    triple_norm_sq B.tgt (fun j => (Cyl j).tgt) _
  rw [hnorm,Fintype.sum_bool,← T.read,u₁]
  change ‖B.tgt (B.d (T.U a).1 - (T.V ((P).d a)).1)‖^2 +
      (‖(Cyl true).tgt ((Cyl true).d ((T.U a).2 true) - (T.V ((P).d a)).2 true)‖^2 +
       ‖(Cyl false).tgt ((Cyl false).d ((T.U a).2 false) - (T.V ((P).d a)).2 false)‖^2)
      ≤ total * X * _
  rw [u₁,u₃,u₂,v₁,v₃,v₂]
  have hd₀ : ((P).d a).1 = A.d a.1 := rfl
  have hd₁ (i : Bool) : ((P).d a).2 i = (Cap i).d (a.2 i) := rfl
  rw [hd₀,hd₁,hd₁]
  have hG : G (0,0) = 0 := map_zero G
  have hg : g (0,0) = 0 := map_zero g
  have hneg (i : Bool) (x y : K' i) : -x - -y = -(x-y) := by abel
  rcases h with hz | ⟨hz,hz'|hz'⟩
  · simp only [hz, Pi.zero_apply, map_zero, hG,hg, add_zero, map_neg]
    rw [hneg true, hneg false, map_neg, map_neg, norm_neg, norm_neg]
    exact add_three hb hq hp (norm_nonneg _) (norm_nonneg _) (eb a.1) (eq a.1) (ep a.1)
      ((hm a.1).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _)))
      (by dsimp only [total]; linarith)
  · simp only [hz,hz',map_zero, neg_zero, zero_add,sub_zero,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact add_three (C:=total) (r:=0) (c:=0) hd hv le_rfl (norm_nonneg _) (norm_nonneg _) (ed (a.2 true)) (ev (a.2 true))
      (by simp) ((hr 0 (a.2 true)).trans
        (mul_le_mul_of_nonneg_right (hN true) (norm_nonneg _))) (by dsimp only [total]; linarith)
  · simp only [hz,hz',map_zero, neg_zero, zero_add,sub_zero,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    simpa only [zero_add] using add_three (C:=total) (q:=0) (b:=0) hc le_rfl hu (norm_nonneg _) (norm_nonneg _) (ec (a.2 false)) (by simp)
      (eu (a.2 false)) ((hl (a.2 false) 0).trans
        (mul_le_mul_of_nonneg_right (hN false) (norm_nonneg _))) (by dsimp only [total]; linarith)

#print axioms GapBound
#print axioms Surgery.seven_gaps
end Knot036.Excision
end
