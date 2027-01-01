import MixedCompact
import ReverseNeck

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

private theorem mixed_joint {I X Y : Type*}
    [AddCommGroup I] [Module ℝ I] [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (a : I →ₗ[ℝ] X) (b : I →ₗ[ℝ] Y)
    (i j : I) (r : ℝ) :
    ∃ k, a k = a i + r • a j ∧ b k = b i + r • b j :=
  ⟨i + r • j, by rw [map_add, map_smul], by rw [map_add, map_smul]⟩

variable {I K I' K' : Bool → Type*}
  [∀ s, AddCommGroup (I s)] [∀ s, Module ℝ (I s)]
  [∀ s, AddCommGroup (K s)] [∀ s, Module ℝ (K s)]
  [∀ s, AddCommGroup (I' s)] [∀ s, Module ℝ (I' s)]
  [∀ s, AddCommGroup (K' s)] [∀ s, Module ℝ (K' s)]
  {A : Piece ι κ} {B : Piece ι' κ'}
  {Cap : ∀ s, Piece (I s) (K s)} {Cyl : ∀ s, Piece (I' s) (K' s)}

local notation "P" => assemble A Cap
local notation "Q" => assemble B Cyl

def Surgery.MixedBounds (T : Surgery A B Cap Cyl) : Prop :=
  comparable (fun a => (P).J ((P).src a)) (fun a => (Q).J ((Q).src (T.U a))) ∧
  comparable (P).tgt ((Q).tgt.comp T.V) ∧
  DenseRange ((Q).tgt.comp T.V) ∧
  ∃ c : ℝ, 0 ≤ c ∧ ∀ a, (a.1 = 0 ∨ a.2 = 0) →
    ‖(Q).tgt (T.E a)‖ ^ 2 ≤ c * ‖(P).J ((P).src a)‖ * ‖B.J (B.src (T.U a).1)‖

private theorem main_value_le (a : ι × (∀ i, I i)) :
    ‖A.J (A.src a.1)‖ ≤ ‖(P).J ((P).src a)‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [value_norm_sq A Cap]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _)

private theorem column_value_le (a : ι × (∀ i, I i)) :
    ‖(P).J ((P).src (a.1, 0))‖ ≤ ‖(P).J ((P).src a)‖ ∧
      ‖(P).J ((P).src (0, a.2))‖ ≤ ‖(P).J ((P).src a)‖ := by
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [value_norm_sq, Pi.zero_apply, map_zero, norm_zero, zero_pow
      (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero, add_zero]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _)
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [value_norm_sq, map_zero, norm_zero, zero_pow
      (by decide : (2 : ℕ) ≠ 0), zero_add]
    exact le_add_of_nonneg_left (sq_nonneg _)

private theorem mixed_core_bound (T : Surgery A B Cap Cyl)
    (c b : ℝ) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hsrc : ∀ a, ‖(Q).J ((Q).src (T.U a))‖ ≤ b * ‖(P).J ((P).src a)‖)
    (he : ∀ a, (a.1 = 0 ∨ a.2 = 0) →
      ‖(Q).tgt (T.E a)‖ ^ 2 ≤ c * ‖(P).J ((P).src a)‖ * ‖B.J (B.src (T.U a).1)‖)
    (a : ι × (∀ i, I i)) :
    ‖(Q).tgt (T.E a)‖ ≤ (2 * Real.sqrt (c * b)) * ‖(P).J ((P).src a)‖ := by
  have hs (x : ι × (∀ i, I i)) (hx : x.1 = 0 ∨ x.2 = 0) :
      ‖(Q).tgt (T.E x)‖ ≤ Real.sqrt (c * b) * ‖(P).J ((P).src x)‖ := by
    have hclosed : ‖B.J (B.src (T.U x).1)‖ ≤ b * ‖(P).J ((P).src x)‖ :=
      (main_value_le (A := B) (Cap := Cyl) (T.U x)).trans (hsrc x)
    apply (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg (c * b)) (norm_nonneg _))).mp
    calc
      ‖(Q).tgt (T.E x)‖ ^ 2 ≤ c * ‖(P).J ((P).src x)‖ * ‖B.J (B.src (T.U x).1)‖ :=
        he x hx
      _ ≤ c * ‖(P).J ((P).src x)‖ * (b * ‖(P).J ((P).src x)‖) :=
        mul_le_mul_of_nonneg_left hclosed (mul_nonneg hc (norm_nonneg _))
      _ = (Real.sqrt (c * b) * ‖(P).J ((P).src x)‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hc hb)]
        ring
  let a₁ : ι × (∀ i, I i) := (a.1, 0)
  let a₂ : ι × (∀ i, I i) := (0, a.2)
  have hsplit : a₁ + a₂ = a := Prod.ext (add_zero _) (zero_add _)
  have hcol := column_value_le (A := A) (Cap := Cap) a
  calc
    ‖(Q).tgt (T.E a)‖ = ‖(Q).tgt (T.E a₁) + (Q).tgt (T.E a₂)‖ := by
      rw [← map_add, ← map_add, hsplit]
    _ ≤ ‖(Q).tgt (T.E a₁)‖ + ‖(Q).tgt (T.E a₂)‖ := norm_add_le _ _
    _ ≤ Real.sqrt (c * b) * ‖(P).J ((P).src a₁)‖ +
        Real.sqrt (c * b) * ‖(P).J ((P).src a₂)‖ :=
      add_le_add (hs a₁ (Or.inr rfl)) (hs a₂ (Or.inl rfl))
    _ ≤ Real.sqrt (c * b) * ‖(P).J ((P).src a)‖ +
        Real.sqrt (c * b) * ‖(P).J ((P).src a)‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hcol.1 (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_left hcol.2 (Real.sqrt_nonneg _))
    _ = (2 * Real.sqrt (c * b)) * ‖(P).J ((P).src a)‖ := by ring

theorem Surgery.mixed_lift (T : Surgery A B Cap Cyl)
    (hCompact : IsCompactOperator B.J) (h : T.MixedBounds) :
    ∃ U : IsoLink (P).D (Q).D, (∀ i, U.src ((P).src i) = (Q).src (T.U i)) ∧
      (∀ j, U.tgt ((P).tgt j) = (Q).tgt (T.V j)) := by
  obtain ⟨⟨b, hb, hsrc⟩, ⟨d, _, htgt⟩, hfull, c, hc, he⟩ := h
  have hd : DenseRange ((Q).src.comp T.U) := by
    intro x
    refine closure_mono ?_ ((Q).source_dense x)
    rintro _ ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := T.onto y
    exact ⟨z, rfl⟩
  obtain ⟨V, hV⟩ := core_bilateral (P).tgt ((Q).tgt.comp T.V) (P).target_dense hfull
    (mixed_joint _ _) d d (fun j => (htgt j).1) (fun j => (htgt j).2)
  have hDiff (a : ι × (∀ i, I i)) :
      (Q).D ((Q).src (T.U a)) - V ((P).D ((P).src a)) = (Q).tgt (T.E a) := by
    rw [(P).read, hV, (Q).read, LinearMap.comp_apply, ← map_sub]
    exact congrArg (Q).tgt (T.read a)
  have hm : 0 ≤ 2 * Real.sqrt (c * b) := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  obtain ⟨U, hU⟩ := graph_equivalence (P).J (P).D (Q).J (Q).D V (P).src ((Q).src.comp T.U)
    (P).source_dense hd (mixed_joint _ _) (fun i => (P).control _) (fun i => (Q).control _)
    hb hb hm (fun i => (hsrc i).1) (fun i => (hsrc i).2) (by
      intro a
      change ‖(Q).D ((Q).src (T.U a)) - V ((P).D ((P).src a))‖ ≤
        (2 * Real.sqrt (c * b)) * ‖(P).J ((P).src a)‖
      rw [hDiff]
      exact mixed_core_bound T c b hc hb (fun i => (hsrc i).1) he a)
  let H : (P).X →L[ℝ] (Q).Y :=
    (Q).D.comp U.toContinuousLinearMap - V.toContinuousLinearMap.comp (P).D
  have hRead (a : ι × (∀ i, I i)) : H ((P).src a) = (Q).tgt (T.E a) := by
    change (Q).D (U ((P).src a)) - V ((P).D ((P).src a)) = _
    rw [hU]
    exact hDiff a
  let L : (P).X →L[ℝ] (P).X := (includeMain A Cap).src.comp (projectMain A Cap).src
  let M : (P).X →L[ℝ] (P).X := ContinuousLinearMap.id ℝ (P).X - L
  have hL (a : ι × (∀ i, I i)) : L ((P).src a) = (P).src (a.1, 0) := by
    change (includeMain A Cap).src (A.src a.1) = _
    exact main_read A Cap a.1
  have hM (a : ι × (∀ i, I i)) : M ((P).src a) = (P).src (0, a.2) := by
    change (P).src a - L ((P).src a) = _
    rw [hL, ← map_sub]
    exact congrArg (P).src (Prod.ext (sub_self _) (sub_zero _))
  have hProj (a : ι' × (∀ i, I' i)) :
      (projectMain B Cyl).src ((Q).src a) = B.src a.1 := rfl
  have compactColumn (N : (P).X →L[ℝ] (P).X)
      (aN : (ι × (∀ i, I i)) → (ι × (∀ i, I i)))
      (hN : ∀ a, N ((P).src a) = (P).src (aN a))
      (hPure : ∀ a, (aN a).1 = 0 ∨ (aN a).2 = 0) :
      IsCompactOperator (H.comp N) := by
    let KN := B.J.comp ((projectMain B Cyl).src.comp (U.toContinuousLinearMap.comp N))
    have hKN : IsCompactOperator KN :=
      hCompact.comp_clm ((projectMain B Cyl).src.comp (U.toContinuousLinearMap.comp N))
    apply compact_mixed_on_core (H.comp N) KN hKN (P).src (P).source_dense ((P).J.comp N) c
    intro a
    change ‖H (N ((P).src a))‖ ^ 2 ≤ c * ‖(P).J (N ((P).src a))‖ *
      ‖B.J ((projectMain B Cyl).src (U (N ((P).src a))))‖
    rw [hN, hRead, hU, LinearMap.comp_apply, hProj]
    exact he (aN a) (hPure a)
  have hCL := compactColumn L (fun a => (a.1, 0)) hL (fun _ => Or.inr rfl)
  have hCR := compactColumn M (fun a => (0, a.2)) hM (fun _ => Or.inl rfl)
  have hH : H.comp L + H.comp M = H := by
    ext x
    change H (L x) + H (x - L x) = H x
    rw [← map_add, add_comm (L x) (x - L x), sub_add_cancel]
  have hCompactH : IsCompactOperator H := by
    rw [← hH]
    exact hCL.add hCR
  exact ⟨⟨U, V, hCompactH⟩, hU, hV⟩

theorem Surgery.reverse_mixed (T : Surgery A B Cap Cyl)
    (ha : A.D.IsFredholm) (hb : B.D.IsFredholm)
    (hCompact : IsCompactOperator B.J) (h : T.MixedBounds) (he : ∀ i, T.Escapes i) :
    (∀ i, Function.Bijective (Cyl i).D ∧ (Cyl i).D.index = 0) ∧
    (∀ i, (Cap i).D.IsFredholm) ∧
    B.D.index = A.D.index + ((Cap false).D.index + (Cap true).D.index) := by
  obtain ⟨R, hs, ht⟩ := T.mixed_lift hCompact h
  have hZ := fun i => T.escapes_bijective R hs ht ha i (he i)
  have hF (i : Bool) : (Cyl i).D.IsFredholm :=
    (ContinuousLinearEquiv.ofBijective (Cyl i).D (LinearMap.ker_eq_bot.mpr (hZ i).1.1)
      (LinearMap.range_eq_top.mpr (hZ i).1.2)).isFredholm
  obtain ⟨hQ, hq⟩ := assemble_fredholm B Cyl hb hF
  obtain ⟨hP, hp⟩ := R.symm.result hQ
  obtain ⟨_, hC, hsum⟩ := assemble_factors A Cap hP
  refine ⟨hZ, hC, ?_⟩
  rw [(hZ false).2, (hZ true).2, add_zero, add_zero] at hq
  exact hq.symm.trans (hp.symm.trans hsum)

#print axioms Surgery.MixedBounds
#print axioms Surgery.mixed_lift
#print axioms Surgery.reverse_mixed

end Knot036.Excision
end
