import MixedLink

/-! The reverse comparison from separate estimates on the main and cap columns. -/
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2100000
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

/-- The mixed energy estimate on the main column and each separate cap column. -/
def Surgery.SingleEstimate (T : Surgery A B Cap Cyl) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ a, (a.2 = 0 ∨ (a.1 = 0 ∧ (a.2 false = 0 ∨ a.2 true = 0))) →
    ‖(Q).tgt (T.E a)‖ ^ 2 ≤ c * ‖(P).J ((P).src a)‖ * ‖B.J (B.src (T.U a).1)‖

private def three_main (a : ι × (∀ i, I i)) : ι × (∀ i, I i) :=
  (a.1, 0)

private def three_cap (i : Bool) (a : ι × (∀ i, I i)) : ι × (∀ i, I i) :=
  (0, Pi.single i (a.2 i))

private theorem three_split (a : ι × (∀ i, I i)) :
    three_main a + three_cap false a + three_cap true a = a := by
  apply Prod.ext
  · change a.1 + 0 + 0 = a.1
    simp
  · funext i
    cases i <;> simp [three_main, three_cap]

private theorem three_cap_pure (i : Bool) (a : ι × (∀ i, I i)) :
    (three_cap i a).2 = 0 ∨
      ((three_cap i a).1 = 0 ∧ ((three_cap i a).2 false = 0 ∨ (three_cap i a).2 true = 0)) := by
  refine Or.inr ⟨rfl, ?_⟩
  cases i
  · exact Or.inr (by simp [three_cap])
  · exact Or.inl (by simp [three_cap])

private theorem three_main_value (a : ι × (∀ i, I i)) :
    ‖A.J (A.src a.1)‖ ≤ ‖(P).J ((P).src a)‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [value_norm_sq A Cap]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _)

private theorem three_main_input_le (a : ι × (∀ i, I i)) :
    ‖(P).J ((P).src (three_main a))‖ ≤ ‖(P).J ((P).src a)‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [three_main, value_norm_sq, Pi.zero_apply, map_zero, norm_zero,
    zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero, add_zero]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _)

private theorem three_cap_input_le (i : Bool) (a : ι × (∀ i, I i)) :
    ‖(P).J ((P).src (three_cap i a))‖ ≤ ‖(P).J ((P).src a)‖ := by
  let q (j : Bool) : ℝ := ‖(Cap j).J ((Cap j).src (a.2 j))‖ ^ 2
  have hRead : ‖(P).J ((P).src (three_cap i a))‖ ^ 2 = q i := by
    cases i <;> simp [three_cap, value_norm_sq, q]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [hRead, value_norm_sq A Cap]
  have hq : q i ≤ ∑ j, q j := Finset.single_le_sum (f := q) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  exact hq.trans (le_add_of_nonneg_left (sq_nonneg _))

private theorem three_joint {N X Y : Type*}
    [AddCommGroup N] [Module ℝ N] [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (a : N →ₗ[ℝ] X) (b : N →ₗ[ℝ] Y)
    (i j : N) (r : ℝ) :
    ∃ k, a k = a i + r • a j ∧ b k = b i + r • b j :=
  ⟨i + r • j, by rw [map_add, map_smul], by rw [map_add, map_smul]⟩

private theorem three_core_bound (T : Surgery A B Cap Cyl)
    (c b : ℝ) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hsrc : ∀ a, ‖(Q).J ((Q).src (T.U a))‖ ≤ b * ‖(P).J ((P).src a)‖)
    (he : ∀ a, (a.2 = 0 ∨ (a.1 = 0 ∧ (a.2 false = 0 ∨ a.2 true = 0))) →
      ‖(Q).tgt (T.E a)‖ ^ 2 ≤ c * ‖(P).J ((P).src a)‖ * ‖B.J (B.src (T.U a).1)‖)
    (a : ι × (∀ i, I i)) :
    ‖(Q).tgt (T.E a)‖ ≤ (3 * Real.sqrt (c*b)) * ‖(P).J ((P).src a)‖ := by
  let E := (Q).tgt.comp T.E
  let M := Real.sqrt (c*b)
  have hPure (x : ι × (∀ i, I i))
      (hx : x.2 = 0 ∨ (x.1 = 0 ∧ (x.2 false = 0 ∨ x.2 true = 0)))
      (hxNorm : ‖(P).J ((P).src x)‖ ≤ ‖(P).J ((P).src a)‖) :
      ‖E x‖ ≤ M * ‖(P).J ((P).src a)‖ := by
    have hClosed := (three_main_value (A := B) (Cap := Cyl) (T.U x)).trans (hsrc x)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hxNorm (Real.sqrt_nonneg _))
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    calc
      _ ≤ c * ‖(P).J ((P).src x)‖ * ‖B.J (B.src (T.U x).1)‖ := he x hx
      _ ≤ c * ‖(P).J ((P).src x)‖ * (b * ‖(P).J ((P).src x)‖) :=
        mul_le_mul_of_nonneg_left hClosed (mul_nonneg hc (norm_nonneg _))
      _ = _ := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hc hb)]
        ring
  let a₀ := three_main a
  let aI := three_cap false a
  let aO := three_cap true a
  have h₀ := hPure a₀ (Or.inl rfl) (three_main_input_le (A := A) (Cap := Cap) a)
  have hI := hPure aI (three_cap_pure false a) (three_cap_input_le (A := A) (Cap := Cap) false a)
  have hO := hPure aO (three_cap_pure true a) (three_cap_input_le (A := A) (Cap := Cap) true a)
  have hSplit : E a = E a₀ + E aI + E aO := by
    calc
      E a = E ((a₀+aI)+aO) := congrArg E (three_split a).symm
      _ = _ := by rw [map_add E, map_add E]
  change ‖E a‖ ≤ (3*M) * ‖(P).J ((P).src a)‖
  calc
    _ = ‖E a₀ + E aI + E aO‖ := congrArg (fun y : (Q).Y => ‖y‖) hSplit
    _ ≤ ‖E a₀‖ + ‖E aI‖ + ‖E aO‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ M * ‖(P).J ((P).src a)‖ + M * ‖(P).J ((P).src a)‖ + M * ‖(P).J ((P).src a)‖ :=
      add_le_add (add_le_add h₀ hI) hO
    _ = _ := by ring

private theorem three_column_lift (T : Surgery A B Cap Cyl)
    (hCompact : IsCompactOperator B.J)
    (hsrc : comparable (fun a => (P).J ((P).src a)) (fun a => (Q).J ((Q).src (T.U a))))
    (htgt : comparable (P).tgt ((Q).tgt.comp T.V))
    (hfull : DenseRange ((Q).tgt.comp T.V)) (hSingle : T.SingleEstimate) :
    ∃ U : IsoLink (P).D (Q).D, (∀ i, U.src ((P).src i) = (Q).src (T.U i)) ∧
      (∀ j, U.tgt ((P).tgt j) = (Q).tgt (T.V j)) := by
  obtain ⟨b, hb, hs⟩ := hsrc
  obtain ⟨d, _, ht⟩ := htgt
  obtain ⟨c, hc, he⟩ := hSingle
  have hd : DenseRange ((Q).src.comp T.U) := by
    intro x
    refine closure_mono ?_ ((Q).source_dense x)
    rintro _ ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := T.onto y
    exact ⟨z, rfl⟩
  obtain ⟨V, hV⟩ := core_bilateral (P).tgt ((Q).tgt.comp T.V) (P).target_dense hfull
    (three_joint _ _) d d (fun j => (ht j).1) (fun j => (ht j).2)
  have hDiff (a : ι × (∀ i, I i)) :
      (Q).D ((Q).src (T.U a)) - V ((P).D ((P).src a)) = (Q).tgt (T.E a) := by
    rw [(P).read, hV, (Q).read, LinearMap.comp_apply, ← map_sub]
    exact congrArg (Q).tgt (T.read a)
  have hm : 0 ≤ 3 * Real.sqrt (c*b) := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  obtain ⟨U, hU⟩ := graph_equivalence (P).J (P).D (Q).J (Q).D V (P).src ((Q).src.comp T.U)
    (P).source_dense hd (three_joint _ _) (fun i => (P).control _) (fun i => (Q).control _)
    hb hb hm (fun i => (hs i).1) (fun i => (hs i).2) (by
      intro a
      change ‖(Q).D ((Q).src (T.U a)) - V ((P).D ((P).src a))‖ ≤
        (3 * Real.sqrt (c*b)) * ‖(P).J ((P).src a)‖
      rw [hDiff]
      exact three_core_bound T c b hc hb (fun i => (hs i).1) he a)
  let H : (P).X →L[ℝ] (Q).Y :=
    (Q).D.comp U.toContinuousLinearMap - V.toContinuousLinearMap.comp (P).D
  have hRead (a : ι × (∀ i, I i)) : H ((P).src a) = (Q).tgt (T.E a) := by
    change (Q).D (U ((P).src a)) - V ((P).D ((P).src a)) = _
    rw [hU]
    exact hDiff a
  let L : (P).X →L[ℝ] (P).X := (includeMain A Cap).src.comp (projectMain A Cap).src
  let N (i : Bool) : (P).X →L[ℝ] (P).X :=
    (includeSide A Cap i).src.comp (projectSide A Cap i).src
  have hL (a : ι × (∀ i, I i)) : L ((P).src a) = (P).src (three_main a) := by
    change (includeMain A Cap).src (A.src a.1) = _
    exact main_read A Cap a.1
  have hN (i : Bool) (a : ι × (∀ j, I j)) :
      N i ((P).src a) = (P).src (three_cap i a) := by
    have hProj : (projectSide A Cap i).src ((P).src a) = (Cap i).src (a.2 i) := by
      cases i <;> rfl
    exact (congrArg (includeSide A Cap i).src hProj).trans (side_read A Cap i (a.2 i))
  have hProj (a : ι' × (∀ i, I' i)) :
      (projectMain B Cyl).src ((Q).src a) = B.src a.1 := rfl
  have hCompactColumn (R : (P).X →L[ℝ] (P).X)
      (aR : (ι × (∀ i, I i)) → (ι × (∀ i, I i)))
      (hR : ∀ a, R ((P).src a) = (P).src (aR a))
      (hPure : ∀ a, (aR a).2 = 0 ∨
        ((aR a).1 = 0 ∧ ((aR a).2 false = 0 ∨ (aR a).2 true = 0))) :
      IsCompactOperator (H.comp R) := by
    let KR := B.J.comp ((projectMain B Cyl).src.comp (U.toContinuousLinearMap.comp R))
    have hKR : IsCompactOperator KR :=
      hCompact.comp_clm ((projectMain B Cyl).src.comp (U.toContinuousLinearMap.comp R))
    apply compact_mixed_on_core (H.comp R) KR hKR (P).src (P).source_dense ((P).J.comp R) c
    intro a
    change ‖H (R ((P).src a))‖ ^ 2 ≤ c * ‖(P).J (R ((P).src a))‖ *
      ‖B.J ((projectMain B Cyl).src (U (R ((P).src a))))‖
    rw [hR, hRead, hU, LinearMap.comp_apply, hProj]
    exact he (aR a) (hPure a)
  have hCL := hCompactColumn L three_main hL (fun _ => Or.inl rfl)
  have hCN (i : Bool) : IsCompactOperator (H.comp (N i)) :=
    hCompactColumn (N i) (three_cap i) (hN i) (three_cap_pure i)
  let Hsum := H.comp L + H.comp (N false) + H.comp (N true)
  have hOnCore : Set.range (P).src ⊆ {x | Hsum x = H x} := by
    rintro _ ⟨a, rfl⟩
    change H (L ((P).src a)) + H (N false ((P).src a)) + H (N true ((P).src a)) = H ((P).src a)
    rw [hL a, hN false a, hN true a, ← map_add H, ← map_add H,
      ← map_add (P).src, ← map_add (P).src, three_split]
  have hH : Hsum = H := by
    apply ContinuousLinearMap.ext
    intro x
    exact closure_minimal hOnCore (isClosed_eq Hsum.continuous H.continuous) ((P).source_dense x)
  have hCompactH : IsCompactOperator H := by
    rw [← hH]
    exact (hCL.add (hCN false)).add (hCN true)
  exact ⟨⟨U, V, hCompactH⟩, hU, hV⟩

/-- Reverse excision with one compact estimate for each of the three actual columns. -/
theorem Surgery.reverse_single (T : Surgery A B Cap Cyl)
    (ha : A.D.IsFredholm) (hb : B.D.IsFredholm) (hCompact : IsCompactOperator B.J)
    (hsrc : comparable (fun a => (P).J ((P).src a)) (fun a => (Q).J ((Q).src (T.U a))))
    (htgt : comparable (P).tgt ((Q).tgt.comp T.V))
    (hfull : DenseRange ((Q).tgt.comp T.V))
    (hSingle : T.SingleEstimate) (he : ∀ i, T.Escapes i) :
    (∀ i, Function.Bijective (Cyl i).D ∧ (Cyl i).D.index = 0) ∧
    (∀ i, (Cap i).D.IsFredholm) ∧
    B.D.index = A.D.index + ((Cap false).D.index + (Cap true).D.index) := by
  obtain ⟨R, hs, ht⟩ := three_column_lift T hCompact hsrc htgt hfull hSingle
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

#print axioms Surgery.SingleEstimate
#print axioms Surgery.reverse_single

end Knot036.Excision
end
