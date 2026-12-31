import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal

noncomputable section

open Set Function
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise Matrix

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.OriginalReflectedCyclicPrincipalHasTheSameSignedFourRows

open private signedPrincipal_row from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal

private abbrev Two := V [⋀^Fin 2]→L[ℝ] ℝ
private def frame := EuclideanSpace.basisFun (Fin 4) ℝ

private def first : Fin 4 → Fin 4 := ![1,0,0,0]
private def middle : Fin 4 → Fin 4 := ![2,3,1,2]
private def lastIndex : Fin 4 → Fin 4 := ![3,2,3,1]
private def reflect (i : Fin 4) : ℝ := if i = 0 then 1 else -1

private def entry (F : Two) (i j : Fin 4) : ℝ := F ![frame i,frame j]

private theorem flip_entry (F : Two) (i j : Fin 4) :
    entry F i j = -entry F j i := by
  have h : (![frame j,frame i] : Fin 2 → V) ∘ Equiv.swap 0 1 =
      ![frame i,frame j] := by
    funext k
    fin_cases k <;> rfl
  change F.toAlternatingMap ![frame i,frame j] = -F.toAlternatingMap ![frame j,frame i]
  rw [← h]
  exact F.toAlternatingMap.map_swap _ (by decide : (0 : Fin 2) ≠ 1)

private def readPair (F : Two) (l : Fin 6) : ℝ :=
  entry F (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond l)

private theorem complement_twice :
    ∀ l : Fin 6, ASDGeometry.complementaryPair (ASDGeometry.complementaryPair l) = l := by
  decide

private theorem first_half :
    ∀ q : Fin 3, (pair3 q).val < 3 := by
  decide

private theorem second_half :
    ∀ q : Fin 3, ¬(ASDGeometry.complementaryPair (pair3 q)).val < 3 := by
  decide

private def delta (j r : Fin 4) : ℝ := if j = r then 1 else 0

private theorem select_value (j r : Fin 4) (x : ℝ) :
    (if j = r then x else 0) = delta j r * x := by
  by_cases h : j = r <;> simp [delta,h]

private def cyclic (F : Two) (i j : Fin 4) : ℝ :=
  (if j = first i then entry F (middle i) (lastIndex i) else 0) -
    (if j = middle i then entry F (first i) (lastIndex i) else 0) +
    (if j = lastIndex i then entry F (first i) (middle i) else 0)

private def contraction (F : Two) (c : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  c (first i) * entry F (middle i) (lastIndex i) -
    c (middle i) * entry F (first i) (lastIndex i) +
    c (lastIndex i) * entry F (first i) (middle i)

private theorem cyclic_is_contraction (F : Two) (i j : Fin 4) :
    cyclic F i j = contraction F (delta j) i := by
  unfold cyclic contraction
  rw [select_value, select_value, select_value]

private def determinant (c e : Fin 4 → ℝ) (p q : Fin 4) : ℝ :=
  c p * e q - c q * e p

private theorem determinant_delta (j k p q : Fin 4) :
    ((if j = p ∧ k = q then (1 : ℝ) else 0) -
      (if j = q ∧ k = p then 1 else 0)) = determinant (delta j) (delta k) p q := by
  have h (a b : Fin 4) :
      (if j = a ∧ k = b then (1 : ℝ) else 0) = delta j a * delta k b := by
    by_cases ha : j = a <;> simp [delta,ha]
  exact congrArg₂ (· - ·) (h p q) (h q p)

private def minor (j k : Fin 4) (l : Fin 6) : ℝ :=
  determinant (delta j) (delta k) (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond l)

/-- At the identity both terms in the Hodge sum are single evaluations.
The orientation belongs to the output row indexed by q. -/
private theorem raw_exterior (s : ℝ) (q : Fin 3) (j k : Fin 4) :
    signedRaw 1 (-s) q.succ j k =
      minor j k (pair3 q) - s * minor j k (ASDGeometry.complementaryPair (pair3 q)) := by
  simp only [signedRaw, Fin.cases_succ, determinant_delta,
    FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient_exact.2.1]
  change (∑ l : Fin 6, ((if l = pair3 q then (1 : ℝ) else 0) +
    -s * (if l = ASDGeometry.complementaryPair (pair3 q) then 1 else 0)) *
      minor j k l) = _
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  simp [ite_mul, sub_eq_add_neg]

private theorem raw_trace (s : ℝ) (j k : Fin 4) :
    signedRaw 1 (-s) 0 j k = delta j k := by
  simp [signedRaw, Matrix.one_apply, delta]

private theorem raw_one (s : ℝ) (j k : Fin 4) :
    signedRaw 1 (-s) 1 j k =
      determinant (delta j) (delta k) 0 1 - s * determinant (delta j) (delta k) 2 3 :=
  raw_exterior s 0 j k

private theorem raw_two (s : ℝ) (j k : Fin 4) :
    signedRaw 1 (-s) 2 j k =
      determinant (delta j) (delta k) 0 2 - s * determinant (delta j) (delta k) 3 1 :=
  raw_exterior s 1 j k

private theorem raw_three (s : ℝ) (j k : Fin 4) :
    signedRaw 1 (-s) 3 j k =
      determinant (delta j) (delta k) 0 3 - s * determinant (delta j) (delta k) 1 2 :=
  raw_exterior s 2 j k

private theorem pair_selector (t q : Fin 3) :
    (if pair3 q = pair3 t then (1 : ℝ) else 0) = delta t.succ q.succ := by
  have h : pair3 q = pair3 t ↔ t.succ = q.succ := by
    exact (show ∀ a b : Fin 3, pair3 b = pair3 a ↔ a.succ = b.succ by decide) t q
  simp only [delta,h]

private theorem no_mixed_pair (q t : Fin 3) :
    ASDGeometry.complementaryPair (pair3 q) ≠ pair3 t := by
  intro h
  exact second_half q (h.symm ▸ first_half t)

/-- Six entries of an actual normalized column. The last three use
the order 23, 31, 12 fixed by the physical Hodge coefficient. -/
private theorem normalized_entries (s : ℝ) (t : Fin 3) (F : Two)
    (hF : ∀ l, readPair F l = (if l = pair3 t then 1 else 0) +
      s * (if ASDGeometry.complementaryPair l = pair3 t then 1 else 0)) :
    entry F 0 1 = delta t.succ 1 ∧
    entry F 0 2 = delta t.succ 2 ∧
    entry F 0 3 = delta t.succ 3 ∧
    entry F 2 3 = s * delta t.succ 1 ∧
    entry F 3 1 = s * delta t.succ 2 ∧
    entry F 1 2 = s * delta t.succ 3 := by
  have left (q : Fin 3) : readPair F (pair3 q) = delta t.succ q.succ := by
    rw [hF, ite_eq_right (no_mixed_pair q t), pair_selector, mul_zero, add_zero]
  have right (q : Fin 3) :
      readPair F (ASDGeometry.complementaryPair (pair3 q)) = s * delta t.succ q.succ := by
    rw [hF, complement_twice, ite_eq_right (no_mixed_pair q t), pair_selector, zero_add]
  exact ⟨left 0, left 1, left 2, right 0, right 1, right 2⟩

private theorem row_zero (F : Two) (c : Fin 4 → ℝ) :
    contraction F c 0 =
      c 1 * entry F 2 3 - c 2 * entry F 1 3 + c 3 * entry F 1 2 := by
  rfl

private theorem row_one (F : Two) (c : Fin 4 → ℝ) :
    contraction F c 1 =
      c 0 * -entry F 2 3 - c 3 * entry F 0 2 + c 2 * entry F 0 3 := by
  change c 0 * entry F 3 2 - c 3 * entry F 0 2 + c 2 * entry F 0 3 = _
  rw [flip_entry F 3 2]

private theorem row_two (F : Two) (c : Fin 4 → ℝ) :
    contraction F c 2 =
      c 0 * -entry F 3 1 - c 1 * entry F 0 3 + c 3 * entry F 0 1 := by
  change c 0 * entry F 1 3 - c 1 * entry F 0 3 + c 3 * entry F 0 1 = _
  rw [flip_entry F 1 3]

private theorem row_three (F : Two) (c : Fin 4 → ℝ) :
    contraction F c 3 =
      c 0 * -entry F 1 2 - c 2 * entry F 0 1 + c 1 * entry F 0 2 := by
  change c 0 * entry F 2 1 - c 2 * entry F 0 1 + c 1 * entry F 0 2 = _
  rw [flip_entry F 2 1]

private theorem spatial_trace (j : Fin 4) (t : Fin 3) :
    delta j 1 * delta t.succ 1 + delta j 2 * delta t.succ 2 +
      delta j 3 * delta t.succ 3 = delta j t.succ := by
  fin_cases t <;> norm_num [delta]

private theorem spatial_column (s : ℝ) (hs : s = 1 ∨ s = -1)
    (t : Fin 3) (F : Two)
    (hF : ∀ l, readPair F l = (if l = pair3 t then 1 else 0) +
      s * (if ASDGeometry.complementaryPair l = pair3 t then 1 else 0))
    (i j : Fin 4) :
    reflect i * s * cyclic F i j = signedRaw 1 (-s) i j t.succ := by
  obtain ⟨h01,h02,h03,h23,h31,h12⟩ := normalized_entries s t F hF
  have h0 : delta t.succ 0 = 0 := ite_eq_right (Fin.succ_ne_zero t)
  rw [cyclic_is_contraction]
  fin_cases i
  · change 1 * s * contraction F (delta j) 0 = signedRaw 1 (-s) 0 j t.succ
    rw [row_zero, flip_entry F 1 3, h23,h31,h12, raw_trace, ← spatial_trace]
    rcases hs with rfl | rfl <;> ring
  · change -1 * s * contraction F (delta j) 1 = signedRaw 1 (-s) 1 j t.succ
    rw [row_one,h23,h02,h03,raw_one]
    unfold determinant
    rw [h0]
    rcases hs with rfl | rfl <;> ring
  · change -1 * s * contraction F (delta j) 2 = signedRaw 1 (-s) 2 j t.succ
    rw [row_two,h31,h03,h01,raw_two]
    unfold determinant
    rw [h0]
    rcases hs with rfl | rfl <;> ring
  · change -1 * s * contraction F (delta j) 3 = signedRaw 1 (-s) 3 j t.succ
    rw [row_three,h12,h01,h02,raw_three]
    unfold determinant
    rw [h0]
    rcases hs with rfl | rfl <;> ring

private theorem scalar_column (s : ℝ) (i j : Fin 4) :
    reflect i * (if i = j then 1 else 0) = signedRaw 1 (-s) i j 0 := by
  fin_cases i
  · change 1 * (if (0 : Fin 4) = j then 1 else 0) = signedRaw 1 (-s) 0 j 0
    rw [raw_trace]
    simp [delta, eq_comm]
  · change -1 * (if (1 : Fin 4) = j then 1 else 0) = signedRaw 1 (-s) 1 j 0
    rw [raw_one]
    norm_num [determinant, delta, eq_comm]
    split <;> simp
  · change -1 * (if (2 : Fin 4) = j then 1 else 0) = signedRaw 1 (-s) 2 j 0
    rw [raw_two]
    norm_num [determinant, delta, eq_comm]
    split <;> simp
  · change -1 * (if (3 : Fin 4) = j then 1 else 0) = signedRaw 1 (-s) 3 j 0
    rw [raw_three]
    norm_num [determinant, delta, eq_comm]
    split <;> simp

/-- Reflected cyclic coefficients retain the scalar trace and the three
signed exterior rows, on each of the three colour components. -/
theorem reflected_cyclic_principal_has_the_same_signed_four_rows :
    ∀ s : ℝ, s = 1 ∨ s = -1 →
  ∀ B : Fin 3 → V [⋀^Fin 2]→L[ℝ] ℝ,
  let b := EuclideanSpace.basisFun (Fin 4) ℝ;
  let a : Fin 4 → Fin 4 := ![1,0,0,0];
  let d : Fin 4 → Fin 4 := ![2,3,1,2];
  let u : Fin 4 → Fin 4 := ![3,2,3,1];
  let R := fun i : Fin 4 => if i = 0 then (1 : ℝ) else -1;
  (∀ t l, B t ![b (ASDGeometry.pairFirst l), b (ASDGeometry.pairSecond l)] =
    (if l = pair3 t then 1 else 0) +
      s * (if ASDGeometry.complementaryPair l = pair3 t then 1 else 0)) →
  let Q := fun t (i j : Fin 4) =>
    (if j = a i then B t ![b (d i),b (u i)] else 0) -
    (if j = d i then B t ![b (a i),b (u i)] else 0) +
    (if j = u i then B t ![b (a i),b (d i)] else 0);
  let P := fun (i j k : Fin 4) => Fin.cases
    (R i * (if i = j then 1 else 0)) (fun t => R i * s * Q t i j) k;
  (∀ i j k, P i j k = signedRaw 1 (-s) i j k) ∧
  (∀ j (z : C) (h : Fin 3) (i : Fin 4),
    (signedPrincipal 1 (-s) j z).ofLp (h,i) = ∑ k : Fin 4, P i j k * z.ofLp (h,k)) := by
  intro s hs B b a d u R hB Q P
  have hP : ∀ i j k, P i j k = signedRaw 1 (-s) i j k := by
    intro i j k
    refine Fin.cases ?_ (fun t => ?_) k
    · exact scalar_column s i j
    · exact spatial_column s hs t (B t) (hB t) i j
  refine ⟨hP, ?_⟩
  intro j z h i
  rw [signedPrincipal_row 1 (-s) j i h z]
  apply Finset.sum_congr rfl
  intro k _
  rw [hP]

private theorem checkedExpected :
  ∀ s : ℝ, s = 1 ∨ s = -1 →
  ∀ B : Fin 3 → V [⋀^Fin 2]→L[ℝ] ℝ,
  let b := EuclideanSpace.basisFun (Fin 4) ℝ;
  let a : Fin 4 → Fin 4 := ![1,0,0,0];
  let d : Fin 4 → Fin 4 := ![2,3,1,2];
  let u : Fin 4 → Fin 4 := ![3,2,3,1];
  let R := fun i : Fin 4 => if i = 0 then (1 : ℝ) else -1;
  (∀ t l, B t ![b (ASDGeometry.pairFirst l), b (ASDGeometry.pairSecond l)] =
    (if l = pair3 t then 1 else 0) +
      s * (if ASDGeometry.complementaryPair l = pair3 t then 1 else 0)) →
  let Q := fun t (i j : Fin 4) =>
    (if j = a i then B t ![b (d i),b (u i)] else 0) -
    (if j = d i then B t ![b (a i),b (u i)] else 0) +
    (if j = u i then B t ![b (a i),b (d i)] else 0);
  let P := fun (i j k : Fin 4) => Fin.cases
    (R i * (if i = j then 1 else 0)) (fun t => R i * s * Q t i j) k;
  (∀ i j k, P i j k = signedRaw 1 (-s) i j k) ∧
  (∀ j (z : C) (h : Fin 3) (i : Fin 4),
    (signedPrincipal 1 (-s) j z).ofLp (h,i) = ∑ k : Fin 4, P i j k * z.ofLp (h,k)) := reflected_cyclic_principal_has_the_same_signed_four_rows

end KnotHolonomy.ProofExecution20261113.OriginalReflectedCyclicPrincipalHasTheSameSignedFourRows
