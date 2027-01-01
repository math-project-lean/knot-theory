import KnotHolonomy.ProofExecution20261113.OriginalExactCorrectionDifferentiatesTheCutoffOnThePlane

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 300000

open Set Filter Function Knot036.Chart
open KnotHolonomy.FullContracts20261013 ASDGeometry
open scoped ContDiff Topology

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedPlaneCutoffRealizesTheFourDefectRows

/- The first three slots contain the radial correction. In the
   other three slots both derivatives of the cutoff vanish.
   Keep complex equalities until after the six slots are known. -/
private theorem read_pairs
    (f : Fin 4 → Plane) (a Z : Plane [⋀^Fin 2]→L[ℝ] ℂ)
    (b : Plane [⋀^Fin 1]→L[ℝ] ℂ) (L : Plane →L[ℝ] ℝ)
    (d ρ σ : ℝ) (A B₀ : EuclideanSpace ℝ (Fin 3))
    (hL : L (f 0) = -(σ * ρ))
    (hs : ∀ i : Fin 3, L (f i.succ) = 0)
    (hz : ∀ i : Fin 3, Z ![f 0,f i.succ] = (A i : ℂ))
    (hsp : ∀ i : Fin 3,
      ![Z ![f 2,f 3],Z ![f 3,f 1],Z ![f 1,f 2]] i = (A i : ℂ))
    (hb : ∀ i : Fin 3, b ![f i.succ] = (B₀ i : ℂ))
    (hp : ∀ j : Fin 6,
      let u := f (ASDGeometry.pairFirst j)
      let v := f (ASDGeometry.pairSecond j)
      a ![u,v] = d • Z ![u,v] + L u • b ![v] - L v • b ![u]) :
    let V := EuclideanSpace ℝ (Fin 3)
    let six : V → V → EuclideanSpace ℝ (Fin 6) := fun u v =>
      WithLp.toLp 2 ![u 0,u 1,u 2,v 0,v 1,v 2]
    let rows := fun j : Fin 6 =>
      a ![f (ASDGeometry.pairFirst j),f (ASDGeometry.pairSecond j)]
    (∀ j, rows j = ((six (d • A - (σ * ρ) • B₀) (d • A) j : ℝ) : ℂ)) ∧
    (WithLp.toLp 2 (fun j => (rows j).re) : EuclideanSpace ℝ (Fin 6)) =
      six (d • A - (σ * ρ) • B₀) (d • A) := by
  intro V six rows
  have mixed (i : Fin 3) :
      a ![f 0,f i.succ] = ((d * A i - σ * ρ * B₀ i : ℝ) : ℂ) := by
    have hi : a ![f 0,f i.succ] =
        d • Z ![f 0,f i.succ] + L (f 0) • b ![f i.succ] -
          L (f i.succ) • b ![f 0] := by
      fin_cases i
      · exact hp 0
      · exact hp 1
      · exact hp 2
    rw [hi, hL, hs, hz, hb, zero_smul, sub_zero, neg_smul, ← sub_eq_add_neg]
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_mul]
  have h₁ : L (f 1) = 0 := hs 0
  have h₂ : L (f 2) = 0 := hs 1
  have h₃ : L (f 3) = 0 := hs 2
  have space (i : Fin 3) :
      ![a ![f 2,f 3],a ![f 3,f 1],a ![f 1,f 2]] i = ((d * A i : ℝ) : ℂ) := by
    have evaluate :
        ![a ![f 2,f 3],a ![f 3,f 1],a ![f 1,f 2]] i =
          d • ![Z ![f 2,f 3],Z ![f 3,f 1],Z ![f 1,f 2]] i := by
      have plain (u v : Plane) (hu : L u = 0) (hv : L v = 0)
          (he : a ![u,v] = d • Z ![u,v] + L u • b ![v] - L v • b ![u]) :
          a ![u,v] = d • Z ![u,v] := by
        rw [he, hu, hv, zero_smul, zero_smul, add_zero, sub_zero]
      fin_cases i
      · exact plain (f 2) (f 3) h₂ h₃ (hp 3)
      · exact plain (f 3) (f 1) h₃ h₁ (hp 4)
      · exact plain (f 1) (f 2) h₁ h₂ (hp 5)
    rw [evaluate, hsp, Complex.real_smul, Complex.ofReal_mul]
  have all_rows (j : Fin 6) :
      rows j = ((six (d • A - (σ * ρ) • B₀) (d • A) j : ℝ) : ℂ) := by
    fin_cases j
    · exact mixed 0
    · exact mixed 1
    · exact mixed 2
    · exact space 0
    · exact space 1
    · exact space 2
  refine ⟨all_rows, ?_⟩
  ext j
  change (rows j).re = _
  rw [all_rows, Complex.ofReal_re]

/- In a mixed triple the two spatial slots occur in reverse order.
   This transposition and the minus sign in the radial derivative
   together produce the plus sign in the correction. -/
private theorem read_triples
    (f : Fin 4 → Plane) (H T : Plane [⋀^Fin 3]→L[ℝ] ℂ)
    (Z E : Plane [⋀^Fin 2]→L[ℝ] ℂ) (L : Plane →L[ℝ] ℝ)
    (d ρ σ : ℝ) (A C : EuclideanSpace ℝ (Fin 3)) (W : Fin 4 → ℝ)
    (hL : L (f 0) = -(σ * ρ))
    (hs : ∀ i : Fin 3, L (f i.succ) = 0)
    (hA : ∀ i : Fin 3,
      ![Z ![f 2,f 3],Z ![f 3,f 1],Z ![f 1,f 2]] i = (A i : ℂ))
    (hC : ∀ i : Fin 3,
      ![E ![f 2,f 3],E ![f 3,f 1],E ![f 1,f 2]] i = (C i : ℂ))
    (hW : ∀ j : Fin 4,
      ![T ![f 1,f 2,f 3],T ![f 0,f 3,f 2],
        T ![f 0,f 1,f 3],T ![f 0,f 2,f 1]] j = (W j : ℂ))
    (ht : ∀ u v w : Plane,
      H ![u,v,w] = d • T ![u,v,w] +
        L u • (Z - E) ![v,w] + L v • (Z - E) ![w,u] + L w • (Z - E) ![u,v]) :
    let D : Fin 4 → ℝ := Fin.cons (d * W 0)
      (fun i : Fin 3 => d * W i.succ + σ * ρ * (A i - C i))
    ∀ j : Fin 4,
      ![H ![f 1,f 2,f 3],H ![f 0,f 3,f 2],
        H ![f 0,f 1,f 3],H ![f 0,f 2,f 1]] j = (D j : ℂ) := by
  intro D
  have h₁ : L (f 1) = 0 := hs 0
  have h₂ : L (f 2) = 0 := hs 1
  have h₃ : L (f 3) = 0 := hs 2
  have pure : H ![f 1,f 2,f 3] = ((d * W 0 : ℝ) : ℂ) := by
    have h₀ : T ![f 1,f 2,f 3] = (W 0 : ℂ) := hW 0
    rw [ht, h₀, h₁, h₂, h₃]
    simp only [zero_smul, add_zero, Complex.real_smul, Complex.ofReal_mul]
  have mixed (i : Fin 3) (u v : Plane) (hu : L u = 0) (hv : L v = 0)
      (ha : Z ![u,v] = (A i : ℂ)) (he : E ![u,v] = (C i : ℂ))
      (hw : T ![f 0,v,u] = (W i.succ : ℂ)) :
      H ![f 0,v,u] = ((d * W i.succ + σ * ρ * (A i - C i) : ℝ) : ℂ) := by
    have swap : (![u,v] : Fin 2 → Plane) ∘ Equiv.swap 0 1 = ![v,u] := by
      funext j
      fin_cases j <;> rfl
    have reverse : (Z - E) ![v,u] = -((A i : ℂ) - (C i : ℂ)) := by
      calc
        (Z - E) ![v,u] = -(Z - E) ![u,v] := by
          rw [← swap]
          exact (Z - E).map_swap (v := ![u,v]) (i := 0) (j := 1) (by decide)
        _ = -((A i : ℂ) - (C i : ℂ)) := by
          change -(Z ![u,v] - E ![u,v]) = _
          rw [ha, he]
    rw [ht, hw, hL, hu, hv, reverse, neg_smul, smul_neg, neg_neg]
    simp only [zero_smul, add_zero, Complex.real_smul, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_sub]
  intro j
  fin_cases j
  · exact pure
  · exact mixed 0 (f 2) (f 3) h₂ h₃ (hA 0) (hC 0) (hW 1)
  · exact mixed 1 (f 3) (f 1) h₃ h₁ (hA 1) (hC 1) (hW 2)
  · exact mixed 2 (f 1) (f 2) h₁ h₂ (hA 2) (hC 2) (hW 3)

/- Relate the chosen ordered triples to the increasing lists left by
   removeNth. Two of the four norms require a transposition. -/
private theorem omitted_norms
    (f : Fin 4 → Plane) (H : Plane [⋀^Fin 3]→L[ℝ] ℂ)
    (D : Fin 4 → ℝ)
    (hr : ∀ j : Fin 4,
      ![H ![f 1,f 2,f 3],H ![f 0,f 3,f 2],
        H ![f 0,f 1,f 3],H ![f 0,f 2,f 1]] j = (D j : ℂ)) :
    (∑ j : Fin 4, ‖H (j.removeNth f)‖ ^ 2) = ∑ j : Fin 4, (D j) ^ 2 := by
  have flip (u v w : Plane) :
      ‖H ![u,v,w]‖ = ‖H ![u,w,v]‖ := by
    have sw : (![u,w,v] : Fin 3 → Plane) ∘ Equiv.swap 1 2 = ![u,v,w] := by
      funext i
      fin_cases i <;> rfl
    have neg : H ![u,v,w] = -H ![u,w,v] := by
      rw [← sw]
      exact H.map_swap (v := ![u,w,v]) (i := 1) (j := 2) (by decide)
    rw [neg, norm_neg]
  have h₀ : (0 : Fin 4).removeNth f = ![f 1,f 2,f 3] := by
    funext i
    fin_cases i <;> rfl
  have h₁ : (1 : Fin 4).removeNth f = ![f 0,f 2,f 3] := by
    funext i
    fin_cases i <;> rfl
  have h₂ : (2 : Fin 4).removeNth f = ![f 0,f 1,f 3] := by
    funext i
    fin_cases i <;> rfl
  have h₃ : (3 : Fin 4).removeNth f = ![f 0,f 1,f 2] := by
    funext i
    fin_cases i <;> rfl
  have read (j : Fin 4) : ‖H (j.removeNth f)‖ = ‖(D j : ℂ)‖ := by
    rw [← hr j]
    fin_cases j
    · change ‖H ((0 : Fin 4).removeNth f)‖ = ‖H ![f 1,f 2,f 3]‖
      rw [h₀]
    · change ‖H ((1 : Fin 4).removeNth f)‖ = ‖H ![f 0,f 3,f 2]‖
      rw [h₁, flip]
    · change ‖H ((2 : Fin 4).removeNth f)‖ = ‖H ![f 0,f 1,f 3]‖
      rw [h₂]
    · change ‖H ((3 : Fin 4).removeNth f)‖ = ‖H ![f 0,f 2,f 1]‖
      rw [h₃, flip]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [read, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/- Only this last estimate needs the unit sign assumption. The
   equality of the four ordered components holds for arbitrary σ. -/
private theorem defect_square
    (A C : EuclideanSpace ℝ (Fin 3)) (W : Fin 4 → ℝ)
    (d ρ σ : ℝ) (hσ : σ ^ 2 = 1) :
    let D : Fin 4 → ℝ := Fin.cons (d * W 0)
      (fun i : Fin 3 => d * W i.succ + σ * ρ * (A i - C i))
    (∑ j : Fin 4, (D j) ^ 2) ≤
      2 * (d ^ 2 * (∑ j : Fin 4, (W j) ^ 2) + ‖ρ • (A - C)‖ ^ 2) := by
  intro D
  let e : Fin 4 → ℝ := Fin.cons 0
    (fun i : Fin 3 => σ * ρ * (A i - C i))
  have split (j : Fin 4) : D j = d * W j + e j := by
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [D, e, Fin.cons_zero, add_zero]
    · simp only [D, e, Fin.cons_succ]
  have mass : (∑ j : Fin 4, (e j) ^ 2) = ‖ρ • (A - C)‖ ^ 2 := by
    rw [Fin.sum_univ_succ, EuclideanSpace.real_norm_sq_eq]
    simp only [e, Fin.cons_zero, Fin.cons_succ, zero_pow (by decide : 2 ≠ 0), zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (σ * ρ * (A i - C i)) ^ 2 = (ρ * (A i - C i)) ^ 2
    rw [mul_assoc, mul_pow, hσ, one_mul]
  have est (u v : ℝ) : (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by
    nlinarith [sq_nonneg (u - v)]
  calc
    _ ≤ ∑ j : Fin 4, 2 * ((d * W j) ^ 2 + (e j) ^ 2) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [split]
      exact est _ _
    _ = _ := by
      rw [← mass]
      simp only [mul_pow, ← Finset.mul_sum, Finset.sum_add_distrib]

/-- Actual six-slot and four-slot readings of the corrected cutoff.
The assumptions only specify the real lifts in the slots needed
for the four defects. No component of B in the radial direction
and no radial component of dB is prescribed. -/
theorem signed_plane_cutoff_realizes_the_four_defect_rows :
  ∀ (U : Set Plane), IsOpen U →
    ∀ (l : Plane → ℝ) (Z : Plane → Plane [⋀^Fin 2]→L[ℝ] ℂ)
      (B : Plane → Plane [⋀^Fin 1]→L[ℝ] ℂ),
    ContDiffOn ℝ ∞ l U → ContDiffOn ℝ ∞ Z U → ContDiffOn ℝ ∞ B U →
    ∀ x ∈ U, ∀ (f : Fin 4 → Plane) (d ρ σ : ℝ),
    let V := EuclideanSpace ℝ (Fin 3)
    ∀ (A B₀ C : V) (W : Fin 4 → ℝ),
    l x = d →
    fderiv ℝ l x (f 0) = -(σ * ρ) →
    (∀ i : Fin 3, fderiv ℝ l x (f i.succ) = 0) →
    (∀ i : Fin 3, Z x ![f 0,f i.succ] = (A i : ℂ)) →
    (∀ i : Fin 3,
      ![Z x ![f 2,f 3],Z x ![f 3,f 1],Z x ![f 1,f 2]] i = (A i : ℂ)) →
    (∀ i : Fin 3, B x ![f i.succ] = (B₀ i : ℂ)) →
    (∀ i : Fin 3,
      ![extDeriv B x ![f 2,f 3],extDeriv B x ![f 3,f 1],
        extDeriv B x ![f 1,f 2]] i = (C i : ℂ)) →
    (∀ j : Fin 4,
      ![extDeriv Z x ![f 1,f 2,f 3],extDeriv Z x ![f 0,f 3,f 2],
        extDeriv Z x ![f 0,f 1,f 3],extDeriv Z x ![f 0,f 2,f 1]] j = (W j : ℂ)) →
    let α := (fun y => l y • (Z y - extDeriv B y)) + extDeriv (fun y => l y • B y)
    let six : V → V → EuclideanSpace ℝ (Fin 6) := fun u v =>
      WithLp.toLp 2 ![u 0,u 1,u 2,v 0,v 1,v 2]
    let rows := fun j : Fin 6 =>
      α x ![f (ASDGeometry.pairFirst j),f (ASDGeometry.pairSecond j)]
    let D : Fin 4 → ℝ := Fin.cons (d * W 0)
      (fun i : Fin 3 => d * W i.succ + σ * ρ * (A i - C i))
    (∀ j, rows j = ((six (d • A - (σ * ρ) • B₀) (d • A) j : ℝ) : ℂ)) ∧
    (WithLp.toLp 2 (fun j => (rows j).re) : EuclideanSpace ℝ (Fin 6)) =
      six (d • A - (σ * ρ) • B₀) (d • A) ∧
    (∀ j : Fin 4,
      ![extDeriv α x ![f 1,f 2,f 3],extDeriv α x ![f 0,f 3,f 2],
        extDeriv α x ![f 0,f 1,f 3],extDeriv α x ![f 0,f 2,f 1]] j = (D j : ℂ)) ∧
    (∑ j : Fin 4, ‖extDeriv α x (j.removeNth f)‖ ^ 2) = (∑ j : Fin 4, (D j) ^ 2) ∧
    (σ ^ 2 = 1 →
      (∑ j : Fin 4, (D j) ^ 2) ≤
        2 * (d ^ 2 * (∑ j : Fin 4, (W j) ^ 2) + ‖ρ • (A - C)‖ ^ 2)) := by
  intro U hU l Z B hl hZ hB x hx f d ρ σ V A B₀ C W
    hd hL hs hmix hA hb hC hW α six rows D
  have master :=
    KnotHolonomy.ProofExecution20261113.OriginalExactCorrectionDifferentiatesTheCutoffOnThePlane.exact_correction_differentiates_the_cutoff_on_the_plane
      U hU l Z B hl hZ hB
  obtain ⟨_, hp, ht, _, _⟩ := master.2 x hx
  have hp' := hp f
  rw [hd] at hp' ht
  obtain ⟨hrows, hreal⟩ :=
    read_pairs f (α x) (Z x) (B x) (fderiv ℝ l x)
      d ρ σ A B₀ hL hs hmix hA hb hp'
  have htr :=
    read_triples f (extDeriv α x) (extDeriv Z x) (Z x) (extDeriv B x)
      (fderiv ℝ l x) d ρ σ A C W hL hs hA hC hW ht
  have hnorm := omitted_norms f (extDeriv α x) D htr
  refine ⟨hrows, hreal, htr, hnorm, ?_⟩
  intro hσ
  exact defect_square A C W d ρ σ hσ

private theorem checkedExpected :
  ∀ (U : Set Plane), IsOpen U →
    ∀ (l : Plane → ℝ) (Z : Plane → Plane [⋀^Fin 2]→L[ℝ] ℂ)
      (B : Plane → Plane [⋀^Fin 1]→L[ℝ] ℂ),
    ContDiffOn ℝ ∞ l U → ContDiffOn ℝ ∞ Z U → ContDiffOn ℝ ∞ B U →
    ∀ x ∈ U, ∀ (f : Fin 4 → Plane) (d ρ σ : ℝ),
    let V := EuclideanSpace ℝ (Fin 3)
    ∀ (A B₀ C : V) (W : Fin 4 → ℝ),
    l x = d →
    fderiv ℝ l x (f 0) = -(σ * ρ) →
    (∀ i : Fin 3, fderiv ℝ l x (f i.succ) = 0) →
    (∀ i : Fin 3, Z x ![f 0,f i.succ] = (A i : ℂ)) →
    (∀ i : Fin 3,
      ![Z x ![f 2,f 3],Z x ![f 3,f 1],Z x ![f 1,f 2]] i = (A i : ℂ)) →
    (∀ i : Fin 3, B x ![f i.succ] = (B₀ i : ℂ)) →
    (∀ i : Fin 3,
      ![extDeriv B x ![f 2,f 3],extDeriv B x ![f 3,f 1],
        extDeriv B x ![f 1,f 2]] i = (C i : ℂ)) →
    (∀ j : Fin 4,
      ![extDeriv Z x ![f 1,f 2,f 3],extDeriv Z x ![f 0,f 3,f 2],
        extDeriv Z x ![f 0,f 1,f 3],extDeriv Z x ![f 0,f 2,f 1]] j = (W j : ℂ)) →
    let α := (fun y => l y • (Z y - extDeriv B y)) + extDeriv (fun y => l y • B y)
    let six : V → V → EuclideanSpace ℝ (Fin 6) := fun u v =>
      WithLp.toLp 2 ![u 0,u 1,u 2,v 0,v 1,v 2]
    let rows := fun j : Fin 6 =>
      α x ![f (ASDGeometry.pairFirst j),f (ASDGeometry.pairSecond j)]
    let D : Fin 4 → ℝ := Fin.cons (d * W 0)
      (fun i : Fin 3 => d * W i.succ + σ * ρ * (A i - C i))
    (∀ j, rows j = ((six (d • A - (σ * ρ) • B₀) (d • A) j : ℝ) : ℂ)) ∧
    (WithLp.toLp 2 (fun j => (rows j).re) : EuclideanSpace ℝ (Fin 6)) =
      six (d • A - (σ * ρ) • B₀) (d • A) ∧
    (∀ j : Fin 4,
      ![extDeriv α x ![f 1,f 2,f 3],extDeriv α x ![f 0,f 3,f 2],
        extDeriv α x ![f 0,f 1,f 3],extDeriv α x ![f 0,f 2,f 1]] j = (D j : ℂ)) ∧
    (∑ j : Fin 4, ‖extDeriv α x (j.removeNth f)‖ ^ 2) = (∑ j : Fin 4, (D j) ^ 2) ∧
    (σ ^ 2 = 1 →
      (∑ j : Fin 4, (D j) ^ 2) ≤
        2 * (d ^ 2 * (∑ j : Fin 4, (W j) ^ 2) + ‖ρ • (A - C)‖ ^ 2)) := signed_plane_cutoff_realizes_the_four_defect_rows

end KnotHolonomy.ProofExecution20261113.OriginalSignedPlaneCutoffRealizesTheFourDefectRows
