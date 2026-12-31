import KnotHolonomy.ProofExecution20261113.OriginalEveryCompactWeakSignedRowHasItsControlledPhysicalFirstJet
import KnotHolonomy.ProofExecution20261113.OriginalTheDifferentiatedWeakCoulombRowHasAQuantitativeSecondJet

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 60000000
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff BigOperators Pointwise InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalCoulombSameFieldHasItsActualHigherWeakJets
  (E4 C4 firstWeakJet weakFirstOrder actualFirstOrder)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (flatPrincipal)
open OriginalEveryCompactWeakSignedRowHasItsControlledPhysicalFirstJet
open OriginalTheDifferentiatedWeakCoulombRowHasAQuantitativeSecondJet
open private dx dx_smooth dx_compact from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombSameFieldHasItsActualHigherWeakJets

open private contracted_estimate from
  KnotHolonomy.ProofExecution20261113.OriginalTheDifferentiatedWeakCoulombRowHasAQuantitativeSecondJet

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameSignedSymbolBoundsTheFirstTwoWeakJetsAtTheirActualOrders

private abbrev Row := Fin 4 → E4 → C4 →L[ℂ] C4
private abbrev Field := E4 → C4
private abbrev mass (u : Field) := (eLpNorm u 2 volume).toReal

-- Bound the sixteen derivatives of the compact extension. The maximum
-- ranges over coordinate pairs only, never over an unbounded chart.
private theorem derivative_bound
    {Ac : Row}
    (hc : ∀ i, ContDiff ℝ ∞ (Ac i) ∧ HasCompactSupport (Ac i)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ i j x,
      ‖fderiv ℝ (Ac i) x (S4StereographicMetric.basis j)‖ ≤ L := by
  classical
  have hpair (p : Fin 4 × Fin 4) :
      ∃ b : ℝ, ∀ x, ‖dx (Ac p.1) p.2 x‖ ≤ b := by
    have hcont : Continuous (dx (Ac p.1) p.2) :=
      (dx_smooth (hc p.1).1 p.2).continuous
    have hcomp : HasCompactSupport (dx (Ac p.1) p.2) :=
      dx_compact (hc p.1).2 p.2
    exact hcomp.exists_bound_of_continuous hcont
  choose b hb using hpair
  let L := Finset.univ.sup' Finset.univ_nonempty b
  have hle (p : Fin 4 × Fin 4) : b p ≤ L :=
    Finset.le_sup' b (Finset.mem_univ p)
  have hzero : 0 ≤ L :=
    (norm_nonneg _).trans ((hb (0, 0) 0).trans (hle (0, 0)))
  refine ⟨L, hzero, ?_⟩
  intro i j x
  exact (hb (i, j) x).trans (hle (i, j))

-- The open neighborhood matters even at boundary points of the buffer.
private theorem derivative_agreement
    {A Ac : Row} {O : Set E4} (hO : IsOpen O)
    (heq : ∀ i, EqOn (A i) (Ac i) O) :
    ∀ i, EqOn (fderiv ℝ (A i)) (fderiv ℝ (Ac i)) O := by
  intro i x hx
  have hnear : A i =ᶠ[𝓝 x] Ac i := by
    filter_upwards [hO.mem_nhds hx] with y hy
    exact heq i hy
  exact hnear.fderiv_eq

private abbrev correction (A : Row) (U : Fin 4 → Field) (j : Fin 4) : Field :=
  fun x => ∑ i : Fin 4,
    (fderiv ℝ (A i) x (S4StereographicMetric.basis j)) (U i x)

private abbrev residual (A : Row) (G U : Fin 4 → Field) (j : Fin 4) : Field :=
  fun x => G j x - correction A U j x

-- Equality is pointwise for the representatives produced by the
-- differentiated row. In particular no exceptional set enters support.
private theorem correction_agreement
    {A Ac : Row} {K O : Set E4}
    (hKO : K ⊆ O)
    (hd : ∀ i, EqOn (fderiv ℝ (A i)) (fderiv ℝ (Ac i)) O)
    {U : Fin 4 → Field} (hs : ∀ i, Function.support (U i) ⊆ K)
    (j : Fin 4) :
    correction A U j = correction Ac U j := by
  funext x
  unfold correction
  apply Finset.sum_congr rfl
  intro i _
  by_cases hx : x ∈ K
  · rw [hd i (hKO hx)]
  · have hz : U i x = 0 := by
      by_contra hne
      exact hx (hs i hne)
    simp only [hz, map_zero]

-- Keep the correction separate from the source derivative. Its bound
-- needs no source derivative and survives cancellation in the residual.
private theorem compact_correction
    {Ac : Row} {K : Set E4} {L : ℝ} {g : Field}
    (hL : 0 ≤ L)
    (hc : ∀ i, ContDiff ℝ ∞ (Ac i) ∧ HasCompactSupport (Ac i))
    (hb : ∀ i j x, ‖fderiv ℝ (Ac i) x (S4StereographicMetric.basis j)‖ ≤ L)
    {U : Fin 4 → Field}
    (hs : ∀ i, Function.support (U i) ⊆ K)
    (hm : ∀ i, MemLp (U i) 2 volume)
    (hn : ∀ i, mass (U i) ≤ 2 * mass g)
    (j : Fin 4) :
    Function.support (correction Ac U j) ⊆ K ∧
    MemLp (correction Ac U j) 2 volume ∧
    mass (correction Ac U j) ≤ 8 * L * mass g := by
  let P : Row := fun i => dx (Ac i) j
  have hp (i : Fin 4) : ContDiff ℝ ∞ (P i) ∧ HasCompactSupport (P i) :=
    ⟨dx_smooth (hc i).1 j, dx_compact (hc i).2 j⟩
  have hpb (i : Fin 4) (x : E4) : ‖P i x‖ ≤ L := hb i j x
  obtain ⟨hK, hmem, hnorm⟩ :=
    contracted_estimate (P := P) (U := U) (R := 2 * mass g)
      hL hp hpb (fun i => ⟨hs i, hm i⟩) hn
  refine ⟨hK, hmem, ?_⟩
  calc
    mass (correction Ac U j) ≤ 4 * L * (2 * mass g) := hnorm
    _ = 8 * L * mass g := by ring

private theorem restore_correction
    {A Ac : Row} {K O : Set E4} {L : ℝ} {g : Field}
    (hK : IsCompact K) (hKO : K ⊆ O)
    (hd : ∀ i, EqOn (fderiv ℝ (A i)) (fderiv ℝ (Ac i)) O)
    {U : Fin 4 → Field}
    (hs : ∀ i, Function.support (U i) ⊆ K)
    (j : Fin 4)
    (hp : Function.support (correction Ac U j) ⊆ K ∧
      MemLp (correction Ac U j) 2 volume ∧
      mass (correction Ac U j) ≤ 8 * L * mass g) :
    Function.support (correction A U j) ⊆ K ∧
    tsupport (correction A U j) ⊆ K ∧
    MemLp (correction A U j) 2 volume ∧
    mass (correction A U j) ≤ 8 * L * mass g := by
  rw [correction_agreement hKO hd hs j]
  exact ⟨hp.1, closure_minimal hp.1 hK.isClosed, hp.2⟩

private theorem restore_row
    {A Ac : Row} {K O : Set E4} {L : ℝ}
    (hK : IsCompact K) (hKO : K ⊆ O)
    (hd : ∀ i, EqOn (fderiv ℝ (A i)) (fderiv ℝ (Ac i)) O)
    (hweak : ∀ v g : Field, Function.support v ⊆ K →
      (weakFirstOrder A (fun _ => 0) v g ↔ weakFirstOrder Ac (fun _ => 0) v g))
    {g : Field} {U G : Fin 4 → Field}
    (hs : ∀ i, Function.support (U i) ⊆ K)
    (j : Fin 4)
    (hr : Function.support (residual Ac G U j) ⊆ K ∧
      MemLp (residual Ac G U j) 2 volume ∧
      weakFirstOrder Ac (fun _ => 0) (U j) (residual Ac G U j) ∧
      mass (residual Ac G U j) ≤ mass (G j) + 8 * L * mass g) :
    Function.support (residual A G U j) ⊆ K ∧
    tsupport (residual A G U j) ⊆ K ∧
    MemLp (residual A G U j) 2 volume ∧
    weakFirstOrder A (fun _ => 0) (U j) (residual A G U j) ∧
    mass (residual A G U j) ≤ mass (G j) + 8 * L * mass g := by
  have heq : residual A G U j = residual Ac G U j := by
    unfold residual
    rw [correction_agreement hKO hd hs j]
  rw [heq]
  obtain ⟨hrK, hm, hw, hcost⟩ := hr
  have ht : tsupport (residual Ac G U j) ⊆ K :=
    closure_minimal hrK hK.isClosed
  have hwA := (hweak (U j) (residual Ac G U j) (hs j)).mpr hw
  exact ⟨hrK, ht, hm, hwA, hcost⟩

-- Keep the derivative direction j fixed when consolidating the two
-- costs. No summation over derivatives of g is needed.
private theorem second_cost
    (L : ℝ) (q g d : Field)
    (h : mass d ≤ 2 * (mass q + 8 * L * mass g)) :
    mass d ≤ 2 * max 1 (8 * L) * (mass q + mass g) := by
  have hq : 0 ≤ mass q := ENNReal.toReal_nonneg
  have hg : 0 ≤ mass g := ENNReal.toReal_nonneg
  have h₁ : mass q ≤ max 1 (8 * L) * mass q := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) (8 * L)) hq
  have h₂ : 8 * L * mass g ≤ max 1 (8 * L) * mass g :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hg
  calc
    mass d ≤ 2 * (mass q + 8 * L * mass g) := h
    _ ≤ 2 * (max 1 (8 * L) * mass q + max 1 (8 * L) * mass g) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num)
    _ = 2 * max 1 (8 * L) * (mass q + mass g) := by ring

theorem the_same_signed_symbol_bounds_the_first_two_weak_jets_at_their_actual_orders :
∀ (K : Set E4) (ε : ℝ) (coord : (Fin 2 × Fin 2) ≃ Fin 4)
    (σ : Fin 4 → ℝ)
    (A : Fin 4 → E4 → C4 →L[ℂ] C4)
    (a : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ),
  IsCompact K → 0 < ε → (∀ i, |σ i| = 1) →
  let S := K + Metric.closedBall (0 : E4) ε
  (∀ j x, x ∈ S → ∀ (u : C4) (s : Fin 2 × Fin 2),
    A j x u s = ∑ i : Fin 2 × Fin 2,
      (flatPrincipal (coord s) j (coord i) * σ j * σ (coord i) +
        a (coord s) j (coord i) x) • u i) →
  (∀ k j i x, x ∈ S → |a k j i x| ≤ 1 / 32) →
  (∀ j, ContDiff ℝ ∞ (A j)) →
  ∃ (C L : ℝ) (Ac : Fin 4 → E4 → C4 →L[ℂ] C4) (O : Set E4),
    0 ≤ C ∧ 0 ≤ L ∧ C = 2 * max 1 (8 * L) ∧
    IsOpen O ∧ K ⊆ S ∧ S ⊆ O ∧
    (∀ i, ContDiff ℝ ∞ (Ac i) ∧ HasCompactSupport (Ac i)) ∧
    (∀ i, EqOn (A i) (Ac i) O) ∧
    (∀ i, EqOn (fderiv ℝ (A i)) (fderiv ℝ (Ac i)) O) ∧
    (∀ i j x, ‖fderiv ℝ (Ac i) x (S4StereographicMetric.basis j)‖ ≤ L) ∧
    (∀ i j x, x ∈ S → ‖fderiv ℝ (A i) x (S4StereographicMetric.basis j)‖ ≤ L) ∧
    ∀ (v g : E4 → C4) (G : Fin 4 → E4 → C4),
    Function.support v ⊆ K → Function.support g ⊆ K →
    MemLp v 2 volume → MemLp g 2 volume →
    weakFirstOrder A (fun _ => 0) v g →
    (∀ j, Function.support (G j) ⊆ K ∧ MemLp (G j) 2 volume ∧
      firstWeakJet g (G j) j) →
    ∃ (U : Fin 4 → E4 → C4) (J : Fin 4 → Fin 4 → E4 → C4),
      (∀ j, Function.support (U j) ⊆ K ∧ tsupport (U j) ⊆ K ∧
        MemLp (U j) 2 volume ∧ firstWeakJet v (U j) j ∧
        (eLpNorm (U j) 2 volume).toReal ≤ 2 * (eLpNorm g 2 volume).toReal) ∧
      (∀ j,
        let p := fun x => ∑ i : Fin 4,
          (fderiv ℝ (A i) x (S4StereographicMetric.basis j)) (U i x)
        Function.support p ⊆ K ∧ tsupport p ⊆ K ∧ MemLp p 2 volume ∧
        (eLpNorm p 2 volume).toReal ≤ 8 * L * (eLpNorm g 2 volume).toReal) ∧
      (∀ j,
        let r := fun x => G j x - ∑ i : Fin 4,
          (fderiv ℝ (A i) x (S4StereographicMetric.basis j)) (U i x)
        Function.support r ⊆ K ∧ tsupport r ⊆ K ∧ MemLp r 2 volume ∧
        weakFirstOrder A (fun _ => 0) (U j) r ∧
        (eLpNorm r 2 volume).toReal ≤
          (eLpNorm (G j) 2 volume).toReal + 8 * L * (eLpNorm g 2 volume).toReal) ∧
      ∀ j k, Function.support (J j k) ⊆ K ∧ tsupport (J j k) ⊆ K ∧
        MemLp (J j k) 2 volume ∧ firstWeakJet (U j) (J j k) k ∧
        (eLpNorm (J j k) 2 volume).toReal ≤
          C * ((eLpNorm (G j) 2 volume).toReal + (eLpNorm g 2 volume).toReal) := by
  intro K ε coord σ A a hK hε hσ S hrow hsmall hA
  obtain ⟨χ, O, _, _, hO, hKS, hSO, _, _, hcompact, _, _, heq, hweak,
      _, _, _, _, hest, _, _⟩ :=
    every_compact_weak_signed_row_has_its_controlled_physical_first_jet
      K ε coord σ A a hK hε hσ hrow hsmall hA
  let Ac : Row := fun i x => χ x • A i x
  have hc : ∀ i, ContDiff ℝ ∞ (Ac i) ∧ HasCompactSupport (Ac i) := hcompact
  have hmatch : ∀ i, EqOn (A i) (Ac i) O := heq
  have hd := derivative_agreement hO hmatch
  obtain ⟨L, hL, hbound⟩ := derivative_bound hc
  have hlocal (i j : Fin 4) (x : E4) (hx : x ∈ S) :
      ‖fderiv ℝ (A i) x (S4StereographicMetric.basis j)‖ ≤ L := by
    rw [hd i (hSO hx)]
    exact hbound i j x
  have htest : ∀ f : Field, ContDiff ℝ ∞ f → tsupport f ⊆ S →
      ∀ (i : Fin 4)
        (hD : MemLp (fun x => fderiv ℝ f x (S4StereographicMetric.basis i)) 2 volume)
        (hg : MemLp (actualFirstOrder Ac (fun _ => 0) f) 2 volume),
        ‖hD.toLp _‖ ≤ 2 * ‖hg.toLp _‖ := by
    intro f hf hs i hD hg
    exact hest f hf hs i hD hg
  have hsolve :=
    the_differentiated_weak_coulomb_row_has_a_quantitative_second_jet
      Ac K ε L hL hc hK hε htest hbound
  have hC : 0 ≤ 2 * max 1 (8 * L) :=
    mul_nonneg (by norm_num) (le_trans zero_le_one (le_max_left _ _))
  refine ⟨2 * max 1 (8 * L), L, Ac, O, hC, hL, rfl, hO, hKS, hSO,
    hc, hmatch, hd, hbound, hlocal, ?_⟩
  intro v g G hvK hgK hv hg hw hG
  have hwc : weakFirstOrder Ac (fun _ => 0) v g :=
    (hweak v g hvK).mp hw
  obtain ⟨U, J, hu, hr, hj⟩ := hsolve v g G hvK hgK hv hg hwc hG
  have hs (i : Fin 4) : Function.support (U i) ⊆ K := (hu i).1
  refine ⟨U, J, ?_, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨hsj, hmj, hjet, hcost⟩ := hu j
    exact ⟨hsj, closure_minimal hsj hK.isClosed, hmj, hjet, hcost⟩
  · intro j
    have hm (i : Fin 4) : MemLp (U i) 2 volume := (hu i).2.1
    have hn (i : Fin 4) : mass (U i) ≤ 2 * mass g := (hu i).2.2.2
    have hp := compact_correction (g := g) hL hc hbound hs hm hn j
    exact restore_correction (g := g) (L := L) hK (hKS.trans hSO) hd hs j hp
  · intro j
    exact restore_row (L := L) (g := g) (G := G)
      hK (hKS.trans hSO) hd hweak hs j (hr j)
  · intro j k
    obtain ⟨hsjk, hmjk, hjet, hcost⟩ := hj j k
    exact ⟨hsjk, closure_minimal hsjk hK.isClosed, hmjk, hjet,
      second_cost L (G j) g (J j k) hcost⟩

private theorem checkedExpected :
  ∀ (K : Set E4) (ε : ℝ) (coord : (Fin 2 × Fin 2) ≃ Fin 4)
    (σ : Fin 4 → ℝ)
    (A : Fin 4 → E4 → C4 →L[ℂ] C4)
    (a : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ),
  IsCompact K → 0 < ε → (∀ i, |σ i| = 1) →
  let S := K + Metric.closedBall (0 : E4) ε
  (∀ j x, x ∈ S → ∀ (u : C4) (s : Fin 2 × Fin 2),
    A j x u s = ∑ i : Fin 2 × Fin 2,
      (flatPrincipal (coord s) j (coord i) * σ j * σ (coord i) +
        a (coord s) j (coord i) x) • u i) →
  (∀ k j i x, x ∈ S → |a k j i x| ≤ 1 / 32) →
  (∀ j, ContDiff ℝ ∞ (A j)) →
  ∃ (C L : ℝ) (Ac : Fin 4 → E4 → C4 →L[ℂ] C4) (O : Set E4),
    0 ≤ C ∧ 0 ≤ L ∧ C = 2 * max 1 (8 * L) ∧
    IsOpen O ∧ K ⊆ S ∧ S ⊆ O ∧
    (∀ i, ContDiff ℝ ∞ (Ac i) ∧ HasCompactSupport (Ac i)) ∧
    (∀ i, EqOn (A i) (Ac i) O) ∧
    (∀ i, EqOn (fderiv ℝ (A i)) (fderiv ℝ (Ac i)) O) ∧
    (∀ i j x, ‖fderiv ℝ (Ac i) x (S4StereographicMetric.basis j)‖ ≤ L) ∧
    (∀ i j x, x ∈ S → ‖fderiv ℝ (A i) x (S4StereographicMetric.basis j)‖ ≤ L) ∧
    ∀ (v g : E4 → C4) (G : Fin 4 → E4 → C4),
    Function.support v ⊆ K → Function.support g ⊆ K →
    MemLp v 2 volume → MemLp g 2 volume →
    weakFirstOrder A (fun _ => 0) v g →
    (∀ j, Function.support (G j) ⊆ K ∧ MemLp (G j) 2 volume ∧
      firstWeakJet g (G j) j) →
    ∃ (U : Fin 4 → E4 → C4) (J : Fin 4 → Fin 4 → E4 → C4),
      (∀ j, Function.support (U j) ⊆ K ∧ tsupport (U j) ⊆ K ∧
        MemLp (U j) 2 volume ∧ firstWeakJet v (U j) j ∧
        (eLpNorm (U j) 2 volume).toReal ≤ 2 * (eLpNorm g 2 volume).toReal) ∧
      (∀ j,
        let p := fun x => ∑ i : Fin 4,
          (fderiv ℝ (A i) x (S4StereographicMetric.basis j)) (U i x)
        Function.support p ⊆ K ∧ tsupport p ⊆ K ∧ MemLp p 2 volume ∧
        (eLpNorm p 2 volume).toReal ≤ 8 * L * (eLpNorm g 2 volume).toReal) ∧
      (∀ j,
        let r := fun x => G j x - ∑ i : Fin 4,
          (fderiv ℝ (A i) x (S4StereographicMetric.basis j)) (U i x)
        Function.support r ⊆ K ∧ tsupport r ⊆ K ∧ MemLp r 2 volume ∧
        weakFirstOrder A (fun _ => 0) (U j) r ∧
        (eLpNorm r 2 volume).toReal ≤
          (eLpNorm (G j) 2 volume).toReal + 8 * L * (eLpNorm g 2 volume).toReal) ∧
      ∀ j k, Function.support (J j k) ⊆ K ∧ tsupport (J j k) ⊆ K ∧
        MemLp (J j k) 2 volume ∧ firstWeakJet (U j) (J j k) k ∧
        (eLpNorm (J j k) 2 volume).toReal ≤
          C * ((eLpNorm (G j) 2 volume).toReal + (eLpNorm g 2 volume).toReal) := the_same_signed_symbol_bounds_the_first_two_weak_jets_at_their_actual_orders

end KnotHolonomy.ProofExecution20261113.OriginalTheSameSignedSymbolBoundsTheFirstTwoWeakJetsAtTheirActualOrders
