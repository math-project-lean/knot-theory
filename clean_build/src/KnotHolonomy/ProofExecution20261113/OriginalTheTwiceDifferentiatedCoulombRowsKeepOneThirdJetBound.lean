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
open scoped _root_.Topology ENNReal ContDiff BigOperators Pointwise
open KnotHolonomy.ProofExecution20261113
open OriginalCoulombSameFieldHasItsActualHigherWeakJets
open OriginalTheDifferentiatedWeakCoulombRowHasAQuantitativeSecondJet
open private dx dx_smooth dx_compact apply_coefficient_Lp firstWeakJet_coefficient
    firstWeakJet_sum firstWeakJet_sub from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombSameFieldHasItsActualHigherWeakJets
open private size₂ contracted contracted_estimate subtract_estimate from
  KnotHolonomy.ProofExecution20261113.OriginalTheDifferentiatedWeakCoulombRowHasAQuantitativeSecondJet

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTwiceDifferentiatedCoulombRowsKeepOneThirdJetBound

private abbrev total (g : E4 → C4) (G : Fin 4 → E4 → C4)
    (H : Fin 4 → Fin 4 → E4 → C4) : ℝ :=
  size₂ g + (∑ j, size₂ (G j)) + ∑ j, ∑ k, size₂ (H j k)

private theorem total_bounds (g : E4 → C4) (G : Fin 4 → E4 → C4)
    (H : Fin 4 → Fin 4 → E4 → C4) :
    0 ≤ total g G H ∧ size₂ g ≤ total g G H ∧
    (∀ j, size₂ (G j) ≤ total g G H) ∧
    ∀ j k, size₂ (H j k) ≤ total g G H := by
  have h0 (f : E4 → C4) : 0 ≤ size₂ f := ENNReal.toReal_nonneg
  have hG0 : 0 ≤ ∑ j, size₂ (G j) :=
    Finset.sum_nonneg (fun j _ => h0 (G j))
  have hH0 (j : Fin 4) : 0 ≤ ∑ k, size₂ (H j k) :=
    Finset.sum_nonneg (fun k _ => h0 (H j k))
  have hHH0 : 0 ≤ ∑ j, ∑ k, size₂ (H j k) :=
    Finset.sum_nonneg (fun j _ => hH0 j)
  have hFirst : size₂ g + (∑ j, size₂ (G j)) ≤ total g G H :=
    le_add_of_nonneg_right hHH0
  have hSecond : (∑ j, ∑ k, size₂ (H j k)) ≤ total g G H :=
    le_add_of_nonneg_left (add_nonneg (h0 g) hG0)
  have hg : size₂ g ≤ total g G H :=
    (le_add_of_nonneg_right hG0).trans hFirst
  refine ⟨(h0 g).trans hg, hg, ?_, ?_⟩
  · intro j
    have hj : size₂ (G j) ≤ ∑ i, size₂ (G i) :=
      Finset.single_le_sum (f := fun i => size₂ (G i))
        (fun i _ => h0 (G i)) (Finset.mem_univ j)
    exact hj.trans ((le_add_of_nonneg_left (h0 g)).trans hFirst)
  · intro j k
    have hk : size₂ (H j k) ≤ ∑ i, size₂ (H j i) :=
      Finset.single_le_sum (f := fun i => size₂ (H j i))
        (fun i _ => h0 (H j i)) (Finset.mem_univ k)
    have hj : (∑ i, size₂ (H j i)) ≤ ∑ m, ∑ i, size₂ (H m i) :=
      Finset.single_le_sum (f := fun m => ∑ i, size₂ (H m i))
        (fun m _ => hH0 m) (Finset.mem_univ j)
    exact hk.trans (hj.trans hSecond)

/- Keep the order of the two directional derivatives. P will be ∂ⱼA,
   and W i will be the chosen k-th weak derivative of U i. -/
private theorem derivative_of_subtracted_row
    {P : Fin 4 → E4 → C4 →L[ℂ] C4} {U W : Fin 4 → E4 → C4}
    {b h : E4 → C4} {k : Fin 4}
    (hP : ∀ i, ContDiff ℝ ∞ (P i) ∧ HasCompactSupport (P i))
    (hU : ∀ i, MemLp (U i) 2 volume)
    (hW : ∀ i, MemLp (W i) 2 volume ∧ firstWeakJet (U i) (W i) k)
    (hb : MemLp b 2 volume) (hh : MemLp h 2 volume)
    (hbh : firstWeakJet b h k) :
    firstWeakJet (b - contracted P U)
      (h - contracted (fun i => dx (P i) k) U - contracted P W) k := by
  let F (i : Fin 4) (x : E4) := P i x (U i x)
  let D (i : Fin 4) (x : E4) :=
    dx (P i) k x (U i x) + P i x (W i x)
  have hF (i : Fin 4) : MemLp (F i) 2 volume :=
    apply_coefficient_Lp (hP i).1 (hP i).2 (hU i)
  have hD (i : Fin 4) : MemLp (D i) 2 volume := by
    have hDP := apply_coefficient_Lp
      (dx_smooth (hP i).1 k) (dx_compact (hP i).2 k) (hU i)
    have hPW := apply_coefficient_Lp (hP i).1 (hP i).2 (hW i).1
    exact hDP.add hPW
  have hFD (i : Fin 4) : firstWeakJet (F i) (D i) k :=
    firstWeakJet_coefficient (hP i).1 (hP i).2 (hU i) (hW i).1 (hW i).2
  let d (x : E4) := ∑ i, D i x
  have hFLp : MemLp (contracted P U) 2 volume :=
    memLp_finsetSum Finset.univ (f := F) (fun i _ => hF i)
  have hDLp : MemLp d 2 volume :=
    memLp_finsetSum Finset.univ (f := D) (fun i _ => hD i)
  have hsum : firstWeakJet (contracted P U) d k :=
    firstWeakJet_sum (s := Finset.univ) (f := F) (F := D)
      (fun i _ => hF i) (fun i _ => hD i) (fun i _ => hFD i)
  have he : h - contracted (fun i => dx (P i) k) U - contracted P W = h - d := by
    funext x
    simp only [Pi.sub_apply, d, D, contracted, Finset.sum_add_distrib, sub_add_eq_sub_sub]
  rw [he]
  exact firstWeakJet_sub hb hFLp hh hDLp hbh hsum

/- The two product terms use different representatives and bounds.
   In the second one W i is J i k, never J k i. -/
private theorem second_forcing_estimate
    {K : Set E4} {L T : ℝ} {k : Fin 4}
    {P : Fin 4 → E4 → C4 →L[ℂ] C4} {U W : Fin 4 → E4 → C4}
    {b h : E4 → C4} (hL : 0 ≤ L)
    (hP : ∀ i, ContDiff ℝ ∞ (P i) ∧ HasCompactSupport (P i))
    (hPL : ∀ i x, ‖P i x‖ ≤ L) (hDPL : ∀ i x, ‖dx (P i) k x‖ ≤ L)
    (hU : ∀ i, Function.support (U i) ⊆ K ∧ MemLp (U i) 2 volume)
    (hW : ∀ i, Function.support (W i) ⊆ K ∧ MemLp (W i) 2 volume ∧
      firstWeakJet (U i) (W i) k)
    (hb : MemLp b 2 volume)
    (hh : Function.support h ⊆ K ∧ MemLp h 2 volume ∧ firstWeakJet b h k)
    (hUT : ∀ i, size₂ (U i) ≤ 2 * T)
    (hWT : ∀ i, size₂ (W i) ≤ 2 * ((1 + 8 * L) * T))
    (hhT : size₂ h ≤ T) :
    let s := h - contracted (fun i => dx (P i) k) U - contracted P W
    Function.support s ⊆ K ∧ MemLp s 2 volume ∧
      firstWeakJet (b - contracted P U) s k ∧
      size₂ s ≤ ((1 + 8 * L) * (1 + 8 * L)) * T := by
  intro s
  let Q (i : Fin 4) := dx (P i) k
  have hQ (i : Fin 4) : ContDiff ℝ ∞ (Q i) ∧ HasCompactSupport (Q i) :=
    ⟨dx_smooth (hP i).1 k, dx_compact (hP i).2 k⟩
  have hQU := contracted_estimate (P := Q) (U := U) hL hQ hDPL hU hUT
  have hPW := contracted_estimate (P := P) (U := W) (K := K) hL hP hPL
    (fun i => ⟨(hW i).1, (hW i).2.1⟩) hWT
  have hSub := subtract_estimate hh.1 hh.2.1 hQU
  have hBoth := subtract_estimate hSub.1 hSub.2.1 hPW
  have hJet : firstWeakJet (b - contracted P U) s k :=
    derivative_of_subtracted_row (P := P) (U := U) (W := W) (k := k)
      (b := b) (h := h) hP (fun i => (hU i).2)
      (fun i => (hW i).2) hb hh.2.1 hh.2.2
  refine ⟨hBoth.1, hBoth.2.1, hJet, ?_⟩
  calc
    size₂ s ≤ size₂ (h - contracted Q U) + 4 * L * (2 * ((1 + 8 * L) * T)) :=
      hBoth.2.2
    _ ≤ size₂ h + 4 * L * (2 * T) + 4 * L * (2 * ((1 + 8 * L) * T)) :=
      add_le_add hSub.2.2 le_rfl
    _ ≤ T + 4 * L * (2 * T) + 4 * L * (2 * ((1 + 8 * L) * T)) :=
      add_le_add (add_le_add hhT le_rfl) le_rfl
    _ = ((1 + 8 * L) * (1 + 8 * L)) * T := by ring

private abbrev thirdConstant (L : ℝ) : ℝ :=
  2 * ((1 + 8 * L) * (1 + 8 * L) + 8 * L * (1 + 8 * L))

private theorem all_three_bounds {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) :
    2 * T ≤ thirdConstant L * T ∧
    2 * ((1 + 8 * L) * T) ≤ thirdConstant L * T ∧
    ∀ r s : ℝ, r ≤ (1 + 8 * L) * T →
      s ≤ ((1 + 8 * L) * (1 + 8 * L)) * T →
      2 * (s + 8 * L * r) ≤ thirdConstant L * T := by
  have h8 : 0 ≤ 8 * L := mul_nonneg (by norm_num) hL
  have h1 : 1 ≤ 1 + 8 * L := le_add_of_nonneg_right h8
  have ha : 0 ≤ 1 + 8 * L := zero_le_one.trans h1
  have hsquare : 1 + 8 * L ≤ (1 + 8 * L) * (1 + 8 * L) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 ha
  have hb : 2 * (1 + 8 * L) ≤ thirdConstant L :=
    mul_le_mul_of_nonneg_left
      (hsquare.trans (le_add_of_nonneg_right (mul_nonneg h8 ha))) (by norm_num)
  have h2 : 2 ≤ 2 * (1 + 8 * L) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)
  refine ⟨mul_le_mul_of_nonneg_right (h2.trans hb) hT, ?_, ?_⟩
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb hT
  · intro r s hr hs
    calc
      2 * (s + 8 * L * r) ≤
          2 * (((1 + 8 * L) * (1 + 8 * L)) * T + 8 * L * ((1 + 8 * L) * T)) :=
        mul_le_mul_of_nonneg_left (add_le_add hs (mul_le_mul_of_nonneg_left hr h8))
          (by norm_num)
      _ = thirdConstant L * T := by
        unfold thirdConstant
        ring

theorem the_twice_differentiated_coulomb_rows_keep_one_third_jet_bound :
    ∀ (L : ℝ), 0 ≤ L → ∃ C₃ : ℝ, 0 < C₃ ∧
    ∀ (A : Fin 4 → E4 → C4 →L[ℂ] C4) (K : Set E4) (ε : ℝ),
    (∀ i, ContDiff ℝ ∞ (A i) ∧ HasCompactSupport (A i)) →
    IsCompact K → 0 < ε →
    (∀ (f : E4 → C4), ContDiff ℝ ∞ f →
      tsupport f ⊆ K + Metric.closedBall (0 : E4) ε →
      ∀ (i : Fin 4)
        (hD : MemLp (fun x => fderiv ℝ f x (S4StereographicMetric.basis i)) 2 volume)
        (hg : MemLp (actualFirstOrder A (fun _ => 0) f) 2 volume),
        ‖hD.toLp _‖ ≤ 2 * ‖hg.toLp _‖) →
    (∀ i j x, ‖fderiv ℝ (A i) x (S4StereographicMetric.basis j)‖ ≤ L) →
    (∀ i j k x, ‖fderiv ℝ (fun y => fderiv ℝ (A i) y (S4StereographicMetric.basis j))
      x (S4StereographicMetric.basis k)‖ ≤ L) →
    ∀ (v g : E4 → C4) (G : Fin 4 → E4 → C4)
      (H : Fin 4 → Fin 4 → E4 → C4),
    Function.support v ⊆ K → Function.support g ⊆ K →
    MemLp v 2 volume → MemLp g 2 volume →
    weakFirstOrder A (fun _ => 0) v g →
    (∀ j, Function.support (G j) ⊆ K ∧ MemLp (G j) 2 volume ∧
      firstWeakJet g (G j) j) →
    (∀ j k, Function.support (H j k) ⊆ K ∧ MemLp (H j k) 2 volume ∧
      firstWeakJet (G j) (H j k) k) →
    let T := (eLpNorm g 2 volume).toReal +
      (∑ j, (eLpNorm (G j) 2 volume).toReal) +
      ∑ j, ∑ k, (eLpNorm (H j k) 2 volume).toReal
    ∃ (U : Fin 4 → E4 → C4) (D : Fin 4 → Fin 4 → E4 → C4)
      (Q : Fin 4 → Fin 4 → Fin 4 → E4 → C4),
      (∀ j, Function.support (U j) ⊆ K ∧ MemLp (U j) 2 volume ∧
        firstWeakJet v (U j) j ∧ (eLpNorm (U j) 2 volume).toReal ≤ C₃ * T) ∧
      (∀ j k, Function.support (D j k) ⊆ K ∧ MemLp (D j k) 2 volume ∧
        firstWeakJet (U j) (D j k) k ∧ (eLpNorm (D j k) 2 volume).toReal ≤ C₃ * T) ∧
      ∀ j k l, Function.support (Q j k l) ⊆ K ∧ MemLp (Q j k l) 2 volume ∧
        firstWeakJet (D j k) (Q j k l) l ∧
        (eLpNorm (Q j k l) 2 volume).toReal ≤ C₃ * T := by
  intro L hL
  have hpos : 0 < thirdConstant L := by
    unfold thirdConstant
    positivity
  refine ⟨thirdConstant L, hpos, ?_⟩
  intro A K ε hA hK hε hEstimate hDA hDDA v g G H hvK hgK hv hg hrow hG hH T
  obtain ⟨hT, hgT, hGT, hHT⟩ := total_bounds g G H
  obtain ⟨h₁, h₂, h₃⟩ := all_three_bounds (T := T) hL hT
  obtain ⟨U, J, hU, hr, hJ⟩ :=
    the_differentiated_weak_coulomb_row_has_a_quantitative_second_jet
      A K ε L hL hA hK hε hEstimate hDA v g G hvK hgK hv hg hrow hG

  let P (j i : Fin 4) := dx (A i) j
  let r (j : Fin 4) := G j - contracted (P j) U
  have hR (j : Fin 4) :
      Function.support (r j) ⊆ K ∧ MemLp (r j) 2 volume ∧
      weakFirstOrder A (fun _ => 0) (U j) (r j) ∧
      size₂ (r j) ≤ size₂ (G j) + 8 * L * size₂ g :=
    hr j
  have hUT (i : Fin 4) : size₂ (U i) ≤ 2 * T :=
    (hU i).2.2.2.trans (mul_le_mul_of_nonneg_left hgT (by norm_num))
  have hRaw (j : Fin 4) :
      size₂ (G j) + 8 * L * size₂ g ≤ (1 + 8 * L) * T := by
    calc
      size₂ (G j) + 8 * L * size₂ g ≤ T + 8 * L * T :=
        add_le_add (hGT j) (mul_le_mul_of_nonneg_left hgT (by positivity))
      _ = (1 + 8 * L) * T := by ring
  have hrT (j : Fin 4) : size₂ (r j) ≤ (1 + 8 * L) * T :=
    (hR j).2.2.2.trans (hRaw j)
  have hJT (i k : Fin 4) : size₂ (J i k) ≤ 2 * ((1 + 8 * L) * T) :=
    (hJ i k).2.2.2.trans (mul_le_mul_of_nonneg_left (hRaw i) (by norm_num))

  let s (j k : Fin 4) :=
    H j k - contracted (fun i => dx (P j i) k) U -
      contracted (P j) (fun i => J i k)
  have hP (j i : Fin 4) : ContDiff ℝ ∞ (P j i) ∧ HasCompactSupport (P j i) :=
    ⟨dx_smooth (hA i).1 j, dx_compact (hA i).2 j⟩
  have hs (j k : Fin 4) :
      Function.support (s j k) ⊆ K ∧ MemLp (s j k) 2 volume ∧
      firstWeakJet (r j) (s j k) k ∧
      size₂ (s j k) ≤ ((1 + 8 * L) * (1 + 8 * L)) * T := by
    have hW (i : Fin 4) :
        Function.support (J i k) ⊆ K ∧ MemLp (J i k) 2 volume ∧
        firstWeakJet (U i) (J i k) k :=
      ⟨(hJ i k).1, (hJ i k).2.1, (hJ i k).2.2.1⟩
    exact second_forcing_estimate
      (K := K) (T := T) (k := k) (P := P j) (U := U) (W := fun i => J i k)
      (b := G j) (h := H j k) hL (hP j)
      (fun i => hDA i j) (fun i => hDDA i j k)
      (fun i => ⟨(hU i).1, (hU i).2.1⟩) hW
      (hG j).2.1 (hH j k) hUT (fun i => hJT i k) (hHT j k)

  /- J supplied the product rule. Choose D and Q jointly so that Q
     differentiates the exact representative D appearing in the result. -/
  have hNext (j : Fin 4) :
      ∃ (D : Fin 4 → E4 → C4) (Q : Fin 4 → Fin 4 → E4 → C4),
        (∀ k, Function.support (D k) ⊆ K ∧ MemLp (D k) 2 volume ∧
          firstWeakJet (U j) (D k) k ∧ size₂ (D k) ≤ thirdConstant L * T) ∧
        ∀ k l, Function.support (Q k l) ⊆ K ∧ MemLp (Q k l) 2 volume ∧
          firstWeakJet (D k) (Q k l) l ∧ size₂ (Q k l) ≤ thirdConstant L * T := by
    have hsJet (k : Fin 4) :
        Function.support (s j k) ⊆ K ∧ MemLp (s j k) 2 volume ∧
        firstWeakJet (r j) (s j k) k :=
      ⟨(hs j k).1, (hs j k).2.1, (hs j k).2.2.1⟩
    obtain ⟨D, Q, hD, _, hQ⟩ :=
      the_differentiated_weak_coulomb_row_has_a_quantitative_second_jet
        A K ε L hL hA hK hε hEstimate hDA
        (U j) (r j) (s j) (hU j).1 (hR j).1 (hU j).2.1
        (hR j).2.1 (hR j).2.2.1 hsJet
    refine ⟨D, Q, ?_, ?_⟩
    · intro k
      obtain ⟨hdK, hdLp, hdJet, hdBound⟩ := hD k
      refine ⟨hdK, hdLp, hdJet, ?_⟩
      calc
        size₂ (D k) ≤ 2 * size₂ (r j) := hdBound
        _ ≤ 2 * ((1 + 8 * L) * T) :=
          mul_le_mul_of_nonneg_left (hrT j) (by norm_num)
        _ ≤ thirdConstant L * T := h₂
    · intro k l
      obtain ⟨hqK, hqLp, hqJet, hqBound⟩ := hQ k l
      refine ⟨hqK, hqLp, hqJet, ?_⟩
      calc
        size₂ (Q k l) ≤ 2 * (size₂ (s j k) + 8 * L * size₂ (r j)) := hqBound
        _ ≤ thirdConstant L * T :=
          h₃ (size₂ (r j)) (size₂ (s j k)) (hrT j) (hs j k).2.2.2
  choose D Q hDQ using hNext
  refine ⟨U, D, Q, ?_, fun j => (hDQ j).1, fun j => (hDQ j).2⟩
  intro j
  exact ⟨(hU j).1, (hU j).2.1, (hU j).2.2.1, (hUT j).trans h₁⟩

private theorem checkedExpected :
  ∀ (L : ℝ), 0 ≤ L → ∃ C₃ : ℝ, 0 < C₃ ∧
    ∀ (A : Fin 4 → E4 → C4 →L[ℂ] C4) (K : Set E4) (ε : ℝ),
    (∀ i, ContDiff ℝ ∞ (A i) ∧ HasCompactSupport (A i)) →
    IsCompact K → 0 < ε →
    (∀ (f : E4 → C4), ContDiff ℝ ∞ f →
      tsupport f ⊆ K + Metric.closedBall (0 : E4) ε →
      ∀ (i : Fin 4)
        (hD : MemLp (fun x => fderiv ℝ f x (S4StereographicMetric.basis i)) 2 volume)
        (hg : MemLp (actualFirstOrder A (fun _ => 0) f) 2 volume),
        ‖hD.toLp _‖ ≤ 2 * ‖hg.toLp _‖) →
    (∀ i j x, ‖fderiv ℝ (A i) x (S4StereographicMetric.basis j)‖ ≤ L) →
    (∀ i j k x, ‖fderiv ℝ (fun y => fderiv ℝ (A i) y (S4StereographicMetric.basis j))
      x (S4StereographicMetric.basis k)‖ ≤ L) →
    ∀ (v g : E4 → C4) (G : Fin 4 → E4 → C4)
      (H : Fin 4 → Fin 4 → E4 → C4),
    Function.support v ⊆ K → Function.support g ⊆ K →
    MemLp v 2 volume → MemLp g 2 volume →
    weakFirstOrder A (fun _ => 0) v g →
    (∀ j, Function.support (G j) ⊆ K ∧ MemLp (G j) 2 volume ∧
      firstWeakJet g (G j) j) →
    (∀ j k, Function.support (H j k) ⊆ K ∧ MemLp (H j k) 2 volume ∧
      firstWeakJet (G j) (H j k) k) →
    let T := (eLpNorm g 2 volume).toReal +
      (∑ j, (eLpNorm (G j) 2 volume).toReal) +
      ∑ j, ∑ k, (eLpNorm (H j k) 2 volume).toReal
    ∃ (U : Fin 4 → E4 → C4) (D : Fin 4 → Fin 4 → E4 → C4)
      (Q : Fin 4 → Fin 4 → Fin 4 → E4 → C4),
      (∀ j, Function.support (U j) ⊆ K ∧ MemLp (U j) 2 volume ∧
        firstWeakJet v (U j) j ∧ (eLpNorm (U j) 2 volume).toReal ≤ C₃ * T) ∧
      (∀ j k, Function.support (D j k) ⊆ K ∧ MemLp (D j k) 2 volume ∧
        firstWeakJet (U j) (D j k) k ∧ (eLpNorm (D j k) 2 volume).toReal ≤ C₃ * T) ∧
      ∀ j k l, Function.support (Q j k l) ⊆ K ∧ MemLp (Q j k l) 2 volume ∧
        firstWeakJet (D j k) (Q j k l) l ∧
        (eLpNorm (Q j k l) 2 volume).toReal ≤ C₃ * T := the_twice_differentiated_coulomb_rows_keep_one_third_jet_bound

end KnotHolonomy.ProofExecution20261113.OriginalTheTwiceDifferentiatedCoulombRowsKeepOneThirdJetBound
