import KnotHolonomy.ProofExecution20261113.OriginalCoulombSameFieldHasItsActualHigherWeakJets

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
open private literal_jet_on_buffer firstWeakJet_congr dx dx_smooth dx_compact
    apply_coefficient_Lp from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombSameFieldHasItsActualHigherWeakJets

namespace KnotHolonomy.ProofExecution20261113.OriginalTheDifferentiatedWeakCoulombRowHasAQuantitativeSecondJet

private abbrev size₂ (f : E4 → C4) : ℝ := (eLpNorm f 2 volume).toReal

private abbrev contracted (P : Fin 4 → E4 → C4 →L[ℂ] C4)
    (U : Fin 4 → E4 → C4) (x : E4) : C4 :=
  ∑ i : Fin 4, P i x (U i x)

/- Transport the actual estimate before choosing the next weak derivative.
   The indicator changes representatives only on a null set. -/
private theorem literal_first_estimate
    {A : Fin 4 → E4 → C4 →L[ℂ] C4} {K : Set E4} {ε : ℝ}
    (hA : ∀ i, ContDiff ℝ ∞ (A i) ∧ HasCompactSupport (A i))
    (hK : IsCompact K) (hε : 0 < ε)
    (hEstimate : ∀ (f : E4 → C4), ContDiff ℝ ∞ f →
      tsupport f ⊆ K + Metric.closedBall (0 : E4) ε →
      ∀ (i : Fin 4)
        (hD : MemLp (fun x => fderiv ℝ f x (S4StereographicMetric.basis i)) 2 volume)
        (hg : MemLp (actualFirstOrder A (fun _ => 0) f) 2 volume),
        ‖hD.toLp _‖ ≤ 2 * ‖hg.toLp _‖)
    {v g : E4 → C4} (hvK : Function.support v ⊆ K)
    (hgK : Function.support g ⊆ K) (hv : MemLp v 2 volume)
    (hg : MemLp g 2 volume) (hrow : weakFirstOrder A (fun _ => 0) v g) :
    ∃ U : Fin 4 → E4 → C4, ∀ i,
      Function.support (U i) ⊆ K ∧ MemLp (U i) 2 volume ∧
      firstWeakJet v (U i) i ∧ size₂ (U i) ≤ 2 * size₂ g := by
  classical
  obtain ⟨J, hJ, hNorm, hJK⟩ :=
    the_same_compact_weak_field_has_its_actual_first_jet
      A (fun _ => 0) K v g 2 ε hA contDiff_const HasCompactSupport.zero
      hK hvK hgK hv hg hrow (by norm_num) hε hEstimate
  let U (i : Fin 4) := K.indicator (J i : E4 → C4)
  refine ⟨U, ?_⟩
  intro i
  obtain ⟨hLp, hSupp, hEq⟩ := literal_jet_on_buffer hK (J i) (hJK i)
  have hEqLp : hLp.toLp (U i) = J i := by
    apply Lp.ext
    calc
      ⇑(hLp.toLp (U i)) =ᵐ[volume] U i := hLp.coeFn_toLp
      _ =ᵐ[volume] ⇑(J i) := hEq.symm
  have hWeak : firstWeakJet v (U i) i :=
    firstWeakJet_congr (hJ i) EventuallyEq.rfl hEq
  refine ⟨hSupp, hLp, hWeak, ?_⟩
  calc
    size₂ (U i) = ‖hLp.toLp (U i)‖ := (Lp.norm_toLp _ hLp).symm
    _ = ‖J i‖ := congrArg norm hEqLp
    _ ≤ 2 * ‖hg.toLp g‖ := hNorm i hg
    _ = 2 * size₂ g := congrArg (fun t : ℝ => 2 * t) (Lp.norm_toLp g hg)

/- On a finite coefficient row the L² cost is at most four times
   the common product bound. Work with the exact pointwise sum. -/
private theorem contracted_estimate
    {K : Set E4} {L R : ℝ} {P : Fin 4 → E4 → C4 →L[ℂ] C4}
    {U : Fin 4 → E4 → C4} (hL : 0 ≤ L)
    (hP : ∀ i, ContDiff ℝ ∞ (P i) ∧ HasCompactSupport (P i))
    (hPL : ∀ i x, ‖P i x‖ ≤ L)
    (hU : ∀ i, Function.support (U i) ⊆ K ∧ MemLp (U i) 2 volume)
    (hUR : ∀ i, size₂ (U i) ≤ R) :
    Function.support (contracted P U) ⊆ K ∧
    MemLp (contracted P U) 2 volume ∧
    size₂ (contracted P U) ≤ 4 * L * R := by
  let F (i : Fin 4) (x : E4) := P i x (U i x)
  have hF (i : Fin 4) : MemLp (F i) 2 volume :=
    apply_coefficient_Lp (hP i).1 (hP i).2 (hU i).2
  have hFK : Function.support (contracted P U) ⊆ K := by
    intro x hx
    by_contra hn
    have hu (i : Fin 4) : U i x = 0 :=
      not_not.mp (fun h => hn ((hU i).1 h))
    exact hx (by simp only [contracted, hu, map_zero, Finset.sum_const_zero])
  have hSum : MemLp (contracted P U) 2 volume :=
    memLp_finsetSum Finset.univ (f := F) (fun i _ => hF i)
  let W (i : Fin 4) := (hF i).toLp (F i)
  have hW (i : Fin 4) : ‖W i‖ ≤ L * R := by
    let V := (hU i).2.toLp (U i)
    have hRaw (x : E4) : ‖F i x‖ ≤ L * ‖U i x‖ := by
      calc
        ‖F i x‖ ≤ ‖P i x‖ * ‖U i x‖ := (P i x).le_opNorm (U i x)
        _ ≤ L * ‖U i x‖ :=
          mul_le_mul_of_nonneg_right (hPL i x) (norm_nonneg _)
    have hWF : ⇑(W i) =ᵐ[volume] F i := (hF i).coeFn_toLp
    have hVU : ⇑V =ᵐ[volume] U i := (hU i).2.coeFn_toLp
    have hPoint : ∀ᵐ x ∂volume, ‖W i x‖ ≤ L * ‖V x‖ := by
      filter_upwards [hWF, hVU] with x hx hx'
      rw [hx, hx']
      exact hRaw x
    have hV : ‖V‖ ≤ R := by
      dsimp only [V]
      rw [Lp.norm_toLp]
      exact hUR i
    exact (Lp.norm_le_mul_norm_of_ae_le_mul hPoint).trans
      (mul_le_mul_of_nonneg_left hV hL)
  have hAll : ∀ᵐ x ∂volume, ∀ i, W i x = F i x :=
    ae_all_iff.mpr fun i => (hF i).coeFn_toLp
  have hContracted : contracted P U =ᵐ[volume] fun x => ∑ i, W i x := by
    filter_upwards [hAll] with x hx
    change (∑ i, F i x) = ∑ i, W i x
    exact Finset.sum_congr rfl (fun i _ => (hx i).symm)
  have hEq : hSum.toLp (contracted P U) = ∑ i, W i := by
    apply Lp.ext
    calc
      ⇑(hSum.toLp (contracted P U)) =ᵐ[volume] contracted P U := hSum.coeFn_toLp
      _ =ᵐ[volume] (fun x => ∑ i, W i x) := hContracted
      _ =ᵐ[volume] ⇑(∑ i, W i) := (Lp.coeFn_fun_finsetSum Finset.univ W).symm
  refine ⟨hFK, hSum, ?_⟩
  calc
    size₂ (contracted P U) = ‖hSum.toLp _‖ := (Lp.norm_toLp _ hSum).symm
    _ = ‖∑ i, W i‖ := congrArg norm hEq
    _ ≤ ∑ i, ‖W i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 4, L * R := Finset.sum_le_sum (fun i _ => hW i)
    _ = 4 * L * R := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      norm_num; ring

private theorem subtract_estimate
    {K : Set E4} {f g : E4 → C4} {R : ℝ}
    (hfK : Function.support f ⊆ K) (hf : MemLp f 2 volume)
    (hg : Function.support g ⊆ K ∧ MemLp g 2 volume ∧ size₂ g ≤ R) :
    Function.support (f - g) ⊆ K ∧ MemLp (f - g) 2 volume ∧
      size₂ (f - g) ≤ size₂ f + R := by
  have hK : Function.support (f - g) ⊆ K := by
    intro x hx
    by_contra hn
    have hf0 : f x = 0 := not_not.mp (fun h => hn (hfK h))
    have hg0 : g x = 0 := not_not.mp (fun h => hn (hg.1 h))
    exact hx (by rw [Pi.sub_apply, hf0, hg0, sub_zero])
  have hfg := hf.sub hg.2.1
  refine ⟨hK, hfg, ?_⟩
  calc
    size₂ (f - g) = ‖hfg.toLp _‖ := (Lp.norm_toLp _ hfg).symm
    _ = ‖hf.toLp f - hg.2.1.toLp g‖ := congrArg norm (hf.toLp_sub hg.2.1)
    _ ≤ ‖hf.toLp f‖ + ‖hg.2.1.toLp g‖ := norm_sub_le _ _
    _ = size₂ f + size₂ g :=
      congrArg₂ (fun a b : ℝ => a + b) (Lp.norm_toLp f hf) (Lp.norm_toLp g hg.2.1)
    _ ≤ size₂ f + R := add_le_add le_rfl hg.2.2

private theorem differentiated_estimate
    {A : Fin 4 → E4 → C4 →L[ℂ] C4} {K : Set E4} {L : ℝ}
    {v g : E4 → C4} {U : Fin 4 → E4 → C4} {j : Fin 4} {gj : E4 → C4}
    (hA : ∀ i, ContDiff ℝ ∞ (A i) ∧ HasCompactSupport (A i))
    (hL : 0 ≤ L) (hDA : ∀ i x, ‖dx (A i) j x‖ ≤ L)
    (hv : MemLp v 2 volume) (hg : MemLp g 2 volume)
    (hrow : weakFirstOrder A (fun _ => 0) v g)
    (hU : ∀ i, Function.support (U i) ⊆ K ∧ MemLp (U i) 2 volume ∧
      firstWeakJet v (U i) i ∧ size₂ (U i) ≤ 2 * size₂ g)
    (hG : Function.support gj ⊆ K ∧ MemLp gj 2 volume ∧ firstWeakJet g gj j) :
    let r := gj - contracted (fun i => dx (A i) j) U
    Function.support r ⊆ K ∧ MemLp r 2 volume ∧
      weakFirstOrder A (fun _ => 0) (U j) r ∧
      size₂ r ≤ size₂ gj + 8 * L * size₂ g := by
  intro r
  let P (i : Fin 4) := dx (A i) j
  have hP (i : Fin 4) : ContDiff ℝ ∞ (P i) ∧ HasCompactSupport (P i) :=
    ⟨dx_smooth (hA i).1 j, dx_compact (hA i).2 j⟩
  have hSum := contracted_estimate (U := U) (K := K) (R := 2 * size₂ g) hL hP hDA
    (fun i => ⟨(hU i).1, (hU i).2.1⟩) (fun i => (hU i).2.2.2)
  obtain ⟨hrK, hrLp, hrBound⟩ := subtract_estimate hG.1 hG.2.1 hSum
  let B : E4 → C4 →L[ℂ] C4 := fun _ => 0
  let t := fun x => gj x - (∑ i, dx (A i) j x (U i x)) - dx B j x (v x)
  have ht : weakFirstOrder A B (U j) t :=
    (the_same_weak_row_has_its_actual_differentiated_commutator
      A B v g U j gj hA contDiff_const HasCompactSupport.zero hv hg hG.2.1
      (fun i => ⟨(hU i).2.1, (hU i).2.2.1⟩) hG.2.2 hrow).2
  have he : t = r := by
    funext x
    have hB : fderiv ℝ B x = 0 := fderiv_const_apply _
    simp only [t, r, contracted, Pi.sub_apply, dx, hB, zero_apply, sub_zero]
  rw [he] at ht
  refine ⟨hrK, hrLp, ht, ?_⟩
  calc
    size₂ r ≤ size₂ gj + 4 * L * (2 * size₂ g) := hrBound
    _ = size₂ gj + 8 * L * size₂ g := by ring

theorem the_differentiated_weak_coulomb_row_has_a_quantitative_second_jet :
    ∀ (A : Fin 4 → E4 → C4 →L[ℂ] C4) (K : Set E4) (ε L : ℝ),
    0 ≤ L → (∀ i, ContDiff ℝ ∞ (A i) ∧ HasCompactSupport (A i)) →
    IsCompact K → 0 < ε →
    (∀ (f : E4 → C4), ContDiff ℝ ∞ f →
      tsupport f ⊆ K + Metric.closedBall (0 : E4) ε →
      ∀ (i : Fin 4)
        (hD : MemLp (fun x => fderiv ℝ f x (S4StereographicMetric.basis i)) 2 volume)
        (hg : MemLp (actualFirstOrder A (fun _ => 0) f) 2 volume),
        ‖hD.toLp _‖ ≤ 2 * ‖hg.toLp _‖) →
    (∀ i j x, ‖fderiv ℝ (A i) x (S4StereographicMetric.basis j)‖ ≤ L) →
    ∀ (v g : E4 → C4) (G : Fin 4 → E4 → C4),
    Function.support v ⊆ K → Function.support g ⊆ K →
    MemLp v 2 volume → MemLp g 2 volume →
    weakFirstOrder A (fun _ => 0) v g →
    (∀ j, Function.support (G j) ⊆ K ∧ MemLp (G j) 2 volume ∧
      firstWeakJet g (G j) j) →
    ∃ (U : Fin 4 → E4 → C4) (J : Fin 4 → Fin 4 → E4 → C4),
      (∀ j, Function.support (U j) ⊆ K ∧ MemLp (U j) 2 volume ∧
        firstWeakJet v (U j) j ∧
        (eLpNorm (U j) 2 volume).toReal ≤ 2 * (eLpNorm g 2 volume).toReal) ∧
      (∀ j,
        let r := fun x => G j x - ∑ i : Fin 4,
          (fderiv ℝ (A i) x (S4StereographicMetric.basis j)) (U i x)
        Function.support r ⊆ K ∧ MemLp r 2 volume ∧
        weakFirstOrder A (fun _ => 0) (U j) r ∧
        (eLpNorm r 2 volume).toReal ≤
          (eLpNorm (G j) 2 volume).toReal + 8 * L * (eLpNorm g 2 volume).toReal) ∧
      ∀ j k, Function.support (J j k) ⊆ K ∧ MemLp (J j k) 2 volume ∧
        firstWeakJet (U j) (J j k) k ∧
        (eLpNorm (J j k) 2 volume).toReal ≤
          2 * ((eLpNorm (G j) 2 volume).toReal + 8 * L * (eLpNorm g 2 volume).toReal) := by
  intro A K ε L hL hA hK hε hEstimate hDA v g G hvK hgK hv hg hrow hG
  obtain ⟨U, hU⟩ := literal_first_estimate hA hK hε hEstimate hvK hgK hv hg hrow
  let r (j : Fin 4) := G j - contracted (fun i => dx (A i) j) U
  have hr (j : Fin 4) :
      Function.support (r j) ⊆ K ∧ MemLp (r j) 2 volume ∧
      weakFirstOrder A (fun _ => 0) (U j) (r j) ∧
      size₂ (r j) ≤ size₂ (G j) + 8 * L * size₂ g :=
    differentiated_estimate (j := j) hA hL (fun i => hDA i j)
      hv hg hrow hU (hG j)
  have hNext (j : Fin 4) :
      ∃ D : Fin 4 → E4 → C4, ∀ k,
        Function.support (D k) ⊆ K ∧ MemLp (D k) 2 volume ∧
        firstWeakJet (U j) (D k) k ∧ size₂ (D k) ≤ 2 * size₂ (r j) :=
    literal_first_estimate hA hK hε hEstimate
      (hU j).1 (hr j).1 (hU j).2.1 (hr j).2.1 (hr j).2.2.1
  choose J hJ using hNext
  refine ⟨U, J, hU, hr, ?_⟩
  intro j k
  obtain ⟨hKjk, hLpjk, hWeakjk, hBoundjk⟩ := hJ j k
  refine ⟨hKjk, hLpjk, hWeakjk, ?_⟩
  calc
    size₂ (J j k) ≤ 2 * size₂ (r j) := hBoundjk
    _ ≤ 2 * (size₂ (G j) + 8 * L * size₂ g) :=
      mul_le_mul_of_nonneg_left (hr j).2.2.2 (by norm_num)

private theorem checkedExpected :
  ∀ (A : Fin 4 → E4 → C4 →L[ℂ] C4) (K : Set E4) (ε L : ℝ),
    0 ≤ L → (∀ i, ContDiff ℝ ∞ (A i) ∧ HasCompactSupport (A i)) →
    IsCompact K → 0 < ε →
    (∀ (f : E4 → C4), ContDiff ℝ ∞ f →
      tsupport f ⊆ K + Metric.closedBall (0 : E4) ε →
      ∀ (i : Fin 4)
        (hD : MemLp (fun x => fderiv ℝ f x (S4StereographicMetric.basis i)) 2 volume)
        (hg : MemLp (actualFirstOrder A (fun _ => 0) f) 2 volume),
        ‖hD.toLp _‖ ≤ 2 * ‖hg.toLp _‖) →
    (∀ i j x, ‖fderiv ℝ (A i) x (S4StereographicMetric.basis j)‖ ≤ L) →
    ∀ (v g : E4 → C4) (G : Fin 4 → E4 → C4),
    Function.support v ⊆ K → Function.support g ⊆ K →
    MemLp v 2 volume → MemLp g 2 volume →
    weakFirstOrder A (fun _ => 0) v g →
    (∀ j, Function.support (G j) ⊆ K ∧ MemLp (G j) 2 volume ∧
      firstWeakJet g (G j) j) →
    ∃ (U : Fin 4 → E4 → C4) (J : Fin 4 → Fin 4 → E4 → C4),
      (∀ j, Function.support (U j) ⊆ K ∧ MemLp (U j) 2 volume ∧
        firstWeakJet v (U j) j ∧
        (eLpNorm (U j) 2 volume).toReal ≤ 2 * (eLpNorm g 2 volume).toReal) ∧
      (∀ j,
        let r := fun x => G j x - ∑ i : Fin 4,
          (fderiv ℝ (A i) x (S4StereographicMetric.basis j)) (U i x)
        Function.support r ⊆ K ∧ MemLp r 2 volume ∧
        weakFirstOrder A (fun _ => 0) (U j) r ∧
        (eLpNorm r 2 volume).toReal ≤
          (eLpNorm (G j) 2 volume).toReal + 8 * L * (eLpNorm g 2 volume).toReal) ∧
      ∀ j k, Function.support (J j k) ⊆ K ∧ MemLp (J j k) 2 volume ∧
        firstWeakJet (U j) (J j k) k ∧
        (eLpNorm (J j k) 2 volume).toReal ≤
          2 * ((eLpNorm (G j) 2 volume).toReal + 8 * L * (eLpNorm g 2 volume).toReal) := the_differentiated_weak_coulomb_row_has_a_quantitative_second_jet

end KnotHolonomy.ProofExecution20261113.OriginalTheDifferentiatedWeakCoulombRowHasAQuantitativeSecondJet
