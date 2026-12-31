import KnotHolonomy.ProofExecution20261113.OriginalASDRelativeGlobalRegularity

noncomputable section

open Set Function
open scoped _root_.Topology InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRelativePhysicalHilbertFrequencyContinuation

universe u v

section Hilbert

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def energy (z : ℝ → H) (t : ℝ) : ℝ :=
  ‖z t‖ ^ 2

private def frequency (z v : ℝ → H) (t : ℝ) : ℝ :=
  inner ℝ (v t) (z t) / energy z t

private def HasFrequencyJet (z v f dz : ℝ → H) (c c₁ t : ℝ) : Prop :=
  HasDerivAt z (v t + f t) t ∧ HasDerivAt v (dz t) t ∧
    ‖f t‖ ≤ c * ‖z t‖ ∧
    |inner ℝ (dz t) (z t) - inner ℝ (v t) (v t + f t)| ≤ c₁ * ‖z t‖ ^ 2

omit [InnerProductSpace ℝ H] in
private theorem energy_pos {z : ℝ → H} {t : ℝ} (ht : z t ≠ 0) :
    0 < energy z t :=
  pow_pos (norm_pos_iff.mpr ht) 2

private theorem frequency_and_log_derivative {z v f dz : ℝ → H} {c c₁ t : ℝ}
    (ht : z t ≠ 0) (jet : HasFrequencyJet z v f dz c c₁ t) :
    (∃ d, HasDerivAt (frequency z v) d t ∧ -(c₁ + c ^ 2 / 2) ≤ d) ∧
    (∃ d, HasDerivAt (fun x => Real.log (energy z x)) d t ∧
      2 * frequency z v t - 2 * c ≤ d) := by
  obtain ⟨hz, hv, hf, hbracket⟩ := jet
  let h := energy z t
  let n := frequency z v t
  let q := inner ℝ (v t) (z t)
  let p := inner ℝ (f t) (z t)
  let g := inner ℝ (v t) (v t + f t)
  let j := inner ℝ (dz t) (z t)
  let w := v t - n • z t
  have hhpos : 0 < h := energy_pos ht
  have hn : n * h = q := div_mul_cancel₀ q hhpos.ne'
  have hInnerSum : inner ℝ (z t) (v t + f t) = q + p := by
    rw [real_inner_comm (v t + f t) (z t), inner_add_left]
  have hEnergy : HasDerivAt (energy z) (2 * (q + p)) t := by
    change HasDerivAt (fun x => ‖z x‖ ^ 2) (2 * (q + p)) t
    simpa only [hInnerSum] using hz.norm_sq
  have hNumerator : HasDerivAt (fun x => inner ℝ (v x) (z x)) (g + j) t :=
    HasDerivAt.inner ℝ hv hz
  have hQuotient :
      ((g + j) * h - q * (2 * (q + p))) / h ^ 2 =
        (g + j - n * (2 * (q + p))) / h := by
    rw [← hn]
    field_simp
  have hFrequency : HasDerivAt (frequency z v) ((g + j - n * (2 * (q + p))) / h) t := by
    rw [← hQuotient]
    exact hNumerator.div hEnergy hhpos.ne'

  -- Remove the component of v parallel to z before estimating the forcing.
  have hOrthogonal : inner ℝ w (z t) = 0 := by
    change inner ℝ (v t - n • z t) (z t) = 0
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact sub_eq_zero.mpr hn.symm
  have hProjectionNorm : inner ℝ w (v t) = ‖w‖ ^ 2 := by
    have hvSplit : v t = w + n • z t := by simp [w]
    calc
      inner ℝ w (v t) = inner ℝ w (w + n • z t) := congrArg (inner ℝ w) hvSplit
      _ = ‖w‖ ^ 2 := by
        rw [inner_add_right, real_inner_smul_right, hOrthogonal, mul_zero, add_zero,
          real_inner_self_eq_norm_sq]
  have hProjection : g - n * (q + p) = ‖w‖ ^ 2 + inner ℝ w (f t) := by
    calc
      g - n * (q + p) = inner ℝ w (v t + f t) := by
        change _ = inner ℝ (v t - n • z t) (v t + f t)
        rw [inner_sub_left, real_inner_smul_left, hInnerSum]
      _ = _ := by rw [inner_add_right, hProjectionNorm]
  have hCross : -(‖w‖ * (c * ‖z t‖)) ≤ inner ℝ w (f t) :=
    (neg_le_neg (mul_le_mul_of_nonneg_left hf (norm_nonneg w))).trans
      (abs_le.mp (abs_real_inner_le_norm w (f t))).1
  have hSquare : 0 ≤ 2 * ‖w‖ ^ 2 - 2 * (‖w‖ * (c * ‖z t‖)) + c ^ 2 / 2 * h := by
    dsimp [h, energy]
    nlinarith only [sq_nonneg (2 * ‖w‖ - c * ‖z t‖)]
  have hBracketLower : -(c₁ * h) ≤ j - g := (abs_le.mp hbracket).1
  have hForce : -(c * h) ≤ p := calc
    -(c * h) = -(‖z t‖ * (c * ‖z t‖)) := by dsimp [h, energy]; ring
    _ ≤ -(‖z t‖ * ‖f t‖) := neg_le_neg (mul_le_mul_of_nonneg_left hf (norm_nonneg _))
    _ = -(‖f t‖ * ‖z t‖) := by rw [mul_comm ‖z t‖]
    _ ≤ p := (abs_le.mp (abs_real_inner_le_norm (f t) (z t))).1
  constructor
  · refine ⟨_, hFrequency, (le_div_iff₀ hhpos).2 ?_⟩
    calc
      -(c₁ + c ^ 2 / 2) * h = -(c₁ * h) - c ^ 2 / 2 * h := by ring
      _ ≤ (j - g) + 2 * ‖w‖ ^ 2 + 2 * inner ℝ w (f t) := by
        linarith only [hBracketLower, hCross, hSquare]
      _ = g + j - n * (2 * (q + p)) := by rw [add_assoc, ← mul_add, ← hProjection]; ring
  · refine ⟨_, hEnergy.log hhpos.ne', (le_div_iff₀ hhpos).2 ?_⟩
    change (2 * n - 2 * c) * h ≤ 2 * (q + p)
    rw [sub_mul, mul_assoc 2 n h, hn]
    linarith only [hForce]

private theorem monotoneOn_Icc_of_nonnegative_derivatives {s t : ℝ} {F : ℝ → ℝ}
    (hF : ∀ x ∈ Icc s t, ∃ d, HasDerivAt F d x ∧ 0 ≤ d) :
    MonotoneOn F (Icc s t) := by
  have hdiff : ∀ x ∈ Icc s t, DifferentiableAt ℝ F x := by
    intro x hx
    obtain ⟨_, hd, _⟩ := hF x hx
    exact hd.differentiableAt
  refine monotoneOn_of_deriv_nonneg (convex_Icc s t)
    (fun x hx => (hdiff x hx).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Icc]
    exact fun x hx => (hdiff x (Ioo_subset_Icc_self hx)).differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    obtain ⟨d, hd, hNonneg⟩ := hF x (Ioo_subset_Icc_self hx)
    rw [hd.deriv]
    exact hNonneg

private def forwardExponent (n c k s t : ℝ) : ℝ :=
  2 * n * (t - s) - k * (t - s) ^ 2 - 2 * c * (t - s)

private theorem forward_bound_on_nonzero_interval {z v f dz : ℝ → H} {c c₁ s t : ℝ}
    (hst : s ≤ t) (hNonzero : ∀ x ∈ Icc s t, z x ≠ 0)
    (jet : ∀ x ∈ Icc s t, HasFrequencyJet z v f dz c c₁ x) :
    energy z s * Real.exp (forwardExponent (frequency z v s) c (c₁ + c ^ 2 / 2) s t)
      ≤ energy z t := by
  let k := c₁ + c ^ 2 / 2
  let N := frequency z v
  have hs : s ∈ Icc s t := ⟨le_rfl, hst⟩
  have ht : t ∈ Icc s t := ⟨hst, le_rfl⟩
  have hSlope (x : ℝ) : HasDerivAt (fun y : ℝ => y - s) 1 x :=
    (hasDerivAt_id x).sub_const s

  have hFrequencyMono : MonotoneOn (fun x => N x + k * (x - s)) (Icc s t) := by
    apply monotoneOn_Icc_of_nonnegative_derivatives
    intro x hx
    obtain ⟨d, hd, hLower⟩ :=
      (frequency_and_log_derivative (hNonzero x hx) (jet x hx)).1
    refine ⟨d + k * 1, hd.add ((hSlope x).const_mul k), ?_⟩
    change -k ≤ d at hLower
    linarith only [hLower]

  let P := forwardExponent (N s) c k s
  have hLogMono : MonotoneOn (fun x => Real.log (energy z x) - P x) (Icc s t) := by
    apply monotoneOn_Icc_of_nonnegative_derivatives
    intro x hx
    have hIncreasing := hFrequencyMono hs hx hx.1
    have hFrequencyLower : N s ≤ N x + k * (x - s) := by simpa using hIncreasing
    have hP : HasDerivAt P (2 * N s - k * (2 * (x - s)) - 2 * c) x := by
      have hDiff := hSlope x
      have hPoly :=
        (((hDiff.const_mul (2 * N s)).sub ((hDiff.pow 2).const_mul k)).sub
          (hDiff.const_mul (2 * c)))
      convert hPoly using 1 <;> first | rfl | norm_num [pow_one]
    obtain ⟨d, hd, hLower⟩ :=
      (frequency_and_log_derivative (hNonzero x hx) (jet x hx)).2
    refine ⟨_, hd.sub hP, ?_⟩
    linarith only [hLower, hFrequencyLower]

  have hIncreasing := hLogMono hs ht hst
  have hPs : P s = 0 := by simp [P, forwardExponent]
  have hLog : Real.log (energy z s) + P t ≤ Real.log (energy z t) := by
    change Real.log (energy z s) - P s ≤ Real.log (energy z t) - P t at hIncreasing
    rw [hPs, sub_zero] at hIncreasing
    linarith only [hIncreasing]
  have hExp := Real.exp_le_exp.mpr hLog
  rw [Real.exp_add, Real.exp_log (energy_pos (hNonzero s hs)),
    Real.exp_log (energy_pos (hNonzero t ht))] at hExp
  exact hExp

private theorem forward_bound_at_right_limit {z v f dz : ℝ → H} {a b c c₁ s r : ℝ}
    (hz : ContinuousOn z (Icc a b)) (jet : ∀ x ∈ Ioo a b, HasFrequencyJet z v f dz c c₁ x)
    (hs : s ∈ Ioo a b) (hr : s < r) (hrb : r ≤ b)
    (hNonzero : ∀ x ∈ Ico s r, z x ≠ 0) :
    energy z s * Real.exp (forwardExponent (frequency z v s) c (c₁ + c ^ 2 / 2) s r)
      ≤ energy z r := by
  -- The endpoint can be a zero, so pass to it in the bound for the energy.
  have hrClosed : r ∈ closure (Ico s r) := by
    rw [closure_Ico hr.ne]
    exact ⟨hr.le, le_rfl⟩
  have hLowerContinuous :
      Continuous (fun t => energy z s *
        Real.exp (forwardExponent (frequency z v s) c (c₁ + c ^ 2 / 2) s t)) := by
    unfold forwardExponent
    fun_prop
  have hrIcc : r ∈ Icc a b := ⟨hs.1.le.trans hr.le, hrb⟩
  have hSub : Ico s r ⊆ Icc a b := fun x hx => ⟨hs.1.le.trans hx.1, hx.2.le.trans hrb⟩
  have hEnergyContinuous : ContinuousOn (energy z) (Icc a b) := by
    exact hz.norm.pow 2
  refine ContinuousWithinAt.closure_le hrClosed hLowerContinuous.continuousWithinAt
    ((hEnergyContinuous r hrIcc).mono hSub) ?_
  intro t ht
  exact forward_bound_on_nonzero_interval ht.1
    (fun x hx => hNonzero x ⟨hx.1, hx.2.trans_lt ht.2⟩)
    (fun x hx => jet x ⟨hs.1.trans_le hx.1, hx.2.trans_lt (ht.2.trans_le hrb)⟩)

private theorem forward_bound {z v f dz : ℝ → H} {a b c c₁ : ℝ}
    (hz : ContinuousOn z (Icc a b)) (jet : ∀ x ∈ Ioo a b, HasFrequencyJet z v f dz c c₁ x)
    {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Icc a b) (hst : s ≤ t) (hzs : z s ≠ 0) :
    energy z s * Real.exp (forwardExponent (frequency z v s) c (c₁ + c ^ 2 / 2) s t)
      ≤ energy z t := by
  have hNonzero : ∀ x ∈ Icc s b, z x ≠ 0 := by
    intro x hx hzx
    let zeros : Set ℝ := Icc s b ∩ z ⁻¹' ({0} : Set H)
    have hClosed : IsClosed zeros := by
      have hRestrict : ContinuousOn z (Icc s b) :=
        hz.mono (fun y hy => ⟨hs.1.le.trans hy.1, hy.2⟩)
      exact hRestrict.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hCompact : IsCompact zeros := isCompact_Icc.of_isClosed_subset hClosed (fun _ hy => hy.1)
    obtain ⟨r, hr, hrLeast⟩ := hCompact.exists_isLeast ⟨x, hx, hzx⟩
    have hrIcc : r ∈ Icc s b := hr.1
    have hzr : z r = 0 := hr.2
    have hsr : s < r := lt_of_le_of_ne hrIcc.1 (fun h => hzs (h ▸ hzr))
    have hrNonzero : ∀ y ∈ Ico s r, z y ≠ 0 := by
      intro y hy hzy
      exact (not_le_of_gt hy.2) (hrLeast ⟨⟨hy.1, hy.2.le.trans hrIcc.2⟩, hzy⟩)
    have hBound := forward_bound_at_right_limit hz jet hs hsr hrIcc.2 hrNonzero
    have hPositive : 0 < energy z s *
        Real.exp (forwardExponent (frequency z v s) c (c₁ + c ^ 2 / 2) s r) :=
      mul_pos (energy_pos hzs) (Real.exp_pos _)
    have hImpossible := hPositive.trans_le hBound
    simp [energy, hzr] at hImpossible

  rcases hst.eq_or_lt with rfl | hst
  · simp [forwardExponent]
  · exact forward_bound_at_right_limit hz jet hs hst ht.2
      (fun x hx => hNonzero x ⟨hx.1, hx.2.le.trans ht.2⟩)

private theorem reflect_jet {z v f dz : ℝ → H} {t c c₁ : ℝ}
    (jet : HasFrequencyJet z v f dz c c₁ (-t)) :
    HasFrequencyJet (fun x => z (-x)) (fun x => -v (-x)) (fun x => -f (-x))
      (fun x => dz (-x)) c c₁ t := by
  obtain ⟨hz, hv, hf, hbracket⟩ := jet
  have hNeg : HasDerivAt (fun x : ℝ => -x) (-1) t := (hasDerivAt_id t).neg
  refine ⟨?_, ?_, ?_, ?_⟩
  · change HasDerivAt (z ∘ fun x : ℝ => -x) (-v (-t) + -f (-t)) t
    simpa only [neg_smul, one_smul, neg_add] using hz.scomp t hNeg
  · change HasDerivAt (-(v ∘ fun x : ℝ => -x)) (dz (-t)) t
    simpa only [neg_smul, one_smul, neg_neg] using (hv.scomp t hNeg).neg
  · simpa only [norm_neg] using hf
  · simpa only [← neg_add, inner_neg_left, inner_neg_right, neg_neg] using hbracket

end Hilbert

theorem two_sided_physical_hilbert_frequency_bound_and_continuation :
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        (a b c c₁ : ℝ) (z v f dz : ℝ → H),
      a < b → 0 ≤ c → 0 ≤ c₁ →
      ContinuousOn z (Icc a b) →
      (∀ t ∈ Ioo a b,
        HasDerivAt z (v t + f t) t ∧ HasDerivAt v (dz t) t ∧
        ‖f t‖ ≤ c * ‖z t‖ ∧
        |inner ℝ (dz t) (z t) - inner ℝ (v t) (v t + f t)| ≤ c₁ * ‖z t‖ ^ 2) →
      let h := fun t => ‖z t‖ ^ 2;
      let N := fun t => inner ℝ (v t) (z t) / h t;
      (∀ s ∈ Ioo a b, ∀ t ∈ Icc a b, s ≤ t → z s ≠ 0 →
        h s * Real.exp (2 * N s * (t - s) - (c₁ + c ^ 2 / 2) * (t - s) ^ 2 -
          2 * c * (t - s)) ≤ h t) ∧
      (∀ s ∈ Ioo a b, ∀ t ∈ Icc a b, t ≤ s → z s ≠ 0 →
        h s * Real.exp (-(2 * N s * (s - t)) - (c₁ + c ^ 2 / 2) * (s - t) ^ 2 -
          2 * c * (s - t)) ≤ h t) ∧
      ((∃ t ∈ Icc a b, z t = 0) → ∀ t ∈ Icc a b, z t = 0) := by
  intro H _ _ a b c c₁ z v f dz hab _hc _hc₁ hz jet
  have hForward (s : ℝ) (hs : s ∈ Ioo a b) (t : ℝ) (ht : t ∈ Icc a b)
      (hst : s ≤ t) (hzs : z s ≠ 0) :
      energy z s * Real.exp (forwardExponent (frequency z v s) c (c₁ + c ^ 2 / 2) s t)
        ≤ energy z t :=
    forward_bound hz jet hs ht hst hzs
  have hBackward (s : ℝ) (hs : s ∈ Ioo a b) (t : ℝ) (ht : t ∈ Icc a b)
      (hts : t ≤ s) (hzs : z s ≠ 0) :
      energy z s * Real.exp (-(2 * frequency z v s * (s - t)) -
        (c₁ + c ^ 2 / 2) * (s - t) ^ 2 - 2 * c * (s - t)) ≤ energy z t := by
    have hReverseContinuous : ContinuousOn (fun x => z (-x)) (Icc (-b) (-a)) := by
      refine hz.comp continuous_neg.continuousOn ?_
      intro x hx
      exact ⟨by simpa only [neg_neg] using neg_le_neg hx.2,
        by simpa only [neg_neg] using neg_le_neg hx.1⟩
    have hReverseJet : ∀ x ∈ Ioo (-b) (-a),
        HasFrequencyJet (fun y => z (-y)) (fun y => -v (-y)) (fun y => -f (-y))
          (fun y => dz (-y)) c c₁ x := by
      intro x hx
      apply reflect_jet
      exact jet (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hsReverse : -s ∈ Ioo (-b) (-a) := ⟨neg_lt_neg hs.2, neg_lt_neg hs.1⟩
    have htReverse : -t ∈ Icc (-b) (-a) := ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩
    have hBound := forward_bound hReverseContinuous hReverseJet hsReverse htReverse
      (neg_le_neg hts) (by simpa only [neg_neg] using hzs)
    simpa only [forwardExponent, energy, frequency, neg_neg, inner_neg_left, neg_div,
      neg_sub_neg, mul_neg, neg_mul] using hBound
  refine ⟨hForward, hBackward, ?_⟩
  rintro ⟨t, ht, hzt⟩
  have hInterior : EqOn z (fun _ => 0) (Ioo a b) := by
    intro s hs
    by_contra hzs
    have hEnergyPos := energy_pos hzs
    have hEnergyZero : energy z t = 0 := by simp [energy, hzt]
    rcases le_total s t with hst | hts
    · have hBound := hForward s hs t ht hst hzs
      rw [hEnergyZero] at hBound
      exact (not_le_of_gt (mul_pos hEnergyPos (Real.exp_pos _))) hBound
    · have hBound := hBackward s hs t ht hts hzs
      rw [hEnergyZero] at hBound
      exact (not_le_of_gt (mul_pos hEnergyPos (Real.exp_pos _))) hBound
  exact hInterior.of_subset_closure hz continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo hab.ne])

theorem same_spatial_graph_with_bounded_relative_zeroth_order_term_has_unique_continuation :
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        (D : Type v) [NormedAddCommGroup D] [NormedSpace ℝ D]
        (i T : D →L[ℝ] H) (B : ℝ → H →L[ℝ] H) (a b c : ℝ)
        (w w' : ℝ → D),
      a < b → 0 ≤ c → Function.Injective i →
      (∀ x y : D, inner ℝ (T x) (i y) = inner ℝ (i x) (T y)) →
      ContinuousOn w (Icc a b) →
      (∀ t ∈ Ioo a b, HasDerivAt w (w' t) t ∧ ‖B t‖ ≤ c ∧
        i (w' t) = T (w t) + B t (i (w t))) →
      (∃ t ∈ Icc a b, i (w t) = 0) →
      ∀ t ∈ Icc a b, w t = 0 := by
  intro H _ _ D _ _ i T B a b c w w' hab hc hi hSymm hw hEvolve hZero
  let z := fun t => i (w t)
  let v := fun t => T (w t)
  let f := fun t => B t (z t)
  let dz := fun t => T (w' t)
  have hz : ContinuousOn z (Icc a b) := i.continuous.comp_continuousOn hw
  have jet : ∀ t ∈ Ioo a b, HasFrequencyJet z v f dz c 0 t := by
    intro t ht
    obtain ⟨hDerivative, hB, hEquation⟩ := hEvolve t ht
    have hdz : HasDerivAt z (i (w' t)) t := by
      change HasDerivAt (i ∘ w) (i (w' t)) t
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        one_smul] using (i.hasFDerivAt.comp t hDerivative.hasFDerivAt).hasDerivAt
    have hdv : HasDerivAt v (dz t) t := by
      change HasDerivAt (T ∘ w) (T (w' t)) t
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        one_smul] using (T.hasFDerivAt.comp t hDerivative.hasFDerivAt).hasDerivAt
    refine ⟨?_, hdv, ?_, ?_⟩
    · rw [hEquation] at hdz
      exact hdz
    · exact ((B t).le_opNorm (z t)).trans
        (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
    · -- The fixed symmetric graph gives an exact cancellation of the bracket.
      change |inner ℝ (T (w' t)) (i (w t)) -
          inner ℝ (T (w t)) (T (w t) + B t (i (w t)))| ≤ 0 * ‖z t‖ ^ 2
      rw [← hEquation, hSymm (w' t) (w t), real_inner_comm (T (w t)) (i (w' t)),
        sub_self, abs_zero, zero_mul]
  have hzZero := (two_sided_physical_hilbert_frequency_bound_and_continuation H a b c 0
    z v f dz hab hc le_rfl hz jet).2.2 hZero
  intro t ht
  apply hi
  simpa only [map_zero] using hzZero t ht

end KnotHolonomy.ProofExecution20261113.OriginalASDRelativePhysicalHilbertFrequencyContinuation
