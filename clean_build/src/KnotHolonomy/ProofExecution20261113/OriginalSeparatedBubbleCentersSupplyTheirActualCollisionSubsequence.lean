import KnotHolonomy.ProofExecution20261113.OriginalASDRoundBubblesBoundTheirActualProtectedExtraction

noncomputable section

open Set Filter
open scoped _root_.Topology

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalSeparatedBubbleCentersSupplyTheirActualCollisionSubsequence

universe u

abbrev E4 := EuclideanSpace ℝ (Fin 4)

def ExpectedWholeB2605 : Prop :=
  ∀ (J : Type u) [Countable J]
    (center : J → ℕ → E4) (radius : J → ℕ → ℝ),
    (∀ i n, 0 < radius i n) →
    (∀ i j, i ≠ j → Tendsto (fun n =>
      radius i n / radius j n + radius j n / radius i n +
        dist (center i n) (center j n) / radius i n) atTop atTop) →
    let relativeCenter := fun i j n =>
      (radius i n + radius j n)⁻¹ • (center j n - center i n)
    let scalePart := fun i j n => radius j n / (radius i n + radius j n)
    let compactCenter := fun i j n =>
      (1 + ‖relativeCenter i j n‖)⁻¹ • relativeCenter i j n
    ∃ (subseq : ℕ → ℕ) (collision : J → J → Option E4)
      (scaleLimit : J → J → ℝ) (centerLimit : J → J → E4),
      let c := fun i n => center i (subseq n)
      let r := fun i n => radius i (subseq n)
      let normalizedCenter := fun i j n => (r i n)⁻¹ • (c j n - c i n)
      let ratio := fun i j n => r j n / r i n
      StrictMono subseq ∧
      (∀ i j,
        scaleLimit i j ∈ Icc 0 1 ∧ centerLimit i j ∈ Metric.closedBall (0 : E4) 1 ∧
        Tendsto (scalePart i j ∘ subseq) atTop (𝓝 (scaleLimit i j)) ∧
        Tendsto (compactCenter i j ∘ subseq) atTop (𝓝 (centerLimit i j))) ∧
      (∀ i j, i ≠ j →
        Tendsto (fun n => dist (c i n) (c j n) / (r i n + r j n)) atTop atTop ∨
        (∃ p, collision i j = some p ∧ Tendsto (normalizedCenter i j) atTop (𝓝 p) ∧
          Tendsto (ratio i j) atTop (𝓝 0)) ∨
        (∃ p, collision j i = some p ∧ Tendsto (normalizedCenter j i) atTop (𝓝 p) ∧
          Tendsto (ratio j i) atTop (𝓝 0)))

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

private def compactify (x : E4) : E4 := (1 + ‖x‖)⁻¹ • x

private def uncompactify (x : E4) : E4 := (1 - ‖x‖)⁻¹ • x

private theorem norm_compactify (x : E4) : ‖compactify x‖ = ‖x‖ / (1 + ‖x‖) := by
  rw [compactify, norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]

private theorem norm_compactify_lt_one (x : E4) : ‖compactify x‖ < 1 := by
  rw [norm_compactify]
  exact (div_lt_one (by positivity)).mpr (lt_add_of_pos_left _ zero_lt_one)

private theorem uncompactify_compactify (x : E4) :
    uncompactify (compactify x) = x := by
  have h : 1 - ‖x‖ / (1 + ‖x‖) = (1 + ‖x‖)⁻¹ := by
    have hx : 1 + ‖x‖ ≠ 0 := by positivity
    field_simp [hx]
    ring
  rw [uncompactify, norm_compactify, h, inv_inv, compactify, smul_inv_smul₀ (by positivity)]

private theorem tendsto_from_compact_interior {z : ℕ → E4} {p : E4}
    (h : Tendsto (fun n => compactify (z n)) atTop (𝓝 p)) (hp : ‖p‖ < 1) :
    Tendsto z atTop (𝓝 (uncompactify p)) := by
  have hDen : Tendsto (fun n => 1 - ‖compactify (z n)‖) atTop (𝓝 (1 - ‖p‖)) :=
    tendsto_const_nhds.sub h.norm
  have hInv := (hDen.inv₀ (sub_ne_zero.mpr hp.ne')).smul h
  change Tendsto (fun n => uncompactify (compactify (z n))) atTop (𝓝 (uncompactify p)) at hInv
  simpa only [uncompactify_compactify] using hInv

private theorem tendsto_norm_from_compact_boundary {z : ℕ → E4} {p : E4}
    (h : Tendsto (fun n => compactify (z n)) atTop (𝓝 p)) (hp : ‖p‖ = 1) :
    Tendsto (fun n => ‖z n‖) atTop atTop := by
  refine tendsto_atTop.2 fun B => ?_
  by_cases hB : 0 ≤ B
  · have hBpos : 0 < 1 + B := by positivity
    have hLt : B / (1 + B) < ‖p‖ := by
      rw [hp]
      exact (div_lt_one hBpos).mpr (lt_add_of_pos_left _ zero_lt_one)
    filter_upwards [h.norm.eventually_const_lt hLt] with n hn
    rw [norm_compactify] at hn
    have hz : 0 < 1 + ‖z n‖ := by positivity
    have hCross := (div_lt_div_iff₀ hBpos hz).mp hn
    nlinarith only [hCross]
  · exact Eventually.of_forall fun n => le_trans (le_of_lt (lt_of_not_ge hB)) (norm_nonneg _)

private theorem one_sub_radius_fraction {a b : ℝ} (h : a + b ≠ 0) :
    1 - b / (a + b) = a / (a + b) := by
  field_simp [h]
  ring

theorem the_same_separated_bubble_centers_supply_their_actual_collision_subsequence :
    ExpectedWholeB2605.{u} := by
  intro J _ center radius hRadius hSeparation relativeCenter scalePart compactCenter
  classical
  let admissible : Set ((J × J) → ℝ × E4) :=
    {L | ∀ q, L q ∈ Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : E4) 1}
  let packed (n : ℕ) (q : J × J) : ℝ × E4 :=
    (scalePart q.1 q.2 n, compactCenter q.1 q.2 n)
  have hCompact : IsCompact admissible :=
    isCompact_pi_infinite fun _ => isCompact_Icc.prod (isCompact_closedBall _ _)
  have hPacked (n : ℕ) : packed n ∈ admissible := by
    intro q
    have ha := hRadius q.1 n
    have hb := hRadius q.2 n
    have hSum := add_pos ha hb
    refine ⟨⟨div_nonneg hb.le hSum.le, (div_le_one hSum).mpr ?_⟩, ?_⟩
    · exact le_add_of_nonneg_left ha.le
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_compactify_lt_one (relativeCenter q.1 q.2 n)).le
  obtain ⟨L, hL, subseq, hs, hPackedConv⟩ := hCompact.tendsto_subseq hPacked
  let scaleLimit (i j : J) : ℝ := (L (i, j)).1
  let centerLimit (i j : J) : E4 := (L (i, j)).2
  have hLimits (i j : J) :
      scaleLimit i j ∈ Icc 0 1 ∧ centerLimit i j ∈ Metric.closedBall 0 1 ∧
      Tendsto (scalePart i j ∘ subseq) atTop (𝓝 (scaleLimit i j)) ∧
      Tendsto (compactCenter i j ∘ subseq) atTop (𝓝 (centerLimit i j)) := by
    have hPoint := tendsto_pi_nhds.1 hPackedConv (i, j)
    exact ⟨(hL (i, j)).1, (hL (i, j)).2, hPoint.fst_nhds, hPoint.snd_nhds⟩
  let c (i : J) (n : ℕ) := center i (subseq n)
  let r (i : J) (n : ℕ) := radius i (subseq n)
  let d (i j : J) (n : ℕ) := relativeCenter i j (subseq n)
  let w (i j : J) (n : ℕ) := scalePart i j (subseq n)
  have hr (i : J) (n : ℕ) : 0 < r i n := hRadius i (subseq n)
  have hSum (i j : J) (n : ℕ) : 0 < r i n + r j n := add_pos (hr i n) (hr j n)
  have hComplement (i j : J) (n : ℕ) : 1 - w i j n = r i n / (r i n + r j n) :=
    one_sub_radius_fraction (hSum i j n).ne'
  have hNorm (i j : J) (n : ℕ) :
      ‖d i j n‖ = dist (c i n) (c j n) / (r i n + r j n) := by
    change ‖(r i n + r j n)⁻¹ • (c j n - c i n)‖ = _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hSum i j n).le), div_eq_inv_mul,
      dist_comm (c i n) (c j n), dist_eq_norm]
  have hRatioSmall (i j : J) (n : ℕ) : w i j n / (1 - w i j n) = r j n / r i n := by
    rw [hComplement]
    exact div_div_div_cancel_right₀ (hSum i j n).ne' _ _
  have hRatioLarge (i j : J) (n : ℕ) : (1 - w i j n) / w i j n = r i n / r j n := by
    rw [hComplement]
    exact div_div_div_cancel_right₀ (hSum i j n).ne' _ _
  have hDistFraction (i j : J) (n : ℕ) :
      ‖d i j n‖ / (1 - w i j n) = dist (c i n) (c j n) / r i n := by
    rw [hNorm, hComplement]
    exact div_div_div_cancel_right₀ (hSum i j n).ne' _ _
  have hCenterFraction (i j : J) (n : ℕ) :
      (1 - w i j n)⁻¹ • d i j n = (r i n)⁻¹ • (c j n - c i n) := by
    rw [hComplement]
    change (r i n / (r i n + r j n))⁻¹ •
        ((r i n + r j n)⁻¹ • (c j n - c i n)) = _
    rw [smul_smul]
    congr 1
    rw [inv_div]
    field_simp [(hr i n).ne', (hSum i j n).ne']
  have hSwapScale (i j : J) : scaleLimit j i = 1 - scaleLimit i j := by
    have hSwap (n : ℕ) : w j i n = 1 - w i j n := by
      rw [hComplement]
      change r i n / (r j n + r i n) = r i n / (r i n + r j n)
      rw [add_comm (r j n) (r i n)]
    have hOpp : Tendsto (fun n => 1 - w i j n) atTop (𝓝 (1 - scaleLimit i j)) :=
      tendsto_const_nhds.sub (hLimits i j).2.2.1
    have hRev : Tendsto (fun n => 1 - w i j n) atTop (𝓝 (scaleLimit j i)) := by
      have hx : Tendsto (fun n => w j i n) atTop (𝓝 (scaleLimit j i)) :=
        (hLimits j i).2.2.1
      simpa only [hSwap] using hx
    exact tendsto_nhds_unique hRev hOpp
  have hSwapCenter (i j : J) : centerLimit j i = -centerLimit i j := by
    have hSwap (n : ℕ) : d j i n = -d i j n := by
      change (r j n + r i n)⁻¹ • (c i n - c j n) = -((r i n + r j n)⁻¹ • (c j n - c i n))
      rw [add_comm (r j n) (r i n), ← smul_neg, neg_sub]
    have hCompactSwap (n : ℕ) : compactify (d j i n) = -compactify (d i j n) := by
      rw [hSwap, compactify, norm_neg, smul_neg, compactify]
    have hRev : Tendsto (fun n => compactify (d j i n)) atTop (𝓝 (centerLimit j i)) :=
      (hLimits j i).2.2.2
    have hNeg : Tendsto (fun n => -compactify (d i j n)) atTop (𝓝 (-centerLimit i j)) :=
      ((hLimits i j).2.2.2).neg
    rw [show (fun n => compactify (d j i n)) = (fun n => -compactify (d i j n)) from
      funext hCompactSwap] at hRev
    exact tendsto_nhds_unique hRev hNeg
  let collision (i j : J) : Option E4 :=
    if scaleLimit i j = 0 ∧ ‖centerLimit i j‖ < 1 then
      some (uncompactify (centerLimit i j)) else none
  have hFiniteCenter (i j : J) (hInside : ‖centerLimit i j‖ < 1) :
      Tendsto (d i j) atTop (𝓝 (uncompactify (centerLimit i j))) :=
    tendsto_from_compact_interior (hLimits i j).2.2.2 hInside
  have hNested (i j : J) (hZero : scaleLimit i j = 0) (hInside : ‖centerLimit i j‖ < 1) :
      ∃ p, collision i j = some p ∧
        Tendsto (fun n => (r i n)⁻¹ • (c j n - c i n)) atTop (𝓝 p) ∧
        Tendsto (fun n => r j n / r i n) atTop (𝓝 0) := by
    have hScale : Tendsto (w i j) atTop (𝓝 0) := hZero ▸ (hLimits i j).2.2.1
    have hDen : Tendsto (fun n => 1 - w i j n) atTop (𝓝 (1 : ℝ)) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hScale
    have hInv : Tendsto (fun n => (1 - w i j n)⁻¹) atTop (𝓝 (1 : ℝ)) := by
      simpa only [inv_one] using hDen.inv₀ one_ne_zero
    refine ⟨uncompactify (centerLimit i j), ?_, ?_, ?_⟩
    · simp [collision, hZero, hInside]
    · simpa only [hCenterFraction, one_smul] using (hInv.smul (hFiniteCenter i j hInside))
    · have hQuot : Tendsto (fun n => w i j n / (1 - w i j n)) atTop (𝓝 ((0 : ℝ) / 1)) :=
        hScale.div hDen one_ne_zero
      simpa only [hRatioSmall, zero_div] using hQuot
  refine ⟨subseq, collision, scaleLimit, centerLimit, hs, hLimits, ?_⟩
  intro i j hij
  have hLe : ‖centerLimit i j‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using (hLimits i j).2.1
  by_cases hBoundary : ‖centerLimit i j‖ = 1
  · left
    simpa only [hNorm] using tendsto_norm_from_compact_boundary
      (z := d i j) (hLimits i j).2.2.2 hBoundary
  · right
    have hInside : ‖centerLimit i j‖ < 1 := lt_of_le_of_ne hLe hBoundary
    by_cases hZero : scaleLimit i j = 0
    · exact Or.inl (hNested i j hZero hInside)
    · right
      have hOne : scaleLimit i j = 1 := by
        by_contra hNotOne
        have hDenNonzero : 1 - scaleLimit i j ≠ 0 := sub_ne_zero.mpr (Ne.symm hNotOne)
        have hS : Tendsto (w i j) atTop (𝓝 (scaleLimit i j)) := (hLimits i j).2.2.1
        have hDen : Tendsto (fun n => 1 - w i j n) atTop (𝓝 (1 - scaleLimit i j)) :=
          tendsto_const_nhds.sub hS
        have hBounded : Tendsto (fun n => r i n / r j n + r j n / r i n +
            dist (c i n) (c j n) / r i n) atTop
              (𝓝 ((1 - scaleLimit i j) / scaleLimit i j +
                scaleLimit i j / (1 - scaleLimit i j) +
                ‖uncompactify (centerLimit i j)‖ / (1 - scaleLimit i j))) := by
          simpa only [Pi.div_apply, hRatioLarge, hRatioSmall, hDistFraction] using
            ((hDen.div hS hZero).add (hS.div hDen hDenNonzero)).add
              ((hFiniteCenter i j hInside).norm.div hDen hDenNonzero)
        exact not_tendsto_atTop_of_tendsto_nhds hBounded
          ((hSeparation i j hij).comp hs.tendsto_atTop)
      apply hNested j i
      · rw [hSwapScale, hOne, sub_self]
      · rw [hSwapCenter, norm_neg]
        exact hInside

end KnotHolonomy.ProofExecution20261113.OriginalSeparatedBubbleCentersSupplyTheirActualCollisionSubsequence
