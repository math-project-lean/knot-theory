import KnotHolonomy.Family.DoubleTwistCancelledHeight
import KnotHolonomy.Family.TwistSphereMotion

/-!
# Actual K cancellation on the entire closed double-twist curve

The supported ambient tangle rotation is translated to the actual K box.
Every other point of the actual closed curve is proved off that support by
literal run/corner geometry. The target raw curve deletes exactly the K
corrections and retains the actual L tangle and closed exterior connectors.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace KnotHolonomy.Family.DoubleTwistKCancellation
open SmoothTwistBox DoubleTwistLayout DoubleTwistCurve DoubleTwistEmbedding
open DoubleTwistPieceData DoubleTwistIntervals DoubleTwistPieceSeparation
open DoubleTwistProjection DoubleTwistProjectionRegular DoubleTwistCancelledHeight
open KnotHolonomy.Unknotting KnotHolonomy.Unknotting.DiagramEquivalence
attribute [local instance] Classical.propDecidable

/-- Literal physical K translation. -/
def kCenter : Space := ![1, 0, 0]

def translation : Space ≃ₘ[ℝ] Space where
  toFun := fun p => p + kCenter
  invFun := fun p => p - kCenter
  left_inv p := add_sub_cancel_right p kCenter
  right_inv p := sub_add_cancel p kCenter
  contMDiff_toFun := contMDiff_id.add contMDiff_const
  contMDiff_invFun := contMDiff_id.sub contMDiff_const

@[simp] theorem translation_apply (p : Space) : translation p = p + kCenter := rfl
@[simp] theorem translation_symm_apply (p : Space) : translation.symm p = p - kCenter := rfl

/-- The proved actual compact rotation moved into the physical K box. -/
def kMotion (m : ℕ) : TauCeti.Diffeotopy 𝓘(ℝ, Space) ∞ Space :=
  (TwistCancellationMotion.motion m).transDiffeomorph translation

@[simp] theorem kMotion_apply (m : ℕ) (u : unitInterval) (p : Space) :
    kMotion m (u, p) = translation (TwistCancellationMotion.motion m (u, translation.symm p)) := rfl

/-- One actual translated compact support for all motion times. -/
def kSupport (m : ℕ) : Set Space := translation '' TwistCancellationMotion.supportBox m

theorem kSupport_isCompact (m : ℕ) : IsCompact (kSupport m) :=
  (TwistCancellationMotion.supportBox_isCompact m).image translation.contMDiff.continuous

theorem mem_kSupport_iff (m : ℕ) (p : Space) :
    p ∈ kSupport m ↔ p - kCenter ∈ TwistCancellationMotion.supportBox m := by
  constructor
  · rintro ⟨q, hq, heq⟩
    have hi : p - kCenter = q := by
      rw [← heq, translation_apply, add_sub_cancel_right]
    exact hi ▸ hq
  · intro hq
    exact ⟨p - kCenter, hq, sub_add_cancel p kCenter⟩

theorem kMotion_fixed_off_support (m : ℕ) (u : unitInterval) (p : Space)
    (hp : p ∉ kSupport m) : kMotion m (u, p) = p := by
  have hq : translation.symm p ∉ TwistCancellationMotion.supportBox m := by
    intro hq
    exact hp ((mem_kSupport_iff m p).mpr hq)
  rw [kMotion_apply, TwistCancellationMotion.motion_fixed_off_support m u _ hq]
  exact translation.apply_symm_apply p

/-- Exact final action on every actual translated canceled K strand. -/
theorem kMotion_final_strand (m : ℕ) (i : Fin 2) (s : ℝ) :
    (kMotion m).final (kCenter + strand (cancelledPhase m) i s) = kCenter + straight i s := by
  rw [TauCeti.Diffeotopy.final_apply, kMotion_apply, translation_symm_apply]
  have hs : kCenter + strand (cancelledPhase m) i s - kCenter = strand (cancelledPhase m) i s := by abel
  rw [hs]
  change translation ((TwistCancellationMotion.motion m).final (strand (cancelledPhase m) i s)) = _
  rw [TwistCancellationMotion.motion_final_strand, translation_apply]
  exact add_comm _ _

/-- Explicit target raw curve: delete only the two original K displacements. -/
def straightRaw (m : ℕ) (t : ℝ) : Space :=
  rawCurve m t - correction m 0 (boxParameter m 0 t) - correction m 1 (boxParameter m 2 t)

/-- The target has a literal whole Circle source, obtained by actual periodization. -/
def straightCurve (m : ℕ) : Circle → Space :=
  PeriodicCircleCurve.descend (period_pos m)
    (PeriodicCircleCurve.periodize_periodic (period_pos m) (straightRaw m))

theorem straightCurve_scaled_exp (m : ℕ) (t : ℝ) (ht : t ∈ Ico 0 (period m)) :
    straightCurve m (Circle.exp (2 * Real.pi / period m * t)) = straightRaw m t := by
  rw [straightCurve, PeriodicCircleCurve.descend_scaled_exp]
  exact PeriodicCircleCurve.periodize_eq_on_Ico (period_pos m) (straightRaw m) ht

/-- Outside an actual full box source interval its affine phase is in a proved collar. -/
theorem boxParameter_collar_of_not_mem (m : ℕ) (b : Fin 4) (t : ℝ)
    (ht : t ∉ Icc (boxStart m b) (boxStart m b + width m)) :
    boxParameter m b t ≤ 0 ∨ 2 * (m : ℝ) ≤ boxParameter m b t := by
  simp only [mem_Icc, not_and_or, not_le] at ht
  rcases ht with ht | ht
  · exact boxParameter_before m b t (by linarith)
  · exact boxParameter_after m b t (by linarith)

/-- Literal actual canceled-space clock coordinates retain the original x. -/
theorem spaceCurve_clock_zero (m : ℕ) (t : ℝ) (ht : t ∈ Ico 0 (period m)) :
    spaceCurve m (Circle.exp (2 * Real.pi / period m * t)) 0 = rawCurve m t 0 := by
  change projectedCurve m (Circle.exp (2 * Real.pi / period m * t)) 0 = _
  rw [projectedCurve_scaled_exp m t ht]
  rfl

/-- Literal actual canceled-space clock coordinates also retain the original y. -/
theorem spaceCurve_clock_one (m : ℕ) (t : ℝ) (ht : t ∈ Ico 0 (period m)) :
    spaceCurve m (Circle.exp (2 * Real.pi / period m * t)) 1 = rawCurve m t 1 := by
  change projectedCurve m (Circle.exp (2 * Real.pi / period m * t)) 1 = _
  rw [projectedCurve_scaled_exp m t ht]
  rfl

/-- Off both full K source intervals the actual canceled point is the original point. -/
theorem spaceCurve_clock_off_k (m : ℕ) (t : ℝ) (ht : t ∈ Ico 0 (period m))
    (h0 : t ∉ Icc (boxStart m 0) (boxStart m 0 + width m))
    (h2 : t ∉ Icc (boxStart m 2) (boxStart m 2 + width m)) :
    spaceCurve m (Circle.exp (2 * Real.pi / period m * t)) = rawCurve m t := by
  have hz0 := heightDelta_zero_collar m 0 _ (boxParameter_collar_of_not_mem m 0 t h0)
  have hz2 := heightDelta_zero_collar m 1 _ (boxParameter_collar_of_not_mem m 2 t h2)
  ext a
  fin_cases a
  · exact spaceCurve_clock_zero m t ht
  · exact spaceCurve_clock_one m t ht
  · change height m (Circle.exp (2 * Real.pi / period m * t)) = _
    rw [height_scaled_exp m t ht]
    simp only [rawHeight, hz0, hz2, add_zero]
    rfl

/-- The explicit target also equals the original point off both K source intervals. -/
theorem straightRaw_off_k (m : ℕ) (t : ℝ)
    (h0 : t ∉ Icc (boxStart m 0) (boxStart m 0 + width m))
    (h2 : t ∉ Icc (boxStart m 2) (boxStart m 2 + width m)) : straightRaw m t = rawCurve m t := by
  have hz0 := correction_zero_collar m 0 _ (boxParameter_collar_of_not_mem m 0 t h0)
  have hz2 := correction_zero_collar m 1 _ (boxParameter_collar_of_not_mem m 2 t h2)
  simp only [straightRaw, hz0, hz2, sub_zero]

/-- Every point of the actual entire closed curve off the two K source intervals
is outside the translated ambient support, by actual run/corner geometry. -/
theorem spaceCurve_off_kSupport (m : ℕ) (t : ℝ) (ht : t ∈ Ico 0 (period m))
    (h0 : t ∉ Icc (boxStart m 0) (boxStart m 0 + width m))
    (h2 : t ∉ Icc (boxStart m 2) (boxStart m 2 + width m)) :
    spaceCurve m (Circle.exp (2 * Real.pi / period m * t)) ∉ kSupport m := by
  intro hp
  have hmem := (mem_kSupport_iff m _).mp hp
  have hx0 := hmem.1 0
  have hx1 := hmem.2 0
  have hy0 := hmem.1 1
  have hy1 := hmem.2 1
  change 0 ≤ spaceCurve m (Circle.exp (2 * Real.pi / period m * t)) 0 - 1 at hx0
  change spaceCurve m (Circle.exp (2 * Real.pi / period m * t)) 0 - 1 ≤ 2 * (m : ℝ) at hx1
  change -2 ≤ spaceCurve m (Circle.exp (2 * Real.pi / period m * t)) 1 - 0 at hy0
  change spaceCurve m (Circle.exp (2 * Real.pi / period m * t)) 1 - 0 ≤ 2 at hy1
  simp only [sub_zero] at hy0 hy1
  rw [spaceCurve_clock_zero m t ht] at hx0 hx1
  rw [spaceCurve_clock_one m t ht] at hy0 hy1
  have hxl : 1 ≤ rawCurve m t 0 := by linarith
  have hxh : rawCurve m t 0 ≤ 2 * (m : ℝ) + 1 := by linarith
  have hm := Nat.cast_nonneg (α := ℝ) m
  rcases source_interval_cover m t ht with ⟨r, hr⟩ | ⟨i, hi⟩
  · rw [DoubleTwistPieceEvaluations.rawCurve_eq_runPoint m r t hr] at hxl hxh hy0 hy1
    rw [runPoint_axial] at hxl hxh
    fin_cases r
    · apply h0
      norm_num [boxStart]
      norm_num [runAffine] at hxl hxh
      dsimp [width]
      constructor <;> linarith
    · norm_num [runAffine] at hxh
      dsimp [width] at hxh
      linarith
    · apply h2
      norm_num [boxStart]
      norm_num [runAffine] at hxl hxh
      dsimp [width] at hxl hxh ⊢
      constructor <;> linarith
    · norm_num [runAffine] at hxl
    · have hs := projected_run_four_left_collar m t (by
        rw [runPoint_axial]
        dsimp [width] at hxh ⊢
        linarith)
      change -2 ≤ runPoint m 4 t 1 at hy0
      rw [hs] at hy0
      norm_num [runAffine] at hy0
    · norm_num [runAffine] at hxh
      dsimp [width] at hxh
      linarith
    · norm_num [runPoint, runCorrection, runAffine] at hy1
    · norm_num [runAffine] at hxl
    · norm_num [runAffine] at hxl
      linarith [ht.2]
  · rw [DoubleTwistPieceEvaluations.rawCurve_eq_cornerCurve m i t hi] at hxl hxh
    have hc := cornerCube_axial_outside m i (cornerCurve m i t) (cornerCurve_mem_cornerCube m i t hi)
    rcases hc with hc | hc
    · linarith
    · dsimp [width] at hc
      linarith

/-- Actual K corrections from the other traversal vanish on every whole box,
with the genuine affine phase support arithmetic used explicitly. -/
theorem correction_zero_other_box (m : ℕ) (b : Fin 4) (j : Fin 2) (t : ℝ)
    (ht : t ∈ Icc (boxStart m b) (boxStart m b + width m))
    (hne : b ≠ DoubleTwistCrossingIndex.physicalBoxTraversal 0 j) :
    correction m j (boxParameter m (DoubleTwistCrossingIndex.physicalBoxTraversal 0 j) t) = 0 := by
  have hm := Nat.cast_nonneg (α := ℝ) m
  fin_cases b <;> fin_cases j
  all_goals first
    | exact False.elim (hne rfl)
    | (apply correction_zero_collar
       norm_num [DoubleTwistCrossingIndex.physicalBoxTraversal, boxParameter, boxOrientation,
         boxStart, boxPhaseStart] at ht ⊢
       dsimp [width] at ht ⊢
       first | (left; linarith [ht.1, ht.2]) | (right; linarith [ht.1, ht.2]))

/-- Both entire actual K boxes in the explicit target are straight, with the
same source clock, strand label and translated attachment collars. -/
theorem straightRaw_k_box_source (m : ℕ) (b : Fin 4) (t : ℝ) (hb : b = 0 ∨ b = 2)
    (ht : t ∈ Icc (boxStart m b) (boxStart m b + width m)) :
    straightRaw m t = boxTranslation m b + straight (boxLabel b) (boxParameter m b t) := by
  rcases hb with rfl | rfl
  · have hz := correction_zero_other_box m 0 1 t ht (by decide)
    change correction m 1 (boxParameter m 2 t) = 0 at hz
    rw [straightRaw, rawCurve_box_source m 0 t ht, hz]
    change boxTranslation m 0 + strand (fullPhase m) 0 (boxParameter m 0 t) -
      (strand (fullPhase m) 0 (boxParameter m 0 t) - straight 0 (boxParameter m 0 t)) - 0 = _
    abel
  · have hz := correction_zero_other_box m 2 0 t ht (by decide)
    change correction m 0 (boxParameter m 0 t) = 0 at hz
    rw [straightRaw, rawCurve_box_source m 2 t ht, hz]
    change boxTranslation m 2 + strand (fullPhase m) 1 (boxParameter m 2 t) - 0 -
      (strand (fullPhase m) 1 (boxParameter m 2 t) - straight 1 (boxParameter m 2 t)) = _
    abel

/-- Both entire actual L boxes are retained literally in the explicit target. -/
theorem straightRaw_l_box_source (m : ℕ) (b : Fin 4) (t : ℝ) (hb : b = 1 ∨ b = 3)
    (ht : t ∈ Icc (boxStart m b) (boxStart m b + width m)) :
    straightRaw m t = boxTranslation m b + strand (fullPhase m) (boxLabel b) (boxParameter m b t) := by
  rcases hb with rfl | rfl
  all_goals have hz0 := correction_zero_other_box m _ 0 t ht (by decide)
  all_goals have hz1 := correction_zero_other_box m _ 1 t ht (by decide)
  all_goals change correction m 0 (boxParameter m 0 t) = 0 at hz0
  all_goals change correction m 1 (boxParameter m 2 t) = 0 at hz1
  all_goals rw [straightRaw, hz0, hz1, sub_zero, sub_zero]
  all_goals exact rawCurve_box_source m _ t ht

/-- The actual endpoint action is proved for every point of the entire closed
source clock: K points straighten and all other pieces are fixed off support. -/
theorem kMotion_final_clock (m : ℕ) (t : ℝ) (ht : t ∈ Ico 0 (period m)) :
    (kMotion m).final (spaceCurve m (Circle.exp (2 * Real.pi / period m * t))) = straightRaw m t := by
  by_cases h0 : t ∈ Icc (boxStart m 0) (boxStart m 0 + width m)
  · have hp : spaceCurve m (Circle.exp (2 * Real.pi / period m * t)) =
        kCenter + strand (cancelledPhase m) 0 (boxParameter m 0 t) := by
      simpa [phaseForBox, boxTranslation, boxLabel, kCenter] using spaceCurve_box_source m 0 t h0
    rw [hp, kMotion_final_strand]
    simpa [boxTranslation, boxLabel, kCenter] using
      (straightRaw_k_box_source m 0 t (Or.inl rfl) h0).symm
  · by_cases h2 : t ∈ Icc (boxStart m 2) (boxStart m 2 + width m)
    · have hp : spaceCurve m (Circle.exp (2 * Real.pi / period m * t)) =
          kCenter + strand (cancelledPhase m) 1 (boxParameter m 2 t) := by
        simpa [phaseForBox, boxTranslation, boxLabel, kCenter] using spaceCurve_box_source m 2 t h2
      rw [hp, kMotion_final_strand]
      simpa [boxTranslation, boxLabel, kCenter] using
        (straightRaw_k_box_source m 2 t (Or.inr rfl) h2).symm
    · rw [TauCeti.Diffeotopy.final_apply,
        kMotion_fixed_off_support m 1 _ (spaceCurve_off_kSupport m t ht h0 h2),
        spaceCurve_clock_off_k m t ht h0 h2, straightRaw_off_k m t h0 h2]

/-- Actual whole-Circle equality identifies the ambient endpoint with the
independently defined literal K-straightened closed curve. -/
theorem kMotion_final_spaceCurve (m : ℕ) (z : Circle) :
    (kMotion m).final (spaceCurve m z) = straightCurve m z := by
  obtain ⟨t, ht, hz⟩ := scaled_exp_surjective_Ico m z
  rw [← hz, straightCurve_scaled_exp m t ht]
  exact kMotion_final_clock m t ht

/-- Bundle the actual smooth transported closed spatial embedding. -/
def straightSpaceEmbedding (m : ℕ) : TauCeti.SmoothCircleEmbedding 𝓘(ℝ, Space) Space :=
  (TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (spaceCurve m) (spaceCurve_isSmoothEmbedding m)).transDiffeomorph
    (kMotion m).final

@[simp] theorem straightSpaceEmbedding_apply (m : ℕ) (z : Circle) :
    straightSpaceEmbedding m z = straightCurve m z := kMotion_final_spaceCurve m z

/-- The literal independent target curve is a genuine global smooth embedding,
derived from the proved entire ambient motion rather than assumed as input. -/
theorem straightCurve_isSmoothEmbedding (m : ℕ) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (straightCurve m) := by
  have he : (straightSpaceEmbedding m : Circle → Space) = straightCurve m :=
    funext (straightSpaceEmbedding_apply m)
  rw [← he]
  exact ⟨(straightSpaceEmbedding m).isImmersion, (straightSpaceEmbedding m).isEmbedding⟩

local instance : Fact (Module.finrank ℝ SphereChart.E4 = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The actual translated compact motion transported into the same fixed sphere chart. -/
def sphereKMotion (m : ℕ) : TauCeti.Diffeotopy (𝓡 3) ∞ KnotType.S3 :=
  chartDiffeotopy SphereChart.northPole (kMotion m) (kSupport m)
    (kSupport_isCompact m) (kMotion_fixed_off_support m)

theorem sphereKMotion_final_embedding (m : ℕ) (p : Space) :
    (sphereKMotion m).final (SphereChart.embedding p) =
      SphereChart.embedding ((kMotion m).final p) := by
  change (sphereKMotion m).final (SphereChart.embeddingAt SphereChart.northPole p) =
    SphereChart.embeddingAt SphereChart.northPole ((kMotion m).final p)
  rw [TauCeti.Diffeotopy.final_apply, sphereKMotion, chartDiffeotopy_apply_embedding]
  rfl

/-- Actual sphere representative of the independently defined straightened closed curve. -/
def straightRepresentative (m : ℕ) : KnotType.Representative :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (SphereChart.embedding ∘ straightCurve m)
    ⟨EndpointEmbedding.embedding_comp_isImmersion (straightCurve_isSmoothEmbedding m).1,
      SphereChart.embedding.isEmbedding.comp (straightCurve_isSmoothEmbedding m).2⟩

@[simp] theorem straightRepresentative_apply (m : ℕ) (z : Circle) :
    straightRepresentative m z = SphereChart.embedding (straightCurve m z) := rfl

theorem straightRepresentative_scaled_exp (m : ℕ) (t : ℝ) (ht : t ∈ Ico 0 (period m)) :
    straightRepresentative m (Circle.exp (2 * Real.pi / period m * t)) =
      SphereChart.embedding (straightRaw m t) := by
  rw [straightRepresentative_apply, straightCurve_scaled_exp m t ht]

/-- The ambient motion carries every actual canceled closed source point to
the explicit independently constructed K-straightened sphere representative. -/
theorem sphereKMotion_final_representative (m : ℕ) (z : Circle) :
    (sphereKMotion m).final (DoubleTwistCancelledHeight.sphereRepresentative m z) =
      straightRepresentative m z := by
  rw [DoubleTwistCancelledHeight.sphereRepresentative_apply, sphereKMotion_final_embedding,
    kMotion_final_spaceCurve, straightRepresentative_apply]

/-- Actual ambient equivalence for the complete closed knots, including all connectors. -/
theorem cancelled_ambientEquiv_straight (m : ℕ) :
    KnotType.AmbientEquiv (DoubleTwistCancelledHeight.sphereRepresentative m) (straightRepresentative m) :=
  KnotType.AmbientEquiv.of_diffeotopy (sphereKMotion m) (sphereKMotion_final_representative m)

/-- The actual K-straightened closed knot type, without an unknot identification. -/
def straightKnot (m : ℕ) : KnotType.Knot := KnotType.mk (straightRepresentative m)

theorem cancelledKnot_eq_straightKnot (m : ℕ) : cancelledKnot m = straightKnot m :=
  (KnotType.mk_eq_mk_iff _ _).mpr (cancelled_ambientEquiv_straight m)

/-- The proved actual m-crossing path followed by the actual zero-cost K cancellation. -/
theorem geometric_path_to_straight (m : ℕ) : ExactPath Crossing m (actualKnot m) (straightKnot m) := by
  rw [← cancelledKnot_eq_straightKnot]
  exact DoubleTwistCancelledHeight.geometric_path m

theorem crossingDistance_to_straight_le (m : ℕ) :
    crossingDistance (actualKnot m) (straightKnot m) ≤ (m : ℕ∞) :=
  crossingDistance_le_of_exactPath (geometric_path_to_straight m)

/-- The L-cap endpoint remains explicit rather than assumed to be the unknot. -/
theorem unknottingCost_le_straight_endpoint (m : ℕ) :
    unknottingCost (actualKnot m) ≤ (m : ℕ∞) + unknottingCost (straightKnot m) := by
  rw [← cancelledKnot_eq_straightKnot]
  exact DoubleTwistCancelledHeight.unknottingCost_le_endpoint m
/-- The explicit independent target is exactly the original rounded connector
polygon with only the two actual full L box corrections retained. -/
theorem straightRaw_eq_baseline_L (m : ℕ) (t : ℝ) :
    straightRaw m t = baseline m t + correction m 0 (boxParameter m 1 t) +
      correction m 1 (boxParameter m 3 t) := by
  unfold straightRaw rawCurve
  simp [Fin.sum_univ_succ, boxLabel]
  abel

/-- The target raw formula is itself globally smooth in its actual real source clock. -/
theorem straightRaw_smooth (m : ℕ) : ContDiff ℝ ∞ (straightRaw m) :=
  ((rawCurve_smooth m).sub ((correction_smooth m 0).comp (boxParameter_smooth m 0))).sub
    ((correction_smooth m 1).comp (boxParameter_smooth m 2))
end KnotHolonomy.Family.DoubleTwistKCancellation