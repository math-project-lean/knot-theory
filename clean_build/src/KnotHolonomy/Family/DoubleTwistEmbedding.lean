import KnotHolonomy.Family.DoubleTwistPieceEvaluations
import KnotHolonomy.Family.DoubleTwistPieceSeparation
import KnotHolonomy.Unknotting.EndpointEmbedding
import KnotHolonomy.Unknotting.KnotType

/-!
# Actual closed embedding of the concrete double-twist curve

The smoothness and seam are literal curve equalities. Derivative and
injectivity proofs are assembled from the actual run and corner functions,
using their proved evaluations and explicit spatial separation. The sphere
representative is obtained from the actual embedding by the fixed sphere
chart; no diagram-family identification or unknotting claim is assumed.
-/

noncomputable section
open Set Function
open scoped Manifold ContDiff
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Family.DoubleTwistEmbedding
open SmoothTwistBox DoubleTwistLayout DoubleTwistCurve DoubleTwistIntervals DoubleTwistPieceData

/-- Actual interval equality transfers ordinary tangents even at the endpoints:
a nondegenerate closed interval has unique derivatives within it. -/
theorem deriv_eq_of_eqOn_Icc {f g : ℝ → Space} {a b t : ℝ}
    (hab : a < b) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (heq : EqOn f g (Icc a b)) (ht : t ∈ Icc a b) : deriv f t = deriv g t := by
  have hdF := (hf.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt (s := Icc a b)
  have hdG := (hg.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt (s := Icc a b)
  have hdG' : HasDerivWithinAt f (deriv g t) (Icc a b) t :=
    hdG.congr_of_mem heq ht
  exact UniqueDiffWithinAt.eq_deriv (Icc a b) (uniqueDiffOn_Icc hab t ht) hdF hdG'

/-- The actual ordinary tangent agrees with its genuine run on the whole
closed source interval, including both attachment endpoints. -/
theorem rawCurve_deriv_eq_runPoint (m : ℕ) (r : Fin 9) (t : ℝ)
    (ht : t ∈ runInterval m r) : deriv (rawCurve m) t = deriv (runPoint m r) t :=
  deriv_eq_of_eqOn_Icc (runInterval_endpoints m r).2.1 (rawCurve_smooth m)
    (runPoint_smooth m r) (DoubleTwistPieceEvaluations.rawCurve_eqOn_runPoint m r) ht

/-- Actual rounded corner tangents also transfer at both attachment endpoints. -/
theorem rawCurve_deriv_eq_cornerCurve (m : ℕ) (i : Fin 8) (t : ℝ)
    (ht : t ∈ cornerInterval m i) : deriv (rawCurve m) t = deriv (cornerCurve m i) t :=
  deriv_eq_of_eqOn_Icc (cornerInterval_endpoints m i).2.1 (rawCurve_smooth m)
    (cornerCurve_smooth m i) (DoubleTwistPieceEvaluations.rawCurve_eqOn_cornerCurve m i) ht

/-- Every actual tangent along the entire closed raw traversal is nonzero. -/
theorem rawCurve_deriv_ne_zero (m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 (period m)) :
    deriv (rawCurve m) t ≠ 0 := by
  rcases source_interval_cover_closed m t ht with ⟨r, hr⟩ | ⟨i, hi⟩
  · rw [rawCurve_deriv_eq_runPoint m r t hr]
    exact runPoint_deriv_ne_zero m r t
  · rw [rawCurve_deriv_eq_cornerCurve m i t hi]
    exact cornerCurve_deriv_ne_zero m i t
/-- Actual run carrying each of the four prescribed box traversals. -/
def boxRun : Fin 4 → Fin 9 := ![0, 2, 2, 4]

/-- Each box traversal occupies a literal subinterval of its actual source run. -/
theorem box_source_mem_run (m : ℕ) (b : Fin 4) (t : ℝ)
    (ht : t ∈ Icc (boxStart m b) (boxStart m b + width m)) :
    t ∈ runInterval m (boxRun b) := by
  have hA := width_ge_two m
  fin_cases b <;>
    norm_num [boxStart, boxRun, runInterval, runStart, runEnd, cornerStart, cornerEnd,
      cornerTime, radius] at ht ⊢ <;> constructor <;> linarith [ht.1, ht.2]

private theorem boxParameter_source_vector (m : ℕ) (b : Fin 4) (t : ℝ) :
    boxParameter m b t =
      (![t - 1, 3 * width m + 9 - t, 4 * width m + 13 - t,
        t - 5 * width m - 25] : Fin 4 → ℝ) b := by
  fin_cases b <;>
    simp [boxParameter, boxOrientation, boxStart, boxPhaseStart] <;> ring

/-- Genuine occurrence of all four actual translated full-twist strands inside
the raw closed curve. The opposite box correction vanishes on exact collars. -/
theorem rawCurve_box_source (m : ℕ) (b : Fin 4) (t : ℝ)
    (ht : t ∈ Icc (boxStart m b) (boxStart m b + width m)) :
    rawCurve m t = boxTranslation m b + strand (fullPhase m) (boxLabel b) (boxParameter m b t) := by
  rw [DoubleTwistPieceEvaluations.rawCurve_eq_runPoint m (boxRun b) t
    (box_source_mem_run m b t ht), boxParameter_source_vector]
  fin_cases b
  · ext a
    fin_cases a <;>
      simp [runPoint, runAffine, runCorrection, boxRun, boxTranslation, boxLabel,
        correction, straight, strand]
  · have hz : correction m 1 (4 * width m + 13 - t) = 0 := by
      apply correction_zero_collar
      right
      norm_num [boxStart] at ht
      dsimp [width] at ht ⊢
      linarith [ht.2]
    change runAffine m 2 t +
      (correction m 0 (3 * width m + 9 - t) + correction m 1 (4 * width m + 13 - t)) = _
    rw [hz, add_zero]
    ext a
    fin_cases a <;>
      simp [runAffine, boxTranslation, boxLabel, correction, straight, strand]
    all_goals ring
  · have hz : correction m 0 (3 * width m + 9 - t) = 0 := by
      apply correction_zero_collar
      left
      norm_num [boxStart] at ht
      linarith [ht.1]
    change runAffine m 2 t +
      (correction m 0 (3 * width m + 9 - t) + correction m 1 (4 * width m + 13 - t)) = _
    rw [hz, zero_add]
    ext a
    fin_cases a <;>
      simp [runAffine, boxTranslation, boxLabel, correction, straight, strand]
    all_goals ring
  · ext a
    fin_cases a <;>
      simp [runPoint, runAffine, runCorrection, boxRun, boxTranslation, boxLabel,
        correction, straight, strand] <;> ring
/-- Literal box intervals are wholly inside the single half-open source clock. -/
theorem box_source_mem_Ico (m : ℕ) (b : Fin 4) (t : ℝ)
    (ht : t ∈ Icc (boxStart m b) (boxStart m b + width m)) : t ∈ Ico 0 (period m) := by
  have hA := width_ge_two m
  fin_cases b <;> norm_num [boxStart, period] at ht ⊢ <;>
    constructor <;> linarith [ht.1, ht.2]

/-- Actual equal spatial points on the raw single source clock have equal
parameters, by concrete run/corner evaluations and proved spatial separation. -/
theorem rawCurve_injOn (m : ℕ) : InjOn (rawCurve m) (Ico 0 (period m)) := by
  intro t ht u hu heq
  rcases source_interval_cover m t ht with ⟨r, hr⟩ | ⟨i, hi⟩
  · rcases source_interval_cover m u hu with ⟨s, hs⟩ | ⟨j, hj⟩
    · rw [DoubleTwistPieceEvaluations.rawCurve_eq_runPoint m r t hr,
        DoubleTwistPieceEvaluations.rawCurve_eq_runPoint m s u hs] at heq
      exact DoubleTwistPieceSeparation.run_run_equal_clock m r s t u hr hs ht hu heq
    · rw [DoubleTwistPieceEvaluations.rawCurve_eq_runPoint m r t hr,
        DoubleTwistPieceEvaluations.rawCurve_eq_cornerCurve m j u hj] at heq
      exact DoubleTwistPieceSeparation.run_corner_equal_clock m r j t u hr hj heq
  · rcases source_interval_cover m u hu with ⟨s, hs⟩ | ⟨j, hj⟩
    · rw [DoubleTwistPieceEvaluations.rawCurve_eq_cornerCurve m i t hi,
        DoubleTwistPieceEvaluations.rawCurve_eq_runPoint m s u hs] at heq
      exact (DoubleTwistPieceSeparation.run_corner_equal_clock m s i u t hs hi heq.symm).symm
    · rw [DoubleTwistPieceEvaluations.rawCurve_eq_cornerCurve m i t hi,
        DoubleTwistPieceEvaluations.rawCurve_eq_cornerCurve m j u hj] at heq
      exact DoubleTwistPieceSeparation.corner_corner_equal_clock m i j t u hi hj heq

/-- The explicit closed Circle map is a genuine smooth embedding, with
immersion charts and topological embedding both proved from actual geometry. -/
theorem circleCurve_isSmoothEmbedding (m : ℕ) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (circleCurve m) :=
  PeriodicCircleCurve.periodize_descend_isSmoothEmbedding (period_pos m) (rawCurve_smooth m)
    radius_pos (rawCurve_seam m)
    (fun t ht => rawCurve_deriv_ne_zero m t ⟨ht.1, ht.2.le⟩) (rawCurve_injOn m)

/-- The actual spatial closed curve, bundled as a Tau Ceti smooth embedding. -/
def spaceEmbedding (m : ℕ) : TauCeti.SmoothCircleEmbedding 𝓘(ℝ, Space) Space :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (circleCurve m) (circleCurve_isSmoothEmbedding m)

@[simp] theorem spaceEmbedding_apply (m : ℕ) (z : Circle) :
    spaceEmbedding m z = circleCurve m z := rfl

open KnotHolonomy.Unknotting
local instance : Fact (Module.finrank ℝ SphereChart.E4 = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- A genuine smooth knot representative in the actual three-sphere, obtained
from the proved concrete closed embedding using the fixed sphere chart. -/
def actualRepresentative (m : ℕ) : KnotType.Representative :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding
    (SphereChart.embedding ∘ circleCurve m)
    ⟨EndpointEmbedding.embedding_comp_isImmersion (circleCurve_isSmoothEmbedding m).1,
      SphereChart.embedding.isEmbedding.comp (circleCurve_isSmoothEmbedding m).2⟩

@[simp] theorem actualRepresentative_apply (m : ℕ) (z : Circle) :
    actualRepresentative m z = SphereChart.embedding (circleCurve m z) := rfl

/-- The genuine sphere representative follows the actual single source clock. -/
theorem actualRepresentative_scaled_exp (m : ℕ) (t : ℝ) (ht : t ∈ Ico 0 (period m)) :
    actualRepresentative m (Circle.exp (2 * Real.pi / period m * t)) =
      SphereChart.embedding (rawCurve m t) := by
  rw [actualRepresentative_apply, circleCurve_scaled_exp m t ht]

/-- Each prescribed box is genuinely present in the actual sphere knot with
its literal translation, label, direction, phase and global source clock. -/
theorem actualRepresentative_box_source (m : ℕ) (b : Fin 4) (t : ℝ)
    (ht : t ∈ Icc (boxStart m b) (boxStart m b + width m)) :
    actualRepresentative m (Circle.exp (2 * Real.pi / period m * t)) =
      SphereChart.embedding
        (boxTranslation m b + strand (fullPhase m) (boxLabel b) (boxParameter m b t)) := by
  rw [actualRepresentative_scaled_exp m t (box_source_mem_Ico m b t ht), rawCurve_box_source m b t ht]

/-- The knot type of the actual explicit embedded double-twist curve.
Identifying this constructor with the named diagram family is a separate proof. -/
def actualKnot (m : ℕ) : KnotType.Knot := KnotType.mk (actualRepresentative m)
end KnotHolonomy.Family.DoubleTwistEmbedding
