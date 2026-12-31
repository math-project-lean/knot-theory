import KnotHolonomy.Family.OrientedDoubleTwistEmbedding
import KnotHolonomy.Family.DoubleTwistCrossingSigns
import KnotHolonomy.Geometry.PuncturedTorusCharts
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Literal embedded twist ribbons with actual double-twist boundary strands

The map is defined on the entire real coordinate plane. Its global left inverse,
smooth differential, and ordered coordinate normal are constructed directly.
The two actual full-twist boxes are translated copies, with exact spatial and
positive-sphere-chart boundary matches on the whole box source intervals.
No compact rectangle atlas, surface quotient, cap, linking form or genus is
assumed or constructed in this local primitive.
-/

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff Matrix
set_option maxHeartbeats 900000

namespace KnotHolonomy.Geometry.TwistRibbon
open KnotHolonomy.Family SmoothTwistBox DoubleTwistLayout DoubleTwistCurve
open DoubleTwistEmbedding DoubleTwistCrossingIndex
open KnotHolonomy.Unknotting.DiagramEquivalence

abbrev Source : Type := PuncturedTorusDomain.Plane

/-- Literal two-dimensional ribbon, extended over the entire source plane. -/
def ribbon (φ : ℝ → ℝ) (p : Source) : Space :=
  ![p.1, p.2 * Real.cos (φ p.1), p.2 * Real.sin (φ p.1)]

/-- Actual globally defined inverse coordinates on the ribbon image. -/
def inverseCoordinates (φ : ℝ → ℝ) (x : Space) : Source :=
  (x 0, x 1 * Real.cos (φ (x 0)) + x 2 * Real.sin (φ (x 0)))

theorem inverseCoordinates_leftInverse (φ : ℝ → ℝ) :
    LeftInverse (inverseCoordinates φ) (ribbon φ) := by
  rintro ⟨s, u⟩
  apply Prod.ext
  · rfl
  · change u * Real.cos (φ s) * Real.cos (φ s) +
      u * Real.sin (φ s) * Real.sin (φ s) = u
    calc
      _ = u * (Real.cos (φ s) ^ 2 + Real.sin (φ s) ^ 2) := by ring
      _ = u := by rw [Real.cos_sq_add_sin_sq]; ring

theorem ribbon_injective (φ : ℝ → ℝ) : Injective (ribbon φ) :=
  (inverseCoordinates_leftInverse φ).injective

theorem ribbon_smooth {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (ribbon φ) := by
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · exact contDiff_fst
  · exact contDiff_snd.mul (Real.contDiff_cos.comp (hφ.comp contDiff_fst))
  · exact contDiff_snd.mul (Real.contDiff_sin.comp (hφ.comp contDiff_fst))

theorem inverseCoordinates_smooth {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (inverseCoordinates φ) := by
  exact (contDiff_apply ℝ ℝ 0).prodMk
    (((contDiff_apply ℝ ℝ 1).mul (Real.contDiff_cos.comp (hφ.comp (contDiff_apply ℝ ℝ 0)))).add
      ((contDiff_apply ℝ ℝ 2).mul (Real.contDiff_sin.comp (hφ.comp (contDiff_apply ℝ ℝ 0)))))

theorem ribbon_isEmbedding {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) : IsEmbedding (ribbon φ) := by
  exact (inverseCoordinates_leftInverse φ).isEmbedding
    (inverseCoordinates_smooth hφ).continuous (ribbon_smooth hφ).continuous

/-- Explicit differential in the ordered source coordinates (s,u). -/
def differential (φ : ℝ → ℝ) (p : Source) : Source →L[ℝ] Space :=
  ContinuousLinearMap.pi
    (![ContinuousLinearMap.fst ℝ ℝ ℝ,
      (p.2 * (-Real.sin (φ p.1) * deriv φ p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        Real.cos (φ p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ,
      (p.2 * (Real.cos (φ p.1) * deriv φ p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        Real.sin (φ p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ] :
      Fin 3 → Source →L[ℝ] ℝ)

theorem differential_apply (φ : ℝ → ℝ) (p v : Source) :
    differential φ p v =
      ![v.1, p.2 * (-Real.sin (φ p.1) * deriv φ p.1) * v.1 + Real.cos (φ p.1) * v.2,
        p.2 * (Real.cos (φ p.1) * deriv φ p.1) * v.1 + Real.sin (φ p.1) * v.2] := by
  ext j
  fin_cases j <;> simp [differential]

theorem ribbon_hasFDerivAt {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (p : Source) :
    HasFDerivAt (ribbon φ) (differential φ p) p := by
  have hd := ((hφ.differentiable (by simp) p.1).hasDerivAt).comp_hasFDerivAt p
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  unfold ribbon differential
  apply hasFDerivAt_pi.mpr
  intro j
  fin_cases j
  · exact hasFDerivAt_fst
  · change HasFDerivAt (fun q : Source => q.2 * Real.cos (φ q.1))
      ((p.2 * (-Real.sin (φ p.1) * deriv φ p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        Real.cos (φ p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) p
    simpa only [smul_smul, mul_assoc] using! (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).mul hd.cos
  · change HasFDerivAt (fun q : Source => q.2 * Real.sin (φ q.1))
      ((p.2 * (Real.cos (φ p.1) * deriv φ p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        Real.sin (φ p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) p
    simpa only [smul_smul, mul_assoc] using! (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).mul hd.sin

theorem differential_injective (φ : ℝ → ℝ) (p : Source) : Injective (differential φ p) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  rw [differential_apply, differential_apply] at h
  have ha : a = c := congrFun h 0
  subst c
  have hc := congrFun h 1
  have hs := congrFun h 2
  have hc' : Real.cos (φ p.1) * b = Real.cos (φ p.1) * d := by
    change _ + Real.cos (φ p.1) * b = _ + Real.cos (φ p.1) * d at hc
    linarith
  have hs' : Real.sin (φ p.1) * b = Real.sin (φ p.1) * d := by
    change _ + Real.sin (φ p.1) * b = _ + Real.sin (φ p.1) * d at hs
    linarith
  apply Prod.ext
  · rfl
  · change b = d
    calc
      b = (Real.cos (φ p.1) * b) * Real.cos (φ p.1) +
          (Real.sin (φ p.1) * b) * Real.sin (φ p.1) := by
        rw [show (Real.cos (φ p.1) * b) * Real.cos (φ p.1) +
            (Real.sin (φ p.1) * b) * Real.sin (φ p.1) =
          b * (Real.cos (φ p.1) ^ 2 + Real.sin (φ p.1) ^ 2) by ring,
          Real.cos_sq_add_sin_sq]
        ring
      _ = (Real.cos (φ p.1) * d) * Real.cos (φ p.1) +
          (Real.sin (φ p.1) * d) * Real.sin (φ p.1) := by rw [hc', hs']
      _ = d := by
        rw [show (Real.cos (φ p.1) * d) * Real.cos (φ p.1) +
            (Real.sin (φ p.1) * d) * Real.sin (φ p.1) =
          d * (Real.cos (φ p.1) ^ 2 + Real.sin (φ p.1) ^ 2) by ring,
          Real.cos_sq_add_sin_sq]
        ring

theorem ribbon_fderiv_injective {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (p : Source) :
    Injective (fderiv ℝ (ribbon φ) p) := by
  rw [(ribbon_hasFDerivAt hφ p).fderiv]
  exact differential_injective φ p

theorem ribbon_isImmersion {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Manifold.IsImmersion 𝓘(ℝ, Source) 𝓘(ℝ, Space) ∞ (ribbon φ) := by
  apply TauCeti.isImmersion_iff_forall_isImmersionAt.mpr
  intro p
  exact isImmersionAt_of_injective_fderiv (ribbon_smooth hφ) p (ribbon_fderiv_injective hφ p)

def ribbonEmbedding {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    TauCeti.SmoothEmbedding 𝓘(ℝ, Source) 𝓘(ℝ, Space) ∞ Source Space :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (ribbon φ)
    ⟨ribbon_isImmersion hφ, ribbon_isEmbedding hφ⟩

@[simp] theorem ribbonEmbedding_apply {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (p : Source) :
    ribbonEmbedding hφ p = ribbon φ p := rfl

/-- Ordered axial and width tangents; this fixes the local normal convention. -/
def axialTangent (φ : ℝ → ℝ) (p : Source) : Space := differential φ p (1, 0)
def widthTangent (φ : ℝ → ℝ) (p : Source) : Space := differential φ p (0, 1)

/-- Standard-coordinate cross product in source order (s,u). -/
def normal (φ : ℝ → ℝ) (p : Source) : Space := axialTangent φ p ⨯₃ widthTangent φ p

theorem normal_formula (φ : ℝ → ℝ) (p : Source) :
    normal φ p = ![-p.2 * deriv φ p.1, -Real.sin (φ p.1), Real.cos (φ p.1)] := by
  rw [normal, axialTangent, widthTangent, differential_apply, differential_apply, cross_apply]
  ext j
  fin_cases j
  · dsimp
    calc
      _ = -p.2 * deriv φ p.1 * (Real.cos (φ p.1) ^ 2 + Real.sin (φ p.1) ^ 2) := by ring
      _ = _ := by rw [Real.cos_sq_add_sin_sq]; ring
  · dsimp; ring
  · dsimp; ring

theorem normal_dot_self (φ : ℝ → ℝ) (p : Source) :
    normal φ p ⬝ᵥ normal φ p = 1 + (p.2 * deriv φ p.1) ^ 2 := by
  rw [normal_formula, Matrix.vec3_dotProduct]
  dsimp
  nlinarith [Real.cos_sq_add_sin_sq (φ p.1)]

theorem normal_ne_zero (φ : ℝ → ℝ) (p : Source) : normal φ p ≠ 0 := by
  intro h
  have hn := normal_dot_self φ p
  rw [h] at hn
  simp only [zero_dotProduct] at hn
  nlinarith [sq_nonneg (p.2 * deriv φ p.1)]

theorem normal_axial_orthogonal (φ : ℝ → ℝ) (p : Source) :
    axialTangent φ p ⬝ᵥ normal φ p = 0 := dot_self_cross _ _

theorem normal_width_orthogonal (φ : ℝ → ℝ) (p : Source) :
    widthTangent φ p ⬝ᵥ normal φ p = 0 := dot_cross_self _ _

/-- Literal boundary at width coordinate ±1 is exactly the existing strand. -/
theorem ribbon_boundary_strand (φ : ℝ → ℝ) (i : Fin 2) (s : ℝ) :
    ribbon φ (s, strandSign i) = strand φ i s := rfl

theorem ribbon_boundary_axialTangent (φ : ℝ → ℝ) (i : Fin 2) (s : ℝ) :
    axialTangent φ (s, strandSign i) = velocity φ i s := by
  rw [axialTangent, differential_apply]
  ext j
  fin_cases j <;> simp [velocity]

/-- A translated actual spatial ribbon. -/
def translatedRibbon (φ : ℝ → ℝ) (a : Space) (p : Source) : Space := a + ribbon φ p

theorem translatedRibbon_smooth {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (a : Space) :
    ContDiff ℝ ∞ (translatedRibbon φ a) := contDiff_const.add (ribbon_smooth hφ)

theorem translatedRibbon_isEmbedding {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (a : Space) :
    IsEmbedding (translatedRibbon φ a) := by
  apply Function.LeftInverse.isEmbedding (f := fun x => inverseCoordinates φ (x - a))
      (g := translatedRibbon φ a)
  · intro p
    simp only [translatedRibbon, add_sub_cancel_left]
    exact inverseCoordinates_leftInverse φ p
  · exact (inverseCoordinates_smooth hφ).continuous.comp (continuous_id.sub continuous_const)
  · exact (translatedRibbon_smooth hφ a).continuous

theorem translatedRibbon_hasFDerivAt {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (a : Space) (p : Source) : HasFDerivAt (translatedRibbon φ a) (differential φ p) p := by
  exact (ribbon_hasFDerivAt hφ p).const_add a

theorem translatedRibbon_isImmersion {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (a : Space) :
    Manifold.IsImmersion 𝓘(ℝ, Source) 𝓘(ℝ, Space) ∞ (translatedRibbon φ a) := by
  apply TauCeti.isImmersion_iff_forall_isImmersionAt.mpr
  intro p
  apply isImmersionAt_of_injective_fderiv (translatedRibbon_smooth hφ a) p
  rw [(translatedRibbon_hasFDerivAt hφ a p).fderiv]
  exact differential_injective φ p

/-- Full-phase ribbon occupying one of the two actual physical boxes. -/
def boxRibbon (m : ℕ) (p : Fin 2) : Source → Space :=
  translatedRibbon (fullPhase m) (physicalTranslation m p)

theorem boxRibbon_smooth (m : ℕ) (p : Fin 2) : ContDiff ℝ ∞ (boxRibbon m p) :=
  translatedRibbon_smooth (pairPhase_smooth m (-1) (-1)) _

theorem boxRibbon_isSmoothEmbedding (m : ℕ) (p : Fin 2) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Source) 𝓘(ℝ, Space) ∞ (boxRibbon m p) :=
  ⟨translatedRibbon_isImmersion (pairPhase_smooth m (-1) (-1)) _,
    translatedRibbon_isEmbedding (pairPhase_smooth m (-1) (-1)) _⟩

theorem boxRibbon_boundary (m : ℕ) (p i : Fin 2) (s : ℝ) :
    boxRibbon m p (s, strandSign i) = physicalTranslation m p + strand (fullPhase m) i s := rfl

theorem full_ribbon_left_collar (m : ℕ) (s u : ℝ) (hs : s ≤ 0) :
    ribbon (fullPhase m) (s, u) = ![s, u, 0] := by
  have hc := congrFun (full_strand_left_collar m 0 hs) 1
  have hz := congrFun (full_strand_left_collar m 0 hs) 2
  simp [strand] at hc hz
  ext j
  fin_cases j <;> simp [ribbon, hc, hz]

theorem full_ribbon_right_collar (m : ℕ) (s u : ℝ) (hs : 2 * (m : ℝ) ≤ s) :
    ribbon (fullPhase m) (s, u) = ![s, u, 0] := by
  have hc := congrFun (full_strand_right_collar m 0 hs) 1
  have hz := congrFun (full_strand_right_collar m 0 hs) 2
  simp [strand] at hc hz
  ext j
  fin_cases j <;> simp [ribbon, hc, hz]

theorem boxRibbon_left_collar (m : ℕ) (p : Fin 2) (s u : ℝ) (hs : s ≤ 0) :
    boxRibbon m p (s, u) = physicalTranslation m p + ![s, u, 0] := by
  exact congrArg (physicalTranslation m p + ·) (full_ribbon_left_collar m s u hs)

theorem boxRibbon_right_collar (m : ℕ) (p : Fin 2) (s u : ℝ) (hs : 2 * (m : ℝ) ≤ s) :
    boxRibbon m p (s, u) = physicalTranslation m p + ![s, u, 0] := by
  exact congrArg (physicalTranslation m p + ·) (full_ribbon_right_collar m s u hs)

/-- Exact boundary match on every point of each actual box traversal, collars included. -/
theorem circleCurve_boxRibbon_boundary (m : ℕ) (p i : Fin 2) (s : ℝ)
    (hs : s ∈ Icc (-1) (width m - 1)) :
    circleCurve m (Circle.exp (2 * Real.pi / period m *
      traversalClock m (physicalBoxTraversal p i) s)) = boxRibbon m p (s, strandSign i) := by
  let b := physicalBoxTraversal p i
  have ht := traversalClock_mem_box m b s hs
  rw [circleCurve_scaled_exp m _ (box_source_mem_Ico m b _ ht), rawCurve_box_source m b _ ht]
  simp only [b, physicalBoxTraversal_translation, physicalBoxTraversal_label, traversalClock_parameter]
  rfl

/-- Actual positive sphere-chart boundary, without a surface quotient or cap assumption. -/
theorem actualRepresentative_boxRibbon_boundary (m : ℕ) (p i : Fin 2) (s : ℝ)
    (hs : s ∈ Icc (-1) (width m - 1)) :
    OrientedDoubleTwistEmbedding.actualRepresentative m
      (Circle.exp (2 * Real.pi / period m * traversalClock m (physicalBoxTraversal p i) s)) =
        OrientedSphereChart.embedding (boxRibbon m p (s, strandSign i)) := by
  rw [OrientedDoubleTwistEmbedding.actualRepresentative_apply,
    circleCurve_boxRibbon_boundary m p i s hs]

theorem circleCurve_crossing_boxRibbon (m : ℕ) (q : CrossingIndex m) (i : Fin 2) :
    circleCurve m (sourcePoint m q i) = boxRibbon m q.1 (rootParameter m q.2, strandSign i) :=
  circleCurve_sourcePoint m q i

/-- The local ribbon tangent is exactly the existing actual spatial strand velocity. -/
theorem boxRibbon_boundary_hasDerivAt (m : ℕ) (p i : Fin 2) (s : ℝ) :
    HasDerivAt (fun t : ℝ => boxRibbon m p (t, strandSign i))
      (velocity (fullPhase m) i s) s := by
  change HasDerivAt (fun t => physicalTranslation m p + strand (fullPhase m) i t)
    (velocity (fullPhase m) i s) s
  exact (strand_hasDerivAt (pairPhase_smooth m (-1) (-1)) i s).const_add (physicalTranslation m p)

/-- The same literal map in the shared actual Euclidean E2/E3 coordinates. -/
def euclideanRibbon (φ : ℝ → ℝ) (w : PuncturedTorusCharts.E2) :
    KnotHolonomy.Unknotting.SphereChart.E3 :=
  KnotHolonomy.Unknotting.SphereChart.euclideanCoordinates
    (ribbon φ (PuncturedTorusCharts.planeCoordinates.symm w))

theorem euclideanRibbon_formula (φ : ℝ → ℝ) (w : PuncturedTorusCharts.E2) :
    euclideanRibbon φ w = WithLp.toLp 2
      ![w 0, w 1 * Real.cos (φ (w 0)), w 1 * Real.sin (φ (w 0))] := by
  change WithLp.toLp 2 (ribbon φ (PuncturedTorusCharts.planeCoordinates.symm w)) = _
  simp only [ribbon, PuncturedTorusCharts.planeCoordinates_symm_fst,
    PuncturedTorusCharts.planeCoordinates_symm_snd]

theorem euclideanRibbon_smooth {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (euclideanRibbon φ) :=
  KnotHolonomy.Unknotting.SphereChart.euclideanCoordinates.contDiff.comp
    ((ribbon_smooth hφ).comp PuncturedTorusCharts.planeCoordinates.symm.contDiff)

theorem euclideanRibbon_isEmbedding {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    IsEmbedding (euclideanRibbon φ) :=
  KnotHolonomy.Unknotting.SphereChart.euclideanCoordinates.toHomeomorph.isEmbedding.comp
    ((ribbon_isEmbedding hφ).comp PuncturedTorusCharts.planeCoordinates.symm.toHomeomorph.isEmbedding)

theorem euclideanRibbon_hasFDerivAt {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (w : PuncturedTorusCharts.E2) :
    HasFDerivAt (euclideanRibbon φ)
      (KnotHolonomy.Unknotting.SphereChart.euclideanCoordinates.toContinuousLinearMap.comp
        ((differential φ (PuncturedTorusCharts.planeCoordinates.symm w)).comp
          PuncturedTorusCharts.planeCoordinates.symm.toContinuousLinearMap)) w := by
  exact KnotHolonomy.Unknotting.SphereChart.euclideanCoordinates.hasFDerivAt.comp w
    ((ribbon_hasFDerivAt hφ _).comp w PuncturedTorusCharts.planeCoordinates.symm.hasFDerivAt)

theorem euclideanRibbon_fderiv_injective {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (w : PuncturedTorusCharts.E2) : Injective (fderiv ℝ (euclideanRibbon φ) w) := by
  rw [(euclideanRibbon_hasFDerivAt hφ w).fderiv]
  exact KnotHolonomy.Unknotting.SphereChart.euclideanCoordinates.injective.comp
    ((differential_injective φ _).comp PuncturedTorusCharts.planeCoordinates.symm.injective)

theorem euclideanRibbon_isSmoothEmbedding {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, PuncturedTorusCharts.E2)
      𝓘(ℝ, KnotHolonomy.Unknotting.SphereChart.E3) ∞ (euclideanRibbon φ) := by
  refine ⟨?_, euclideanRibbon_isEmbedding hφ⟩
  apply TauCeti.isImmersion_iff_forall_isImmersionAt.mpr
  intro w
  exact isImmersionAt_of_injective_fderiv (euclideanRibbon_smooth hφ) w
    (euclideanRibbon_fderiv_injective hφ w)

/-- The ordered normal, converted using the shared genuine Euclidean norm. -/
def euclideanNormal (φ : ℝ → ℝ) (p : Source) : KnotHolonomy.Unknotting.SphereChart.E3 :=
  KnotHolonomy.Unknotting.SphereChart.euclideanCoordinates (normal φ p)

theorem euclideanNormal_norm_sq (φ : ℝ → ℝ) (p : Source) :
    ‖euclideanNormal φ p‖ ^ 2 = 1 + (p.2 * deriv φ p.1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [euclideanNormal, KnotHolonomy.Unknotting.SphereChart.euclideanCoordinates,
    normal_formula, Fin.sum_univ_succ]
  nlinarith [Real.cos_sq_add_sin_sq (φ p.1)]

theorem fullPhase_deriv_root (m : ℕ) (k : Fin (2 * m)) :
    deriv (fullPhase m) (rootParameter m k) = -2 * Real.pi := by
  rw [rootParameter_eq_crossingParameter]
  exact (TwistCrossings.fullPhase_hasDerivAt_crossing m _).deriv

/-- Actual normal at every half-cell crossing, in the ordered (s,u) convention. -/
theorem full_ribbon_normal_at_root (m : ℕ) (k : Fin (2 * m)) (u : ℝ) :
    normal (fullPhase m) (rootParameter m k, u) =
      ![2 * Real.pi * u, -(2 * ((k.val % 2 : ℕ) : ℝ) - 1), 0] := by
  rw [normal_formula]
  simp only [fullPhase_deriv_root, rootParameter_sin, rootParameter_cos]
  ext j
  fin_cases j <;> norm_num
  ring

theorem full_velocity_at_root (m : ℕ) (k : Fin (2 * m)) (i : Fin 2) :
    velocity (fullPhase m) i (rootParameter m k) =
      ![1, 2 * Real.pi * strandSign i * (2 * ((k.val % 2 : ℕ) : ℝ) - 1), 0] := by
  ext j
  fin_cases j <;>
    simp [velocity, fullPhase_deriv_root, rootParameter_sin, rootParameter_cos]
  ring

/-- The actual spatial ribbon tangent projects to the already proved crossing tangent. -/
theorem ribbon_crossing_projected_axial (m : ℕ) (k : Fin (2 * m)) (i : Fin 2) :
    PlanarLift.projection (axialTangent (fullPhase m) (rootParameter m k, strandSign i)) =
      TwistCrossings.planarTangent m (TwistCrossings.pairOfHalfIndex m k) i := by
  rw [ribbon_boundary_axialTangent, full_velocity_at_root]
  ext j
  fin_cases j <;> rfl

/-- Both actual clock direction and angular speed are included in the boundary tangent match. -/
theorem actualTangent_ribbon_boundary (m : ℕ) (q : CrossingIndex m) (i : Fin 2) :
    DoubleTwistCrossingSigns.actualTangent m q i =
      (DoubleTwistProjectionRegular.clockScale m * boxOrientation (physicalBoxTraversal q.1 i)) •
        PlanarLift.projection
          (axialTangent (fullPhase m) (rootParameter m q.2, strandSign i)) := by
  rw [ribbon_crossing_projected_axial, DoubleTwistCrossingSigns.actualTangent_eq]

/-- Source directions induce opposite ordered ribbon orientations in K and L.
This is a coordinate boundary calculation, not a linking or Conway convention. -/
theorem boundarySource_orientation_factor (p i : Fin 2) :
    -(strandSign i) * boxOrientation (physicalBoxTraversal p i) =
      if p = 0 then (-1 : ℝ) else 1 := by
  fin_cases p <;> fin_cases i <;> norm_num [strandSign, boxOrientation, physicalBoxTraversal]

end KnotHolonomy.Geometry.TwistRibbon