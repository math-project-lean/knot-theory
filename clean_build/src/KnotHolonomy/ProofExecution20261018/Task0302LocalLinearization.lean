import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalLinearMaps
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# A puncture-preserving local linearization from an actual derivative

An invertible derivative at a zero supplies a whole small ball on which the
straight homotopy to the derivative has no further zero.  Only differentiability
at the center is used for this quantitative statement; continuity on the ball
is a separate requirement when constructing continuous pair maps.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.LocalLinearization

universe u v
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every point sufficiently near an actual zero has a puncture-preserving
straight homotopy to the invertible derivative, uniformly for all times. -/
theorem eventually_straight_nonzero {f : E → F} {a : E}
    (L : E ≃L[ℝ] F) (hf : HasFDerivAt f L.toContinuousLinearMap a)
    (hfa : f a = 0) :
    ∀ᶠ x in 𝓝 a, ∀ τ : unitInterval, x ≠ a →
      (1 - (τ : ℝ)) • f x + (τ : ℝ) • L (x - a) ≠ 0 := by
  let C : ℝ := ‖L.symm.toContinuousLinearMap‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hε : 0 < (2 * C)⁻¹ := by positivity
  filter_upwards [hf.isLittleO.bound hε] with x hx
  intro τ hxa hzero
  have herr : ‖f x - L (x - a)‖ ≤ (2 * C)⁻¹ * ‖x - a‖ := by
    simpa only [hfa, sub_zero, ContinuousLinearEquiv.coe_coe] using hx
  have hnormlower : ‖x - a‖ ≤ C * ‖L (x - a)‖ := by
    calc
      ‖x - a‖ = ‖L.symm (L (x - a))‖ := by rw [L.symm_apply_apply]
      _ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖L (x - a)‖ :=
        L.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ C * ‖L (x - a)‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        dsimp [C]
        linarith
  have hsum : (1 - (τ : ℝ)) • (f x - L (x - a)) + L (x - a) = 0 := by
    calc
      _ = (1 - (τ : ℝ)) • f x + (τ : ℝ) • L (x - a) := by
        simp only [smul_sub, sub_smul, one_smul]
        abel
      _ = 0 := hzero
  have hlinear : L (x - a) = -((1 - (τ : ℝ)) • (f x - L (x - a))) :=
    eq_neg_of_add_eq_zero_right hsum
  have hupper : ‖L (x - a)‖ ≤ (2 * C)⁻¹ * ‖x - a‖ := by
    calc
      ‖L (x - a)‖ = (1 - (τ : ℝ)) * ‖f x - L (x - a)‖ := by
        conv_lhs => rw [hlinear]
        rw [norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr τ.property.2)]
      _ ≤ ‖f x - L (x - a)‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ τ.property.1)
      _ ≤ _ := herr
  have hcontra : ‖x - a‖ ≤ C * ((2 * C)⁻¹ * ‖x - a‖) :=
    hnormlower.trans (mul_le_mul_of_nonneg_left hupper hC.le)
  have hmul : C * ((2 * C)⁻¹ * ‖x - a‖) = ‖x - a‖ / 2 := by
    field_simp [ne_of_gt hC]
  rw [hmul] at hcontra
  have hpos : 0 < ‖x - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxa)
  linarith

/-- The uniform neighborhood above contains an actual positive-radius ball. -/
theorem exists_ball_straight_nonzero {f : E → F} {a : E}
    (L : E ≃L[ℝ] F) (hf : HasFDerivAt f L.toContinuousLinearMap a)
    (hfa : f a = 0) :
    ∃ r > 0, ∀ x ∈ Metric.ball a r, ∀ τ : unitInterval, x ≠ a →
      (1 - (τ : ℝ)) • f x + (τ : ℝ) • L (x - a) ≠ 0 :=
  Metric.eventually_nhds_iff_ball.mp (eventually_straight_nonzero L hf hfa)

/-- In particular the actual zero is isolated, with no regularity assumption
away from the center. -/
theorem exists_ball_zero_iff {f : E → F} {a : E}
    (L : E ≃L[ℝ] F) (hf : HasFDerivAt f L.toContinuousLinearMap a)
    (hfa : f a = 0) :
    ∃ r > 0, ∀ x ∈ Metric.ball a r, f x = 0 ↔ x = a := by
  obtain ⟨r, hr, hball⟩ := exists_ball_straight_nonzero L hf hfa
  refine ⟨r, hr, fun x hx => ⟨fun hz => ?_, fun h => h ▸ hfa⟩⟩
  by_contra hne
  have hn := hball x hx (0 : unitInterval) hne
  exact hn (by simpa using hz)

open ContinuousMap DifferentialGeometry.Topology

/-- A continuous straight homotopy with the internally verified nonvanishing
condition is a homotopy of the actual punctured-subspace restrictions. -/
theorem punctured_straight_homotopic {X : Type v} [TopologicalSpace X]
    (f g : C(X, F)) (A : Set X)
    (hf : MapsTo f A ({0}ᶜ : Set F)) (hg : MapsTo g A ({0}ᶜ : Set F))
    (havoid : ∀ (τ : unitInterval) (x : X), x ∈ A →
      (1 - (τ : ℝ)) • f x + (τ : ℝ) • g x ≠ 0) :
    (singularPairRestriction f hf).Homotopic (singularPairRestriction g hg) := by
  refine ⟨{
    toFun := fun p => ⟨(1 - (p.1 : ℝ)) • f p.2 + (p.1 : ℝ) • g p.2,
      havoid p.1 p.2 p.2.property⟩
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · have ht : Continuous (fun p : unitInterval × A => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hfx : Continuous (fun p : unitInterval × A => f p.2) :=
      f.continuous.comp (continuous_subtype_val.comp continuous_snd)
    have hgx : Continuous (fun p : unitInterval × A => g p.2) :=
      g.continuous.comp (continuous_subtype_val.comp continuous_snd)
    exact (((continuous_const.sub ht).smul hfx).add (ht.smul hgx)).subtype_mk _
  · intro x
    apply Subtype.ext
    simp [singularPairRestriction]
  · intro x
    apply Subtype.ext
    simp [singularPairRestriction]

/-- For the original integral relative H2, the punctured homotopy yields
equality of the induced maps.  The codomain is a contractible normed space. -/
theorem relative_h2_eq_of_punctured_straight {X : Type v} [TopologicalSpace X]
    (f g : C(X, F)) (A : Set X)
    (hf : MapsTo f A ({0}ᶜ : Set F)) (hg : MapsTo g A ({0}ᶜ : Set F))
    (havoid : ∀ (τ : unitInterval) (x : X), x ∈ A →
      (1 - (τ : ℝ)) • f x + (τ : ℝ) • g x ≠ 0) :
    integralRelativeHomologyMap 2 f hf = integralRelativeHomologyMap 2 g hg := by
  letI := integralSingularHomology_subsingleton_of_contractible 2 (by decide) F
  exact integralRelativeHomologyMap_eq_of_restriction_homotopic 1 f g A {0}ᶜ hf hg
    (punctured_straight_homotopic f g A hf hg havoid)

end KnotHolonomy.ProofExecution20261018.Task0302.LocalLinearization
