import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeHodgeTwo

/-! Actual native Hodge inverse, its intrinsic cross-product interpretation,
both inverse identities, and anchor independence. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Module Manifold
open scoped Matrix Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def patchedConeHodgeOne (K : Representative) (nu : ℝ) (z₀ : Circle) (p : Complement K)
    (a : TangentSpace (𝓡 3) p →L[ℝ] V) :
    TangentSpace (𝓡 3) p →L[ℝ] TangentSpace (𝓡 3) p →L[ℝ] V :=
  ∑ i : Fin 3, (
    (patchedConeCoframe K nu z₀ p (coneHodgeFirst i)).smulRight
      ((patchedConeCoframe K nu z₀ p (coneHodgeSecond i)).smulRight (a (patchedConeFrame K nu z₀ p i))) -
    (patchedConeCoframe K nu z₀ p (coneHodgeSecond i)).smulRight
      ((patchedConeCoframe K nu z₀ p (coneHodgeFirst i)).smulRight (a (patchedConeFrame K nu z₀ p i))))

theorem patchedConeHodgeOne_apply (K : Representative) (nu : ℝ) (z₀ : Circle) (p : Complement K)
    (a : TangentSpace (𝓡 3) p →L[ℝ] V) (u v : TangentSpace (𝓡 3) p) :
    patchedConeHodgeOne K nu z₀ p a u v = ∑ i : Fin 3,
      (patchedConeCoframe K nu z₀ p (coneHodgeFirst i) u * patchedConeCoframe K nu z₀ p (coneHodgeSecond i) v -
        patchedConeCoframe K nu z₀ p (coneHodgeSecond i) u * patchedConeCoframe K nu z₀ p (coneHodgeFirst i) v) •
        a (patchedConeFrame K nu z₀ p i) := by
  simp only [patchedConeHodgeOne, sum_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_smul, sub_smul]

theorem patchedConeHodgeOne_eq_apply_cross (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) (a : TangentSpace (𝓡 3) p →L[ℝ] V)
    (u v : TangentSpace (𝓡 3) p) :
    patchedConeHodgeOne K nu z₀ p a u v = a (patchedConeCross K nu z₀ p u v) := by
  rw [patchedConeHodgeOne_apply]
  have h := congrArg a (patchedConeFrame_expansion K hnu z₀ p (patchedConeCross K nu z₀ p u v))
  simp only [map_sum, map_smul, patchedConeCross_coframe_cyclic K hnu] at h
  exact h

theorem patchedConeHodgeOne_self (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) (a : TangentSpace (𝓡 3) p →L[ℝ] V)
    (u : TangentSpace (𝓡 3) p) : patchedConeHodgeOne K nu z₀ p a u u = 0 := by
  rw [patchedConeHodgeOne_eq_apply_cross K hnu, patchedConeCross_self K hnu, map_zero]

theorem patchedConeHodgeOne_anchor_independent (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ z₁ : Circle) (p : Complement K) (a : TangentSpace (𝓡 3) p →L[ℝ] V) :
    patchedConeHodgeOne K nu z₀ p a = patchedConeHodgeOne K nu z₁ p a := by
  ext u v
  rw [patchedConeHodgeOne_eq_apply_cross K hnu, patchedConeHodgeOne_eq_apply_cross K hnu,
    patchedConeCross_anchor_independent K hnu z₀ z₁]

theorem patchedConeHodgeTwo_hodgeOne (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) (a : TangentSpace (𝓡 3) p →L[ℝ] V) :
    patchedConeHodgeTwo K nu z₀ p (patchedConeHodgeOne K nu z₀ p a) = a := by
  apply nativeOneForm_eq_of_cone_frame K hnu z₀ p
  intro i
  rw [patchedConeHodgeTwo_frame K hnu]
  fin_cases i <;>
    simp [patchedConeHodgeOne, Fin.sum_univ_succ, sub_apply,
      ContinuousLinearMap.smulRight_apply, coneHodgeFirst, coneHodgeSecond,
      patchedConeCoframe_frame K hnu]

theorem patchedConeHodgeOne_hodgeTwo (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K)
    (W : TangentSpace (𝓡 3) p →L[ℝ] TangentSpace (𝓡 3) p →L[ℝ] V)
    (hW : ∀ u, W u u = 0) :
    patchedConeHodgeOne K nu z₀ p (patchedConeHodgeTwo K nu z₀ p W) = W := by
  have ha (u v : TangentSpace (𝓡 3) p) : W v u = -W u v := by
    have h := hW (u + v)
    simp only [map_add, add_apply, hW, zero_add, add_zero] at h
    exact eq_neg_iff_add_eq_zero.mpr (by simpa only [add_comm] using h)
  apply nativeTwoForm_eq_of_cone_frame K hnu z₀ p
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [patchedConeHodgeOne, Fin.sum_univ_succ, sub_apply,
      ContinuousLinearMap.smulRight_apply, coneHodgeFirst, coneHodgeSecond,
      patchedConeCoframe_frame K hnu, patchedConeHodgeTwo_frame K hnu, hW]
  all_goals exact (ha _ _).symm

theorem patchedConeHodgeTwo_anchor_independent (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ z₁ : Circle) (p : Complement K)
    (W : TangentSpace (𝓡 3) p →L[ℝ] TangentSpace (𝓡 3) p →L[ℝ] V)
    (hW : ∀ u, W u u = 0) :
    patchedConeHodgeTwo K nu z₀ p W = patchedConeHodgeTwo K nu z₁ p W := by
  have h := patchedConeHodgeTwo_hodgeOne K hnu z₀ p (patchedConeHodgeTwo K nu z₁ p W)
  rw [patchedConeHodgeOne_anchor_independent K hnu z₀ z₁,
    patchedConeHodgeOne_hodgeTwo K hnu z₁ p W hW] at h
  exact h

/-- Intrinsic star-two evaluation on the genuine metric cross product. -/
theorem patchedConeHodgeTwo_cross (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K)
    (W : TangentSpace (𝓡 3) p →L[ℝ] TangentSpace (𝓡 3) p →L[ℝ] V)
    (hW : ∀ u, W u u = 0) (u v : TangentSpace (𝓡 3) p) :
    patchedConeHodgeTwo K nu z₀ p W (patchedConeCross K nu z₀ p u v) = W u v := by
  rw [← patchedConeHodgeOne_eq_apply_cross K hnu z₀ p (patchedConeHodgeTwo K nu z₀ p W) u v,
    patchedConeHodgeOne_hodgeTwo K hnu z₀ p W hW]

end KnotHolonomy.Dots.Development.SphereIntegration
