import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization

/-!
# Comparing actual test-curve velocities with angular circle velocities

A source test curve is not assumed to be the standard angular parametrization.
Its actual tangent is a scalar multiple of the canonical nonzero circle tangent.
A nonzero composed velocity forces that scalar to be nonzero, so independence
of two actual test velocities implies independence of the angular velocities.
-/

noncomputable section
open Function Manifold
open scoped Manifold ContDiff

namespace KnotHolonomy.Unknotting.DiagramEquivalence.CircleTangentComparison
open DiagramReparametrization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The ordinary derivative along the actual angular source curve. -/
def angularVelocity (f : Circle → E) (p : Circle) : E :=
  deriv (fun s : ℝ => f (p * Circle.exp s)) 0

/-- An actual test velocity is a nonzero scalar multiple of the angular velocity. -/
theorem exists_test_curve_scale {f : Circle → E} {γ : ℝ → Circle} {v : E}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, E) ∞ f)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ)
    (hv : HasDerivAt (f ∘ γ) v 0) (hn : v ≠ 0) :
    ∃ a : ℝ, a ≠ 0 ∧ v = a • angularVelocity f (γ 0) := by
  let w : TangentSpace (𝓡 1) (γ 0) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ 0
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1)
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 1) (γ 0)) = 1 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1
    simp
  obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one hdim (angularDirection_ne_zero (γ 0)) w
  have hchain : deriv (f ∘ γ) 0 = mvfderiv (𝓡 1) f (γ 0) w := by
    have h := mvfderiv_comp_apply_of_eq (I := 𝓡 1) (I' := 𝓘(ℝ, ℝ)) (0 : ℝ)
      (hf.mdifferentiable (by simp) (γ 0))
      ((hγ.mdifferentiable (by simp)) 0) rfl
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1)
    simpa only [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
      fderiv_apply_one_eq_deriv, w] using h
  have hang : angularVelocity f (γ 0) =
      mvfderiv (𝓡 1) f (γ 0) (angularDirection (γ 0)) :=
    deriv_comp_angularCurve hf (γ 0)
  have hval : v = a • angularVelocity f (γ 0) := by
    rw [← hv.deriv, hchain, ← ha, map_smul, ← hang]
  refine ⟨a, ?_, hval⟩
  intro haz
  exact hn (by simpa [haz] using hval)

/-- Independence cannot be created by choosing different regular source parameters. -/
theorem angular_pair_linearIndependent {f : Circle → E} {γ δ : ℝ → Circle} {v w : E}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, E) ∞ f)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ)
    (hδ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ δ)
    (hv : HasDerivAt (f ∘ γ) v 0) (hw : HasDerivAt (f ∘ δ) w 0)
    (hli : LinearIndependent ℝ ![v, w]) :
    LinearIndependent ℝ ![angularVelocity f (γ 0), angularVelocity f (δ 0)] := by
  have hvn : v ≠ 0 := by simpa using hli.ne_zero 0
  have hwn : w ≠ 0 := by simpa using hli.ne_zero 1
  obtain ⟨a, ha, hva⟩ := exists_test_curve_scale hf hγ hv hvn
  obtain ⟨b, hb, hwb⟩ := exists_test_curve_scale hf hδ hw hwn
  rw [hva, hwb] at hli
  exact (LinearIndependent.pair_smul_smul_iff
    (isUnit_iff_ne_zero.mpr ha) (isUnit_iff_ne_zero.mpr hb)).mp hli

/-- The planar specialization uses precisely Diagram's actual angular tangent. -/
theorem planar_angularTangent_linearIndependent {f : Circle → Plane}
    {γ δ : ℝ → Circle} {v w : Plane}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ f)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ)
    (hδ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ δ)
    (hv : HasDerivAt (f ∘ γ) v 0) (hw : HasDerivAt (f ∘ δ) w 0)
    (hli : LinearIndependent ℝ ![v, w]) :
    LinearIndependent ℝ ![angularTangent f (γ 0), angularTangent f (δ 0)] :=
  angular_pair_linearIndependent hf hγ hδ hv hw hli

end KnotHolonomy.Unknotting.DiagramEquivalence.CircleTangentComparison
