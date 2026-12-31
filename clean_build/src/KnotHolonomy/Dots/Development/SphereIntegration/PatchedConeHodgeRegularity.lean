import KnotHolonomy.Dots.Development.SphereIntegration.NativeExteriorEvaluationRegularity
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeHodgeOne
import KnotHolonomy.Dots.Development.GaugeGeometry.TangentFormRegularity

/-! Actual smooth Hodge-D1 output on the unchanged smooth native one-form
carrier. Native D1 evaluation regularity is proved, not assumed as a certificate. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Module Manifold Bundle
open scoped Matrix Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.GaugeGeometry

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem patchedConeHodgeD1_evaluation_contMDiff (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (cov : CovariantDerivative (𝓡 3) V (Bundle.Trivial (Complement K) V))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (α : ContMDiffSection (𝓡 3) (EuclideanSpace ℝ (Fin 3) →L[ℝ] V) ∞
      (fun p : Complement K => TangentSpace (𝓡 3) p →L[ℝ] V)) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, V) ∞
      (fun u : TangentBundle (𝓡 3) (Complement K) =>
        patchedConeHodgeTwo K nu z₀ u.proj (nativeSmoothD1 cov α u.proj) u.2) := by
  simp_rw [patchedConeHodgeTwo_apply]
  apply contMDiff_finsetSum
  intro i _
  apply (patchedConeCoframe_contMDiff K hnu z₀ i).smul
  have h := nativeSmoothD1_evaluation_contMDiff cov hcov α
    (fun p => patchedConeFrame K nu z₀ p (coneHodgeFirst i))
    (fun p => patchedConeFrame K nu z₀ p (coneHodgeSecond i))
    (patchedConeFrame_contMDiff K hnu z₀ (coneHodgeFirst i))
    (patchedConeFrame_contMDiff K hnu z₀ (coneHodgeSecond i))
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞
      (fun p => nativeSmoothD1 cov α p (patchedConeFrame K nu z₀ p (coneHodgeFirst i))
        (patchedConeFrame K nu z₀ p (coneHodgeSecond i))) :=
    (contMDiff_trivial_section_iff (𝓡 3) V _).mp h
  exact hc.comp (contMDiff_proj (TangentSpace (𝓡 3)))

/-- Actual star-D1 as a real-linear endomorphism of the original C-infinity native one-forms. -/
def nativeSmoothHodgeD1 (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    (cov : CovariantDerivative (𝓡 3) V (Bundle.Trivial (Complement K) V))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) :
    ContMDiffSection (𝓡 3) (EuclideanSpace ℝ (Fin 3) →L[ℝ] V) ∞
      (fun p : Complement K => TangentSpace (𝓡 3) p →L[ℝ] V) →ₗ[ℝ]
    ContMDiffSection (𝓡 3) (EuclideanSpace ℝ (Fin 3) →L[ℝ] V) ∞
      (fun p : Complement K => TangentSpace (𝓡 3) p →L[ℝ] V) where
  toFun α := ⟨fun p => patchedConeHodgeTwo K nu z₀ p (nativeSmoothD1 cov α p),
    tangentForm_section_contMDiff_of_evaluation (𝓡 3) _
      (patchedConeHodgeD1_evaluation_contMDiff K hnu z₀ cov hcov α)⟩
  map_add' α β := by
    apply ContMDiffSection.ext
    intro p
    ext u
    change patchedConeHodgeTwo K nu z₀ p (nativeSmoothD1 cov (α + β) p) u =
      patchedConeHodgeTwo K nu z₀ p (nativeSmoothD1 cov α p) u +
        patchedConeHodgeTwo K nu z₀ p (nativeSmoothD1 cov β p) u
    simp only [map_add, Pi.add_apply, add_apply, patchedConeHodgeTwo_apply,
      smul_add, Finset.sum_add_distrib]
  map_smul' r α := by
    apply ContMDiffSection.ext
    intro p
    ext u
    change patchedConeHodgeTwo K nu z₀ p (nativeSmoothD1 cov (r • α) p) u =
      r • patchedConeHodgeTwo K nu z₀ p (nativeSmoothD1 cov α p) u
    simp only [map_smul, Pi.smul_apply, smul_apply, patchedConeHodgeTwo_apply]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact smul_comm _ _ _

@[simp] theorem nativeSmoothHodgeD1_apply (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (cov : CovariantDerivative (𝓡 3) V (Bundle.Trivial (Complement K) V))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (α : ContMDiffSection (𝓡 3) (EuclideanSpace ℝ (Fin 3) →L[ℝ] V) ∞
      (fun p : Complement K => TangentSpace (𝓡 3) p →L[ℝ] V)) (p : Complement K) :
    nativeSmoothHodgeD1 K hnu z₀ cov hcov α p =
      patchedConeHodgeTwo K nu z₀ p (nativeSmoothD1 cov α p) := rfl

/-- The resulting smooth curl map is independent of the implementation anchor. -/
theorem nativeSmoothHodgeD1_anchor_independent (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ z₁ : Circle) (cov : CovariantDerivative (𝓡 3) V (Bundle.Trivial (Complement K) V))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) :
    nativeSmoothHodgeD1 K hnu z₀ cov hcov = nativeSmoothHodgeD1 K hnu z₁ cov hcov := by
  apply LinearMap.ext
  intro α
  apply ContMDiffSection.ext
  intro p
  exact patchedConeHodgeTwo_anchor_independent K hnu z₀ z₁ p (nativeSmoothD1 cov α p)
    (nativeSmoothD1_self cov α p)

end KnotHolonomy.Dots.Development.SphereIntegration
