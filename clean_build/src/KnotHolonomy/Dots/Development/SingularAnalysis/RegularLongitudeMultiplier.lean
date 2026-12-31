import KnotHolonomy.Dots.Development.SingularAnalysis.RegularLongitudeAction
import KnotHolonomy.Dots.Development.SingularAnalysis.RegularSourceL2Extension
import KnotHolonomy.Dots.Development.SingularAnalysis.OperatorFieldMultiplier

/-! The actual bounded longitudinal term acts on the unchanged whole-source L2
space, with genuine a.e. representatives and physical Hilbert symmetry. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace ENNReal
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration ReferenceConnection SU2HilbertTrace SU2OneForm
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

/-- The literal operator field is continuous in the full source, including the axis. -/
theorem regularLongitudeOperatorField_continuous (K : Representative)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2)) :
    Continuous (fun x : Source => regularLongitudeActionCLM (regularLongitudeCoefficient K beta x.1)) := by
  have he : (fun x : Source => regularLongitudeActionCLM (regularLongitudeCoefficient K beta x.1)) =
      fun x : Source => regularLongitudeCoefficient K beta x.1 • regularLongitudeActionCLM 1 := by
    funext x
    apply ContinuousLinearMap.ext
    intro u
    exact regularLongitudeAction_coefficient _ _
  rw [he]
  exact ((regularLongitudeCoefficient_contMDiff K beta hbeta).continuous.comp continuous_fst).smul continuous_const

/-- The operator field has the actual physical bound 2B. -/
theorem regularLongitudeOperatorField_bound (K : Representative) (R : ℝ)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (B : ℝ) (hB : ∀ s : Circle, |regularLongitudeCoefficient K beta s| ≤ B) :
    ∀ᵐ x ∂regularTubeSourceMeasure K R,
      ‖regularLongitudeActionCLM (regularLongitudeCoefficient K beta x.1)‖ ≤ 2*B := by
  filter_upwards with x
  apply ContinuousLinearMap.opNorm_le_bound _ (by linarith [abs_nonneg (regularLongitudeCoefficient K beta x.1),hB x.1])
  intro u
  exact (regularLongitudeAction_norm_le _ u).trans (by gcongr; exact hB x.1)

/-- Genuine bounded pointwise multiplication, on the existing whole-source Hilbert carrier. -/
def regularLongitudeMultiplier (K : Representative) (R : ℝ)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (B : ℝ) (hB : ∀ s : Circle, |regularLongitudeCoefficient K beta s| ≤ B) :
    WholeRegularSourceL2 K R →L[ℝ] WholeRegularSourceL2 K R :=
  OperatorFieldMultiplier.clm (regularTubeSourceMeasure K R)
    (fun x => regularLongitudeActionCLM (regularLongitudeCoefficient K beta x.1))
    (regularLongitudeOperatorField_continuous K beta hbeta).aestronglyMeasurable
    (2*B) (regularLongitudeOperatorField_bound K R beta B hB)

/-- The actual quotient representative equals the literal physical longitude action a.e. -/
theorem regularLongitudeMultiplier_ae (K : Representative) (R : ℝ)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (B : ℝ) (hB : ∀ s : Circle, |regularLongitudeCoefficient K beta s| ≤ B)
    (U : WholeRegularSourceL2 K R) :
    regularLongitudeMultiplier K R beta hbeta B hB U =ᵐ[regularTubeSourceMeasure K R]
      (fun x => regularLongitudeAction (regularLongitudeCoefficient K beta x.1) (U x)) :=
  OperatorFieldMultiplier.clm_ae _ _ _ _ _ U

theorem regularLongitudeMultiplier_norm_le (K : Representative) (R : ℝ)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ s : Circle, |regularLongitudeCoefficient K beta s| ≤ B) :
    ‖regularLongitudeMultiplier K R beta hbeta B hB‖ ≤ 2*B :=
  OperatorFieldMultiplier.norm_clm_le _ _ _ _ _ (by positivity)

/-- Symmetry is proved in the actual physical L2 pairing, including representatives. -/
theorem regularLongitudeMultiplier_inner (K : Representative) (R : ℝ)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (B : ℝ) (hB : ∀ s : Circle, |regularLongitudeCoefficient K beta s| ≤ B)
    (U V : WholeRegularSourceL2 K R) :
    ⟪regularLongitudeMultiplier K R beta hbeta B hB U,V⟫_ℝ =
      ⟪U,regularLongitudeMultiplier K R beta hbeta B hB V⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [regularLongitudeMultiplier_ae K R beta hbeta B hB U,
    regularLongitudeMultiplier_ae K R beta hbeta B hB V] with x hu hv
  rw [hu,hv]
  exact regularLongitudeAction_inner _ _ _

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
