import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeCoverCovector
import KnotHolonomy.Dots.Development.SingularAnalysis.NormalConeFrameCalculus

/-! Genuine derivatives of the polar-to-Cartesian rotation on the actual open source. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Genuine derivative of an arbitrary differentiable normal-plane coefficient on the full source. -/
theorem tubeNormalFunction_mvfderiv (f : E2 → V) (x : Source)
    (hf : DifferentiableAt ℝ f x.2) (u : TangentSpace sourceModel x) :
    mvfderiv sourceModel (fun y : Source => f y.2) x u = fderiv ℝ f x.2 u.2 := by
  change mvfderiv sourceModel (f ∘ (Prod.snd : Source → E2)) x u = _
  rw [mvfderiv_comp x hf.mdifferentiableAt mdifferentiableAt_snd,
    mvfderiv_eq_fderiv, mfderiv_snd]
  rfl

/-- The actual open-subtype normal derivative retains its proved inclusion tangent map. -/
theorem nativeTubeNormalFunction_mvfderiv (K : Representative) (f : E2 → V)
    (x : nativeTubeSourceOpen K) (hf : DifferentiableAt ℝ f x.1.2)
    (u : TangentSpace sourceModel x) :
    mvfderiv sourceModel (fun y : nativeTubeSourceOpen K => f y.1.2) x u =
      fderiv ℝ f x.1.2 (nativeTubeSourceDerivativeEquiv K x u).2 := by
  let inc : nativeTubeSourceOpen K → Source := fun y => (y : Source)
  have hi : MDifferentiableAt sourceModel sourceModel inc x :=
    (show ContMDiff sourceModel sourceModel ∞ inc from contMDiff_subtype_val).mdifferentiableAt (by simp)
  have hfull : MDifferentiableAt sourceModel 𝓘(ℝ, V) (fun y : Source => f y.2) (x : Source) :=
    hf.mdifferentiableAt.comp (x : Source) mdifferentiableAt_snd
  change mvfderiv sourceModel ((fun y : Source => f y.2) ∘ inc) x u = _
  rw [mvfderiv_comp x hfull hi]
  exact tubeNormalFunction_mvfderiv f (x : Source) hf (nativeTubeSourceDerivativeEquiv K x u)

/-- The actual two real entries of the positive polar rotation. -/
def nativeTubeRadialCoordinates (K : Representative) (x : nativeTubeSourceOpen K) : E2 :=
  NormalCone.radialUnit x.1.2

theorem nativeTubeRadialCoordinates_contMDiff (K : Representative) :
    ContMDiff sourceModel 𝓘(ℝ, E2) ∞ (nativeTubeRadialCoordinates K) := by
  have hn : ContMDiff sourceModel 𝓘(ℝ, E2) ∞
      (fun y : nativeTubeSourceOpen K => y.1.2) := contMDiff_snd.comp contMDiff_subtype_val
  intro x
  exact (NormalCone.radialUnit_contDiffAt x.property.2).contMDiffAt.comp x (hn x)

/-- The rotation is constant in the actual normalized longitude direction. -/
theorem nativeTubeRadialCoordinates_longitude (K : Representative) (x : nativeTubeSourceOpen K) :
    mvfderiv sourceModel (nativeTubeRadialCoordinates K) x (nativeTubeSourceConeFrame K 1 x 0) = 0 := by
  unfold nativeTubeRadialCoordinates
  rw [nativeTubeNormalFunction_mvfderiv K _ x
    ((NormalCone.radialUnit_contDiffAt x.property.2).differentiableAt (by simp))]
  change fderiv ℝ NormalCone.radialUnit x.1.2
    (nativeTubeSourceDerivativeEquiv K x ((nativeTubeSourceDerivativeEquiv K x).symm _)).2 = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact map_zero _

/-- The radial derivative of the actual polar rotation vanishes. -/
theorem nativeTubeRadialCoordinates_radial (K : Representative) (x : nativeTubeSourceOpen K) :
    mvfderiv sourceModel (nativeTubeRadialCoordinates K) x (nativeTubeSourceConeFrame K 1 x 1) = 0 := by
  unfold nativeTubeRadialCoordinates
  rw [nativeTubeNormalFunction_mvfderiv K _ x
    ((NormalCone.radialUnit_contDiffAt x.property.2).differentiableAt (by simp))]
  change fderiv ℝ NormalCone.radialUnit x.1.2
    (nativeTubeSourceDerivativeEquiv K x ((nativeTubeSourceDerivativeEquiv K x).symm _)).2 = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact NormalCone.radialUnit_derivative_radial x.property.2

/-- The ordinary angular derivative has the genuine 1/r moving-frame correction. -/
theorem nativeTubeRadialCoordinates_angular (K : Representative) (x : nativeTubeSourceOpen K) :
    mvfderiv sourceModel (nativeTubeRadialCoordinates K) x (nativeTubeSourceConeFrame K 1 x 2) =
      ‖x.1.2‖⁻¹ • NormalCone.angularUnit x.1.2 := by
  unfold nativeTubeRadialCoordinates
  rw [nativeTubeNormalFunction_mvfderiv K _ x
    ((NormalCone.radialUnit_contDiffAt x.property.2).differentiableAt (by simp))]
  change fderiv ℝ NormalCone.radialUnit x.1.2
    (nativeTubeSourceDerivativeEquiv K x ((nativeTubeSourceDerivativeEquiv K x).symm _)).2 = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change fderiv ℝ NormalCone.radialUnit x.1.2 (NormalCone.coneAngularUnit 1 x.1.2) = _
  simpa only [NormalCone.coneAngularUnit, one_smul] using
    NormalCone.radialUnit_derivative_angular 1 x.property.2

end KnotHolonomy.Dots.Development.SphereIntegration
