import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeSourcePullback
import KnotHolonomy.Dots.Development.ReferenceConnection.GlobalForm

/-! Exact coefficients of the unchanged global reference in the positive true-speed tube frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SingularAnalysis

/-- The source adapter is definitionally the existing canonical manifold pullback. -/
theorem nativeTubeMatrixPullback_eq_manifoldPullback (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) :
    nativeTubeMatrixPullback K A = manifoldPullback sourceModel (𝓡 3) A (nativeTubeParam K) := rfl

/-- Literal normal velocity in the product source is its actual normal component. -/
theorem normalComplex_mvfderiv_source (p : Source) (u : TangentSpace sourceModel p) :
    mvfderiv sourceModel normalComplex p u = normalComplexCLM u.2 := by
  change mvfderiv sourceModel (normalComplexCLM ∘ (Prod.snd : Source → E2)) p u = _
  rw [mvfderiv_comp p normalComplexCLM.differentiableAt.mdifferentiableAt mdifferentiableAt_snd,
    mvfderiv_eq_fderiv, normalComplexCLM.fderiv, mfderiv_snd]
  rfl

/-- The two independently constructed literal angular forms agree on the actual normal tangent. -/
theorem sourceAngularForm_eq_normalTheta (p : Source) (u : TangentSpace sourceModel p) :
    sourceAngularForm p u = NormalCone.thetaForm p.2 u.2 := by
  rw [sourceAngularForm_apply, normalComplex_mvfderiv_source]
  rfl

/-- Exact global reference coefficient, before evaluating the three normal-frame entries. -/
theorem referenceConnection_nativeTubeFrame (K : Representative) (omega nu : ℝ)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ ≤ innerRadius K) (i : Fin 3) :
    referenceConnection K omega (nativeTubeParam K x) (nativeTubeConeFrame K nu x i) =
      NormalCone.thetaForm x.1.2 (tubeConeSourceFrame K nu (x : Source) i).2 • (-omega • H) := by
  rw [referenceConnection_near K omega (nativeTubeParam_mem_puncturedTube K x)
    (by simpa only [tubeInverse_nativeTubeParam] using hx), nativeTubeConeFrame_inverse,
    tubeInverse_nativeTubeParam, sourceAngularForm_eq_normalTheta]

/-- The reference has no longitude coefficient, with the actual speed unchanged. -/
theorem referenceConnection_nativeTubeFrame_longitude (K : Representative) (omega nu : ℝ)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ ≤ innerRadius K) :
    referenceConnection K omega (nativeTubeParam K x) (nativeTubeConeFrame K nu x 0) = 0 := by
  rw [referenceConnection_nativeTubeFrame K omega nu x hx]
  change NormalCone.thetaForm x.1.2 0 • (-omega • H) = 0
  rw [map_zero, zero_smul]

/-- The reference has no radial coefficient in the genuine normal radial direction. -/
theorem referenceConnection_nativeTubeFrame_radial (K : Representative) (omega nu : ℝ)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ ≤ innerRadius K) :
    referenceConnection K omega (nativeTubeParam K x) (nativeTubeConeFrame K nu x 1) = 0 := by
  rw [referenceConnection_nativeTubeFrame K omega nu x hx]
  change NormalCone.thetaForm x.1.2 (NormalCone.radialUnit x.1.2) • (-omega • H) = 0
  simp [NormalCone.thetaForm_eq x.property.2]

/-- The angular coefficient is literally -nu omega H/r in the positive cone frame. -/
theorem referenceConnection_nativeTubeFrame_angular (K : Representative) (omega nu : ℝ)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ ≤ innerRadius K) :
    referenceConnection K omega (nativeTubeParam K x) (nativeTubeConeFrame K nu x 2) =
      -(nu * omega / ‖x.1.2‖) • H := by
  rw [referenceConnection_nativeTubeFrame K omega nu x hx]
  change NormalCone.thetaForm x.1.2 (NormalCone.coneAngularUnit nu x.1.2) • (-omega • H) = _
  simp [NormalCone.thetaForm_eq x.property.2, NormalCone.coneAngularUnit, NormalCone.angularForm_angularUnit x.property.2,
    smul_smul]
  congr 1
  ring

end KnotHolonomy.Dots.Development.SphereIntegration
