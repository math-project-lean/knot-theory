import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeSourcePullback
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeFrameRegularity
import KnotHolonomy.Dots.Development.SphereIntegration.TubePolarJacobian
import KnotHolonomy.Dots.Development.SphereIntegration.TubeRadialCarrier

/-!
The positive angular curve is the literal map into the original complement.
Its ambient derivative reuses the original tubePolar_angular_hasDerivAt, and
its intrinsic derivative is read through the genuine inverse-tube derivative
equivalence. Thus r/nu is proved for the actual tangent, not used to define a
replacement period. No boundary field or curve trace assumption occurs here.
SOURCE_ONLY until matching native and recursive-axiom validation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Manifold ContDiff InnerProductSpace unitInterval

namespace KnotHolonomy.ContractRevision20261031.NativeActualMeridianCurve
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotNormalTwoFrame KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis ReferenceConnection

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def nativeActualMeridianSource (K : Representative) (s : TubeAngle)
    (r : TubeRadial K) (t : ℝ) : nativeTubeSourceOpen K :=
  ⟨(AddCircle.homeomorphCircle' s,(r : ℝ) • circleCoordinates (Circle.exp t)),by
    have hn : ‖(r : ℝ) • circleCoordinates (Circle.exp t)‖ = (r : ℝ) := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos r.property.1,circleCoordinates_norm,mul_one]
    constructor
    · change ‖(r : ℝ) • circleCoordinates (Circle.exp t)‖ < tubeRadius K
      rw [hn]
      exact r.property.2
    · change (r : ℝ) • circleCoordinates (Circle.exp t) ≠ 0
      intro hz
      have he : (r : ℝ) = 0 := hn.symm.trans (by rw [hz,norm_zero])
      exact r.property.1.ne' he⟩

/-- The same positive radius, longitude, and positive original Circle.exp. -/
def nativeActualMeridianCurve (K : Representative) (s : TubeAngle)
    (r : TubeRadial K) (t : ℝ) : Complement K :=
  nativeTubeParam K (nativeActualMeridianSource K s r t)

theorem nativeActualMeridianCurve_eq_polarPoint (K : Representative)
    (s : TubeAngle) (r : TubeRadial K) (t : ℝ) :
    nativeActualMeridianCurve K s r t = tubePolarPoint K s r (t : TubeAngle) := by
  apply Subtype.ext
  change tubeMap K (AddCircle.homeomorphCircle' s,
      (r : ℝ) • circleCoordinates (Circle.exp t)) = _
  rw [tubePolarPoint_coe,AddCircle.homeomorphCircle'_apply_mk]

theorem nativeActualMeridianCurve_contMDiff (K : Representative)
    (s : TubeAngle) (r : TubeRadial K) :
    ContMDiff 𝓘(ℝ,ℝ) (𝓡 3) ∞ (nativeActualMeridianCurve K s r) := by
  have hsource : ContMDiff 𝓘(ℝ,ℝ) sourceModel ∞ (nativeActualMeridianSource K s r) := by
    apply (ContMDiff.subtypeVal_comp_iff (nativeTubeSourceOpen K) _).mp
    have hscaled : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,KnotHolonomy.Family.KnotNormalTwoFrame.E2) ∞
        (fun z : ℝ => (r : ℝ) • circleCoordinates (Circle.exp z)) := by
      have hconstant : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞
          (fun _ : ℝ => (r : ℝ)) := contMDiff_const
      have hcircle : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,KnotHolonomy.Family.KnotNormalTwoFrame.E2) ∞
          (fun z : ℝ => circleCoordinates (Circle.exp z)) :=
        circleCoordinates_contMDiff.comp contMDiff_circleExp
      simpa only [Pi.smul_def'] using
        hconstant.smul hcircle
    exact contMDiff_const.prodMk hscaled
  exact (nativeTubeParam_contMDiff K).comp hsource

/-- The original already verified ambient derivative, on this same curve. -/
theorem nativeActualMeridianCurve_ambient_hasDerivAt (K : Representative)
    (s : TubeAngle) (r : TubeRadial K) (t : ℝ) :
    HasDerivAt (fun x => complementAmbientMap K (nativeActualMeridianCurve K s r x))
      (tubeFiberDerivative K (AddCircle.homeomorphCircle' s)
        ((r : ℝ) • circleCoordinates (Circle.exp t)) ((r : ℝ) • sourceAngularVelocity t)) t := by
  exact tubePolar_angular_hasDerivAt K (AddCircle.homeomorphCircle' s) (r : ℝ) t

/-- The actual manifold tangent equals r/nu times the original cone angular
field. The inverse derivative is a proved equivalence on the actual tube. -/
theorem nativeActualMeridianCurve_mfderiv (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (s : TubeAngle) (r : TubeRadial K) (t : ℝ) :
    mfderiv 𝓘(ℝ,ℝ) (𝓡 3) (nativeActualMeridianCurve K s r) t 1 =
      ((r : ℝ) / nu) •
        nativeTubeConeVectorField K nu 2 (nativeActualMeridianCurve K s r t) := by
  let x := nativeActualMeridianSource K s r t
  have hp : nativeActualMeridianCurve K s r t ∈ puncturedTube K :=
    nativeTubeParam_mem_puncturedTube K x
  have hcurve := (nativeActualMeridianCurve_contMDiff K s r).mdifferentiable (by simp) t
  have hi := (tubeInverse_contMDiffAt K hp).mdifferentiableAt (by simp)
  have he : tubeInverse K ∘ nativeActualMeridianCurve K s r =
      (fun z : ℝ => (AddCircle.homeomorphCircle' s,
        (r : ℝ) • circleCoordinates (Circle.exp z))) := by
    funext z
    exact tubeInverse_nativeTubeParam K (nativeActualMeridianSource K s r z)
  have hc := mfderiv_comp t hi hcurve
  rw [he] at hc
  have hca := congrArg (fun L => L (1 : ℝ)) hc
  have hd : HasDerivAt (fun z : ℝ => (r : ℝ) • circleCoordinates (Circle.exp z))
      ((r : ℝ) • sourceAngularVelocity t) t :=
    (circlePoint_exp_hasDerivAt t).const_smul (r : ℝ)
  have hs : mfderiv 𝓘(ℝ,ℝ) sourceModel
      (fun z : ℝ => (AddCircle.homeomorphCircle' s,
        (r : ℝ) • circleCoordinates (Circle.exp z))) t 1 =
      (0,(r : ℝ) • sourceAngularVelocity t) := by
    rw [mfderiv_prodMk mdifferentiableAt_const hd.differentiableAt.mdifferentiableAt,
      mfderiv_const,mfderiv_eq_fderiv,hd.hasFDerivAt.fderiv]
    change ((0 : EuclideanSpace ℝ (Fin 1)),
      (1 : ℝ) • ((r : ℝ) • sourceAngularVelocity t)) = _
    simp only [one_smul]
  have hframe : mfderiv (𝓡 3) sourceModel (tubeInverse K)
      (nativeActualMeridianCurve K s r t)
      (nativeTubeConeVectorField K nu 2 (nativeActualMeridianCurve K s r t)) =
      tubeConeSourceFrame K nu (x : Source) 2 := by
    have h := nativeTubeConeFrame_inverse K nu x 2
    rw [← nativeTubeConeVectorField_param K nu x 2] at h
    exact h
  have hnormal : ((r : ℝ) / nu) •
      NormalCone.coneAngularUnit nu ((r : ℝ) • circleCoordinates (Circle.exp t)) =
      (r : ℝ) • sourceAngularVelocity t := by
    change ((r : ℝ) / nu) • (nu • NormalCone.angularUnit (NormalCone.polarPoint ((r : ℝ),t))) = _
    rw [NormalCone.angularUnit_polarPoint r.property.1,NormalCone.quarterTurn_circle,
      smul_smul,div_mul_cancel₀ _ hnu]
  apply (nativeTubeInverseDerivativeEquiv K hp).injective
  change mfderiv (𝓡 3) sourceModel (tubeInverse K) (nativeActualMeridianCurve K s r t)
      (mfderiv 𝓘(ℝ,ℝ) (𝓡 3) (nativeActualMeridianCurve K s r) t 1) =
    mfderiv (𝓡 3) sourceModel (tubeInverse K) (nativeActualMeridianCurve K s r t)
      (((r : ℝ) / nu) • nativeTubeConeVectorField K nu 2 (nativeActualMeridianCurve K s r t))
  rw [map_smul,hframe]
  calc
    _ = (0,(r : ℝ) • sourceAngularVelocity t) := hca.symm.trans hs
    _ = ((r : ℝ) / nu) • tubeConeSourceFrame K nu (x : Source) 2 := by
      apply Prod.ext
      · change (0 : EuclideanSpace ℝ (Fin 1)) = ((r : ℝ) / nu) • 0
        rw [smul_zero]
      · exact hnormal.symm

theorem nativeActualMeridianCurve_closed (K : Representative)
    (s : TubeAngle) (r : TubeRadial K) :
    nativeActualMeridianCurve K s r (2 * Real.pi) = nativeActualMeridianCurve K s r 0 := by
  apply Subtype.ext
  change tubeMap K (AddCircle.homeomorphCircle' s,
      (r : ℝ) • circleCoordinates (Circle.exp (2 * Real.pi))) =
    tubeMap K (AddCircle.homeomorphCircle' s,(r : ℝ) • circleCoordinates (Circle.exp 0))
  simp

/-- The actual based positive meridian path, without a presentation model. -/
def nativeActualMeridianLoop (K : Representative) (s : TubeAngle) (r : TubeRadial K) :
    Path (nativeActualMeridianCurve K s r 0) (nativeActualMeridianCurve K s r 0) where
  toFun t := nativeActualMeridianCurve K s r (2 * Real.pi * (t : ℝ))
  continuous_toFun := (nativeActualMeridianCurve_contMDiff K s r).continuous.comp
    (continuous_const.mul continuous_subtype_val)
  source' := by simp
  target' := by simpa using nativeActualMeridianCurve_closed K s r

#print axioms nativeActualMeridianCurve_eq_polarPoint
#print axioms nativeActualMeridianCurve_contMDiff
#print axioms nativeActualMeridianCurve_ambient_hasDerivAt
#print axioms nativeActualMeridianCurve_mfderiv
#print axioms nativeActualMeridianCurve_closed

end KnotHolonomy.ContractRevision20261031.NativeActualMeridianCurve
end
