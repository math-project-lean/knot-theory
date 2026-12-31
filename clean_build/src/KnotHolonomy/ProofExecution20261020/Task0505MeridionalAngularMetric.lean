import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementMeridionalBoundary
import KnotHolonomy.Dots.Development.ReferenceConnection.RadialComplement
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeMetric
import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization

/-! Squared length of the actual positively oriented radial-meridian tangent.
The inverse derivative is derived from the literal radial map and tube inverse. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
open scoped Manifold ContDiff InnerProductSpace
open Function Filter Set Topology Manifold
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Unknotting.DiagramEquivalence

namespace KnotHolonomy.ProofExecution20261020.Task0505MeridionalAngularMetric

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact

private theorem circle_coordinates_angular (theta : Circle) :
    mvfderiv (𝓡 1) circleCoordinates theta
        (DiagramReparametrization.angularDirection theta) =
      NormalCone.quarterTurn (circleCoordinates theta) := by
  have hd : HasDerivAt
      (fun t : ℝ => circleCoordinates (DiagramReparametrization.angularCurve theta t))
      (Complex.orthonormalBasisOneI.repr ((theta : ℂ) * Complex.I)) 0 :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) (DiagramReparametrization.angularCurve_coe_hasDerivAt theta)
  have hq : Complex.orthonormalBasisOneI.repr ((theta : ℂ) * Complex.I) =
      NormalCone.quarterTurn (circleCoordinates theta) := by
    change Complex.orthonormalBasisOneI.repr ((theta : ℂ) * Complex.I) =
      WithLp.toLp 2 ![-circleCoordinates theta 1, circleCoordinates theta 0]
    rw [circleCoordinates_eq_re_im]
    rw [show Complex.orthonormalBasisOneI.repr ((theta : ℂ) * Complex.I) =
      WithLp.toLp 2 ![((theta : ℂ) * Complex.I).re, ((theta : ℂ) * Complex.I).im] from
        congrArg (WithLp.toLp 2) (Complex.orthonormalBasisOneI_repr_apply _)]
    simp
  rw [← DiagramReparametrization.deriv_comp_angularCurve circleCoordinates_contMDiff theta]
  exact hd.deriv.trans hq

private theorem radial_source_angular (r : ℝ) (s theta : Circle) :
    mfderiv (𝓡 1) sourceModel
        (fun z : Circle => radialSource r (s, z)) theta
        (DiagramReparametrization.angularDirection theta) =
      (0, NormalCone.quarterTurn (radialSource r (s, theta)).2) := by
  have hc : MDifferentiableAt (𝓡 1) (𝓡 1) (fun _ : Circle => s) theta :=
    mdifferentiableAt_const
  have hconst : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun _ : Circle => r) :=
    contMDiff_const
  have hn : MDifferentiableAt (𝓡 1) 𝓘(ℝ, E2)
      (fun z : Circle => r • circleCoordinates z) theta :=
    ((hconst.smul circleCoordinates_contMDiff :
      ContMDiff (𝓡 1) 𝓘(ℝ, E2) ∞ (fun z : Circle => r • circleCoordinates z)) theta).mdifferentiableAt
        (by simp)
  change mfderiv (𝓡 1) sourceModel
      (fun z : Circle => (s, r • circleCoordinates z)) theta
      (DiagramReparametrization.angularDirection theta) =
    (0, NormalCone.quarterTurn (r • circleCoordinates theta))
  erw [mfderiv_prodMk hc hn]
  change
    (mfderiv (𝓡 1) (𝓡 1) (fun _ : Circle => s) theta
        (DiagramReparametrization.angularDirection theta),
      mfderiv (𝓡 1) 𝓘(ℝ, E2) (fun z : Circle => r • circleCoordinates z) theta
        (DiagramReparametrization.angularDirection theta)) =
      (0, NormalCone.quarterTurn (r • circleCoordinates theta))
  apply Prod.ext
  · simp only [mfderiv_const]
    rfl
  · change mvfderiv (𝓡 1) (fun z : Circle => r • circleCoordinates z) theta
        (DiagramReparametrization.angularDirection theta) =
      NormalCone.quarterTurn (r • circleCoordinates theta)
    have hs := congrArg
      (fun L : TangentSpace (𝓡 1) theta →L[ℝ] E2 =>
        L (DiagramReparametrization.angularDirection theta))
      (mvfderiv_smul (I := 𝓡 1) (x := theta)
        (a := fun _ : Circle => r) mdifferentiableAt_const
        ((circleCoordinates_contMDiff theta).mdifferentiableAt (by simp)))
    have hfun : ((fun _ : Circle => r) • circleCoordinates) =
        (fun z : Circle => r • circleCoordinates z) := by
      funext z
      rfl
    rw [hfun, mvfderiv_const] at hs
    simpa [circle_coordinates_angular, map_smul] using hs

private theorem normal_metric_quarterTurn (nu : ℝ) {z : E2} (hz : z ≠ 0) :
    NormalCone.metric nu z (NormalCone.quarterTurn z) (NormalCone.quarterTurn z) =
      (nu⁻¹ * ‖z‖) ^ 2 := by
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hq : ‖z‖ • NormalCone.angularUnit z = NormalCone.quarterTurn z := by
    unfold NormalCone.angularUnit
    rw [smul_smul]
    have hc : ‖z‖ * ‖z‖⁻¹ = (1 : ℝ) := by field_simp [hn]
    rw [hc, one_smul]
  have hr : NormalCone.radialForm z (NormalCone.quarterTurn z) = 0 := by
    rw [← hq]
    simp only [map_smul, NormalCone.radialForm_angularUnit, smul_zero]
  have ha : NormalCone.angularForm z (NormalCone.quarterTurn z) = ‖z‖ := by
    rw [← hq]
    simp only [map_smul, NormalCone.angularForm_angularUnit hz, smul_eq_mul, mul_one]
  simp only [NormalCone.metric, hr, NormalCone.coneAngularForm_apply, ha,
    zero_mul, zero_add, pow_two]

private theorem source_tensor_quarterTurn (K : Representative) (nu : ℝ) (x : Source)
    (hx : x.2 ≠ 0) :
    tubeProductConeTensor K nu x
        (0, NormalCone.quarterTurn x.2) (0, NormalCone.quarterTurn x.2) =
      (nu⁻¹ * ‖x.2‖) ^ 2 := by
  rw [tubeProductConeTensor_apply]
  simpa only [map_zero, mul_zero, zero_add] using normal_metric_quarterTurn nu hx

/-- The actual positive angular tangent uses radians and has squared length r²/nu². -/
theorem radial_meridian_angular_metric
    (K : Representative) (nu r : ℝ) (hr : 0 < r)
    (hrR : r < tubeRadius K) (s theta : Circle) :
    let Phi : Circle → Complement K := radialMeridianCircleMap K r hr hrR s
    let p : Complement K := Phi theta
    let u : TangentSpace (𝓡 3) p :=
      mfderiv (𝓡 1) (𝓡 3) Phi theta
        (DiagramReparametrization.angularDirection theta)
    (mfderiv (𝓡 3) sourceModel (tubeInverse K) p) u =
        (0, NormalCone.quarterTurn (tubeInverse K p).2) ∧
      nativeTubeConeInner K nu p u u = (nu⁻¹ * r) ^ 2 ∧
      (r ≤ innerRadius K → patchedConeInner K nu p u u = (nu⁻¹ * r) ^ 2) := by
  let Phi : Circle → Complement K := radialMeridianCircleMap K r hr hrR s
  let p : Complement K := Phi theta
  let u : TangentSpace (𝓡 3) p :=
    mfderiv (𝓡 1) (𝓡 3) Phi theta (DiagramReparametrization.angularDirection theta)
  change (mfderiv (𝓡 3) sourceModel (tubeInverse K) p) u =
      (0, NormalCone.quarterTurn (tubeInverse K p).2) ∧
    nativeTubeConeInner K nu p u u = (nu⁻¹ * r) ^ 2 ∧
    (r ≤ innerRadius K → patchedConeInner K nu p u u = (nu⁻¹ * r) ^ 2)
  have hp : p ∈ puncturedTube K :=
    radialTubePoint_mem_puncturedTube K r hr hrR (s, theta)
  have hi : tubeInverse K p = radialSource r (s, theta) :=
    tubeInverse_radialTubePoint K r hr hrR (s, theta)
  have hnorm : ‖(tubeInverse K p).2‖ = r := by
    rw [hi, radialSource_norm, abs_of_pos hr]
  have hPhi : ContMDiff (𝓡 1) (𝓡 3) ∞ Phi :=
    (radialTubePoint_contMDiff K r hr hrR).comp (contMDiff_const.prodMk contMDiff_id)
  have he : tubeInverse K ∘ Phi = (fun z : Circle => radialSource r (s, z)) :=
    funext (fun z => tubeInverse_radialTubePoint K r hr hrR (s, z))
  have hd := mfderiv_comp theta
    ((tubeInverse_contMDiffAt K hp).mdifferentiableAt (by simp))
    ((hPhi theta).mdifferentiableAt (by simp))
  have hv : (mfderiv (𝓡 3) sourceModel (tubeInverse K) p) u =
      (0, NormalCone.quarterTurn (tubeInverse K p).2) := by
    calc
      (mfderiv (𝓡 3) sourceModel (tubeInverse K) p) u =
          ((mfderiv (𝓡 3) sourceModel (tubeInverse K) p).comp
            (mfderiv (𝓡 1) (𝓡 3) Phi theta))
            (DiagramReparametrization.angularDirection theta) := rfl
      _ = mfderiv (𝓡 1) sourceModel (tubeInverse K ∘ Phi) theta
          (DiagramReparametrization.angularDirection theta) := by
        exact congrArg
          (fun L : TangentSpace (𝓡 1) theta →L[ℝ]
              TangentSpace sourceModel (tubeInverse K p) =>
            L (DiagramReparametrization.angularDirection theta)) hd.symm
      _ = (0, NormalCone.quarterTurn (tubeInverse K p).2) := by
        rw [he, radial_source_angular, hi]
  have hnative : nativeTubeConeInner K nu p u u = (nu⁻¹ * r) ^ 2 := by
    unfold nativeTubeConeInner
    rw [hv, source_tensor_quarterTurn K nu (tubeInverse K p)
      (tubeInverse_normal_ne_zero K hp), hnorm]
  refine ⟨hv, hnative, ?_⟩
  intro hinner
  exact (patchedConeInner_near K nu hp (hnorm.le.trans hinner) u u).trans hnative

end KnotHolonomy.ProofExecution20261020.Task0505MeridionalAngularMetric
