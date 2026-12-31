import KnotHolonomy.Dots.Development.ReferenceConnection.SourceForm

/-! The actual radial torus parametrizations in the original tube source and
the exact pullback of Im(z⁻¹ dz) to the sealed meridional torus form. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Function Filter Set Topology Manifold

namespace KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.SmoothTorusDescent

/-- The actual torus at any fixed normal radius, in the existing tube source. -/
def radialSource (r : ℝ) (q : TorusSource) : Source := (q.1, r • circleCoordinates q.2)

theorem radialSource_contMDiff (r : ℝ) : ContMDiff torusModel sourceModel ∞ (radialSource r) := by
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun _ : Circle => r) := contMDiff_const
  have h : ContMDiff (𝓡 1) 𝓘(ℝ, E2) ∞ (fun z : Circle => r • circleCoordinates z) :=
    hc.smul circleCoordinates_contMDiff
  exact contMDiff_fst.prodMk (h.comp contMDiff_snd)

theorem radialSource_norm (r : ℝ) (q : TorusSource) : ‖(radialSource r q).2‖ = |r| := by
  simp only [radialSource, norm_smul, circleCoordinates_norm, mul_one, Real.norm_eq_abs]

/-- These are precisely the complex normal coordinates already used by the actual boundary torus. -/
theorem normalComplex_radialSource (r : ℝ) (q : TorusSource) :
    normalComplex (radialSource r q) = r • (q.2 : ℂ) := by
  simp only [normalComplex, radialSource, map_smul]
  change r • Complex.orthonormalBasisOneI.repr.symm
    (Complex.orthonormalBasisOneI.repr (q.2 : ℂ)) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

/-- Actual normal-coordinate differentiation along the radial torus. -/
theorem normalVelocity_radialSource (r : ℝ) (q : TorusSource)
    (u : TangentSpace torusModel q) :
    mvfderiv sourceModel normalComplex (radialSource r q)
      (mfderiv torusModel sourceModel (radialSource r) q u) =
        r • mvfderiv torusModel meridianCoordinate q u := by
  have hc := mvfderiv_comp_apply q
    ((normalComplex_contMDiff (radialSource r q)).mdifferentiableAt (by simp))
    ((radialSource_contMDiff r q).mdifferentiableAt (by simp)) u
  have he : normalComplex ∘ radialSource r = (fun _ : TorusSource => r) • meridianCoordinate :=
    funext (normalComplex_radialSource r)
  rw [← hc, he, mvfderiv_smul mdifferentiableAt_const
    ((meridianCoordinate_contMDiff q).mdifferentiableAt (by simp))]
  have hz : mvfderiv torusModel (fun _ : TorusSource => r) q = 0 := mvfderiv_const r
  rw [hz]
  simp

/-- The angular form agrees exactly with the sealed meridian form on every nonzero radial torus. -/
theorem sourceAngularForm_radialSource (r : ℝ) (hr : r ≠ 0) (q : TorusSource)
    (u : TangentSpace torusModel q) :
    sourceAngularForm (radialSource r q) (mfderiv torusModel sourceModel (radialSource r) q u) =
      circleAngularRate q.2 (mvfderiv torusModel meridianCoordinate q u) := by
  rw [sourceAngularForm_apply, normalComplex_radialSource, normalVelocity_radialSource,
    circleAngularRate_apply, Circle.coe_inv]
  simp only [Complex.real_smul, mul_inv_rev]
  congr 1
  calc
    _ = (q.2 : ℂ)⁻¹ * ((r : ℂ)⁻¹ * ((r : ℂ) * mvfderiv torusModel meridianCoordinate q u)) :=
      mul_assoc _ _ _
    _ = _ := congrArg (fun z : ℂ => (q.2 : ℂ)⁻¹ * z)
      (inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hr) _)

/-- Inside the cutoff plateau, the actual source form pulls back literally to
`torusConnection omega 0`, preserving the fixed meridian/framed-longitude order. -/
theorem sourceReferenceForm_radialSource (K : Representative) (omega r : ℝ)
    (hr : 0 < r) (hinner : r ≤ innerRadius K) (q : TorusSource)
    (u : TangentSpace torusModel q) :
    sourceReferenceForm K omega (radialSource r q)
      (mfderiv torusModel sourceModel (radialSource r) q u) = torusConnection omega 0 q u := by
  rw [sourceReferenceForm_near K omega _ (by rw [radialSource_norm, abs_of_pos hr]; exact hinner)]
  simp only [ContinuousLinearMap.smulRight_apply]
  rw [sourceAngularForm_radialSource r hr.ne']
  simp only [torusConnection_apply, torusAngularForm, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply, constantConnection_apply, zero_mul, add_zero]
  rw [smul_smul]
  congr 1
  ring

end KnotHolonomy.Dots.Development.ReferenceConnection
