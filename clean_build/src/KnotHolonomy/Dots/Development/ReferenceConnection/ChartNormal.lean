import KnotHolonomy.Dots.Development.ReferenceConnection.GlobalForm
import KnotHolonomy.Dots.Development.ReferenceConnection.LogarithmicExactness
import KnotHolonomy.Dots.Development.ManifoldConnections.CurvatureTensor

/-! The literal inverse-tube complex normal coordinate in an actual complement
chart, and its explicit ordinary derivative/tangent-map bridge. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Function Filter Set Topology Manifold

namespace KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections

/-- The actual normal coordinate after the actual inverse chart and tube inverse. -/
def chartNormal (K : Representative) (a : Complement K) (x : ComplementCoordinates) : ℂ :=
  normalComplex (tubeInverse K ((extChartAt (𝓡 3) a).symm x))

/-- This coordinate is smooth exactly on the genuine chart/tube overlap. -/
theorem chartNormal_contDiffAt (K : Representative) (a : Complement K)
    {x : ComplementCoordinates} (hx : x ∈ (extChartAt (𝓡 3) a).target)
    (hp : (extChartAt (𝓡 3) a).symm x ∈ puncturedTube K) :
    ContDiffAt ℝ ∞ (chartNormal K a) x := by
  have ht := (tubeInverse_contMDiffAt K hp).comp x
    (complementChartInverse_contMDiffAt K a hx)
  have hn := normalComplex_contMDiff.contMDiffAt.comp x ht
  exact contMDiffAt_iff_contDiffAt.mp hn

/-- The complex derivative is the literal successive actual manifold tangent maps,
with the source model tangent conversion kept explicit. -/
theorem chartNormal_fderiv (K : Representative) (a : Complement K)
    {x : ComplementCoordinates} (hx : x ∈ (extChartAt (𝓡 3) a).target)
    (hp : (extChartAt (𝓡 3) a).symm x ∈ puncturedTube K) (u : ComplementCoordinates) :
    fderiv ℝ (chartNormal K a) x u =
      mvfderiv sourceModel normalComplex (tubeInverse K ((extChartAt (𝓡 3) a).symm x))
        (mfderiv (𝓡 3) sourceModel (tubeInverse K) ((extChartAt (𝓡 3) a).symm x)
          (mfderiv 𝓘(ℝ, ComplementCoordinates) (𝓡 3) (extChartAt (𝓡 3) a).symm x
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u))) := by
  have hi := (complementChartInverse_contMDiffAt K a hx).mdifferentiableAt (by simp)
  have ht := (tubeInverse_contMDiffAt K hp).mdifferentiableAt (by simp)
  have hc := ht.comp x hi
  have h := mvfderiv_comp x (normalComplex_contMDiff.mdifferentiable (by simp) _) hc
  rw [mfderiv_comp x ht hi] at h
  change mvfderiv 𝓘(ℝ, ComplementCoordinates) (chartNormal K a) x = _ at h
  rw [mvfderiv_eq_fderiv] at h
  have he := congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)) h
  simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] using he

/-- The actual near-tube chart coefficients are literally Im(z⁻¹ Dz) times −omega H. -/
theorem referenceChart_angular (K : Representative) (omega : ℝ) (a : Complement K)
    {x : ComplementCoordinates} (hx : x ∈ (extChartAt (𝓡 3) a).target)
    (hp : (extChartAt (𝓡 3) a).symm x ∈ puncturedTube K)
    (hr : ‖(tubeInverse K ((extChartAt (𝓡 3) a).symm x)).2‖ ≤ innerRadius K)
    (u : ComplementCoordinates) :
    complementChartForm K (referenceConnection K omega) a x u =
      ((chartNormal K a x)⁻¹ * fderiv ℝ (chartNormal K a) x u).im • (-omega • H) := by
  change referenceConnection K omega ((extChartAt (𝓡 3) a).symm x)
    (mfderiv 𝓘(ℝ, ComplementCoordinates) (𝓡 3) (extChartAt (𝓡 3) a).symm x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)) = _
  rw [referenceConnection_near K omega hp hr, sourceAngularForm_apply,
    chartNormal_fderiv K a hx hp u]
  rfl

end KnotHolonomy.Dots.Development.ReferenceConnection
