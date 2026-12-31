import KnotHolonomy.Dots.Development.SphereIntegration.TubeLongitudeForm
import KnotHolonomy.ProofExecution20261020.Task0505MeridionalL2PeriodZero
import KnotHolonomy.Dots.Development.HolonomyPerturbation.CurveHolonomy
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementMeridianConvention
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeCollarAdmission
import KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
import KnotHolonomy.FullContracts20261013.FloerConstruction

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane

open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis SingularAnalysis.FixedCone GaugeGeometry ReferenceConnection
open ManifoldConnections SU2HilbertTrace SU2OneForm BoundaryTransport
open scoped _root_.Topology ContDiff Manifold InnerProductSpace Matrix Matrix.Norms.Elementwise
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12500000
set_option maxRecDepth 9000
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization
open NormalCone
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
open SmoothTorusDescent
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

namespace KnotHolonomy.ProofExecution20261113.OriginalLongitudeAverageIsExactlyTheActualOrientedPeriod

theorem the_actual_haar_average_times_the_positive_angular_length_is_the_original_longitude_period :
  ∀ β : CircleForm, BetaSmooth β →
    let c := fun (δ : CircleForm) (s : Circle) => δ s (angularDirection s)
    let σ := fun z : TubeAngle => AddCircle.homeomorphCircle' z
    let z : ℝ → Circle := fun t => Circle.exp (2 * Real.pi * t)
    let P := fun (a : CircleForm) => ∫ t in (0 : ℝ)..1,
      a (z t) (realCurveTangent (𝓡 1) z t)
    Continuous (c β) ∧
    (∀ t, realCurveTangent (𝓡 1) z t = (2 * Real.pi) • angularDirection (z t)) ∧
    (2 * Real.pi) * (∫ s : TubeAngle, c β (σ s) ∂AddCircle.haarAddCircle) = P β := by
  intro β hβ c σ z P
  have hz : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ z :=
    contMDiff_circleExp.comp ((contMDiff_const (c := 2 * Real.pi)).mul contMDiff_id)
  have hpos : 0 < 2 * Real.pi := by positivity
  have speed (t : ℝ) :
      realCurveTangent (𝓡 1) z t = (2 * Real.pi) • angularDirection (z t) := by
    have hr : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := by
      simpa using! (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt
    have hd : HasDerivAt (fun x : ℝ => (z x : ℂ))
        ((z t : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I)) t := by
      simpa only [z, Circle.coe_exp, Complex.ofReal_mul, mul_one] using
        ((hr.const_mul ((2 * Real.pi : ℝ) : ℂ)).mul_const Complex.I).cexp
    let _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact
    let f : Circle → ℂ := fun x => (x : ℂ)
    have hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ f := contMDiff_coe_sphere
    have hder : deriv (f ∘ z) t =
        mvfderiv (𝓡 1) f (z t) (realCurveTangent (𝓡 1) z t) := by
      have h := mvfderiv_comp_apply t (hf.mdifferentiable (by simp) (z t))
        (hz.mdifferentiable (by simp) t)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1)
      simpa only [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
        fderiv_apply_one_eq_deriv, realCurveTangent] using h
    have hrate : tubeLongitudeForm (z t) (realCurveTangent (𝓡 1) z t) = 2 * Real.pi := by
      change circleAngularRate (z t) (mvfderiv (𝓡 1) f (z t) (realCurveTangent (𝓡 1) z t)) = _
      rw [hder.symm.trans hd.deriv, circleAngularRate_apply, ← mul_assoc, ← Circle.coe_mul,
        inv_mul_cancel, Circle.coe_one, one_mul]
      simp
    have he := tubeLongitudeForm_expansion (z t) (realCurveTangent (𝓡 1) z t)
    rw [hrate] at he
    exact he.symm
  have hcoeff (t : ℝ) :
      β (z t) (realCurveTangent (𝓡 1) z t) = (2 * Real.pi) * c β (z t) := by
    rw [speed, map_smul, smul_eq_mul]
  have hc : Continuous (c β) := by
    have hu : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
        (fun t : ℝ => (⟨t, (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1⟩ :
          TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
      contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
    have ht := (hz.contMDiff_tangentMap (m := ∞) (by simp)).comp hu
    unfold BetaSmooth at hβ
    have hv : Continuous (fun t : ℝ => β (z t) (realCurveTangent (𝓡 1) z t)) :=
      (hβ.comp ht).continuous
    have hz' : Continuous (fun t : ℝ => c β (z t)) := by
      apply (hv.div_const (2 * Real.pi)).congr
      intro t
      rw [hcoeff, mul_div_cancel_left₀ _ hpos.ne']
    have hsurj : Surjective Circle.exp := fun s => ⟨_, Circle.exp_arg s⟩
    apply (Circle.isCoveringMap_exp.isQuotientMap hsurj).continuous_iff.mpr
    apply (hz'.comp (continuous_id.div_const (2 * Real.pi))).congr
    intro t
    change c β (Circle.exp (2 * Real.pi * (t / (2 * Real.pi)))) = c β (Circle.exp t)
    rw [mul_div_cancel₀ _ hpos.ne']
  refine ⟨hc, speed, ?_⟩
  let G : TubeAngle → ℝ := fun s => c β (σ s)
  let F : ℝ → ℝ := fun x => G (x : TubeAngle)
  have hscale : (∫ x in (0 : ℝ)..1, F ((2 * Real.pi) * x)) =
      (2 * Real.pi)⁻¹ • ∫ x in (0 : ℝ)..(2 * Real.pi), F x := by
    simpa only [mul_zero, mul_one] using
      (intervalIntegral.integral_comp_mul_left
        (f := F) (a := (0 : ℝ)) (b := 1) (c := 2 * Real.pi) hpos.ne')
  have hpre : (∫ x in (0 : ℝ)..(2 * Real.pi), F x) = ∫ s : TubeAngle, G s := by
    simpa only [F, zero_add] using (AddCircle.intervalIntegral_preimage (2 * Real.pi) 0 G)
  have havg : (∫ s : TubeAngle, G s ∂AddCircle.haarAddCircle) =
      ∫ x in (0 : ℝ)..1, c β (z x) := by
    rw [AddCircle.integral_haarAddCircle (T := 2 * Real.pi) (f := G), ← hpre, ← hscale]
    rfl
  change (2 * Real.pi) * (∫ s : TubeAngle, G s ∂AddCircle.haarAddCircle) = _
  rw [havg, ← intervalIntegral.integral_const_mul]
  exact congrArg (fun f : ℝ → ℝ => ∫ t in (0 : ℝ)..1, f t) (funext fun t => (hcoeff t).symm)

end KnotHolonomy.ProofExecution20261113.OriginalLongitudeAverageIsExactlyTheActualOrientedPeriod
