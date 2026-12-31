import KnotHolonomy.ProofExecution20261020.Task0505MeridionalL2PeriodZero

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace ENNReal
open Set Topology Filter Manifold Bundle MeasureTheory
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Handoff20261011.BirthOriginalCompactPhysicalCore
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.ProofExecution20261020
open private actualEnergy polarAngularEnergy longitudinalRadialEnergy
  exists_finite_longitude polarAngularEnergy_eq_ofReal_integral radial_energy_contradiction
  actualEnergy_nonneg actualEnergy_continuous compact_angular_energy_integrable
  positiveLoop_integral_eq_haar probability_integral_sq_le parameterMeasure_isProbability from
  KnotHolonomy.ProofExecution20261020.Task0505MeridionalL2PeriodZero
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalMeridianMatrixIntegralIsControlledByItsAngularEnergy

open private positive_circle_velocity from
  KnotHolonomy.ProofExecution20261020.Task0505MeridionalRadialPeriod

theorem the_matrix_l1_norm_on_the_actual_positive_meridian_is_controlled_by_its_scaled_cone_energy :
  ∀ (K : Representative) (nu : ℝ) (z₀ : Circle)
    (B : ComplementOriginalSmoothOneForms K), 0 < nu →
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Circle) (r : ℝ) (hr : 0 < r) (hle : r ≤ collarBaseRadius K),
        let Φ := radialMeridianCircleMap K r hr (hle.trans_lt (collarBaseRadius_lt_tube K)) s
        let v := fun t : unitInterval => (2 * Real.pi) •
          mfderiv (𝓡 1) (𝓡 3) Φ (positiveLoop t)
            (DiagramReparametrization.angularDirection (positiveLoop t))
        let f := fun t : unitInterval => ‖(B (Φ (positiveLoop t)) (v t) : Matrix2)‖
        Continuous f ∧ (∫ t, f t ∂(Measure.comap ((↑) : unitInterval → ℝ) (volume : Measure ℝ))) ^ 2 ≤ C * (r ^ 2 * (∫ z : TubeAngle, ‖fieldCoordinates K nu z₀
         (smoothNativeField K (originalPhysicalExtended K B))
         (radialMeridianCircleMap K r hr (hle.trans_lt (collarBaseRadius_lt_tube K)) s
           (AddCircle.homeomorphCircle' z))‖ ^ 2 ∂AddCircle.haarAddCircle)) := by
  intro K nu z₀ B hnu
  let L : HilbertSU2 →L[ℝ] Matrix2 := SU2HilbertTrace.toMatrix
  let C := (2 * Real.pi)^2 * (‖L‖ + 1)^2 * 3 * (nu⁻¹)^2
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro s r hr hle Φ v f
  let μ := Measure.comap ((↑) : unitInterval → ℝ) (volume : Measure ℝ)
  let _ : IsProbabilityMeasure μ := parameterMeasure_isProbability
  let Γ := fun t : ℝ => Φ (Circle.exp (2 * Real.pi * t))
  have hΓ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ Γ :=
    Φ.contMDiff.comp (contMDiff_circleExp.comp
      ((contMDiff_const.mul contMDiff_id) :
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => 2 * Real.pi * t)))
  have hvel : Continuous (fun t : unitInterval =>
      (⟨Φ (positiveLoop t), v t⟩ : TangentBundle (𝓡 3) (Complement K))) := by
    let X := fun t : unitInterval =>
      (⟨(t : ℝ),(NormedSpace.fromTangentSpace (𝕜 := ℝ) (t : ℝ)).symm 1⟩ :
        TangentBundle 𝓘(ℝ,ℝ) ℝ)
    have hX : Continuous X := by
      have hp : Continuous (fun t : unitInterval => ((t : ℝ),(1 : ℝ))) :=
        continuous_subtype_val.prodMk continuous_const
      exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,ℝ)).symm.continuous.comp
        (show Continuous (fun t : unitInterval => (⟨t,1⟩ : ModelProd ℝ ℝ)) from hp)
    have he : (fun t : unitInterval =>
        (⟨Φ (positiveLoop t), v t⟩ : TangentBundle (𝓡 3) (Complement K))) =
        tangentMap 𝓘(ℝ,ℝ) (𝓡 3) Γ ∘ X := by
      funext t
      have hv : mfderiv 𝓘(ℝ,ℝ) (𝓡 3) Γ (t : ℝ)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (t : ℝ)).symm 1) = v t :=
        positive_circle_velocity K Φ (t : ℝ)
      rw [← hv]
      rfl
    rw [he]
    exact (hΓ.continuous_tangentMap (by simp)).comp hX
  have heval : ContMDiff (𝓡 3).tangent 𝓘(ℝ, su2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => B z.proj z.2) := by
    intro z
    exact (Bundle.contMDiffAt_totalSpace.mp (nativeSmoothOneForm_evaluation_contMDiff B z)).2
  have hf : Continuous f := (heval.continuous.comp hvel).norm
  refine ⟨hf,?_⟩
  let e := fun t : unitInterval => actualEnergy K nu z₀ B (Φ (positiveLoop t))
  have hbound (t : unitInterval) : f t ^ 2 ≤ C * r ^ 2 * e t := by
    let x := Φ (positiveLoop t)
    let u := mfderiv (𝓡 1) (𝓡 3) Φ (positiveLoop t)
      (DiagramReparametrization.angularDirection (positiveLoop t))
    let w := (originalPhysicalExtended K B).2 x u
    have hw : toActual w = B x u := (originalPhysicalExtended_apply K B x u).2
    have hnorm : ‖B x u‖ ≤ ‖L‖ * ‖w‖ := by
      rw [← hw]
      exact L.le_opNorm w
    have hsq : ‖B x u‖^2 ≤ ‖L‖^2 * ‖w‖^2 := by
      rw [← mul_pow]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hnorm
    have hm : patchedConeInner K nu x u u = (nu⁻¹ * r) ^ 2 :=
      (Task0505MeridionalAngularMetric.radial_meridian_angular_metric K nu r hr
        (hle.trans_lt (collarBaseRadius_lt_tube K)) s (positiveLoop t)).2.2
        (hle.trans (collarBaseRadius_lt_inner K).le)
    have hd : ‖w‖^2 ≤ 3 * e t * (nu⁻¹ * r)^2 := by
      rw [← hm]
      exact Task0505MeridionalDualEnergy.native_field_one_form_eval_norm_sq_le
        K hnu.ne' z₀ (smoothNativeField K (originalPhysicalExtended K B)) x u
    have hpad : ‖L‖^2 ≤ (‖L‖ + 1)^2 := by nlinarith [norm_nonneg L]
    have hh : ‖B x u‖^2 ≤ (‖L‖ + 1)^2 * (3 * e t * (nu⁻¹ * r)^2) :=
      hsq.trans (mul_le_mul hpad hd (sq_nonneg _) (sq_nonneg _))
    have heq : f t = (2 * Real.pi) * ‖B x u‖ := by
      change ‖B x ((2 * Real.pi) • u)‖ = _
      rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    rw [heq,mul_pow]
    exact (mul_le_mul_of_nonneg_left hh (sq_nonneg (2 * Real.pi))).trans_eq (by unfold C; ring)
  have hi : Integrable f μ := by
    simpa only [IntegrableOn, Measure.restrict_univ] using
      hf.continuousOn.integrableOn_compact isCompact_univ
  have hi2 : Integrable (fun t => f t ^ 2) μ := by
    simpa only [IntegrableOn, Measure.restrict_univ, Pi.pow_def] using
      (hf.pow 2).continuousOn.integrableOn_compact isCompact_univ
  have he : Continuous e := (actualEnergy_continuous K hnu.ne' z₀ B).comp
    (Φ.contMDiff.continuous.comp positiveLoop.continuous)
  have hei : Integrable e μ := by
    simpa only [IntegrableOn, Measure.restrict_univ] using
      he.continuousOn.integrableOn_compact isCompact_univ
  have hhaar : (∫ t, e t ∂μ) =
      ∫ z : TubeAngle, actualEnergy K nu z₀ B (Φ (AddCircle.homeomorphCircle' z))
        ∂AddCircle.haarAddCircle :=
    positiveLoop_integral_eq_haar (fun θ => actualEnergy K nu z₀ B (Φ θ))
  calc
    (∫ t, f t ∂μ)^2 ≤ ∫ t, f t ^ 2 ∂μ := probability_integral_sq_le μ f hi hi2
    _ ≤ ∫ t, C * r ^ 2 * e t ∂μ :=
      integral_mono_ae hi2 (hei.const_mul (C * r^2)) (Eventually.of_forall hbound)
    _ = C * (r ^ 2 * ∫ z : TubeAngle, actualEnergy K nu z₀ B
        (Φ (AddCircle.homeomorphCircle' z)) ∂AddCircle.haarAddCircle) := by
      rw [integral_const_mul,hhaar,mul_assoc]

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalMeridianMatrixIntegralIsControlledByItsAngularEnergy
