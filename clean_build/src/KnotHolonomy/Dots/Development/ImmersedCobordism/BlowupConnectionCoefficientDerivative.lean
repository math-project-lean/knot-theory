import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupBaseConnectionExterior

/-! # Differentiating the actual modified unit-frame coefficient -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1200000
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

theorem blowupChartConnectionForm_north_smooth (b : ℝ) (hb : 0 < b) :
    ContDiff ℝ ∞ (blowupChartConnectionForm b northBlowupFrom) :=
  blowupBaseConnectionCovector_smooth.sub (blowupLineCorrectionChart_north_smooth b hb)

theorem blowupChartConnectionForm_south_smooth (b : ℝ) (hb : 0 < b) :
    ContDiff ℝ ∞ (blowupChartConnectionForm b southBlowupFrom) :=
  blowupBaseConnectionCovector_smooth.sub (blowupLineCorrectionChart_south_smooth b hb)

theorem blowupChartConnectionForm_eval (b : ℝ) (φ : (ℂ × ℂ) → LocalBlowup) (v h : ℂ × ℂ) :
    blowupChartConnectionForm b φ v h = tautologicalLocalConnectionForm v.1 h.1 -
      2 * Real.pi * (localBlowupCutoff b (φ v) + 1) * localBlowupAngularChart φ v h := rfl

theorem blowupChartConnectionForm_evaluation_fderiv (b : ℝ)
    (φ : (ℂ × ℂ) → LocalBlowup) (v h k : ℂ × ℂ)
    (hφ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ φ)
    (hη : ContDiffAt ℝ ∞ (localBlowupAngularChart φ) v) :
    fderiv ℝ (fun w => blowupChartConnectionForm b φ w h) v k =
      tautologicalLocalConnectionDifferential v.1 k.1 h.1 -
        2 * Real.pi * ((localBlowupCutoff b (φ v) + 1) *
          fderiv ℝ (fun w => localBlowupAngularChart φ w h) v k +
          fderiv ℝ (localBlowupCutoff b ∘ φ) v k * localBlowupAngularChart φ v h) := by
  have hc : ContDiff ℝ ∞ (localBlowupCutoff b ∘ φ) :=
    ((localBlowupCutoff_smooth b).comp hφ).contDiff
  have hA := ((tautologicalLocalConnectionForm_hasFDerivAt v.1).comp v
    (hasFDerivAt_fst (𝕜 := ℝ))).clm_apply (hasFDerivAt_const (x := v) h.1)
  have hE : DifferentiableAt ℝ (fun w => localBlowupAngularChart φ w h) v :=
    (hη.differentiableAt (by simp)).clm_apply (differentiableAt_const _)
  have hR := (hc.differentiable (by simp) v).hasFDerivAt.add_const 1
  have hd := hA.sub ((hR.mul hE.hasFDerivAt).const_smul (2 * Real.pi))
  have he : (fun w => blowupChartConnectionForm b φ w h) =
      fun w => tautologicalLocalConnectionForm w.1 h.1 -
        (2 * Real.pi) * (((localBlowupCutoff b ∘ φ) w + 1) * localBlowupAngularChart φ w h) := by
    funext w
    rw [blowupChartConnectionForm_eval]
    simp only [Function.comp_apply]
    ring
  change HasFDerivAt (fun w => tautologicalLocalConnectionForm w.1 h.1 -
    (2 * Real.pi) * (((localBlowupCutoff b ∘ φ) w + 1) * localBlowupAngularChart φ w h)) _ v at hd
  rw [he, hd.fderiv]
  change (tautologicalLocalConnectionForm v.1 0 +
      tautologicalLocalConnectionDifferential v.1 k.1 h.1) -
    (2 * Real.pi) * ((localBlowupCutoff b (φ v) + 1) *
      fderiv ℝ (fun w => localBlowupAngularChart φ w h) v k +
        localBlowupAngularChart φ v h * fderiv ℝ (localBlowupCutoff b ∘ φ) v k) = _
  rw [map_zero, zero_add]
  ring

theorem blowupAngularChart_evaluation_fderiv_north (v h k : ℂ × ℂ) (hv : v.2 ≠ 0) :
    fderiv ℝ (fun w => localBlowupAngularChart northBlowupFrom w h) v k =
      fderiv ℝ (fun w => blowupAngularCoordinateForm w h) v k := by
  have he : (fun w => localBlowupAngularChart northBlowupFrom w h) =ᶠ[𝓝 v]
      (fun w => blowupAngularCoordinateForm w h) := by
    filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds hv] with w hw
    exact congrArg (fun L => L h) (localBlowupAngularChart_north_eq w hw)
  rw [he.fderiv_eq]

theorem blowupAngularChart_evaluation_fderiv_south (v h k : ℂ × ℂ) (hv : v.2 ≠ 0) :
    fderiv ℝ (fun w => localBlowupAngularChart southBlowupFrom w h) v k =
      fderiv ℝ (fun w => blowupAngularCoordinateForm w h) v k := by
  have he : (fun w => localBlowupAngularChart southBlowupFrom w h) =ᶠ[𝓝 v]
      (fun w => blowupAngularCoordinateForm w h) := by
    filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds hv] with w hw
    exact congrArg (fun L => L h) (localBlowupAngularChart_south_eq w hw)
  rw [he.fderiv_eq]

end KnotHolonomy.Dots.Development.ImmersedCobordism
