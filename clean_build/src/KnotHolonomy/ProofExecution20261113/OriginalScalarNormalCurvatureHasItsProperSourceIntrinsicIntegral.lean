import KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes
import KnotHolonomy.ProofExecution20261113.OriginalScalarNormalCurvatureHasItsSmoothOperatorReadoutOnTheCompletedDisk
import KnotHolonomy.ProofExecution20261113.OriginalCompletedDiskCurvatureVanishesOnItsNativePositiveEnds
import KnotHolonomy.ProofExecution20261113.OriginalCompletedDiskHasItsChartIndependentScalarNormalCurvature

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold MeasureTheory
open scoped _root_.Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes
open KnotHolonomy.ProofExecution20261113.OriginalCompletedDiskHasItsChartIndependentScalarNormalCurvature
open KnotHolonomy.ProofExecution20261113.OriginalScalarNormalCurvatureHasItsSmoothOperatorReadoutOnTheCompletedDisk
open KnotHolonomy.ProofExecution20261113.OriginalCompletedDiskCurvatureVanishesOnItsNativePositiveEnds

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarNormalCurvatureHasItsProperSourceIntrinsicIntegral

local notation "E₂" => Model 2
local notation "χ" => CompletionOrientedNormalFrame.surfaceChart
local notation "A" => CompletionScalarNormalReadout.chartConnection
local notation "G₀" => CompletionGeometryAssembly.geometryData

private def alternatingOfBilinear {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V →L[ℝ] V →L[ℝ] ℝ) : V [⋀^Fin 2]→L[ℝ] ℝ :=
  (1 / 2 : ℝ) • ContinuousAlternatingMap.alternatizeUncurryFin
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp L)

private theorem alternatingOfBilinear_apply {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V →L[ℝ] V →L[ℝ] ℝ) (hL : ∀ u, L u u = 0) (v : Fin 2 → V) :
    alternatingOfBilinear L v = L (v 0) (v 1) := by
  have h := hL (v 0 + v 1)
  simp only [map_add, add_apply, hL, zero_add, add_zero] at h
  have hdiff : alternatingOfBilinear L v =
      (1 / 2 : ℝ) * (L (v 0) (v 1) - L (v 1) (v 0)) := by
    simp only [alternatingOfBilinear, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, pow_zero, pow_one,
      one_smul, neg_smul, zero_add, add_zero, sub_eq_add_neg]
    rfl
  rw [hdiff]
  linarith only [h]

private def physicalCoreFrame {K : Representative} (d : ImmersedDisk K)
    (p : PuncturedSource d) (i : Fin 2) : TangentSpace (𝓡∂ 2) p :=
  (properSourceInclusionEquiv d p).symm (basis2 i)

section Native
variable {K : Representative} (d : ImmersedDisk K)
local instance : ChartedSpace (Model 4) (Completion.Ambient d) := (G₀ d).ambientCharts
local instance : IsManifold (𝓡 4) ∞ (Completion.Ambient d) := (G₀ d).ambientManifold
local instance : ChartedSpace E₂ (Completion.Surface d) := (G₀ d).surfaceCharts
local instance : IsManifold (𝓡 2) ∞ (Completion.Surface d) := (G₀ d).surfaceManifold

local notation "Fiber" => TangentSpace (𝓡 2)
local notation "Core" => PuncturedSource d
local notation "Σ" => Completion.Surface d

private def chartLift (a : Σ) (y : E₂) : E₂ →L[ℝ] Fiber (χ d a y) :=
  (mfderiv 𝓘(ℝ,E₂) (𝓡 2) (χ d a) y).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap

private def chartOperator (Ω : ∀ p : Σ, Fiber p →L[ℝ] Fiber p →L[ℝ] ℝ) (a : Σ) (y : E₂) : E₂ →L[ℝ] E₂ →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ (chartLift d a y)).comp
    ((Ω (χ d a y)).comp (chartLift d a y))

private theorem chart_inverse_signed_value (a s : Σ) (hs : s ∈ (χ d a).target)
    (v : Fiber s) :
    chartLift d a ((χ d a).symm s) (mvfderiv (𝓡 2) (χ d a).symm s v) = v := by
  let e := χ d a
  have h := CompletionOrientedNormalFrame.surfaceChart_spec d a
  have hD : e.MDifferentiable 𝓘(ℝ,E₂) (𝓡 2) :=
    ⟨h.2.2.1.mdifferentiableOn (by simp), h.2.2.2.mdifferentiableOn (by simp)⟩
  have hC := congrArg (fun L : Fiber s →L[ℝ] Fiber s => L v) (hD.comp_symm_deriv hs)
  let y := e.symm s
  let N := NormedSpace.fromTangentSpace (𝕜 := ℝ) y
  let J := mfderiv (𝓡 2) 𝓘(ℝ,E₂) e.symm s
  let L := mfderiv 𝓘(ℝ,E₂) (𝓡 2) e y
  change @Eq E₂ (L (J v)) v at hC
  change @Eq E₂ (L (N.symm (N (J v)))) v
  rw [N.symm_apply_apply]
  exact hC

private def physicalCoreCoefficient (Ω : ∀ p : Σ, Fiber p →L[ℝ] Fiber p →L[ℝ] ℝ) (p : Core) : ℝ :=
  let D := mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p
  Ω (Completion.surfaceCore d p)
    (D (physicalCoreFrame d p 0)) (D (physicalCoreFrame d p 1))

private theorem chart_core_within_derivative (p₀ : Core) (a : Σ) (x : E₂)
    (hx : x ∈ (PuncturedSource d))
    (hChart : Completion.surfaceCore d (properSourceTotalization d p₀ x) ∈ (χ d a).target)
    (i : Fin 2) :
    let p := properSourceTotalization d p₀ x
    let s := Completion.surfaceCore d p
    let y := (χ d a).symm s
    let g := ((χ d a).symm ∘ Completion.surfaceCore d) ∘ properSourceTotalization d p₀
    chartLift d a y (fderivWithin ℝ g (PuncturedSource d) x (basis2 i)) =
      mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p (physicalCoreFrame d p i) := by
  let τ := properSourceTotalization d p₀
  let p := τ x
  let f := Completion.surfaceCore d
  let s := f p
  let e := χ d a
  let b := e.symm ∘ f
  let N := NormedSpace.fromTangentSpace (𝕜 := ℝ) x
  have hτ := properSourceTotalization_contMDiffOn d p₀ x hx
  have he := (CompletionOrientedNormalFrame.surfaceChart_spec d a).2.2.2.contMDiffAt
    (e.open_target.mem_nhds hChart)
  have hf := ((G₀ d).surfaceCore_smooth p).mdifferentiableAt (by simp)
  have he' := he.mdifferentiableAt (by simp)
  have hb := he'.comp p hf
  have hchain := mvfderiv_comp_mfderivWithin x hb
    (hτ.mdifferentiableWithinAt (by simp))
    (properSourceCarrier_uniqueDiffOn d x hx).uniqueMDiffWithinAt
  rw [mvfderivWithin_eq_fderivWithin] at hchain
  have hv := congrArg (fun L => L (N.symm (basis2 i))) hchain
  change fderivWithin ℝ (b ∘ τ) (PuncturedSource d) x (N (N.symm (basis2 i))) =
    mvfderiv (𝓡∂ 2) b p (properSourceWithinTangent d p₀ x (basis2 i)) at hv
  rw [N.apply_symm_apply, properSourceWithinTangent_eq_inverse d p₀ x hx] at hv
  change fderivWithin ℝ (b ∘ τ) (PuncturedSource d) x (basis2 i) =
    mvfderiv (𝓡∂ 2) b p (physicalCoreFrame d p i) at hv
  dsimp only
  rw [hv]
  have hb' := mfderiv_comp p he' hf
  change chartLift d a (e.symm s)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (b p))
      (mfderiv (𝓡∂ 2) 𝓘(ℝ,E₂) b p (physicalCoreFrame d p i))) = _
  rw [hb']
  exact chart_inverse_signed_value d a s hChart _

private theorem physical_core_coefficient_smooth (Ω : ∀ p : Σ, Fiber p →L[ℝ] Fiber p →L[ℝ] ℝ)
    (hΩ : ∀ a : Σ, ContDiffOn ℝ ∞ (chartOperator d Ω a) (χ d a).source)
    (p₀ : Core) :
    ContDiffOn ℝ ∞ (physicalCoreCoefficient d Ω ∘ properSourceTotalization d p₀)
      (PuncturedSource d) := by
  intro x hx
  let τ := properSourceTotalization d p₀
  let f := Completion.surfaceCore d
  let a := f (τ x)
  let e := χ d a
  let b := e.symm ∘ f
  let g := b ∘ τ
  have hs : a ∈ e.target := (CompletionOrientedNormalFrame.surfaceChart_spec d a).2.1
  have hSource : g x ∈ e.source := e.symm.map_source hs
  have hτ := properSourceTotalization_contMDiffOn d p₀ x hx
  have hF := ((G₀ d).surfaceCore_smooth (τ x)).comp_contMDiffWithinAt x hτ
  have he := (CompletionOrientedNormalFrame.surfaceChart_spec d a).2.2.2.contMDiffAt
    (e.open_target.mem_nhds hs)
  have hg : ContDiffWithinAt ℝ ∞ g (PuncturedSource d) x := by
    have hg' := he.comp_contMDiffWithinAt x hF
    simpa only [g, b, e, f, Function.comp_assoc] using hg'.contDiffWithinAt
  have hG : ContDiffWithinAt ℝ ∞
      (chartOperator d Ω a ∘ g) (PuncturedSource d) x := by
    have hOuter := (hΩ a (g x) hSource).contDiffAt (e.open_source.mem_nhds hSource)
    exact hOuter.comp_contDiffWithinAt x hg
  have hD := hg.fderivWithin_right (properSourceCarrier_uniqueDiffOn d) (m := ∞) (by simp) hx
  have hD₀ := hD.clm_apply (contDiffWithinAt_const (c := basis2 0))
  have hD₁ := hD.clm_apply (contDiffWithinAt_const (c := basis2 1))
  have hRead := (hG.clm_apply hD₀).clm_apply hD₁
  have hU : ∀ᶠ q in 𝓝[PuncturedSource d] x, f (τ q) ∈ e.target :=
    hF.continuousWithinAt.preimage_mem_nhdsWithin (e.open_target.mem_nhds hs)
  have hEq (q : E₂) (hq : q ∈ PuncturedSource d) (ht : f (τ q) ∈ e.target) :
      chartOperator d Ω a (g q)
          (fderivWithin ℝ g (PuncturedSource d) q (basis2 0))
          (fderivWithin ℝ g (PuncturedSource d) q (basis2 1)) =
        physicalCoreCoefficient d Ω (τ q) := by
    change Ω (e (g q))
        (chartLift d a (g q) (fderivWithin ℝ g (PuncturedSource d) q (basis2 0)))
        (chartLift d a (g q) (fderivWithin ℝ g (PuncturedSource d) q (basis2 1))) = _
    have hJ (i : Fin 2) :
        chartLift d a (g q) (fderivWithin ℝ g (PuncturedSource d) q (basis2 i)) =
          mfderiv (𝓡∂ 2) (𝓡 2) f (τ q) (physicalCoreFrame d (τ q) i) := by
      simpa only [g, b, e, f, τ, Function.comp_apply] using
        (chart_core_within_derivative d p₀ a q hq ht i)
    have hPoint : e (g q) = f (τ q) := e.right_inv ht
    rw [hJ 0, hJ 1]
    let U : (s : Σ) → Fiber s := fun _ =>
      (show E₂ from mfderiv (𝓡∂ 2) (𝓡 2) f (τ q) (physicalCoreFrame d (τ q) 0))
    let V : (s : Σ) → Fiber s := fun _ =>
      (show E₂ from mfderiv (𝓡∂ 2) (𝓡 2) f (τ q) (physicalCoreFrame d (τ q) 1))
    change Ω (e (g q)) (U (e (g q))) (V (e (g q))) =
      Ω (f (τ q)) (U (f (τ q))) (V (f (τ q)))
    exact congrArg (fun s => Ω s (U s) (V s)) hPoint
  apply hRead.congr_of_eventuallyEq_of_mem _ hx
  filter_upwards [self_mem_nhdsWithin, hU] with q hq ht
  exact (hEq q hq ht).symm

end Native

/-- The original normal curvature, pulled back to the actual physical compact
source. The scalar on the literal punctured plane uses the true inclusion
derivative at both rims. Only the proper-source intrinsic integral is compared;
the independent full-completion ASD contract and end-frame trace are not assumed. -/
theorem the_original_scalar_normal_curvature_has_its_proper_source_intrinsic_integral :
    ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∃ (Ω : ∀ p : Completion.Surface d,
          TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ)
      (α : ProperSourceTwoForm d) (c : Model 2 → ℝ),
      (∀ (a : Completion.Surface d) (y : Model 2)
        (_hy : y ∈ (CompletionOrientedNormalFrame.surfaceChart d a).source) (u v : Model 2),
        let e := CompletionOrientedNormalFrame.surfaceChart d a
        let L := (mfderiv 𝓘(ℝ,Model 2) (𝓡 2) e y).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
        Ω (e y) (L u) (L v) =
          fderiv ℝ (CompletionScalarNormalReadout.chartConnection d a) y u v -
            fderiv ℝ (CompletionScalarNormalReadout.chartConnection d a) y v u) ∧
      (∀ (side : Bool) (s : Completion.Surface d),
        s ∈ range (CompletionNativeEndNormalMetric.endSurface d side) → Ω s = 0) ∧
      (∀ (p : PuncturedSource d) (v : Fin 2 → TangentSpace (𝓡∂ 2) p),
        let D := mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p
        α p v = Ω (Completion.surfaceCore d p) (D (v 0)) (D (v 1))) ∧
      (∀ (p : PuncturedSource d),
        let D := mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p
        let W := (properSourceInclusionEquiv d p).symm
        c p = Ω (Completion.surfaceCore d p) (D (W (basis2 0))) (D (W (basis2 1)))) ∧
      (∀ p : PuncturedSource d, properSourceFormRatio d p (α p) = c p) ∧
      ContDiffOn ℝ ∞ c (PuncturedSource d) ∧
      ProperSourceFormIntegrable d α ∧
      properSourceIntrinsicIntegral d α = ∫ x in (PuncturedSource d), c x := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  dsimp only
  obtain ⟨Ω, ⟨hAlt, hEval, hNative, _⟩, _⟩ :=
    the_original_completed_disk_curvature_vanishes_on_its_native_positive_ends d
  obtain ⟨Λ, ⟨hAltΛ, hCharts, _⟩, _⟩ :=
    the_original_scalar_normal_curvature_has_its_smooth_operator_readout d
  obtain ⟨Ξ, _, hUniq⟩ :=
    the_original_completed_disk_has_its_chart_independent_scalar_normal_curvature d
  have hEvalΛ : ∀ (a : Completion.Surface d) (y : E₂) (_hy : y ∈ (χ d a).source) (u v : E₂),
      chartOperator d Λ a y u v = fderiv ℝ (A d a) y u v - fderiv ℝ (A d a) y v u := by
    intro a y hy u v
    have h := congrArg (fun L : E₂ →L[ℝ] E₂ →L[ℝ] ℝ => L u v) ((hCharts a).2.1 y hy)
    simpa only [chartOperator, chartLift, sub_apply, ContinuousLinearMap.flip_apply] using h
  have hΛ : Λ = Ξ := hUniq Λ ⟨hAltΛ, hEvalΛ⟩
  have hΩ : Ω = Ξ := hUniq Ω ⟨hAlt, hEval⟩
  have hChart : ∀ a : Completion.Surface d,
      ContDiffOn ℝ ∞ (chartOperator d Ω a) (χ d a).source := by
    intro a
    rw [hΩ, ← hΛ]
    exact (hCharts a).1
  let α : ProperSourceTwoForm d := fun p =>
    let L : E₂ →L[ℝ] E₂ →L[ℝ] ℝ := Ω (Completion.surfaceCore d p)
    let D : TangentSpace (𝓡∂ 2) p →L[ℝ] E₂ :=
      mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p
    (alternatingOfBilinear (V := E₂) L).compContinuousLinearMap D
  have hRead (p : PuncturedSource d) (v : Fin 2 → TangentSpace (𝓡∂ 2) p) :
      α p v = Ω (Completion.surfaceCore d p)
        (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p (v 0))
        (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p (v 1)) :=
    alternatingOfBilinear_apply _ (hAlt _) _
  let p₀ : PuncturedSource d := outerSourceCircle d 1
  let c : E₂ → ℝ := physicalCoreCoefficient d Ω ∘ properSourceTotalization d p₀
  have hc : ContDiffOn ℝ ∞ c (PuncturedSource d) :=
    physical_core_coefficient_smooth d Ω hChart p₀
  have hcRead (p : PuncturedSource d) : c p = physicalCoreCoefficient d Ω p := by
    change physicalCoreCoefficient d Ω (properSourceTotalization d p₀ p) = _
    rw [properSourceTotalization_coe]
  have hRatio (p : PuncturedSource d) : properSourceFormRatio d p (α p) = c p := by
    rw [properSourceFormRatio_inclusion_coefficient, hcRead]
    change α p (fun i => (properSourceInclusionEquiv d p).symm (![basis2 0, basis2 1] i)) = _
    have hFrame : (fun i => (properSourceInclusionEquiv d p).symm (![basis2 0, basis2 1] i)) =
        physicalCoreFrame d p := by
      funext i
      fin_cases i <;> rfl
    rw [hFrame, hRead]; rfl
  have hCompact : IsCompact (PuncturedSource d : Set E₂) :=
    puncturedDomain_isCompact (punctureGeometry d).center (punctureGeometry d).radius
  have hI : IntegrableOn c (PuncturedSource d) volume := hc.continuousOn.integrableOn_compact hCompact
  have hm := actual_current_source_measure_pushes_to_its_literal_punctured_plane d
  have hEmb := properSourceInclusion_measurableEmbedding d
  have hEq : (fun p : PuncturedSource d => properSourceFormRatio d p (α p)) =
      c ∘ (Subtype.val : PuncturedSource d → E₂) := funext hRatio
  refine ⟨Ω, α, c, hEval, hNative, hRead, hcRead, hRatio, hc, ?_, ?_⟩
  · unfold ProperSourceFormIntegrable
    rw [hEq]
    apply hEmb.integrable_map_iff.mp
    rwa [hm]
  · unfold properSourceIntrinsicIntegral
    rw [hEq, ← hm, hEmb.integral_map]; rfl

end KnotHolonomy.ProofExecution20261113.OriginalScalarNormalCurvatureHasItsProperSourceIntrinsicIntegral
