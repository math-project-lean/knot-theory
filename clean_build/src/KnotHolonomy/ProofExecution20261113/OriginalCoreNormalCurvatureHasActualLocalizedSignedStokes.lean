import KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes
import KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurvatureReadsItsActualAreaAndBothRims
import KnotHolonomy.ProofExecution20261113.OriginalScalarNormalCurvatureHasItsSmoothOperatorReadoutOnTheCompletedDisk
import Mathlib.Geometry.Manifold.BumpFunction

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
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes
open KnotHolonomy.ProofExecution20261113.OriginalScalarNormalCurvatureHasItsSmoothOperatorReadoutOnTheCompletedDisk

namespace KnotHolonomy.ProofExecution20261113.OriginalCoreNormalCurvatureHasActualLocalizedSignedStokes

open private actual_rim_in_positive_end_closure zero_on_closure_of_physical_end chartValue liftChart from KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurvatureReadsItsActualAreaAndBothRims

local notation "E" => Model 2
local notation "G₀" => CompletionGeometryAssembly.geometryData
local notation "χ" => CompletionOrientedNormalFrame.surfaceChart
local notation "A" => CompletionScalarNormalReadout.chartConnection

section Native
variable {K : Representative} (d : ImmersedDisk K)
local instance : ChartedSpace (Model 4) (Completion.Ambient d) := (G₀ d).ambientCharts
local instance : IsManifold (𝓡 4) ∞ (Completion.Ambient d) := (G₀ d).ambientManifold
local instance : ChartedSpace E (Completion.Surface d) := (G₀ d).surfaceCharts
local instance : IsManifold (𝓡 2) ∞ (Completion.Surface d) := (G₀ d).surfaceManifold
local notation "Core" => PuncturedSource d
local notation "Σ" => Completion.Surface d
local notation "TF" => TangentSpace (𝓡∂ 2)
local notation "CF" => TangentSpace (𝓡 2)
local notation "I" => 𝓡∂ 2

/-- The cutoff acts only on the chosen chart's pullback; signed Stokes retains
two genuine, potentially nonzero, connection line integrals in these charts. -/
def ActualLocalizedSignedStokes (a : Σ) (ρ : Core → ℝ) : Prop :=
  let β := localizedCorePotential d a ρ
  ProperSourceFormIntegrable d (properSourceIntrinsicExteriorDerivative d β) ∧
  IntegrableOn (properSourceIntrinsicBoundaryCovectorDensity d β true) (Icc (-Real.pi) Real.pi) volume ∧
  IntegrableOn (properSourceIntrinsicBoundaryCovectorDensity d β false) (Icc (-Real.pi) Real.pi) volume ∧
  properSourceIntrinsicIntegral d (properSourceIntrinsicExteriorDerivative d β) =
      (∫ θ in Icc (-Real.pi) Real.pi,
        ρ (properSourceBoundaryCurve d true θ) *
          properSourceIntrinsicBoundaryCovectorDensity d (physicalChartCorePotential d a) true θ) -
      (∫ θ in Icc (-Real.pi) Real.pi,
        ρ (properSourceBoundaryCurve d false θ) *
          properSourceIntrinsicBoundaryCovectorDensity d (physicalChartCorePotential d a) false θ)

private theorem actual_localized_signed_stokes (a : Σ) (ρ : Core → ℝ)
    (hs : ContMDiff I ((𝓡∂ 2).prod 𝓘(ℝ,E →L[ℝ] ℝ)) ∞
      (fun p => (⟨p, localizedCorePotential d a ρ p⟩ :
        TotalSpace (E →L[ℝ] ℝ) (fun p : Core => TF p →L[ℝ] Bundle.Trivial Core ℝ p)))) :
    ActualLocalizedSignedStokes d a ρ := by
  have hS := native_proper_source_current_reference_intrinsic_covector_stokes d
    (localizedCorePotential d a ρ) hs
  have htrace (side : Bool) (θ : ℝ) :
      properSourceIntrinsicBoundaryCovectorDensity d (localizedCorePotential d a ρ) side θ =
        ρ (properSourceBoundaryCurve d side θ) *
          properSourceIntrinsicBoundaryCovectorDensity d (physicalChartCorePotential d a) side θ := by
    simp only [properSourceIntrinsicBoundaryCovectorDensity, localizedCorePotential,
      smul_apply, smul_eq_mul]
  exact ⟨hS.1, hS.2.1, hS.2.2.1, by simpa only [htrace] using hS.2.2.2⟩

private theorem actual_cut_chart_exists (a : Σ) (p : Core) (hp : p ∈ goodCorePatch d a) :
    ∃ ρ : Core → ℝ, ContMDiff I 𝓘(ℝ,ℝ) ∞ ρ ∧
      tsupport ρ ⊆ goodCorePatch d a ∧ ρ =ᶠ[𝓝 p] 1 := by
  have hU : IsOpen (goodCorePatch d a) :=
    (χ d a).open_target.preimage (G₀ d).surfaceCore_smooth.continuous
  obtain ⟨ψ, -, hψ⟩ :=
    ((SmoothBumpFunction.nhds_basis_tsupport («I» := I) p).mem_iff).mp (hU.mem_nhds hp)
  exact ⟨ψ, ψ.contMDiff, hψ, ψ.eventuallyEq_one⟩

private theorem actual_covector_curl_at_rim
    (Ω : ∀ q : Σ, CF q →L[ℝ] CF q →L[ℝ] ℝ)
    (α : ProperSourceTwoForm d) (hΩ : readsActualCurvature d Ω α)
    (hrim : ∀ (side : Bool) (θ : ℝ), Ω (Completion.surfaceCore d (properSourceBoundaryCurve d side θ)) = 0)
    (a : Σ) (ρ : Core → ℝ)
    (hCut : ∀ p : Core, p ∈ goodCorePatch d a → ∀ v : Fin 2 → TF p,
      properSourceIntrinsicExteriorDerivative d (localizedCorePotential d a ρ) p v =
        ρ p * α p v + cutoffCorrection d a ρ p v)
    (side : Bool) (θ : ℝ)
    (hp : properSourceBoundaryCurve d side θ ∈ goodCorePatch d a)
    (v : Fin 2 → TF (properSourceBoundaryCurve d side θ)) :
    properSourceIntrinsicExteriorDerivative d (localizedCorePotential d a ρ)
        (properSourceBoundaryCurve d side θ) v =
      cutoffCorrection d a ρ (properSourceBoundaryCurve d side θ) v := by
  have hz := hΩ.2 (properSourceBoundaryCurve d side θ) v
  rw [hrim side θ] at hz
  simp only [zero_apply] at hz
  rw [hCut _ hp v, hz, mul_zero, zero_add]

end Native

/-- Independent consumer: unpack only the actual producer curvature/core pair
and reuse B4450N's seam-closure comparison on that very Ω. The uncut connection
is local, so global Stokes is applied to the genuinely smooth supported
covector, with its pointwise correction retained even at the physical rim. -/
theorem the_original_core_normal_curvature_has_actual_localized_signed_stokes :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∃ (Ω : ∀ q : Completion.Surface d, TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
      (α : ProperSourceTwoForm d) (c : Model 2 → ℝ),
      readsActualCurvature d Ω α ∧
      (∀ p : PuncturedSource d, properSourceFormRatio d p (α p) = c p) ∧
      ProperSourceFormIntegrable d α ∧
      properSourceIntrinsicIntegral d α = (∫ x in (PuncturedSource d), c x) ∧
      (∀ (side : Bool) (θ : ℝ), Ω (Completion.surfaceCore d (properSourceBoundaryCurve d side θ)) = 0) ∧
      (∀ (a b : Completion.Surface d) (p : PuncturedSource d),
        p ∈ goodCorePatch d a → p ∈ goodCorePatch d b →
          properSourceIntrinsicExteriorDerivative d (physicalChartCorePotential d a) p =
            properSourceIntrinsicExteriorDerivative d (physicalChartCorePotential d b) p) ∧
      (∀ (a : Completion.Surface d) (p : PuncturedSource d), p ∈ goodCorePatch d a →
        ∃ ρ : PuncturedSource d → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ,ℝ) ∞ ρ ∧
          tsupport ρ ⊆ goodCorePatch d a ∧ ρ =ᶠ[𝓝 p] 1) ∧
      (∀ (a : Completion.Surface d) (ρ : PuncturedSource d → ℝ),
        ContMDiff (𝓡∂ 2) 𝓘(ℝ,ℝ) ∞ ρ → tsupport ρ ⊆ goodCorePatch d a →
        (let β := localizedCorePotential d a ρ
        ProperSourceFormIntegrable d (properSourceIntrinsicExteriorDerivative d β) ∧
        IntegrableOn (properSourceIntrinsicBoundaryCovectorDensity d β true) (Icc (-Real.pi) Real.pi) volume ∧
        IntegrableOn (properSourceIntrinsicBoundaryCovectorDensity d β false) (Icc (-Real.pi) Real.pi) volume ∧
        properSourceIntrinsicIntegral d (properSourceIntrinsicExteriorDerivative d β) =
          (∫ θ in Icc (-Real.pi) Real.pi,
            ρ (properSourceBoundaryCurve d true θ) *
              properSourceIntrinsicBoundaryCovectorDensity d (physicalChartCorePotential d a) true θ) -
          (∫ θ in Icc (-Real.pi) Real.pi,
            ρ (properSourceBoundaryCurve d false θ) *
              properSourceIntrinsicBoundaryCovectorDensity d (physicalChartCorePotential d a) false θ)) ∧
        (∀ (p : PuncturedSource d), p ∈ goodCorePatch d a → ∀ v : Fin 2 → TangentSpace (𝓡∂ 2) p,
          properSourceIntrinsicExteriorDerivative d (localizedCorePotential d a ρ) p v =
            ρ p * α p v + cutoffCorrection d a ρ p v) ∧
        (∀ (side : Bool) (θ : ℝ), let p := properSourceBoundaryCurve d side θ
          p ∈ goodCorePatch d a → ∀ v : Fin 2 → TangentSpace (𝓡∂ 2) p,
          properSourceIntrinsicExteriorDerivative d (localizedCorePotential d a ρ) p v =
            cutoffCorrection d a ρ p v)) := by
  intro K d
  let G := G₀ d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  dsimp only
  obtain ⟨Ω, α, c, hRead, hEnd, hRatio, hInt, hVal, hRaw, hSm, hCut⟩ :=
    the_original_physical_chart_normal_connection_has_intrinsic_core_curl d
  obtain ⟨Λ, ⟨_, hCharts, _⟩, _⟩ :=
    the_original_scalar_normal_curvature_has_its_smooth_operator_readout d
  have hSmooth : ∀ a : Completion.Surface d, ContDiffOn ℝ ∞ (chartValue d Ω a) (χ d a).source := by
    intro a
    have hb : ContDiffOn ℝ ∞ (chartValue d Λ a) (χ d a).source := (hCharts a).1
    apply hb.congr
    intro y hy
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    have hΛ := congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ => L u v) ((hCharts a).2.1 y hy)
    change chartValue d Ω a y u v = chartValue d Λ a y u v
    exact (hRead.1 a y hy u v).trans (by
      simpa only [chartValue, liftChart, sub_apply, ContinuousLinearMap.flip_apply] using hΛ.symm)
  have hRim (side : Bool) (θ : ℝ) :
      Ω (Completion.surfaceCore d (properSourceBoundaryCurve d side θ)) = 0 := by
    apply zero_on_closure_of_physical_end d Ω hSmooth side (hEnd side)
    exact actual_rim_in_positive_end_closure d side (Circle.exp θ)
  refine ⟨Ω, α, c, hRead, hRatio, hInt, hVal, hRim, ?_, actual_cut_chart_exists d, ?_⟩
  · intro a b p ha hb
    exact (hRaw a p ha).trans (hRaw b p hb).symm
  · intro a ρ hs ht
    refine ⟨actual_localized_signed_stokes d a ρ (hSm a ρ hs ht),
      hCut a ρ hs, ?_⟩
    exact actual_covector_curl_at_rim d Ω α hRead hRim a ρ (hCut a ρ hs)

end KnotHolonomy.ProofExecution20261113.OriginalCoreNormalCurvatureHasActualLocalizedSignedStokes
