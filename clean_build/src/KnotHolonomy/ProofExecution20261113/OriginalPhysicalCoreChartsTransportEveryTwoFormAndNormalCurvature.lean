import KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoreChartsHaveTheirSignedInclusionJacobian
import KnotHolonomy.ProofExecution20261113.OriginalNativeAngularCurvatureSquareHasItsActualNormalFiberChernCoefficient

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000
open Set Function Filter Bundle Manifold MeasureTheory
open scoped _root_.Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalProperSourceCurrentReferenceStokes
open OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes

open OriginalPhysicalCoreChartsHaveTheirSignedInclusionJacobian
open OriginalNativeAngularCurvatureSquareHasItsActualNormalFiberChernCoefficient (normalCurvatureRead)

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoreChartsTransportEveryTwoFormAndNormalCurvature

open private physicalCoord physicalCoord_total_deriv physicalCoord_smooth_at
  goodCorePatch_open mem_closure_inter_open_of_mem core_mem_closure_interior
  physicalChartCorePotential_curl from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes
open private realCovectorExteriorDerivativeWithin_pullback from
  KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes

local notation "E" => Model 2
local notation "G₀" => CompletionGeometryAssembly.geometryData
local notation "χ" => CompletionOrientedNormalFrame.surfaceChart
local notation "I" => 𝓡∂ 2
local notation "J" => 𝓘(ℝ,E)
local notation "TF" => TangentSpace (𝓡∂ 2)
local notation "CF" => TangentSpace (𝓡 2)

section Native
variable {K : Representative} (d : ImmersedDisk K)
local instance : ChartedSpace (Model 4) (Completion.Ambient d) := (G₀ d).ambientCharts
local instance : IsManifold (𝓡 4) ∞ (Completion.Ambient d) := (G₀ d).ambientManifold
local instance : ChartedSpace E (Completion.Surface d) := (G₀ d).surfaceCharts
local instance : IsManifold (𝓡 2) ∞ (Completion.Surface d) := (G₀ d).surfaceManifold
local notation "Core" => PuncturedSource d
local notation "Σ" => Completion.Surface d

private def pulledPotential (a : Σ) (b : E → E →L[ℝ] ℝ) (q : Core) : TF q →L[ℝ] ℝ :=
  (b (physicalCoord d a q)).comp (mvfderiv I (physicalCoord d a) q)

/-- The physical chart argument for the native connection applies to a
second potential even when it is smooth only at the given chart point.
Use the same carrier intersection on both sides of the within derivative. -/
private theorem pulledPotential_slots (a : Σ) (p : Core)
    (hp : p ∈ goodCorePatch d a) (A : E → E →L[ℝ] ℝ)
    (hreg : ContDiffAt ℝ ∞ A (physicalCoord d a p)) (v : Fin 2 → TF p) :
    properSourceIntrinsicExteriorDerivative d (pulledPotential d a A) p v =
      realCovectorExteriorDerivativeWithin A Set.univ (physicalCoord d a p)
        (fun i => mvfderiv I (physicalCoord d a) p (v i)) := by
  let S : Set E := PuncturedSource d
  let x : E := p
  let τ := properSourceTotalization d p
  let g := physicalCoord d a ∘ τ
  let B := properSourceCovectorInclusionCoordinate d p (pulledPotential d a A)
  have hτp : properSourceTotalization d p x = p := properSourceTotalization_coe d p p
  have hτ := properSourceTotalization_contMDiffOn d p x p.property
  have hτgood : properSourceTotalization d p x ∈ goodCorePatch d a := by
    rw [hτp]
    exact hp
  have hChart : τ ⁻¹' goodCorePatch d a ∈ 𝓝[S] x :=
    hτ.continuousWithinAt.preimage_mem_nhdsWithin
      ((goodCorePatch_open d a).mem_nhds hτgood)
  obtain ⟨U₀, hU₀, hsU₀⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hChart
  obtain ⟨U, hUsub, hU, hxU⟩ := mem_nhds_iff.mp hU₀
  let T := S ∩ U
  have hU' : ∀ z ∈ T, τ z ∈ goodCorePatch d a := by
    intro z hz
    exact hsU₀ ⟨hUsub hz.2, hz.1⟩
  have hT : UniqueDiffOn ℝ T :=
    fun z hz => (properSourceCarrier_uniqueDiffOn d z hz.1).inter (hU.mem_nhds hz.2)
  have hxT : x ∈ T := ⟨p.property, hxU⟩
  have hxC : x ∈ closure (interior T) :=
    closure_mono (interior_maximal (by
      intro z hz
      exact ⟨interior_subset hz.1, hz.2⟩) (isOpen_interior.inter hU))
      (mem_closure_inter_open_of_mem (core_mem_closure_interior d x p.property) hU hxU)
  have hg : ContDiffWithinAt ℝ ∞ g T x :=
    ((physicalCoord_smooth_at d a (hU' x hxT)).comp_contMDiffWithinAt x hτ).contDiffWithinAt.mono
      inter_subset_left
  have hA : ContDiffWithinAt ℝ ∞ A Set.univ (g x) := by
    have he : g x = physicalCoord d a p := congrArg (physicalCoord d a) hτp
    rw [he]
    exact hreg.contDiffWithinAt
  have hB : EqOn B (fun z => (A (g z)).comp (fderivWithin ℝ g T z)) T := by
    intro z hz
    apply ContinuousLinearMap.ext
    intro w
    have hd := physicalCoord_total_deriv d a p z hz.1 (hU' z hz) w
    change B z w = A (g z) (fderivWithin ℝ g T z w)
    rw [fderivWithin_inter (hU.mem_nhds hz.2), hd]
    rfl
  have hPull := realCovectorExteriorDerivativeWithin_pullback A g T Set.univ x
    hA hg hT uniqueDiffWithinAt_univ hxT hxC (mapsTo_univ _ _)
  let P := fun z => (A (g z)).comp (fderivWithin ℝ g T z)
  have hDB0 : fderivWithin ℝ B T x = fderivWithin ℝ B S x :=
    fderivWithin_inter (hU.mem_nhds hxU)
  have hDB1 : fderivWithin ℝ B T x = fderivWithin ℝ P T x :=
    fderivWithin_congr hB (hB hxT)
  have hDB : fderivWithin ℝ B S x = fderivWithin ℝ P T x :=
    hDB0.symm.trans hDB1
  have hDg : fderivWithin ℝ g T x = fderivWithin ℝ g S x :=
    fderivWithin_inter (hU.mem_nhds hxU)
  have hext : realCovectorExteriorDerivativeWithin B S x =
      (realCovectorExteriorDerivativeWithin A Set.univ (g x)).compContinuousLinearMap
        (fderivWithin ℝ g S x) := by
    calc
      realCovectorExteriorDerivativeWithin B S x =
          realCovectorExteriorDerivativeWithin P T x := by
        unfold realCovectorExteriorDerivativeWithin
        rw [hDB]
      _ = (realCovectorExteriorDerivativeWithin A Set.univ (g x)).compContinuousLinearMap
            (fderivWithin ℝ g T x) := hPull
      _ = _ := by rw [hDg]
  let W := properSourceInclusionEquiv d p
  let V : Fin 2 → E := fun i => W (v i)
  have hh := congrArg (fun L : E [⋀^Fin 2]→L[ℝ] ℝ => L V) hext
  change realCovectorExteriorDerivativeWithin B S x V =
    realCovectorExteriorDerivativeWithin A Set.univ (g x)
      (fun i => fderivWithin ℝ g S x (V i)) at hh
  simp only [realCovectorExteriorDerivativeWithin_apply A, fderivWithin_univ] at hh
  have hi := congrArg (fun L : E [⋀^Fin 2]→L[ℝ] ℝ => L V)
    (properSourceIntrinsicExteriorDerivative_inclusion d (pulledPotential d a A) p p)
  change properSourceIntrinsicExteriorDerivative d (pulledPotential d a A) p
    (fun i => W.symm (W (v i))) = realCovectorExteriorDerivativeWithin B S x V at hi
  simp only [ContinuousLinearEquiv.symm_apply_apply] at hi
  have hd (i : Fin 2) : fderivWithin ℝ g S x (V i) =
      mvfderiv I (physicalCoord d a) p (v i) := by
    have h := physicalCoord_total_deriv d a p x p.property (hU' x hxT) (V i)
    dsimp only at h
    rw [hτp] at h
    change fderivWithin ℝ g S x (V i) =
      mvfderiv I (physicalCoord d a) p (W.symm (W (v i))) at h
    rw [W.symm_apply_apply] at h
    exact h
  rw [hi, hh]
  simp only [realCovectorExteriorDerivativeWithin_apply A, fderivWithin_univ, hd,
    show g x = physicalCoord d a p from congrArg (physicalCoord d a) hτp]

private theorem pulledPotential_form (a : Σ) (p : Core)
    (hp : p ∈ goodCorePatch d a) (b : E → E →L[ℝ] ℝ)
    (hb : ContDiffAt ℝ ∞ b (physicalCoord d a p)) :
    properSourceIntrinsicExteriorDerivative d (pulledPotential d a b) p =
      (realCovectorExteriorDerivativeWithin b Set.univ (physicalCoord d a p)).compContinuousLinearMap
        (mvfderiv I (physicalCoord d a) p) := by
  apply ContinuousAlternatingMap.ext
  exact pulledPotential_slots d a p hp b hb

private theorem standard_curl (b : E → E →L[ℝ] ℝ) (y : E) :
    realCovectorExteriorDerivativeWithin b Set.univ y basis2 =
      normalCurvatureRead b y := by
  rw [realCovectorExteriorDerivativeWithin_apply, fderivWithin_univ]
  unfold normalCurvatureRead
  simp only [EuclideanSpace.basisFun_apply, basis2]

private theorem coefficient_difference (p : Core) (α γ : TF p [⋀^Fin 2]→L[ℝ] ℝ) :
    properSourceFormRatio d p (α - γ) =
      properSourceFormRatio d p α - properSourceFormRatio d p γ := by
  rw [properSourceFormRatio_inclusion_coefficient d p (α - γ),
    properSourceFormRatio_inclusion_coefficient d p α,
    properSourceFormRatio_inclusion_coefficient d p γ]
  rfl

private theorem signed_transport (p : Core) (L : TF p →L[ℝ] E) (j t : ℝ)
    (hs : Real.sign t * |j| = j)
    (hr : ∀ β : E [⋀^Fin 2]→L[ℝ] ℝ,
      properSourceFormRatio d p (β.compContinuousLinearMap L) = β basis2 * j)
    (β : E [⋀^Fin 2]→L[ℝ] ℝ) :
    β basis2 * j = properSourceFormRatio d p (β.compContinuousLinearMap L) ∧
    Real.sign t * β basis2 * |j| = properSourceFormRatio d p (β.compContinuousLinearMap L) := by
  refine ⟨(hr β).symm, ?_⟩
  rw [hr β, mul_comm (Real.sign t) (β basis2), mul_assoc, hs]

private theorem curl_transport (a : Σ) (p : Core) (hp : p ∈ goodCorePatch d a)
    (j t : ℝ)
    (hr : ∀ β : E [⋀^Fin 2]→L[ℝ] ℝ,
      let L := mvfderiv I (physicalCoord d a) p
      β basis2 * j = properSourceFormRatio d p (β.compContinuousLinearMap L) ∧
      Real.sign t * β basis2 * |j| = properSourceFormRatio d p (β.compContinuousLinearMap L))
    (b : E → E →L[ℝ] ℝ) (hb : ContDiffAt ℝ ∞ b (physicalCoord d a p)) :
    let γ := properSourceIntrinsicExteriorDerivative d (pulledPotential d a b) p
    let y := physicalCoord d a p
    let L := mvfderiv I (physicalCoord d a) p
    γ = (realCovectorExteriorDerivativeWithin b Set.univ y).compContinuousLinearMap L ∧
    normalCurvatureRead b y * j = properSourceFormRatio d p γ ∧
    Real.sign t * normalCurvatureRead b y * |j| = properSourceFormRatio d p γ := by
  have he := pulledPotential_form d a p hp b hb
  refine ⟨he, ?_⟩
  have h := hr (realCovectorExteriorDerivativeWithin b Set.univ (physicalCoord d a p))
  dsimp only at h ⊢
  rw [standard_curl] at h
  rw [he]
  exact h

private theorem native_smooth (a : Σ) (p : Core) (hp : p ∈ goodCorePatch d a) :
    ContDiffAt ℝ ∞ (CompletionScalarNormalReadout.chartConnection d a)
      (physicalCoord d a p) :=
  (CompletionScalarNormalReadout.chartConnection_smoothOn d a).contDiffAt
    ((χ d a).open_source.mem_nhds ((χ d a).symm.map_source hp))

private theorem native_transport (a : Σ) (p : Core) (hp : p ∈ goodCorePatch d a)
    (j t : ℝ)
    (hcurl : ∀ b : E → E →L[ℝ] ℝ, ContDiffAt ℝ ∞ b (physicalCoord d a p) →
      let γ := properSourceIntrinsicExteriorDerivative d (pulledPotential d a b) p
      let y := physicalCoord d a p
      normalCurvatureRead b y * j = properSourceFormRatio d p γ ∧
      Real.sign t * normalCurvatureRead b y * |j| = properSourceFormRatio d p γ)
    (Ω : ∀ q : Σ, CF q →L[ℝ] CF q →L[ℝ] ℝ)
    (α : ProperSourceTwoForm d) (hΩ : readsActualCurvature d Ω α) :
    let A := CompletionScalarNormalReadout.chartConnection d a
    let y := physicalCoord d a p
    normalCurvatureRead A y * j = properSourceFormRatio d p (α p) ∧
    Real.sign t * normalCurvatureRead A y * |j| = properSourceFormRatio d p (α p) ∧
    (∀ b : E → E →L[ℝ] ℝ, ContDiffAt ℝ ∞ b y →
      let γ := properSourceIntrinsicExteriorDerivative d (pulledPotential d a b) p
      Real.sign t * (normalCurvatureRead A y - normalCurvatureRead b y) * |j| =
        properSourceFormRatio d p (α p - γ)) := by
  let A := CompletionScalarNormalReadout.chartConnection d a
  let y := physicalCoord d a p
  have he : properSourceIntrinsicExteriorDerivative d (pulledPotential d a A) p = α p :=
    physicalChartCorePotential_curl d Ω α hΩ a p hp
  have hc := hcurl A (native_smooth d a p hp)
  dsimp only at hc
  rw [he] at hc
  refine ⟨hc.1, hc.2, ?_⟩
  intro b hb
  let γ := properSourceIntrinsicExteriorDerivative d (pulledPotential d a b) p
  have hβ : Real.sign t * normalCurvatureRead b y * |j| =
      properSourceFormRatio d p γ := (hcurl b hb).2
  change Real.sign t * (normalCurvatureRead A y - normalCurvatureRead b y) * |j| =
    properSourceFormRatio d p (α p - γ)
  rw [coefficient_difference, mul_sub, sub_mul, hc.2, hβ]

end Native

/-- Every alternating coefficient, and in particular every local curl,
has the signed Jacobian conversion. For the given curvature witnesses
the same equality is valid after subtracting a smooth chart potential.
The source derivative uses the actual boundary of the punctured disk. -/
theorem physical_core_charts_transport_every_two_form_and_normal_curvature :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ (a : Completion.Surface d) (p : PuncturedSource d), p ∈ goodCorePatch d a →
    let e := CompletionOrientedNormalFrame.surfaceChart d a
    let θ := e.symm ∘ Completion.surfaceCore d
    let y := θ p
    let L := mvfderiv (𝓡∂ 2) θ p
    let D := L.comp (properSourceInclusionEquiv d p).symm.toContinuousLinearMap
    let F := (mfderiv 𝓘(ℝ,Model 2) (𝓡 2) e y).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
    let t := G.surfaceOrientation.topForm (e y) (fun i => F (basis2 i))
    (∀ β : (Model 2) [⋀^Fin 2]→L[ℝ] ℝ,
      β basis2 * D.det = properSourceFormRatio d p (β.compContinuousLinearMap L) ∧
      Real.sign t * β basis2 * |D.det| =
        properSourceFormRatio d p (β.compContinuousLinearMap L)) ∧
    (∀ (b : Model 2 → Model 2 →L[ℝ] ℝ), ContDiffAt ℝ ∞ b y →
      let B := fun q : PuncturedSource d => (b (θ q)).comp (mvfderiv (𝓡∂ 2) θ q)
      let γ := properSourceIntrinsicExteriorDerivative d B p
      γ = (realCovectorExteriorDerivativeWithin b Set.univ y).compContinuousLinearMap L ∧
      normalCurvatureRead b y * D.det = properSourceFormRatio d p γ ∧
      Real.sign t * normalCurvatureRead b y * |D.det| = properSourceFormRatio d p γ) ∧
    (∀ (Ω : ∀ q : Completion.Surface d,
        TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
      (α : ProperSourceTwoForm d), readsActualCurvature d Ω α →
      let A := CompletionScalarNormalReadout.chartConnection d a
      normalCurvatureRead A y * D.det = properSourceFormRatio d p (α p) ∧
      Real.sign t * normalCurvatureRead A y * |D.det| = properSourceFormRatio d p (α p) ∧
      (∀ (b : Model 2 → Model 2 →L[ℝ] ℝ), ContDiffAt ℝ ∞ b y →
        let B := fun q : PuncturedSource d => (b (θ q)).comp (mvfderiv (𝓡∂ 2) θ q)
        let γ := properSourceIntrinsicExteriorDerivative d B p
        Real.sign t * (normalCurvatureRead A y - normalCurvatureRead b y) * |D.det| =
          properSourceFormRatio d p (α p - γ))) := by
  intro K d
  let G := G₀ d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  dsimp only
  intro a p hp
  let e := CompletionOrientedNormalFrame.surfaceChart d a
  let θ := e.symm ∘ Completion.surfaceCore d
  let y := θ p
  let L := mvfderiv (𝓡∂ 2) θ p
  let D := L.comp (properSourceInclusionEquiv d p).symm.toContinuousLinearMap
  let F := (mfderiv 𝓘(ℝ,Model 2) (𝓡 2) e y).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
  let t := G.surfaceOrientation.topForm (e y) (fun i => F (basis2 i))
  obtain ⟨_, _, hs, _, _, hr, _⟩ :=
    physical_core_charts_have_their_signed_inclusion_jacobian d a p hp
  have hform := signed_transport d p L D.det t hs hr
  have hcurl := curl_transport d a p hp D.det t hform
  refine ⟨hform, hcurl, ?_⟩
  exact native_transport d a p hp D.det t (fun b hb => (hcurl b hb).2)

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ (a : Completion.Surface d) (p : PuncturedSource d), p ∈ goodCorePatch d a →
    let e := CompletionOrientedNormalFrame.surfaceChart d a
    let θ := e.symm ∘ Completion.surfaceCore d
    let y := θ p
    let L := mvfderiv (𝓡∂ 2) θ p
    let D := L.comp (properSourceInclusionEquiv d p).symm.toContinuousLinearMap
    let F := (mfderiv 𝓘(ℝ,Model 2) (𝓡 2) e y).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
    let t := G.surfaceOrientation.topForm (e y) (fun i => F (basis2 i))
    (∀ β : (Model 2) [⋀^Fin 2]→L[ℝ] ℝ,
      β basis2 * D.det = properSourceFormRatio d p (β.compContinuousLinearMap L) ∧
      Real.sign t * β basis2 * |D.det| =
        properSourceFormRatio d p (β.compContinuousLinearMap L)) ∧
    (∀ (b : Model 2 → Model 2 →L[ℝ] ℝ), ContDiffAt ℝ ∞ b y →
      let B := fun q : PuncturedSource d => (b (θ q)).comp (mvfderiv (𝓡∂ 2) θ q)
      let γ := properSourceIntrinsicExteriorDerivative d B p
      γ = (realCovectorExteriorDerivativeWithin b Set.univ y).compContinuousLinearMap L ∧
      normalCurvatureRead b y * D.det = properSourceFormRatio d p γ ∧
      Real.sign t * normalCurvatureRead b y * |D.det| = properSourceFormRatio d p γ) ∧
    (∀ (Ω : ∀ q : Completion.Surface d,
        TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
      (α : ProperSourceTwoForm d), readsActualCurvature d Ω α →
      let A := CompletionScalarNormalReadout.chartConnection d a
      normalCurvatureRead A y * D.det = properSourceFormRatio d p (α p) ∧
      Real.sign t * normalCurvatureRead A y * |D.det| = properSourceFormRatio d p (α p) ∧
      (∀ (b : Model 2 → Model 2 →L[ℝ] ℝ), ContDiffAt ℝ ∞ b y →
        let B := fun q : PuncturedSource d => (b (θ q)).comp (mvfderiv (𝓡∂ 2) θ q)
        let γ := properSourceIntrinsicExteriorDerivative d B p
        Real.sign t * (normalCurvatureRead A y - normalCurvatureRead b y) * |D.det| =
          properSourceFormRatio d p (α p - γ))) := physical_core_charts_transport_every_two_form_and_normal_curvature

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoreChartsTransportEveryTwoFormAndNormalCurvature
