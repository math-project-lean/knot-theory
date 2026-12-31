import KnotHolonomy.ProofExecution20261113.OriginalTheCorrectedPhysicalChartCurlReadsTheActualSignedSourceDensity
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoreChartTransfersItsActualAreaAndDiskIntegrals
import KnotHolonomy.ProofExecution20261113.OriginalThePuncturedNormalCoefficientNormalizesOnTheClosedUnitDisk
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 8000000
open Set Function Filter Bundle Manifold MeasureTheory
open scoped _root_.Topology ContDiff Manifold ENNReal
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalProperSourceCurrentReferenceStokes
open OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes
open OriginalNativeAngularCurvatureSquareHasItsActualNormalFiberChernCoefficient (normalCurvatureRead)
open OriginalTheCorrectedPhysicalChartCurlReadsTheActualSignedSourceDensity
open OriginalPhysicalCoreChartTransfersItsActualAreaAndDiskIntegrals

open OriginalThePuncturedNormalCoefficientNormalizesOnTheClosedUnitDisk

namespace KnotHolonomy.ProofExecution20261113.OriginalTheCorrectedPhysicalChartCurlTransfersToTheComplexUnitDisk

local notation "E" => Model 2

private theorem source_sigma_finite {K : Representative} (d : ImmersedDisk K) :
    SigmaFinite (properSourceAreaMeasure d) := by
  let ι := (Subtype.val : PuncturedSource d → E)
  let μ := properSourceAreaMeasure d
  have he : MeasurableEmbedding ι := properSourceInclusion_measurableEmbedding d
  have hm : Measure.map ι μ = volume.restrict (PuncturedSource d) :=
    actual_current_source_measure_pushes_to_its_literal_punctured_plane d
  have hσ : SigmaFinite (Measure.map ι μ) := by
    rw [hm]
    infer_instance
  exact SigmaFinite.of_map μ he.measurable.aemeasurable hσ

-- The chart area formula is expressed with a second Euclidean plane.
-- Transport the whole restricted product rather than assuming any
-- measurability or integrability property of the fiber test.
private theorem change_fiber
    {X : Type} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (C : Set X) (e : E ≃ₗᵢ[ℝ] ℂ) (U : Set ℂ)
    (g : X × ℂ → ℝ) :
    let T := e ⁻¹' U
    let ν := μ.prod (volume : Measure E)
    let ρ := μ.prod (volume : Measure ℂ)
    (IntegrableOn (fun x => g (x.1, e x.2)) (C ×ˢ T) ν ↔
      IntegrableOn g (C ×ˢ U) ρ) ∧
    (∫ x in C ×ˢ T, g (x.1, e x.2) ∂ν) = (∫ x in C ×ˢ U, g x ∂ρ) := by
  intro T ν ρ
  let P := Prod.map (id : X → X) (e : E → ℂ)
  have he : MeasurableEmbedding (e : E → ℂ) := e.toHomeomorph.measurableEmbedding
  have hP : MeasurableEmbedding P := MeasurableEmbedding.id.prodMap he
  have hm : MeasurePreserving P ν ρ :=
    (MeasurePreserving.id μ).prod e.measurePreserving
  have hr : MeasurePreserving P (ν.restrict (C ×ˢ T)) (ρ.restrict (C ×ˢ U)) :=
    hm.restrict_preimage_emb hP (C ×ˢ U)
  exact ⟨hr.integrable_comp_emb (g := g) hP, hr.integral_comp hP g⟩

private theorem transfer_complex_tests
    {X : Type} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (C : Set X) (B : Set E) (θ : X → E) (j : X → ℝ)
    (hplane : ∀ T : Set E, MeasurableSet T →
      ∀ g : E × E → ℝ,
        (IntegrableOn g (B ×ˢ T) volume ↔
          IntegrableOn (fun z => g (θ z.1, z.2) * |j z.1|) (C ×ˢ T)
            (μ.prod (volume : Measure E))) ∧
        (∫ w in B ×ˢ T, g w) =
          ∫ z in C ×ˢ T, g (θ z.1, z.2) * |j z.1| ∂μ.prod (volume : Measure E))
    (U : Set ℂ) (hU : MeasurableSet U) :
    let ν := (volume : Measure E).prod (volume : Measure ℂ)
    let ρ := μ.prod (volume : Measure ℂ)
    ∀ g : E × ℂ → ℝ,
      (IntegrableOn g (B ×ˢ U) ν ↔
        IntegrableOn (fun x => g (θ x.1, x.2) * |j x.1|) (C ×ˢ U) ρ) ∧
      (∫ x in B ×ˢ U, g x ∂ν) =
        ∫ x in C ×ˢ U, g (θ x.1, x.2) * |j x.1| ∂ρ := by
  intro ν ρ g
  let e : E ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let T := e ⁻¹' U
  have hT : MeasurableSet T := e.continuous.measurable hU
  let g' := fun z : E × E => g (z.1, e z.2)
  let f := fun x : X × ℂ => g (θ x.1, x.2) * |j x.1|
  have hleft := change_fiber (volume : Measure E) B e U g
  have hright := change_fiber μ C e U f
  have hmiddle := hplane T hT g'
  refine ⟨?_, ?_⟩
  · calc
      IntegrableOn g (B ×ˢ U) ν ↔ IntegrableOn g' (B ×ˢ T) volume := hleft.1.symm
      _ ↔ IntegrableOn (fun z => g' (θ z.1, z.2) * |j z.1|) (C ×ˢ T)
            (μ.prod (volume : Measure E)) := hmiddle.1
      _ ↔ IntegrableOn f (C ×ˢ U) ρ := hright.1
  · calc
      (∫ x in B ×ˢ U, g x ∂ν) = ∫ w in B ×ˢ T, g' w := hleft.2.symm
      _ = ∫ z in C ×ˢ T, g' (θ z.1, z.2) * |j z.1| ∂μ.prod (volume : Measure E) :=
        hmiddle.2
      _ = ∫ x in C ×ˢ U, f x ∂ρ := hright.2

-- Apply the chart formula twice, to a test and its absolute value.
-- Equality on the source rectangle suffices for both applications.
private theorem transfer_pair
    {X : Type} [MeasurableSpace X]
    (ρ : Measure (X × ℂ)) (ν : Measure (E × ℂ))
    (P : Set (E × ℂ)) (Q : Set (X × ℂ)) (hQ : MeasurableSet Q)
    (θ : X → E) (j : X → ℝ)
    (hchange : ∀ g : E × ℂ → ℝ,
      (IntegrableOn g P ν ↔
        IntegrableOn (fun x => g (θ x.1, x.2) * |j x.1|) Q ρ) ∧
      (∫ x in P, g x ∂ν) = ∫ x in Q, g (θ x.1, x.2) * |j x.1| ∂ρ)
    (H : E × ℂ → ℝ) (h : X × ℂ → ℝ)
    (he : ∀ x ∈ Q, H (θ x.1, x.2) * |j x.1| = h x) :
    (IntegrableOn H P ν ↔ IntegrableOn h Q ρ) ∧
    (∫ x in P, H x ∂ν) = (∫ x in Q, h x ∂ρ) ∧
    (IntegrableOn (fun x => |H x|) P ν ↔ IntegrableOn (fun x => |h x|) Q ρ) ∧
    (∫ x in P, |H x| ∂ν) = (∫ x in Q, |h x| ∂ρ) := by
  have h₁ : EqOn (fun x => H (θ x.1, x.2) * |j x.1|) h Q := he
  have h₂ : EqOn (fun x => |H (θ x.1, x.2)| * |j x.1|) (fun x => |h x|) Q := by
    intro x hx
    change |H (θ x.1, x.2)| * |j x.1| = |h x|
    rw [← he x hx, abs_mul, abs_abs]
  obtain ⟨hi, hv⟩ := hchange H
  obtain ⟨hai, hav⟩ := hchange (fun x => |H x|)
  exact ⟨hi.trans (integrableOn_congr_fun h₁ hQ),
    hv.trans (setIntegral_congr_fun hQ h₁),
    hai.trans (integrableOn_congr_fun h₂ hQ),
    hav.trans (setIntegral_congr_fun hQ h₂)⟩

private theorem totalized_image
    {K : Representative} (d : ImmersedDisk K) (p₀ : PuncturedSource d)
    (θ : PuncturedSource d → E) (C : Set (PuncturedSource d)) :
    (θ ∘ properSourceTotalization d p₀) ''
      ((Subtype.val : PuncturedSource d → E) '' C) = θ '' C := by
  ext y
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, (congrArg θ (properSourceTotalization_coe d p₀ p)).symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.val, ⟨p, hp, rfl⟩, congrArg θ (properSourceTotalization_coe d p₀ p)⟩

/-- Transport the physical normal row on the actual complex unit disk.
The final specialization keeps the order of the radial and base factors
used by the normalized punctured coefficient and the disjoint source sum. -/
theorem the_corrected_physical_chart_curl_transfers_to_the_complex_unit_disk :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ b₀ : (q : Completion.Ambient d) → TangentSpace (𝓡 4) q →L[ℝ] ℝ,
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 4) (Completion.Ambient d) => b₀ z.proj z.2) →
    ∀ (Ω : ∀ q : Completion.Surface d,
        TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
      (α : ProperSourceTwoForm d), readsActualCurvature d Ω α →
    ∀ (W : Completion.Surface d → Set (Model 2))
      (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ)
      (a : Completion.Surface d), IsOpen (W a) →
    (∀ y ∈ W a, A a y = CompletionScalarNormalReadout.chartConnection d a y) →
    ∀ (omegaReal : ℝ) (C : Set (PuncturedSource d)), C ⊆ goodCorePatch d a →
    let χ := CompletionOrientedNormalFrame.surfaceChart d a
    let θ := χ.symm ∘ Completion.surfaceCore d
    MapsTo θ C (W a) →
    let B := θ '' C
    let L := Completion.surfaceMap d ∘ χ
    let F := Completion.surfaceMap d ∘ Completion.surfaceCore d
    let bChart := fun x : Model 2 => (b₀ (L x)).comp
      ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L x).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)
    let b := fun p : PuncturedSource d => (b₀ (F p)).comp (mfderiv (𝓡∂ 2) (𝓡 4) F p)
    let Db := properSourceIntrinsicExteriorDerivative d b
    let D := fun p : PuncturedSource d => (mvfderiv (𝓡∂ 2) θ p).comp
      (properSourceInclusionEquiv d p).symm.toContinuousLinearMap
    let t := fun y : Model 2 =>
      let H := (mfderiv 𝓘(ℝ,Model 2) (𝓡 2) χ y).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
      G.surfaceOrientation.topForm (χ y) (fun i => H (basis2 i))
    let u := fun y => normalCurvatureRead bChart y - omegaReal * normalCurvatureRead (A a) y
    let F₀ := fun y => Real.sign (t y) * u y
    let f := fun p => properSourceFormRatio d p (Db p) - omegaReal * properSourceFormRatio d p (α p)
    let μ := properSourceAreaMeasure d
    MeasurableSet C →
    let U := Metric.closedBall (0 : ℂ) 1
    let ν := (volume : Measure (Model 2)).prod (volume : Measure ℂ)
    let ρ := μ.prod (volume : Measure ℂ)
    MeasurableSet B ∧ B ⊆ W a ∧ B ⊆ χ.source ∧
    (∀ y ∈ B, t y ≠ 0 ∧ F₀ y = u y * Real.sign (t y) ∧ |F₀ y| = |u y|) ∧
    (∀ p ∈ C, F₀ (θ p) * |(D p).det| = f p) ∧
    (IntegrableOn F₀ B ↔ IntegrableOn f C μ) ∧
    (∫ y in B, F₀ y) = (∫ p in C, f p ∂μ) ∧
    (∀ g : Model 2 × ℂ → ℝ,
      (IntegrableOn g (B ×ˢ U) ν ↔
        IntegrableOn (fun x => g (θ x.1, x.2) * |(D x.1).det|) (C ×ˢ U) ρ) ∧
      (∫ x in B ×ˢ U, g x ∂ν) =
        ∫ x in C ×ˢ U, g (θ x.1, x.2) * |(D x.1).det| ∂ρ) ∧
    (∀ (c : ℝ) (k : ℂ → ℝ),
      let H := fun x : Model 2 × ℂ => c * F₀ x.1 * k x.2
      let h := fun x : PuncturedSource d × ℂ => c * f x.1 * k x.2
      (IntegrableOn H (B ×ˢ U) ν ↔ IntegrableOn h (C ×ˢ U) ρ) ∧
      (∫ x in B ×ˢ U, H x ∂ν) = (∫ x in C ×ˢ U, h x ∂ρ) ∧
      (IntegrableOn (fun x => |H x|) (B ×ˢ U) ν ↔
        IntegrableOn (fun x => |h x|) (C ×ˢ U) ρ) ∧
      (∫ x in B ×ˢ U, |H x| ∂ν) = (∫ x in C ×ˢ U, |h x| ∂ρ)) ∧
    ∀ (R : ℝ) (ψ₀ : ℝ → ℝ),
      let k := fun z : ℂ => R ^ 2 * (deriv ψ₀ (R * ‖z‖) / (R * ‖z‖))
      let H := fun x : Model 2 × ℂ => F₀ x.1 * omegaReal / (4 * Real.pi ^ 2) * k x.2
      let h := fun x : PuncturedSource d × ℂ => f x.1 * omegaReal / (4 * Real.pi ^ 2) * k x.2
      (IntegrableOn H (B ×ˢ U) ν ↔ IntegrableOn h (C ×ˢ U) ρ) ∧
      (∫ x in B ×ˢ U, H x ∂ν) = (∫ x in C ×ˢ U, h x ∂ρ) ∧
      (IntegrableOn (fun x => |H x|) (B ×ˢ U) ν ↔
        IntegrableOn (fun x => |h x|) (C ×ˢ U) ρ) ∧
      (∫ x in B ×ˢ U, |H x| ∂ν) = (∫ x in C ×ˢ U, |h x| ∂ρ) ∧
      (0 < R →
        let Z := {z : Model 4 | ASDGeometry.baseCoordinates z ∈ B ∧
          0 < ASDGeometry.normalRadius z ∧ ASDGeometry.normalRadius z ≤ R}
        let v := fun z : Model 4 =>
          omegaReal / (4 * Real.pi ^ 2) *
            (deriv ψ₀ (ASDGeometry.normalRadius z) / ASDGeometry.normalRadius z) *
            u (ASDGeometry.baseCoordinates z)
        let ε := fun z : Model 4 => Real.sign (t (ASDGeometry.baseCoordinates z))
        MeasurableSet Z ∧
        (IntegrableOn (fun z => v z * ε z) Z ↔ IntegrableOn h (C ×ˢ U) ρ) ∧
        (∫ z in Z, v z * ε z) = (∫ x in C ×ˢ U, h x ∂ρ) ∧
        (IntegrableOn (fun z => |v z|) Z ↔
          IntegrableOn (fun x => |h x|) (C ×ˢ U) ρ) ∧
        (∫ z in Z, |v z|) = (∫ x in C ×ˢ U, |h x| ∂ρ) ∧
        ∀ (q J : Model 4 → ℝ),
          (∀ z ∈ Z, q z * |J z| = v z * ε z) →
          (IntegrableOn (fun z => q z * |J z|) Z ↔ IntegrableOn h (C ×ˢ U) ρ) ∧
          (∫ z in Z, q z * |J z|) = (∫ x in C ×ˢ U, h x ∂ρ) ∧
          (IntegrableOn (fun z => |q z| * |J z|) Z ↔
            IntegrableOn (fun x => |h x|) (C ×ˢ U) ρ) ∧
          (∫ z in Z, |q z| * |J z|) = (∫ x in C ×ˢ U, |h x| ∂ρ)) := by
  intro K d G b₀ hb Ω α hΩ W A a hW hA omegaReal C hC χ θ hθ B L F bChart b Db D t u F₀ f μ hm U ν ρ
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  have hM :=
    the_corrected_physical_chart_curl_reads_the_actual_signed_source_density
      d b₀ hb Ω α hΩ W A a hW hA omegaReal C hC hθ
  have hB : B ⊆ W a := hM.1
  have horient : ∀ y ∈ B,
      t y ≠ 0 ∧ F₀ y = u y * Real.sign (t y) ∧ |F₀ y| = |u y| := hM.2.1
  have he : EqOn (fun p => F₀ (θ p) * |(D p).det|) f C := hM.2.2.1
  let p₀ := outerSourceCircle d 1
  obtain ⟨hmb, _, hsource, _, hreal, _, _, _, _, hprod⟩ :=
    physical_core_chart_transfers_its_actual_area_and_disk_integrals d a p₀ C hm hC B
      (totalized_image d p₀ θ C)
  have hi : IntegrableOn F₀ B ↔ IntegrableOn f C μ :=
    (hreal F₀).1.trans (integrableOn_congr_fun he hm)
  have hv : (∫ y in B, F₀ y) = (∫ p in C, f p ∂μ) :=
    (hreal F₀).2.trans (setIntegral_congr_fun hm he)
  let _ : SigmaFinite μ := source_sigma_finite d
  let j := fun p => (D p).det
  have hU : MeasurableSet U := Metric.isClosed_closedBall.measurableSet
  have hQ : MeasurableSet (C ×ˢ U) := hm.prod hU
  have hcomplex : ∀ g : E × ℂ → ℝ,
      (IntegrableOn g (B ×ˢ U) ν ↔
        IntegrableOn (fun x => g (θ x.1, x.2) * |j x.1|) (C ×ˢ U) ρ) ∧
      (∫ x in B ×ˢ U, g x ∂ν) =
        ∫ x in C ×ˢ U, g (θ x.1, x.2) * |j x.1| ∂ρ :=
    transfer_complex_tests μ C B θ j (fun T hT => (hprod T hT).2.2.1) U hU
  have hpair := transfer_pair ρ ν (B ×ˢ U) (C ×ˢ U) hQ θ j hcomplex
  refine ⟨hmb, hB, hsource, horient, hM.2.2.1, hi, hv, hcomplex, ?_, ?_⟩
  · intro c k H h
    apply hpair H h
    intro x hx
    have hx' : F₀ (θ x.1) * |j x.1| = f x.1 := he hx.1
    change c * F₀ (θ x.1) * k x.2 * |j x.1| = c * f x.1 * k x.2
    rw [← hx']
    ring
  · intro R ψ₀ k H h
    have hh : ∀ x ∈ C ×ˢ U, H (θ x.1, x.2) * |j x.1| = h x := by
      intro x hx
      have hx' : F₀ (θ x.1) * |j x.1| = f x.1 := he hx.1
      change F₀ (θ x.1) * omegaReal / (4 * Real.pi ^ 2) * k x.2 * |j x.1| =
        f x.1 * omegaReal / (4 * Real.pi ^ 2) * k x.2
      rw [← hx']
      ring
    obtain ⟨hiH, hvH, haiH, havH⟩ := hpair H h hh
    refine ⟨hiH, hvH, haiH, havH, ?_⟩
    intro hR Z v ε
    obtain ⟨hZ, _, _, _, _, hcoeff⟩ :=
      the_punctured_normal_coefficient_normalizes_on_the_closed_unit_disk d B R hmb hR
    obtain ⟨_, _, _, _, _, hfix, hchart⟩ := hcoeff omegaReal ψ₀ F₀
    obtain ⟨heq, _, h₁, h₂, h₃, h₄⟩ :=
      hfix u t (fun y hy => (horient y hy).2.1) (fun y hy => (horient y hy).1)
    refine ⟨hZ, h₁.trans hiH, h₃.trans hvH, h₂.trans haiH, h₄.trans havH, ?_⟩
    intro q J hq
    have hq' : ∀ z ∈ Z, q z * |J z| =
        omegaReal / (4 * Real.pi ^ 2) *
          (deriv ψ₀ (ASDGeometry.normalRadius z) / ASDGeometry.normalRadius z) *
          F₀ (ASDGeometry.baseCoordinates z) := by
      intro z hz
      exact (hq z hz).trans (heq hz)
    obtain ⟨hq₁, hq₂, hq₃, hq₄⟩ := hchart q J hq'
    exact ⟨hq₁.trans hiH, hq₃.trans hvH, hq₂.trans haiH, hq₄.trans havH⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ b₀ : (q : Completion.Ambient d) → TangentSpace (𝓡 4) q →L[ℝ] ℝ,
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 4) (Completion.Ambient d) => b₀ z.proj z.2) →
    ∀ (Ω : ∀ q : Completion.Surface d,
        TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
      (α : ProperSourceTwoForm d), readsActualCurvature d Ω α →
    ∀ (W : Completion.Surface d → Set (Model 2))
      (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ)
      (a : Completion.Surface d), IsOpen (W a) →
    (∀ y ∈ W a, A a y = CompletionScalarNormalReadout.chartConnection d a y) →
    ∀ (omegaReal : ℝ) (C : Set (PuncturedSource d)), C ⊆ goodCorePatch d a →
    let χ := CompletionOrientedNormalFrame.surfaceChart d a
    let θ := χ.symm ∘ Completion.surfaceCore d
    MapsTo θ C (W a) →
    let B := θ '' C
    let L := Completion.surfaceMap d ∘ χ
    let F := Completion.surfaceMap d ∘ Completion.surfaceCore d
    let bChart := fun x : Model 2 => (b₀ (L x)).comp
      ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L x).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)
    let b := fun p : PuncturedSource d => (b₀ (F p)).comp (mfderiv (𝓡∂ 2) (𝓡 4) F p)
    let Db := properSourceIntrinsicExteriorDerivative d b
    let D := fun p : PuncturedSource d => (mvfderiv (𝓡∂ 2) θ p).comp
      (properSourceInclusionEquiv d p).symm.toContinuousLinearMap
    let t := fun y : Model 2 =>
      let H := (mfderiv 𝓘(ℝ,Model 2) (𝓡 2) χ y).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
      G.surfaceOrientation.topForm (χ y) (fun i => H (basis2 i))
    let u := fun y => normalCurvatureRead bChart y - omegaReal * normalCurvatureRead (A a) y
    let F₀ := fun y => Real.sign (t y) * u y
    let f := fun p => properSourceFormRatio d p (Db p) - omegaReal * properSourceFormRatio d p (α p)
    let μ := properSourceAreaMeasure d
    MeasurableSet C →
    let U := Metric.closedBall (0 : ℂ) 1
    let ν := (volume : Measure (Model 2)).prod (volume : Measure ℂ)
    let ρ := μ.prod (volume : Measure ℂ)
    MeasurableSet B ∧ B ⊆ W a ∧ B ⊆ χ.source ∧
    (∀ y ∈ B, t y ≠ 0 ∧ F₀ y = u y * Real.sign (t y) ∧ |F₀ y| = |u y|) ∧
    (∀ p ∈ C, F₀ (θ p) * |(D p).det| = f p) ∧
    (IntegrableOn F₀ B ↔ IntegrableOn f C μ) ∧
    (∫ y in B, F₀ y) = (∫ p in C, f p ∂μ) ∧
    (∀ g : Model 2 × ℂ → ℝ,
      (IntegrableOn g (B ×ˢ U) ν ↔
        IntegrableOn (fun x => g (θ x.1, x.2) * |(D x.1).det|) (C ×ˢ U) ρ) ∧
      (∫ x in B ×ˢ U, g x ∂ν) =
        ∫ x in C ×ˢ U, g (θ x.1, x.2) * |(D x.1).det| ∂ρ) ∧
    (∀ (c : ℝ) (k : ℂ → ℝ),
      let H := fun x : Model 2 × ℂ => c * F₀ x.1 * k x.2
      let h := fun x : PuncturedSource d × ℂ => c * f x.1 * k x.2
      (IntegrableOn H (B ×ˢ U) ν ↔ IntegrableOn h (C ×ˢ U) ρ) ∧
      (∫ x in B ×ˢ U, H x ∂ν) = (∫ x in C ×ˢ U, h x ∂ρ) ∧
      (IntegrableOn (fun x => |H x|) (B ×ˢ U) ν ↔
        IntegrableOn (fun x => |h x|) (C ×ˢ U) ρ) ∧
      (∫ x in B ×ˢ U, |H x| ∂ν) = (∫ x in C ×ˢ U, |h x| ∂ρ)) ∧
    ∀ (R : ℝ) (ψ₀ : ℝ → ℝ),
      let k := fun z : ℂ => R ^ 2 * (deriv ψ₀ (R * ‖z‖) / (R * ‖z‖))
      let H := fun x : Model 2 × ℂ => F₀ x.1 * omegaReal / (4 * Real.pi ^ 2) * k x.2
      let h := fun x : PuncturedSource d × ℂ => f x.1 * omegaReal / (4 * Real.pi ^ 2) * k x.2
      (IntegrableOn H (B ×ˢ U) ν ↔ IntegrableOn h (C ×ˢ U) ρ) ∧
      (∫ x in B ×ˢ U, H x ∂ν) = (∫ x in C ×ˢ U, h x ∂ρ) ∧
      (IntegrableOn (fun x => |H x|) (B ×ˢ U) ν ↔
        IntegrableOn (fun x => |h x|) (C ×ˢ U) ρ) ∧
      (∫ x in B ×ˢ U, |H x| ∂ν) = (∫ x in C ×ˢ U, |h x| ∂ρ) ∧
      (0 < R →
        let Z := {z : Model 4 | ASDGeometry.baseCoordinates z ∈ B ∧
          0 < ASDGeometry.normalRadius z ∧ ASDGeometry.normalRadius z ≤ R}
        let v := fun z : Model 4 =>
          omegaReal / (4 * Real.pi ^ 2) *
            (deriv ψ₀ (ASDGeometry.normalRadius z) / ASDGeometry.normalRadius z) *
            u (ASDGeometry.baseCoordinates z)
        let ε := fun z : Model 4 => Real.sign (t (ASDGeometry.baseCoordinates z))
        MeasurableSet Z ∧
        (IntegrableOn (fun z => v z * ε z) Z ↔ IntegrableOn h (C ×ˢ U) ρ) ∧
        (∫ z in Z, v z * ε z) = (∫ x in C ×ˢ U, h x ∂ρ) ∧
        (IntegrableOn (fun z => |v z|) Z ↔
          IntegrableOn (fun x => |h x|) (C ×ˢ U) ρ) ∧
        (∫ z in Z, |v z|) = (∫ x in C ×ˢ U, |h x| ∂ρ) ∧
        ∀ (q J : Model 4 → ℝ),
          (∀ z ∈ Z, q z * |J z| = v z * ε z) →
          (IntegrableOn (fun z => q z * |J z|) Z ↔ IntegrableOn h (C ×ˢ U) ρ) ∧
          (∫ z in Z, q z * |J z|) = (∫ x in C ×ˢ U, h x ∂ρ) ∧
          (IntegrableOn (fun z => |q z| * |J z|) Z ↔
            IntegrableOn (fun x => |h x|) (C ×ˢ U) ρ) ∧
          (∫ z in Z, |q z| * |J z|) = (∫ x in C ×ˢ U, |h x| ∂ρ)) := the_corrected_physical_chart_curl_transfers_to_the_complex_unit_disk

end KnotHolonomy.ProofExecution20261113.OriginalTheCorrectedPhysicalChartCurlTransfersToTheComplexUnitDisk
