import KnotHolonomy.ProofExecution20261113.OriginalCorrectedChartCurlNormalizesOnTheCoreImageUnitDisk
import KnotHolonomy.ProofExecution20261113.OriginalTheCorrectedPhysicalChartCurlTransfersToTheComplexUnitDisk

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000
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
open OriginalNativeAngularCurvatureSquareHasItsActualNormalFiberChernCoefficient (normalCurvatureRead)
open KnotHolonomy.FullContracts20261013.ASDGeometry (baseCoordinates normalRadius)
open OriginalCorrectedChartCurlHasItsSignedProperSourceCoefficient
open OriginalCorrectedChartCurlNormalizesOnTheCoreImageUnitDisk
open OriginalTheCorrectedPhysicalChartCurlTransfersToTheComplexUnitDisk

namespace KnotHolonomy.ProofExecution20261113.OriginalCorrectedPhysicalTubesTransferTheirSignedAndAbsoluteIntegralsToTheProperSource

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


private theorem separate_signed_integral
    {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (C : Set X) (Z : Set ℂ) (f : X → ℝ) (k : ℂ → ℝ) (omega : ℝ) :
    (∫ x in C ×ˢ Z, f x.1 * omega / (4 * Real.pi ^ 2) * k x.2
      ∂μ.prod (volume : Measure ℂ)) =
      (∫ p in C, f p ∂μ) * omega / (4 * Real.pi ^ 2) * (∫ z in Z, k z) := by
  let g := fun p => f p * omega / (4 * Real.pi ^ 2)
  have hg : (∫ p in C, g p ∂μ) = (∫ p in C, f p ∂μ) * omega / (4 * Real.pi ^ 2) := by
    unfold g
    rw [integral_div, integral_mul_const]
  exact (setIntegral_prod_mul (μ := μ) (ν := volume) g k C Z).trans
    (congrArg (fun v => v * (∫ z in Z, k z)) hg)

private theorem separate_absolute_integral
    {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (C : Set X) (Z : Set ℂ) (f : X → ℝ) (k : ℂ → ℝ) (omega : ℝ) :
    (∫ x in C ×ˢ Z, |f x.1 * omega / (4 * Real.pi ^ 2) * k x.2|
      ∂μ.prod (volume : Measure ℂ)) =
      (∫ p in C, |f p| ∂μ) * |omega| / (4 * Real.pi ^ 2) * (∫ z in Z, |k z|) := by
  have hden : |(4 : ℝ) * Real.pi ^ 2| = 4 * Real.pi ^ 2 :=
    abs_of_nonneg (by positivity)
  have he : (fun x : X × ℂ => |f x.1 * omega / (4 * Real.pi ^ 2) * k x.2|) =
      (fun x => |f x.1| * |omega| / (4 * Real.pi ^ 2) * |k x.2|) := by
    funext x
    rw [abs_mul, abs_div, abs_mul, hden]
  rw [he]
  exact separate_signed_integral μ C Z (fun p => |f p|) (fun z => |k z|) |omega|

private theorem product_integrability
    {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (C : Set X) (Z : Set ℂ) (f : X → ℝ) (k : ℂ → ℝ) (omega : ℝ)
    (hf : IntegrableOn f C μ) (hk : IntegrableOn k Z) :
    IntegrableOn (fun x : X × ℂ => f x.1 * omega / (4 * Real.pi ^ 2) * k x.2)
      (C ×ˢ Z) (μ.prod volume) := by
  have hg : Integrable (fun p => f p * omega / (4 * Real.pi ^ 2)) (μ.restrict C) :=
    (hf.integrable.mul_const omega).div_const _
  rw [IntegrableOn, ← Measure.prod_restrict]
  exact hg.mul_prod hk.integrable

-- The rectangle is restricted on the chart side.  Pulling back the
-- signed test and its absolute value only requires equality on C × Z.
private theorem pull_disk_tests
    {X : Type} [MeasurableSpace X] (ν : Measure (X × ℂ))
    (B : Set E) (C : Set X) (Z : Set ℂ) (hm : MeasurableSet C) (hz : MeasurableSet Z)
    (θ : X → E) (j : X → ℝ) (H : E × ℂ → ℝ) (h : X × ℂ → ℝ)
    (he : ∀ x ∈ C ×ˢ Z, H (θ x.1, x.2) * |j x.1| = h x)
    (hchange : ∀ g : E × ℂ → ℝ,
      (IntegrableOn g (B ×ˢ Z) ((volume : Measure E).prod volume) ↔
        IntegrableOn (fun x => g (θ x.1, x.2) * |j x.1|) (C ×ˢ Z) ν) ∧
      (∫ x in B ×ˢ Z, g x ∂(volume : Measure E).prod volume) =
        ∫ x in C ×ˢ Z, g (θ x.1, x.2) * |j x.1| ∂ν) :
    let μBZ := (volume.restrict B).prod (volume.restrict Z)
    (Integrable H μBZ ↔ IntegrableOn h (C ×ˢ Z) ν) ∧
    (Integrable (fun x => |H x|) μBZ ↔ IntegrableOn (fun x => |h x|) (C ×ˢ Z) ν) ∧
    (∫ x, H x ∂μBZ) = (∫ x in C ×ˢ Z, h x ∂ν) ∧
    (∫ x, |H x| ∂μBZ) = (∫ x in C ×ˢ Z, |h x| ∂ν) := by
  intro μBZ
  have hν : μBZ = ((volume : Measure E).prod volume).restrict (B ×ˢ Z) :=
    Measure.prod_restrict B Z
  have heq : EqOn (fun x => H (θ x.1, x.2) * |j x.1|) h (C ×ˢ Z) :=
    fun {x} hx => he x hx
  have habs : EqOn (fun x => |H (θ x.1, x.2)| * |j x.1|) (fun x => |h x|) (C ×ˢ Z) := by
    intro x hx
    change |H (θ x.1, x.2)| * |j x.1| = |h x|
    rw [← he x hx, abs_mul, abs_abs]
  obtain ⟨hi, hs⟩ := hchange H
  obtain ⟨ha, ht⟩ := hchange (fun x => |H x|)
  rw [hν]
  exact ⟨hi.trans (integrableOn_congr_fun heq (hm.prod hz)),
    ha.trans (integrableOn_congr_fun habs (hm.prod hz)),
    hs.trans (setIntegral_congr_fun (hm.prod hz) heq),
    ht.trans (setIntegral_congr_fun (hm.prod hz) habs)⟩


-- The chart comparison yields equality of the two source densities
-- before multiplication by the radial kernel. This also works at zero
-- angular weight and at every zero of the kernel.
private theorem replace_source_density
    {X : Type} [MeasurableSpace X] (μ : Measure X)
    (C : Set X) (Z : Set ℂ) (hm : MeasurableSet C) (hz : MeasurableSet Z)
    (f g : X → ℝ) (he : EqOn f g C) (omega : ℝ) (k : ℂ → ℝ) :
    let ν := μ.prod (volume : Measure ℂ)
    let h := fun x : X × ℂ => f x.1 * omega / (4 * Real.pi ^ 2) * k x.2
    let h' := fun x : X × ℂ => g x.1 * omega / (4 * Real.pi ^ 2) * k x.2
    EqOn h h' (C ×ˢ Z) ∧
    (IntegrableOn h (C ×ˢ Z) ν ↔ IntegrableOn h' (C ×ˢ Z) ν) ∧
    (IntegrableOn (fun x => |h x|) (C ×ˢ Z) ν ↔
      IntegrableOn (fun x => |h' x|) (C ×ˢ Z) ν) ∧
    (∫ x in C ×ˢ Z, h x ∂ν) = (∫ x in C ×ˢ Z, h' x ∂ν) ∧
    (∫ x in C ×ˢ Z, |h x| ∂ν) = (∫ x in C ×ˢ Z, |h' x| ∂ν) := by
  intro ν h h'
  have hp : EqOn h h' (C ×ˢ Z) := by
    intro x hx
    exact congrArg (fun v => v * omega / (4 * Real.pi ^ 2) * k x.2) (he hx.1)
  have ha : EqOn (fun x => |h x|) (fun x => |h' x|) (C ×ˢ Z) := by
    intro x hx
    exact congrArg (fun v : ℝ => |v|) (hp hx)
  have hrect := hm.prod hz
  exact ⟨hp, integrableOn_congr_fun hp hrect, integrableOn_congr_fun ha hrect,
    setIntegral_congr_fun hrect hp, setIntegral_congr_fun hrect ha⟩


private theorem disk_mass_bound
    {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (C : Set X) (Z : Set ℂ) (f : X → ℝ) (k : ℂ → ℝ) (omega : ℝ)
    (P Q : ℝ) (hP : (∫ p in C, |f p| ∂μ) ≤ P) (hQ : (∫ z in Z, |k z|) ≤ Q) :
    let ν := μ.prod (volume : Measure ℂ)
    let h := fun x : X × ℂ => f x.1 * omega / (4 * Real.pi ^ 2) * k x.2
    |∫ x in C ×ˢ Z, h x ∂ν| ≤ (∫ x in C ×ˢ Z, |h x| ∂ν) ∧
    (∫ x in C ×ˢ Z, |h x| ∂ν) ≤ P * |omega| / (4 * Real.pi ^ 2) * Q := by
  intro ν h
  have hf : 0 ≤ (∫ p in C, |f p| ∂μ) := integral_nonneg (fun _ => abs_nonneg _)
  have hk : 0 ≤ (∫ z in Z, |k z|) := integral_nonneg (fun _ => abs_nonneg _)
  have hp : 0 ≤ P := hf.trans hP
  refine ⟨abs_integral_le_integral_abs, ?_⟩
  apply le_trans (separate_absolute_integral μ C Z f k omega).le
  have hscale : (∫ p in C, |f p| ∂μ) * |omega| / (4 * Real.pi ^ 2) ≤
      P * |omega| / (4 * Real.pi ^ 2) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hP (abs_nonneg _)) (by positivity)
  exact mul_le_mul hscale hQ hk (div_nonneg (mul_nonneg hp (abs_nonneg _)) (by positivity))

theorem corrected_physical_tubes_transfer_their_signed_and_absolute_integrals_to_the_proper_source :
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
    ∀ (a : Completion.Surface d) (W : Set (Model 2))
      (A : Model 2 → Model 2 →L[ℝ] ℝ) (omega : ℝ),
    let χ := CompletionOrientedNormalFrame.surfaceChart d a
    let A₀ := CompletionScalarNormalReadout.chartConnection d a
    IsOpen W → W ⊆ χ.source → EqOn A A₀ W →
    let L := Completion.surfaceMap d ∘ χ
    let b := fun x : Model 2 => (b₀ (L x)).comp
      ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L x).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)
    let b' := fun x => b x - omega • A x
    let T := fun x => G.surfaceOrientation.topForm (χ x)
      (fun i => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
        (EuclideanSpace.basisFun (Fin 2) ℝ i))
    let ε := fun x => Real.sign (T x)
    let θ := χ.symm ∘ Completion.surfaceCore d
    let F := Completion.surfaceMap d ∘ Completion.surfaceCore d
    let bS := fun p : PuncturedSource d => (b₀ (F p)).comp (mfderiv (𝓡∂ 2) (𝓡 4) F p)
    let Db := properSourceIntrinsicExteriorDerivative d bS
    let f := fun p => properSourceFormRatio d p (Db p) -
      omega * properSourceFormRatio d p (α p)
    let μ := properSourceAreaMeasure d
    ∀ (D : Set (Model 2)) (R : ℝ) (ψ₀ : ℝ → ℝ),
    MeasurableSet D → D ⊆ W → 0 < R → (∀ x ∈ D, T x ≠ 0) →
    ∀ C ⊆ goodCorePatch d a, MeasurableSet C →
    let B := θ '' C
    B = D ∩ χ ⁻¹' range (Completion.surfaceCore d) →
    (∀ x ∈ D, χ x ∉ range (Completion.surfaceCore d) → normalCurvatureRead b' x = 0) →
    let U := {z : Model 4 | baseCoordinates z ∈ D ∧
      0 < normalRadius z ∧ normalRadius z ≤ R}
    let σ := fun z : Model 4 => ε (baseCoordinates z)
    let r := fun z : Model 4 =>
      omega / (4 * Real.pi ^ 2) * (deriv ψ₀ (normalRadius z) / normalRadius z)
    let c := fun z => r z * normalCurvatureRead b' (baseCoordinates z)
    let k := fun z : ℂ => R ^ 2 * (deriv ψ₀ (R * ‖z‖) / (R * ‖z‖))
    let Z := Metric.closedBall (0 : ℂ) 1
    let ν := μ.prod (volume : Measure ℂ)
    let h := fun x : PuncturedSource d × ℂ => f x.1 * omega / (4 * Real.pi ^ 2) * k x.2
    MeasurableSet U ∧ MeasurableSet B ∧ MapsTo θ C W ∧
    (IntegrableOn (fun z => c z * σ z) U ↔ IntegrableOn h (C ×ˢ Z) ν) ∧
    (IntegrableOn (fun z => |c z|) U ↔ IntegrableOn (fun x => |h x|) (C ×ˢ Z) ν) ∧
    (∫ z in U, c z * σ z) = (∫ x in C ×ˢ Z, h x ∂ν) ∧
    (∫ z in U, |c z|) = (∫ x in C ×ˢ Z, |h x| ∂ν) ∧
    (∫ x in C ×ˢ Z, h x ∂ν) =
      (∫ p in C, f p ∂μ) * omega / (4 * Real.pi ^ 2) * (∫ z in Z, k z) ∧
    (∫ x in C ×ˢ Z, |h x| ∂ν) =
      (∫ p in C, |f p| ∂μ) * |omega| / (4 * Real.pi ^ 2) * (∫ z in Z, |k z|) ∧
    (IntegrableOn f C μ → IntegrableOn k Z → IntegrableOn h (C ×ˢ Z) ν) ∧
    (ProperSourceFormIntegrable d α →
      IntegrableOn f C μ ∧
      (∫ p in C, f p ∂μ) =
        (∫ p in C, properSourceFormRatio d p (Db p) ∂μ) -
          omega * (∫ p in C, properSourceFormRatio d p (α p) ∂μ)) ∧
    (∀ P Q : ℝ, (∫ p in C, |f p| ∂μ) ≤ P → (∫ z in Z, |k z|) ≤ Q →
      |∫ z in U, c z * σ z| ≤ (∫ z in U, |c z|) ∧
      (∫ z in U, |c z|) ≤ P * |omega| / (4 * Real.pi ^ 2) * Q) ∧
    (∀ (Ω' : ∀ q : Completion.Surface d,
        TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
      (α' : ProperSourceTwoForm d), readsActualCurvature d Ω' α' →
      let f' := fun p => properSourceFormRatio d p (Db p) -
        omega * properSourceFormRatio d p (α' p)
      let h' := fun x : PuncturedSource d × ℂ => f' x.1 * omega / (4 * Real.pi ^ 2) * k x.2
      EqOn f f' C ∧ EqOn h h' (C ×ˢ Z) ∧
      (IntegrableOn h (C ×ˢ Z) ν ↔ IntegrableOn h' (C ×ˢ Z) ν) ∧
      (IntegrableOn (fun x => |h x|) (C ×ˢ Z) ν ↔
        IntegrableOn (fun x => |h' x|) (C ×ˢ Z) ν) ∧
      (∫ x in C ×ˢ Z, h x ∂ν) = (∫ x in C ×ˢ Z, h' x ∂ν) ∧
      (∫ x in C ×ˢ Z, |h x| ∂ν) = (∫ x in C ×ˢ Z, |h' x| ∂ν)) ∧
    ∀ j J : Model 4 → ℝ, (∀ z ∈ U, j z * |J z| = c z * σ z) →
      (IntegrableOn (fun z => j z * |J z|) U ↔ IntegrableOn h (C ×ˢ Z) ν) ∧
      (IntegrableOn (fun z => |j z| * |J z|) U ↔
        IntegrableOn (fun x => |h x|) (C ×ˢ Z) ν) ∧
      (∫ z in U, j z * |J z|) = (∫ x in C ×ˢ Z, h x ∂ν) ∧
      (∫ z in U, |j z| * |J z|) = (∫ x in C ×ˢ Z, |h x| ∂ν) := by
  intro K d G b₀ hb Ω α hΩ a W A omega χ A₀ hW hsource hA
    L b b' T ε θ F bS Db f μ D R ψ₀ hD hDW hR hT C hc hm B hB hZero U σ r c k Z ν h
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  let K₀ := fun x => normalCurvatureRead b x - omega * normalCurvatureRead A₀ x
  let H := fun x : E × ℂ => (ε x.1 * K₀ x.1) * omega / (4 * Real.pi ^ 2) * k x.2
  let J₀ := fun p : PuncturedSource d => ((mvfderiv (𝓡∂ 2) θ p).comp
    (properSourceInclusionEquiv d p).symm.toContinuousLinearMap).det
  have hchart := corrected_chart_curl_has_its_signed_proper_source_coefficient
    d b₀ hb a W A omega hW hsource hA
  have hK : EqOn (normalCurvatureRead b') K₀ W := hchart.2.1
  have hz (x : E) (hx : x ∈ D) (hn : χ x ∉ range (Completion.surfaceCore d)) :
      K₀ x = 0 := (hK (hDW hx)).symm.trans (hZero x hx hn)
  obtain ⟨hU, _, _, _, _, _, _, _, _, _, _, _, _, _, hrestrict⟩ :=
    corrected_chart_curl_normalizes_on_the_core_image_unit_disk
      d b₀ hb a W A omega hW hsource hA D R ψ₀ hD hDW hR hT
  obtain ⟨hBm, hθ, _, _, _, _, _, _, _, _, _, _, hi, ha, hs, ht, hjac⟩ :=
    hrestrict C hc hm hB hz
  -- Both applications use the very same pullback of the ambient covector.
  -- The first identifies the coefficient, the second moves the measure.
  obtain ⟨hpoint, _, hsourceInt⟩ := hchart.2.2.2.2.2.2 Ω α hΩ
  have hcoef (p : PuncturedSource d) (hp : p ∈ C) :
      ε (θ p) * K₀ (θ p) * |J₀ p| = f p := by
    have hrow := (hpoint p (hc hp) (hθ hp)).2.2.2.2.1
    have he := hK (hθ hp)
    change normalCurvatureRead b' (θ p) = K₀ (θ p) at he
    rw [← he]
    exact hrow
  have hpair (x : PuncturedSource d × ℂ) (hx : x ∈ C ×ˢ Z) :
      H (θ x.1, x.2) * |J₀ x.1| = h x := by
    change ε (θ x.1) * K₀ (θ x.1) * omega / (4 * Real.pi ^ 2) *
      k x.2 * |J₀ x.1| = f x.1 * omega / (4 * Real.pi ^ 2) * k x.2
    rw [← hcoef x.1 hx.1]
    ring
  obtain ⟨_, _, _, _, _, _, _, hchange, _, _⟩ :=
    the_corrected_physical_chart_curl_transfers_to_the_complex_unit_disk
      d b₀ hb Ω α hΩ (fun _ => W) (fun _ => A) a hW (fun _ hy => hA hy)
      omega C hc hθ hm
  have hZm : MeasurableSet Z := Metric.isClosed_closedBall.measurableSet
  obtain ⟨hi', ha', hs', ht'⟩ :=
    pull_disk_tests ν B C Z hm hZm θ J₀ H h hpair hchange
  let _ : SigmaFinite μ := source_sigma_finite d
  refine ⟨hU, hBm, hθ, hi.trans hi', ha.trans ha', hs.trans hs', ht.trans ht',
    separate_signed_integral μ C Z f k omega,
    separate_absolute_integral μ C Z f k omega,
    product_integrability μ C Z f k omega, ?_, ?_, ?_, ?_⟩
  · intro hα
    let g := fun p : PuncturedSource d => (ε (θ p) * normalCurvatureRead b' (θ p)) * |J₀ p|
    have he : EqOn g f C := by
      intro p hp
      exact (hpoint p (hc hp) (hθ hp)).2.2.2.2.1
    obtain ⟨hg, hv, _, _⟩ := hsourceInt C hc hm hθ hα
    exact ⟨(integrableOn_congr_fun he hm).mp hg, (setIntegral_congr_fun hm he).symm.trans hv⟩
  · intro P Q hP hQ
    rw [hs.trans hs', ht.trans ht']
    exact disk_mass_bound μ C Z f k omega P Q hP hQ
  · intro Ω' α' hΩ' f' h'
    have hpoint' := (hchart.2.2.2.2.2.2 Ω' α' hΩ').1
    have he : EqOn f f' C := by
      intro p hp
      have hp₁ := (hpoint p (hc hp) (hθ hp)).2.2.2.2.1
      have hp₂ := (hpoint' p (hc hp) (hθ hp)).2.2.2.2.1
      exact hp₁.symm.trans hp₂
    exact ⟨he, replace_source_density μ C Z hm hZm f f' he omega k⟩
  · intro j J hj
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hjac j J hj
    exact ⟨h₁.trans hi', h₂.trans ha', h₃.trans hs', h₄.trans ht'⟩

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
    ∀ (a : Completion.Surface d) (W : Set (Model 2))
      (A : Model 2 → Model 2 →L[ℝ] ℝ) (omega : ℝ),
    let χ := CompletionOrientedNormalFrame.surfaceChart d a
    let A₀ := CompletionScalarNormalReadout.chartConnection d a
    IsOpen W → W ⊆ χ.source → EqOn A A₀ W →
    let L := Completion.surfaceMap d ∘ χ
    let b := fun x : Model 2 => (b₀ (L x)).comp
      ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L x).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)
    let b' := fun x => b x - omega • A x
    let T := fun x => G.surfaceOrientation.topForm (χ x)
      (fun i => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
        (EuclideanSpace.basisFun (Fin 2) ℝ i))
    let ε := fun x => Real.sign (T x)
    let θ := χ.symm ∘ Completion.surfaceCore d
    let F := Completion.surfaceMap d ∘ Completion.surfaceCore d
    let bS := fun p : PuncturedSource d => (b₀ (F p)).comp (mfderiv (𝓡∂ 2) (𝓡 4) F p)
    let Db := properSourceIntrinsicExteriorDerivative d bS
    let f := fun p => properSourceFormRatio d p (Db p) -
      omega * properSourceFormRatio d p (α p)
    let μ := properSourceAreaMeasure d
    ∀ (D : Set (Model 2)) (R : ℝ) (ψ₀ : ℝ → ℝ),
    MeasurableSet D → D ⊆ W → 0 < R → (∀ x ∈ D, T x ≠ 0) →
    ∀ C ⊆ goodCorePatch d a, MeasurableSet C →
    let B := θ '' C
    B = D ∩ χ ⁻¹' range (Completion.surfaceCore d) →
    (∀ x ∈ D, χ x ∉ range (Completion.surfaceCore d) → normalCurvatureRead b' x = 0) →
    let U := {z : Model 4 | baseCoordinates z ∈ D ∧
      0 < normalRadius z ∧ normalRadius z ≤ R}
    let σ := fun z : Model 4 => ε (baseCoordinates z)
    let r := fun z : Model 4 =>
      omega / (4 * Real.pi ^ 2) * (deriv ψ₀ (normalRadius z) / normalRadius z)
    let c := fun z => r z * normalCurvatureRead b' (baseCoordinates z)
    let k := fun z : ℂ => R ^ 2 * (deriv ψ₀ (R * ‖z‖) / (R * ‖z‖))
    let Z := Metric.closedBall (0 : ℂ) 1
    let ν := μ.prod (volume : Measure ℂ)
    let h := fun x : PuncturedSource d × ℂ => f x.1 * omega / (4 * Real.pi ^ 2) * k x.2
    MeasurableSet U ∧ MeasurableSet B ∧ MapsTo θ C W ∧
    (IntegrableOn (fun z => c z * σ z) U ↔ IntegrableOn h (C ×ˢ Z) ν) ∧
    (IntegrableOn (fun z => |c z|) U ↔ IntegrableOn (fun x => |h x|) (C ×ˢ Z) ν) ∧
    (∫ z in U, c z * σ z) = (∫ x in C ×ˢ Z, h x ∂ν) ∧
    (∫ z in U, |c z|) = (∫ x in C ×ˢ Z, |h x| ∂ν) ∧
    (∫ x in C ×ˢ Z, h x ∂ν) =
      (∫ p in C, f p ∂μ) * omega / (4 * Real.pi ^ 2) * (∫ z in Z, k z) ∧
    (∫ x in C ×ˢ Z, |h x| ∂ν) =
      (∫ p in C, |f p| ∂μ) * |omega| / (4 * Real.pi ^ 2) * (∫ z in Z, |k z|) ∧
    (IntegrableOn f C μ → IntegrableOn k Z → IntegrableOn h (C ×ˢ Z) ν) ∧
    (ProperSourceFormIntegrable d α →
      IntegrableOn f C μ ∧
      (∫ p in C, f p ∂μ) =
        (∫ p in C, properSourceFormRatio d p (Db p) ∂μ) -
          omega * (∫ p in C, properSourceFormRatio d p (α p) ∂μ)) ∧
    (∀ P Q : ℝ, (∫ p in C, |f p| ∂μ) ≤ P → (∫ z in Z, |k z|) ≤ Q →
      |∫ z in U, c z * σ z| ≤ (∫ z in U, |c z|) ∧
      (∫ z in U, |c z|) ≤ P * |omega| / (4 * Real.pi ^ 2) * Q) ∧
    (∀ (Ω' : ∀ q : Completion.Surface d,
        TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
      (α' : ProperSourceTwoForm d), readsActualCurvature d Ω' α' →
      let f' := fun p => properSourceFormRatio d p (Db p) -
        omega * properSourceFormRatio d p (α' p)
      let h' := fun x : PuncturedSource d × ℂ => f' x.1 * omega / (4 * Real.pi ^ 2) * k x.2
      EqOn f f' C ∧ EqOn h h' (C ×ˢ Z) ∧
      (IntegrableOn h (C ×ˢ Z) ν ↔ IntegrableOn h' (C ×ˢ Z) ν) ∧
      (IntegrableOn (fun x => |h x|) (C ×ˢ Z) ν ↔
        IntegrableOn (fun x => |h' x|) (C ×ˢ Z) ν) ∧
      (∫ x in C ×ˢ Z, h x ∂ν) = (∫ x in C ×ˢ Z, h' x ∂ν) ∧
      (∫ x in C ×ˢ Z, |h x| ∂ν) = (∫ x in C ×ˢ Z, |h' x| ∂ν)) ∧
    ∀ j J : Model 4 → ℝ, (∀ z ∈ U, j z * |J z| = c z * σ z) →
      (IntegrableOn (fun z => j z * |J z|) U ↔ IntegrableOn h (C ×ˢ Z) ν) ∧
      (IntegrableOn (fun z => |j z| * |J z|) U ↔
        IntegrableOn (fun x => |h x|) (C ×ˢ Z) ν) ∧
      (∫ z in U, j z * |J z|) = (∫ x in C ×ˢ Z, h x ∂ν) ∧
      (∫ z in U, |j z| * |J z|) = (∫ x in C ×ˢ Z, |h x| ∂ν) := corrected_physical_tubes_transfer_their_signed_and_absolute_integrals_to_the_proper_source

end KnotHolonomy.ProofExecution20261113.OriginalCorrectedPhysicalTubesTransferTheirSignedAndAbsoluteIntegralsToTheProperSource
