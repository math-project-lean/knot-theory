import KnotHolonomy.ProofExecution20261113.OriginalCorrectedChartCurlHasItsSignedProperSourceCoefficient
import KnotHolonomy.ProofExecution20261113.OriginalThePuncturedNormalCoefficientNormalizesOnTheClosedUnitDisk
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoreChartTransfersItsActualAreaAndDiskIntegrals

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 9000000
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
open OriginalThePuncturedNormalCoefficientNormalizesOnTheClosedUnitDisk
open OriginalPhysicalCoreChartTransfersItsActualAreaAndDiskIntegrals

namespace KnotHolonomy.ProofExecution20261113.OriginalCorrectedChartCurlNormalizesOnTheCoreImageUnitDisk

private theorem restrict_zero_extension
    {X : Type} [MeasurableSpace X] (μ : Measure X) (D B : Set X)
    (hD : MeasurableSet D) (hB : MeasurableSet B) (hsub : B ⊆ D)
    (f g : X → ℝ) (he : EqOn f g D) (hz : ∀ x ∈ D, x ∉ B → g x = 0) :
    (IntegrableOn f D μ ↔ IntegrableOn g B μ) ∧
    (∫ x in D, f x ∂μ) = (∫ x in B, g x ∂μ) := by
  have hi : D.indicator f = B.indicator g := by
    funext x
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem (hsub hx), Set.indicator_of_mem hx, he (hsub hx)]
    rw [Set.indicator_of_notMem hx]
    by_cases hd : x ∈ D
    · rw [Set.indicator_of_mem hd, he hd, hz x hd hx]
    rw [Set.indicator_of_notMem hd]
  constructor
  · rw [← integrable_indicator_iff hD, ← integrable_indicator_iff hB, hi]
  · rw [← integral_indicator hD, ← integral_indicator hB, hi]

private theorem restrict_disk
    (D B : Set (Model 2)) (Z : Set ℂ)
    (hD : MeasurableSet D) (hB : MeasurableSet B) (hZ : MeasurableSet Z)
    (hsub : B ⊆ D)
    (F H : Model 2 × ℂ → ℝ) (he : EqOn F H (D ×ˢ Z))
    (hz : ∀ x ∈ D, x ∉ B → ∀ z : ℂ, H (x, z) = 0) :
    let μ := (volume : Measure (Model 2)).prod (volume : Measure ℂ)
    (IntegrableOn F (D ×ˢ Z) μ ↔ IntegrableOn H (B ×ˢ Z) μ) ∧
    (IntegrableOn (fun x => |F x|) (D ×ˢ Z) μ ↔
      IntegrableOn (fun x => |H x|) (B ×ˢ Z) μ) ∧
    (∫ x in D ×ˢ Z, F x ∂μ) = (∫ x in B ×ˢ Z, H x ∂μ) ∧
    (∫ x in D ×ˢ Z, |F x| ∂μ) = (∫ x in B ×ˢ Z, |H x| ∂μ) := by
  intro μ
  have hs : B ×ˢ Z ⊆ D ×ˢ Z := fun _ h => ⟨hsub h.1, h.2⟩
  have hv : ∀ x ∈ D ×ˢ Z, x ∉ B ×ˢ Z → H x = 0 := by
    intro x hx hn
    exact hz x.1 hx.1 (fun h => hn ⟨h, hx.2⟩) x.2
  have ha : EqOn (fun x => |F x|) (fun x => |H x|) (D ×ˢ Z) :=
    fun _ hx => congrArg abs (he hx)
  have hw : ∀ x ∈ D ×ˢ Z, x ∉ B ×ˢ Z → |H x| = 0 := by
    intro x hx hn
    rw [hv x hx hn, abs_zero]
  obtain ⟨hi, hs₁⟩ := restrict_zero_extension μ _ _ (hD.prod hZ) (hB.prod hZ)
    hs F H he hv
  obtain ⟨hi', hs₂⟩ := restrict_zero_extension μ _ _ (hD.prod hZ) (hB.prod hZ)
    hs (fun x => |F x|) (fun x => |H x|) ha hw
  exact ⟨hi, hi', hs₁, hs₂⟩

private theorem disk_measures
    (D B : Set (Model 2)) (Z : Set ℂ) (F H : Model 2 × ℂ → ℝ) :
    let μ := (volume : Measure (Model 2)).prod (volume : Measure ℂ)
    let ν := fun V : Set (Model 2) => (volume.restrict V).prod (volume.restrict Z)
    (IntegrableOn F (D ×ˢ Z) μ ↔ IntegrableOn H (B ×ˢ Z) μ) →
    (IntegrableOn (fun x => |F x|) (D ×ˢ Z) μ ↔
      IntegrableOn (fun x => |H x|) (B ×ˢ Z) μ) →
    (∫ x in D ×ˢ Z, F x ∂μ) = (∫ x in B ×ˢ Z, H x ∂μ) →
    (∫ x in D ×ˢ Z, |F x| ∂μ) = (∫ x in B ×ˢ Z, |H x| ∂μ) →
    (Integrable F (ν D) ↔ Integrable H (ν B)) ∧
    (Integrable (fun x => |F x|) (ν D) ↔ Integrable (fun x => |H x|) (ν B)) ∧
    (∫ x, F x ∂ν D) = (∫ x, H x ∂ν B) ∧
    (∫ x, |F x| ∂ν D) = (∫ x, |H x| ∂ν B) := by
  intro μ ν hi ha hs ht
  have hm (V : Set (Model 2)) : ν V = μ.restrict (V ×ˢ Z) := by
    unfold ν μ
    rw [Measure.prod_restrict]
  rw [hm D, hm B]
  exact ⟨hi, ha, hs, ht⟩

private theorem chart_disk_congr
    (U : Set (Model 4)) (P : Set (Model 2 × ℂ)) (μ : Measure (Model 2 × ℂ))
    (hP : MeasurableSet P) (F H : Model 2 × ℂ → ℝ) (he : EqOn F H P)
    (j J : Model 4 → ℝ)
    (hi : IntegrableOn (fun z => j z * |J z|) U ↔ IntegrableOn F P μ)
    (ha : IntegrableOn (fun z => |j z| * |J z|) U ↔ IntegrableOn (fun x => |F x|) P μ)
    (hs : (∫ z in U, j z * |J z|) = (∫ x in P, F x ∂μ))
    (ht : (∫ z in U, |j z| * |J z|) = (∫ x in P, |F x| ∂μ)) :
    (IntegrableOn (fun z => j z * |J z|) U ↔ IntegrableOn H P μ) ∧
    (IntegrableOn (fun z => |j z| * |J z|) U ↔ IntegrableOn (fun x => |H x|) P μ) ∧
    (∫ z in U, j z * |J z|) = (∫ x in P, H x ∂μ) ∧
    (∫ z in U, |j z| * |J z|) = (∫ x in P, |H x| ∂μ) := by
  have h : EqOn (fun x => |F x|) (fun x => |H x|) P :=
    fun _ hx => congrArg abs (he hx)
  exact ⟨hi.trans (integrableOn_congr_fun he hP),
    ha.trans (integrableOn_congr_fun h hP),
    hs.trans (setIntegral_congr_fun hP he),
    ht.trans (setIntegral_congr_fun hP h)⟩

private theorem core_image_measurable
    {K : Representative} (d : ImmersedDisk K) (a : Completion.Surface d)
    (C : Set (PuncturedSource d)) (hc : C ⊆ goodCorePatch d a)
    (hm : MeasurableSet C) :
    let χ := CompletionOrientedNormalFrame.surfaceChart d a
    let θ := χ.symm ∘ Completion.surfaceCore d
    MeasurableSet (θ '' C) := by
  intro χ θ
  let p₀ := outerSourceCircle d 1
  let τ := properSourceTotalization d p₀
  let ι := (Subtype.val : PuncturedSource d → Model 2)
  have he : (θ ∘ τ) '' (ι '' C) = θ '' C := by
    rw [Set.image_image]
    have hf : (fun p => (θ ∘ τ) (ι p)) = θ := by
      funext p
      exact congrArg θ (properSourceTotalization_coe d p₀ p)
    rw [hf]
  exact (physical_core_chart_transfers_its_actual_area_and_disk_integrals
    d a p₀ C hm hc (θ '' C) he).1

theorem corrected_chart_curl_normalizes_on_the_core_image_unit_disk :
    ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ b₀ : (q : Completion.Ambient d) → TangentSpace (𝓡 4) q →L[ℝ] ℝ,
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 4) (Completion.Ambient d) => b₀ z.proj z.2) →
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
    let K₀ := fun x => normalCurvatureRead b x - omega * normalCurvatureRead A₀ x
    let F₀ := fun x => ε x * normalCurvatureRead b' x
    let θ := χ.symm ∘ Completion.surfaceCore d
    ∀ (D : Set (Model 2)) (R : ℝ) (ψ₀ : ℝ → ℝ),
    MeasurableSet D → D ⊆ W → 0 < R → (∀ x ∈ D, T x ≠ 0) →
    let U := {z : Model 4 | baseCoordinates z ∈ D ∧
      0 < normalRadius z ∧ normalRadius z ≤ R}
    let σ := fun z : Model 4 => ε (baseCoordinates z)
    let r := fun z : Model 4 =>
      omega / (4 * Real.pi ^ 2) * (deriv ψ₀ (normalRadius z) / normalRadius z)
    let c := fun z => r z * normalCurvatureRead b' (baseCoordinates z)
    let c₀ := fun z => r z * F₀ (baseCoordinates z)
    let k := fun z : ℂ => R ^ 2 * (deriv ψ₀ (R * ‖z‖) / (R * ‖z‖))
    let F := fun x : Model 2 × ℂ => F₀ x.1 * omega / (4 * Real.pi ^ 2) * k x.2
    let H := fun x : Model 2 × ℂ =>
      (ε x.1 * K₀ x.1) * omega / (4 * Real.pi ^ 2) * k x.2
    let Z := Metric.closedBall (0 : ℂ) 1
    let μ := (volume : Measure (Model 2)).prod (volume : Measure ℂ)
    let ν := fun B : Set (Model 2) => (volume.restrict B).prod (volume.restrict Z)
    MeasurableSet U ∧
    EqOn (fun z => c z * σ z) c₀ U ∧
    EqOn (fun z => |c z|) (fun z => |c₀ z|) U ∧
    EqOn F H (D ×ˢ Z) ∧
    EqOn c (fun z => r z * K₀ (baseCoordinates z)) U ∧
    (IntegrableOn (fun z => c z * σ z) U ↔ IntegrableOn F (D ×ˢ Z) μ) ∧
    (IntegrableOn (fun z => |c z|) U ↔ IntegrableOn (fun x => |F x|) (D ×ˢ Z) μ) ∧
    (∫ z in U, c z * σ z) = (∫ x in D ×ˢ Z, F x ∂μ) ∧
    (∫ z in U, |c z|) = (∫ x in D ×ˢ Z, |F x| ∂μ) ∧
    (IntegrableOn c₀ U ↔ Integrable F (ν D)) ∧
    (IntegrableOn (fun z => |c₀ z|) U ↔ Integrable (fun x => |F x|) (ν D)) ∧
    (∫ z in U, c₀ z) = (∫ x, F x ∂ν D) ∧
    (∫ z in U, |c₀ z|) = (∫ x, |F x| ∂ν D) ∧
    (∀ j J : Model 4 → ℝ, (∀ z ∈ U, j z * |J z| = c z * σ z) →
      (IntegrableOn (fun z => j z * |J z|) U ↔ IntegrableOn H (D ×ˢ Z) μ) ∧
      (IntegrableOn (fun z => |j z| * |J z|) U ↔
        IntegrableOn (fun x => |H x|) (D ×ˢ Z) μ) ∧
      (∫ z in U, j z * |J z|) = (∫ x in D ×ˢ Z, H x ∂μ) ∧
      (∫ z in U, |j z| * |J z|) = (∫ x in D ×ˢ Z, |H x| ∂μ)) ∧
    ∀ C ⊆ goodCorePatch d a, MeasurableSet C →
    let B := θ '' C
    B = D ∩ χ ⁻¹' range (Completion.surfaceCore d) →
    (∀ x ∈ D, χ x ∉ range (Completion.surfaceCore d) → K₀ x = 0) →
    MeasurableSet B ∧ MapsTo θ C W ∧
    (IntegrableOn F₀ D ↔ IntegrableOn (fun x => ε x * K₀ x) B) ∧
    (∫ x in D, F₀ x) = (∫ x in B, ε x * K₀ x) ∧
    (IntegrableOn F (D ×ˢ Z) μ ↔ IntegrableOn H (B ×ˢ Z) μ) ∧
    (IntegrableOn (fun x => |F x|) (D ×ˢ Z) μ ↔
      IntegrableOn (fun x => |H x|) (B ×ˢ Z) μ) ∧
    (∫ x in D ×ˢ Z, F x ∂μ) = (∫ x in B ×ˢ Z, H x ∂μ) ∧
    (∫ x in D ×ˢ Z, |F x| ∂μ) = (∫ x in B ×ˢ Z, |H x| ∂μ) ∧
    (Integrable F (ν D) ↔ Integrable H (ν B)) ∧
    (Integrable (fun x => |F x|) (ν D) ↔ Integrable (fun x => |H x|) (ν B)) ∧
    (∫ x, F x ∂ν D) = (∫ x, H x ∂ν B) ∧
    (∫ x, |F x| ∂ν D) = (∫ x, |H x| ∂ν B) ∧
    (IntegrableOn (fun z => c z * σ z) U ↔ Integrable H (ν B)) ∧
    (IntegrableOn (fun z => |c z|) U ↔ Integrable (fun x => |H x|) (ν B)) ∧
    (∫ z in U, c z * σ z) = (∫ x, H x ∂ν B) ∧
    (∫ z in U, |c z|) = (∫ x, |H x| ∂ν B) ∧
    ∀ j J : Model 4 → ℝ, (∀ z ∈ U, j z * |J z| = c z * σ z) →
      (IntegrableOn (fun z => j z * |J z|) U ↔ Integrable H (ν B)) ∧
      (IntegrableOn (fun z => |j z| * |J z|) U ↔ Integrable (fun x => |H x|) (ν B)) ∧
      (∫ z in U, j z * |J z|) = (∫ x, H x ∂ν B) ∧
      (∫ z in U, |j z| * |J z|) = (∫ x, |H x| ∂ν B) := by
  intro K d G b₀ hb a W A omega χ A₀ hW hsource hA
    L b b' T ε K₀ F₀ θ D R ψ₀ hD hDW hR hT U σ r c c₀ k F H Z μ ν
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  have hM := corrected_chart_curl_has_its_signed_proper_source_coefficient
    d b₀ hb a W A omega hW hsource hA
  have hSigned : EqOn F₀ (fun x => ε x * K₀ x) D := hM.2.2.1.mono hDW
  have hDisk : EqOn F H (D ×ˢ Z) := by
    intro x hx
    exact congrArg (fun v : ℝ => v * omega / (4 * Real.pi ^ 2) * k x.2)
      (hSigned hx.1)
  have hOrder (x : Model 2) (_hx : x ∈ D) :
      F₀ x = normalCurvatureRead b' x * Real.sign (T x) := mul_comm _ _
  have hEqK : EqOn (normalCurvatureRead b') K₀ D := hM.2.1.mono hDW
  obtain ⟨hU, hP, _, _, _, hNormalize⟩ :=
    the_punctured_normal_coefficient_normalizes_on_the_closed_unit_disk d D R hD hR
  obtain ⟨_, _, _, _, hProduct, hOrient, hChart⟩ := hNormalize omega ψ₀ F₀
  obtain ⟨he, heAbs, hi, ha, hs, ht⟩ := hOrient (normalCurvatureRead b') T hOrder hT
  obtain ⟨hiν, haν, hsν, htν⟩ := hProduct
  have hChartEq (j J : Model 4 → ℝ) (hj : ∀ z ∈ U, j z * |J z| = c z * σ z) :
      ∀ z ∈ U, j z * |J z| = c₀ z := by
    intro z hz
    exact (hj z hz).trans (he hz)
  have hAxis : EqOn c (fun z => r z * K₀ (baseCoordinates z)) U := by
    intro z hz
    exact congrArg (fun v => r z * v) (hEqK hz.1)
  refine ⟨hU, he, heAbs, hDisk, hAxis, hi, ha, hs, ht, hiν, haν, hsν, htν, ?_, ?_⟩
  · intro j J hj
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hChart j J (hChartEq j J hj)
    exact chart_disk_congr U (D ×ˢ Z) μ hP F H hDisk j J h₁ h₂ h₃ h₄
  intro C hc hm B hB hZero
  have hBm : MeasurableSet B := core_image_measurable d a C hc hm
  have hBD : B ⊆ D := by
    rw [hB]
    exact inter_subset_left
  have hθ : MapsTo θ C W := by
    intro p hp
    exact hDW (hBD (show θ p ∈ B from ⟨p, hp, rfl⟩))
  have hVanishing (x : Model 2) (hx : x ∈ D) (hn : x ∉ B) : K₀ x = 0 := by
    apply hZero x hx
    intro hr
    apply hn
    rw [hB]
    exact ⟨hx, hr⟩
  have hBaseZero (x : Model 2) (hx : x ∈ D) (hn : x ∉ B) :
      ε x * K₀ x = 0 := by
    rw [hVanishing x hx hn, mul_zero]
  have hDiskZero (x : Model 2) (hx : x ∈ D) (hn : x ∉ B) (z : ℂ) :
      H (x, z) = 0 := by
    change ε x * K₀ x * omega / (4 * Real.pi ^ 2) * k z = 0
    rw [hBaseZero x hx hn, zero_mul, zero_div, zero_mul]
  obtain ⟨hBaseI, hBaseS⟩ := restrict_zero_extension volume D B hD hBm hBD
    F₀ (fun x => ε x * K₀ x) hSigned hBaseZero
  have hZ : MeasurableSet Z := Metric.isClosed_closedBall.measurableSet
  obtain ⟨hDI, hDA, hDS, hDT⟩ :=
    restrict_disk D B Z hD hBm hZ hBD F H hDisk hDiskZero
  obtain ⟨hνI, hνA, hνS, hνT⟩ := disk_measures D B Z F H hDI hDA hDS hDT
  have hμ : ν B = μ.restrict (B ×ˢ Z) := by
    unfold ν μ
    rw [Measure.prod_restrict]
  have hI : IntegrableOn F (D ×ˢ Z) μ ↔ Integrable H (ν B) := by
    rw [hμ]
    exact hDI
  have hAb : IntegrableOn (fun x => |F x|) (D ×ˢ Z) μ ↔
      Integrable (fun x => |H x|) (ν B) := by
    rw [hμ]
    exact hDA
  have hS : (∫ x in D ×ˢ Z, F x ∂μ) = ∫ x, H x ∂ν B := by
    rw [hμ]
    exact hDS
  have hAbsS : (∫ x in D ×ˢ Z, |F x| ∂μ) = ∫ x, |H x| ∂ν B := by
    rw [hμ]
    exact hDT
  refine ⟨hBm, hθ, hBaseI, hBaseS, hDI, hDA, hDS, hDT, hνI, hνA, hνS, hνT,
    hi.trans hI, ha.trans hAb, hs.trans hS, ht.trans hAbsS, ?_⟩
  intro j J hj
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hChart j J (hChartEq j J hj)
  exact ⟨h₁.trans hI, h₂.trans hAb, h₃.trans hS, h₄.trans hAbsS⟩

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
    let K₀ := fun x => normalCurvatureRead b x - omega * normalCurvatureRead A₀ x
    let F₀ := fun x => ε x * normalCurvatureRead b' x
    let θ := χ.symm ∘ Completion.surfaceCore d
    ∀ (D : Set (Model 2)) (R : ℝ) (ψ₀ : ℝ → ℝ),
    MeasurableSet D → D ⊆ W → 0 < R → (∀ x ∈ D, T x ≠ 0) →
    let U := {z : Model 4 | baseCoordinates z ∈ D ∧
      0 < normalRadius z ∧ normalRadius z ≤ R}
    let σ := fun z : Model 4 => ε (baseCoordinates z)
    let r := fun z : Model 4 =>
      omega / (4 * Real.pi ^ 2) * (deriv ψ₀ (normalRadius z) / normalRadius z)
    let c := fun z => r z * normalCurvatureRead b' (baseCoordinates z)
    let c₀ := fun z => r z * F₀ (baseCoordinates z)
    let k := fun z : ℂ => R ^ 2 * (deriv ψ₀ (R * ‖z‖) / (R * ‖z‖))
    let F := fun x : Model 2 × ℂ => F₀ x.1 * omega / (4 * Real.pi ^ 2) * k x.2
    let H := fun x : Model 2 × ℂ =>
      (ε x.1 * K₀ x.1) * omega / (4 * Real.pi ^ 2) * k x.2
    let Z := Metric.closedBall (0 : ℂ) 1
    let μ := (volume : Measure (Model 2)).prod (volume : Measure ℂ)
    let ν := fun B : Set (Model 2) => (volume.restrict B).prod (volume.restrict Z)
    MeasurableSet U ∧
    EqOn (fun z => c z * σ z) c₀ U ∧
    EqOn (fun z => |c z|) (fun z => |c₀ z|) U ∧
    EqOn F H (D ×ˢ Z) ∧
    EqOn c (fun z => r z * K₀ (baseCoordinates z)) U ∧
    (IntegrableOn (fun z => c z * σ z) U ↔ IntegrableOn F (D ×ˢ Z) μ) ∧
    (IntegrableOn (fun z => |c z|) U ↔ IntegrableOn (fun x => |F x|) (D ×ˢ Z) μ) ∧
    (∫ z in U, c z * σ z) = (∫ x in D ×ˢ Z, F x ∂μ) ∧
    (∫ z in U, |c z|) = (∫ x in D ×ˢ Z, |F x| ∂μ) ∧
    (IntegrableOn c₀ U ↔ Integrable F (ν D)) ∧
    (IntegrableOn (fun z => |c₀ z|) U ↔ Integrable (fun x => |F x|) (ν D)) ∧
    (∫ z in U, c₀ z) = (∫ x, F x ∂ν D) ∧
    (∫ z in U, |c₀ z|) = (∫ x, |F x| ∂ν D) ∧
    (∀ j J : Model 4 → ℝ, (∀ z ∈ U, j z * |J z| = c z * σ z) →
      (IntegrableOn (fun z => j z * |J z|) U ↔ IntegrableOn H (D ×ˢ Z) μ) ∧
      (IntegrableOn (fun z => |j z| * |J z|) U ↔
        IntegrableOn (fun x => |H x|) (D ×ˢ Z) μ) ∧
      (∫ z in U, j z * |J z|) = (∫ x in D ×ˢ Z, H x ∂μ) ∧
      (∫ z in U, |j z| * |J z|) = (∫ x in D ×ˢ Z, |H x| ∂μ)) ∧
    ∀ C ⊆ goodCorePatch d a, MeasurableSet C →
    let B := θ '' C
    B = D ∩ χ ⁻¹' range (Completion.surfaceCore d) →
    (∀ x ∈ D, χ x ∉ range (Completion.surfaceCore d) → K₀ x = 0) →
    MeasurableSet B ∧ MapsTo θ C W ∧
    (IntegrableOn F₀ D ↔ IntegrableOn (fun x => ε x * K₀ x) B) ∧
    (∫ x in D, F₀ x) = (∫ x in B, ε x * K₀ x) ∧
    (IntegrableOn F (D ×ˢ Z) μ ↔ IntegrableOn H (B ×ˢ Z) μ) ∧
    (IntegrableOn (fun x => |F x|) (D ×ˢ Z) μ ↔
      IntegrableOn (fun x => |H x|) (B ×ˢ Z) μ) ∧
    (∫ x in D ×ˢ Z, F x ∂μ) = (∫ x in B ×ˢ Z, H x ∂μ) ∧
    (∫ x in D ×ˢ Z, |F x| ∂μ) = (∫ x in B ×ˢ Z, |H x| ∂μ) ∧
    (Integrable F (ν D) ↔ Integrable H (ν B)) ∧
    (Integrable (fun x => |F x|) (ν D) ↔ Integrable (fun x => |H x|) (ν B)) ∧
    (∫ x, F x ∂ν D) = (∫ x, H x ∂ν B) ∧
    (∫ x, |F x| ∂ν D) = (∫ x, |H x| ∂ν B) ∧
    (IntegrableOn (fun z => c z * σ z) U ↔ Integrable H (ν B)) ∧
    (IntegrableOn (fun z => |c z|) U ↔ Integrable (fun x => |H x|) (ν B)) ∧
    (∫ z in U, c z * σ z) = (∫ x, H x ∂ν B) ∧
    (∫ z in U, |c z|) = (∫ x, |H x| ∂ν B) ∧
    ∀ j J : Model 4 → ℝ, (∀ z ∈ U, j z * |J z| = c z * σ z) →
      (IntegrableOn (fun z => j z * |J z|) U ↔ Integrable H (ν B)) ∧
      (IntegrableOn (fun z => |j z| * |J z|) U ↔ Integrable (fun x => |H x|) (ν B)) ∧
      (∫ z in U, j z * |J z|) = (∫ x, H x ∂ν B) ∧
      (∫ z in U, |j z| * |J z|) = (∫ x, |H x| ∂ν B) := corrected_chart_curl_normalizes_on_the_core_image_unit_disk

end KnotHolonomy.ProofExecution20261113.OriginalCorrectedChartCurlNormalizesOnTheCoreImageUnitDisk
