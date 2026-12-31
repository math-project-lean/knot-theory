import KnotHolonomy.ProofExecution20261113.OriginalTheCompletedBaselineHasZeroChartCurlOnBothOpenEnds
import KnotHolonomy.ProofExecution20261113.OriginalScalarNormalCurvatureHasItsProperSourceIntrinsicIntegral
import KnotHolonomy.ProofExecution20261113.OriginalRelativeNormalMetricGivesASmoothSquaredRadius

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
open Set Function Filter Topology Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Interface
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalIncomingReferenceHasItsActualZeroRealPreferredPeriod
open OriginalOneTwoEndBoundaryKeepsItsLiteralNativeCollarsAndCubicLattice
open KnotHolonomy.Family KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
open KnotHolonomy.ProofExecution20261021.SourceOriginalRepresentationComparison
open KnotHolonomy.ProofExecution20261021.SourceActualGeometryBindings
open KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
open KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.OriginalOneBaselineSuppliesItsTwoCollaredCompletedSurfaceForms

local notation "G₀" => CompletionGeometryAssembly.geometryData
local notation "IC" => 𝓡∂ 2
local notation "IS" => 𝓡 2
local notation "IE" => Completion.surfaceEndModel
local notation "seam" => CompletionNormalMetricSeam.seamSurface
local notation "IA" => 𝓡 4
local notation "I₃" => 𝓡 3

open OriginalTheAmbientBaselineRestrictsToItsActualSurfaceLongitudes
open OriginalNativeAngularCurvatureSquareHasItsActualNormalFiberChernCoefficient (normalCurvatureRead)
open CompletionNativeEndNormalMetric (endSurface endSurface_smooth)

local notation "E" => Model 2
local notation "J" => 𝓘(ℝ, Model 2)
local notation "P" => Circle × Completion.PositiveTime

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSignedCorrectedChartDensityVanishesOffThePhysicalCore

open OriginalTheCompletedBaselineHasZeroChartCurlOnBothOpenEnds
open OriginalRelativeNormalMetricGivesASmoothSquaredRadius
open OriginalScalarNormalCurvatureHasItsProperSourceIntrinsicIntegral

-- The same intrinsic readout computes the chart curl and vanishes on
-- the image of every native end. Use all pairs before selecting a basis.
private theorem connection_on_end {K : Representative} (d : ImmersedDisk K)
    (a : Completion.Surface d) (W : Set E) (A : E → E →L[ℝ] ℝ)
    (ho : IsOpen W)
    (hu : W ⊆ (CompletionOrientedNormalFrame.surfaceChart d a).source)
    (ha : ∀ z ∈ W, A z = CompletionScalarNormalReadout.chartConnection d a z)
    (y : E) (hy : y ∈ W) (e : Bool) (p : P)
    (hp : CompletionOrientedNormalFrame.surfaceChart d a y = endSurface d e p) :
    DifferentiableAt ℝ A y ∧ ∀ r s, fderiv ℝ A y r s = fderiv ℝ A y s r := by
  let G := G₀ d
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  let χ := CompletionOrientedNormalFrame.surfaceChart d a
  let C := CompletionScalarNormalReadout.chartConnection d a
  have he : A =ᶠ[𝓝 y] C := by
    filter_upwards [ho.mem_nhds hy] with z hz
    exact ha z hz
  have hc : DifferentiableAt ℝ C y :=
    ((CompletionScalarNormalReadout.chartConnection_smoothOn d a).contDiffAt
      (χ.open_source.mem_nhds (hu hy))).differentiableAt (by simp)
  refine ⟨hc.congr_of_eventuallyEq he, ?_⟩
  obtain ⟨Ω, _, _, hread, hzero, _⟩ :=
    the_original_scalar_normal_curvature_has_its_proper_source_intrinsic_integral d
  have hz : Ω (χ y) = 0 := hzero e (χ y) ⟨p, hp.symm⟩
  intro r s
  rw [he.fderiv_eq]
  apply sub_eq_zero.mp
  have h := hread a y (hu hy) r s
  let H := (mfderiv J IS χ y).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
  change Ω (χ y) (H r) (H s) = fderiv ℝ C y r s - fderiv ℝ C y s r at h
  rw [← h, hz]
  rfl

private theorem corrected_derivative
    (B A : E → E →L[ℝ] ℝ) («omega» : ℝ) (y : E)
    (hb : DifferentiableAt ℝ B y)
    (hs : ∀ r s, fderiv ℝ B y r s = fderiv ℝ B y s r)
    (ha : DifferentiableAt ℝ A y)
    (ht : ∀ r s, fderiv ℝ A y r s = fderiv ℝ A y s r) :
    (∀ r s, fderiv ℝ (B - «omega» • A) y r s = fderiv ℝ (B - «omega» • A) y s r) ∧
    normalCurvatureRead (B - «omega» • A) y = 0 := by
  have hd : fderiv ℝ (B - «omega» • A) y = fderiv ℝ B y - «omega» • fderiv ℝ A y :=
    (hb.hasFDerivAt.sub (ha.hasFDerivAt.const_smul «omega»)).fderiv
  have h (r s : E) :
      fderiv ℝ (B - «omega» • A) y r s = fderiv ℝ (B - «omega» • A) y s r := by
    rw [hd]
    change fderiv ℝ B y r s - «omega» * fderiv ℝ A y r s =
      fderiv ℝ B y s r - «omega» * fderiv ℝ A y s r
    rw [hs r s, ht r s]
  refine ⟨h, ?_⟩
  unfold normalCurvatureRead
  exact sub_eq_zero.mpr (h _ _)

-- Restricting to the physical part of a chart commutes with multiplication
-- by an arbitrary fibre weight, even before imposing measurability.
private theorem restrict_base
    (D S : Set E) (F : E → ℝ) (h : ∀ y ∈ D, y ∉ S → F y = 0) :
    D.indicator F = (D ∩ S).indicator F := by
  classical
  funext y
  by_cases hy : y ∈ D
  · rw [Set.indicator_of_mem hy]
    by_cases hs : y ∈ S
    · exact (Set.indicator_of_mem (show y ∈ D ∩ S from ⟨hy, hs⟩) F).symm
    · have hn : y ∉ D ∩ S := fun hm => hs hm.2
      rw [Set.indicator_of_notMem hn, h y hy hs]
  · have hn : y ∉ D ∩ S := fun hm => hy hm.1
    rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hn]

private theorem restrict_weighted_product
    (D S : Set E) (F : E → ℝ) (h : ∀ y ∈ D, y ∉ S → F y = 0)
    (V : Set ℂ) (k : E × ℂ → ℝ) :
    let f := fun z : E × ℂ => k z * F z.1
    (D ×ˢ V).indicator f = ((D ∩ S) ×ˢ V).indicator f ∧
    ∀ μ : Measure (E × ℂ), MeasurableSet (D ×ˢ V) →
      MeasurableSet ((D ∩ S) ×ˢ V) →
      (IntegrableOn f (D ×ˢ V) μ ↔ IntegrableOn f ((D ∩ S) ×ˢ V) μ) ∧
      (∫ z in D ×ˢ V, f z ∂μ) = (∫ z in (D ∩ S) ×ˢ V, f z ∂μ) ∧
      (∫ z in D ×ˢ V, |f z| ∂μ) = ∫ z in (D ∩ S) ×ˢ V, |f z| ∂μ := by
  intro f
  have he : (D ×ˢ V).indicator f = ((D ∩ S) ×ˢ V).indicator f := by
    classical
    funext z
    by_cases hz : z ∈ D ×ˢ V
    · rw [Set.indicator_of_mem hz]
      by_cases hs : z.1 ∈ S
      · have hm : z ∈ (D ∩ S) ×ˢ V := ⟨⟨hz.1, hs⟩, hz.2⟩
        rw [Set.indicator_of_mem hm]
      · have hn : z ∉ (D ∩ S) ×ˢ V := fun hm => hs hm.1.2
        rw [Set.indicator_of_notMem hn]
        exact mul_eq_zero_of_right _ (h z.1 hz.1 hs)
    · have hn : z ∉ (D ∩ S) ×ˢ V := fun hm => hz ⟨hm.1.1, hm.2⟩
      rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hn]
  refine ⟨he, ?_⟩
  intro μ hm hn
  constructor
  · rw [← integrable_indicator_iff hm, ← integrable_indicator_iff hn, he]
  constructor
  · rw [← integral_indicator hm, ← integral_indicator hn, he]
  · have haux (T : Set (E × ℂ)) :
        T.indicator (fun z => |f z|) = fun z => |T.indicator f z| := by
      classical
      funext z
      by_cases hz : z ∈ T
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, abs_zero]
    have habs : (D ×ˢ V).indicator (fun z => |f z|) =
        ((D ∩ S) ×ˢ V).indicator (fun z => |f z|) := by
      rw [haux (D ×ˢ V), haux ((D ∩ S) ×ˢ V), he]
    rw [← integral_indicator hm, ← integral_indicator hn, habs]

/-- Both the curvature of the corrected row and the oriented scalar used
in the fibre integral vanish locally on the complement of the core. -/
theorem the_signed_corrected_chart_density_vanishes_off_the_physical_core :
∀ {K : Representative} (d : ImmersedDisk K)
    (β : Bool → LongitudeForm) (ρ : ℝ)
    (Fs : Bool → (p : UnitS3) → TangentSpace I₃ p →L[ℝ] ℝ),
    let G := G₀ d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    ∀ b₀ : (p : Completion.Ambient d) → TangentSpace IA p →L[ℝ] ℝ,
    0 < ρ →
    (∀ e, ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => β e z.proj z.2)) →
    (∀ e : Bool, let k := ASDGeometry.endKnot (K := K) e
      ∀ p : Source, ‖p.2‖ < ρ / 2 → ∀ v : TangentSpace sourceModel p,
        Fs e (tubeMap k p) (mfderiv sourceModel I₃ (tubeMap k) p v) = β e p.1 v.1) →
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle IA (Completion.Ambient d) => b₀ z.proj z.2) →
    (∀ e (p : UnitS3 × Completion.PositiveTime)
        (v : TangentSpace Completion.ambientEndModel p),
      b₀ (ASDGeometry.openEndMap (d := d) e p)
        (mfderiv Completion.ambientEndModel IA (ASDGeometry.openEndMap (d := d) e) p v) =
          Fs e p.1 v.1) →
    ∀ a : Completion.Surface d,
    let χ := CompletionOrientedNormalFrame.surfaceChart d a
    let L := Completion.surfaceMap d ∘ χ
    let B := fun z : Model 2 => (b₀ (L z)).comp
      ((mfderiv 𝓘(ℝ, Model 2) IA L z).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)
    ∀ (W : Set (Model 2)) (A : Model 2 → Model 2 →L[ℝ] ℝ),
    IsOpen W → W ⊆ χ.source →
    (∀ y ∈ W, A y = CompletionScalarNormalReadout.chartConnection d a y) →
    ∀ «omega» : ℝ,
    let t := fun y : Model 2 =>
      let H := (mfderiv 𝓘(ℝ,Model 2) IS χ y).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
      G.surfaceOrientation.topForm (χ y) (fun i => H (basis2 i))
    let u := fun y => normalCurvatureRead B y - «omega» * normalCurvatureRead A y
    let F₀ := fun y => Real.sign (t y) * u y
    let S := χ ⁻¹' range (Completion.surfaceCore d)
    (∀ y ∈ W, χ y ∉ range (Completion.surfaceCore d) →
      normalCurvatureRead B y = 0 ∧ normalCurvatureRead A y = 0 ∧
      (∀ r s, fderiv ℝ (B - «omega» • A) y r s = fderiv ℝ (B - «omega» • A) y s r) ∧
      normalCurvatureRead (B - «omega» • A) y = 0 ∧ u y = 0 ∧ F₀ y = 0 ∧
      (normalCurvatureRead (B - «omega» • A) =ᶠ[𝓝 y] 0) ∧ (F₀ =ᶠ[𝓝 y] 0)) ∧
    (∀ D : Set (Model 2), D ⊆ W →
      D.indicator F₀ = (D ∩ S).indicator F₀ ∧
      D.indicator (normalCurvatureRead (B - «omega» • A)) =
        (D ∩ S).indicator (normalCurvatureRead (B - «omega» • A)) ∧
      ∀ (V : Set ℂ) (k : Model 2 × ℂ → ℝ),
        (D ×ˢ V).indicator (fun z => k z * F₀ z.1) =
          ((D ∩ S) ×ˢ V).indicator (fun z => k z * F₀ z.1) ∧
        ∀ μ : Measure (Model 2 × ℂ), MeasurableSet (D ×ˢ V) →
          MeasurableSet ((D ∩ S) ×ˢ V) →
          (IntegrableOn (fun z => k z * F₀ z.1) (D ×ˢ V) μ ↔
            IntegrableOn (fun z => k z * F₀ z.1) ((D ∩ S) ×ˢ V) μ) ∧
          (∫ z in D ×ˢ V, k z * F₀ z.1 ∂μ) =
            (∫ z in (D ∩ S) ×ˢ V, k z * F₀ z.1 ∂μ) ∧
          (∫ z in D ×ˢ V, |k z * F₀ z.1| ∂μ) =
            ∫ z in (D ∩ S) ×ˢ V, |k z * F₀ z.1| ∂μ) := by
  intro K d β ρ Fs G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  intro b₀ hρ hβ hFs hb₀ hend a χ L B W A ho hu ha «omega» t u F₀ S
  have hB := the_completed_baseline_has_zero_chart_curl_on_both_open_ends
    d β ρ Fs b₀ hρ hβ hFs hb₀ hend a
  obtain ⟨_, _, _, _, _, _, _, _, _, hc, hcover⟩ :=
    relative_normal_metric_gives_a_smooth_squared_radius d
  have hpoint (y : E) (hy : y ∈ W) (hs : y ∉ S) :
      normalCurvatureRead B y = 0 ∧ normalCurvatureRead A y = 0 ∧
      (∀ r s, fderiv ℝ (B - «omega» • A) y r s = fderiv ℝ (B - «omega» • A) y s r) ∧
      normalCurvatureRead (B - «omega» • A) y = 0 ∧ u y = 0 ∧ F₀ y = 0 := by
    obtain ⟨e, p, hp⟩ := (hcover (χ y)).resolve_left hs
    obtain ⟨hb, hsym, hz⟩ := hB y (hu hy) e p hp
    obtain ⟨hA, hAsym⟩ := connection_on_end d a W A ho hu ha y hy e p hp
    obtain ⟨hD, hcurl⟩ := corrected_derivative B A «omega» y hb hsym hA hAsym
    have hzA : normalCurvatureRead A y = 0 := by
      unfold normalCurvatureRead
      exact sub_eq_zero.mpr (hAsym _ _)
    have hzu : u y = 0 := by
      change normalCurvatureRead B y - «omega» * normalCurvatureRead A y = 0
      rw [hz, hzA, mul_zero, sub_zero]
    have hzF : F₀ y = 0 := by
      change Real.sign (t y) * u y = 0
      rw [hzu, mul_zero]
    exact ⟨hz, hzA, hD, hcurl, hzu, hzF⟩
  have hraw (y : E) (hy : y ∈ W) (hs : y ∉ S) :
      normalCurvatureRead (B - «omega» • A) y = 0 :=
    (hpoint y hy hs).2.2.2.1
  have hF (y : E) (hy : y ∈ W) (hs : y ∉ S) : F₀ y = 0 :=
    (hpoint y hy hs).2.2.2.2.2
  constructor
  · intro y hy hs
    obtain ⟨hb, hA, hD, hcurl, hzu, hzF⟩ := hpoint y hy hs
    let _ := G.surfaceT2
    have hχon : ContinuousOn χ χ.source := χ.continuousOn
    have hχ : ContinuousAt χ y :=
      hχon.continuousAt (χ.open_source.mem_nhds (hu hy))
    have hnear : ∀ᶠ z in 𝓝 y, z ∉ S :=
      hχ.eventually (hc.isClosed.isOpen_compl.eventually_mem hs)
    refine ⟨hb, hA, hD, hcurl, hzu, hzF, ?_, ?_⟩
    · filter_upwards [ho.mem_nhds hy, hnear] with z hz hn
      exact hraw z hz hn
    · filter_upwards [ho.mem_nhds hy, hnear] with z hz hn
      exact hF z hz hn
  · intro D hD
    have he (y : E) (hy : y ∈ D) (hs : y ∉ S) : F₀ y = 0 := hF y (hD hy) hs
    exact ⟨restrict_base D S F₀ he,
      restrict_base D S _ (fun y hy => hraw y (hD hy)),
      restrict_weighted_product D S F₀ he⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K)
    (β : Bool → LongitudeForm) (ρ : ℝ)
    (Fs : Bool → (p : UnitS3) → TangentSpace I₃ p →L[ℝ] ℝ),
    let G := G₀ d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    ∀ b₀ : (p : Completion.Ambient d) → TangentSpace IA p →L[ℝ] ℝ,
    0 < ρ →
    (∀ e, ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => β e z.proj z.2)) →
    (∀ e : Bool, let k := ASDGeometry.endKnot (K := K) e
      ∀ p : Source, ‖p.2‖ < ρ / 2 → ∀ v : TangentSpace sourceModel p,
        Fs e (tubeMap k p) (mfderiv sourceModel I₃ (tubeMap k) p v) = β e p.1 v.1) →
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle IA (Completion.Ambient d) => b₀ z.proj z.2) →
    (∀ e (p : UnitS3 × Completion.PositiveTime)
        (v : TangentSpace Completion.ambientEndModel p),
      b₀ (ASDGeometry.openEndMap (d := d) e p)
        (mfderiv Completion.ambientEndModel IA (ASDGeometry.openEndMap (d := d) e) p v) =
          Fs e p.1 v.1) →
    ∀ a : Completion.Surface d,
    let χ := CompletionOrientedNormalFrame.surfaceChart d a
    let L := Completion.surfaceMap d ∘ χ
    let B := fun z : Model 2 => (b₀ (L z)).comp
      ((mfderiv 𝓘(ℝ, Model 2) IA L z).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)
    ∀ (W : Set (Model 2)) (A : Model 2 → Model 2 →L[ℝ] ℝ),
    IsOpen W → W ⊆ χ.source →
    (∀ y ∈ W, A y = CompletionScalarNormalReadout.chartConnection d a y) →
    ∀ «omega» : ℝ,
    let t := fun y : Model 2 =>
      let H := (mfderiv 𝓘(ℝ,Model 2) IS χ y).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
      G.surfaceOrientation.topForm (χ y) (fun i => H (basis2 i))
    let u := fun y => normalCurvatureRead B y - «omega» * normalCurvatureRead A y
    let F₀ := fun y => Real.sign (t y) * u y
    let S := χ ⁻¹' range (Completion.surfaceCore d)
    (∀ y ∈ W, χ y ∉ range (Completion.surfaceCore d) →
      normalCurvatureRead B y = 0 ∧ normalCurvatureRead A y = 0 ∧
      (∀ r s, fderiv ℝ (B - «omega» • A) y r s = fderiv ℝ (B - «omega» • A) y s r) ∧
      normalCurvatureRead (B - «omega» • A) y = 0 ∧ u y = 0 ∧ F₀ y = 0 ∧
      (normalCurvatureRead (B - «omega» • A) =ᶠ[𝓝 y] 0) ∧ (F₀ =ᶠ[𝓝 y] 0)) ∧
    (∀ D : Set (Model 2), D ⊆ W →
      D.indicator F₀ = (D ∩ S).indicator F₀ ∧
      D.indicator (normalCurvatureRead (B - «omega» • A)) =
        (D ∩ S).indicator (normalCurvatureRead (B - «omega» • A)) ∧
      ∀ (V : Set ℂ) (k : Model 2 × ℂ → ℝ),
        (D ×ˢ V).indicator (fun z => k z * F₀ z.1) =
          ((D ∩ S) ×ˢ V).indicator (fun z => k z * F₀ z.1) ∧
        ∀ μ : Measure (Model 2 × ℂ), MeasurableSet (D ×ˢ V) →
          MeasurableSet ((D ∩ S) ×ˢ V) →
          (IntegrableOn (fun z => k z * F₀ z.1) (D ×ˢ V) μ ↔
            IntegrableOn (fun z => k z * F₀ z.1) ((D ∩ S) ×ˢ V) μ) ∧
          (∫ z in D ×ˢ V, k z * F₀ z.1 ∂μ) =
            (∫ z in (D ∩ S) ×ˢ V, k z * F₀ z.1 ∂μ) ∧
          (∫ z in D ×ˢ V, |k z * F₀ z.1| ∂μ) =
            ∫ z in (D ∩ S) ×ˢ V, |k z * F₀ z.1| ∂μ) := the_signed_corrected_chart_density_vanishes_off_the_physical_core

end KnotHolonomy.ProofExecution20261113.OriginalTheSignedCorrectedChartDensityVanishesOffThePhysicalCore
