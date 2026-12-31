import KnotHolonomy.ProofExecution20261113.OriginalThePuncturedDensityReadsTheOrientedSurfaceCoefficient
import KnotHolonomy.ProofExecution20261113.OriginalTheAdaptedNormalChartTransportsAbsoluteVolumeAcrossAllOrdinaryCharts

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

open Set Filter Function MeasureTheory Bundle Manifold Module
open scoped _root_.Topology ContDiff MeasureTheory ENNReal Matrix Matrix.Norms.Elementwise Manifold BigOperators Bundle InnerProductSpace
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113
open OriginalSameNativeRelativeThreeFormGluesOnTheRawComplement
open OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk.NativeWitnessAuxiliary
open OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression
open OriginalNativeAngularCurvatureSquareHasItsActualNormalFiberChernCoefficient
open OriginalFixedNativeFrameReadsConnectionDifferenceAndBothCurvatures
open ASDGeometry
open OriginalNativeRelativeCurvatureHasItsGlobalCompactTestStokes
open OriginalGlobalNativeRelativeThreeFormReadsItsAbelianCenter
open OriginalRadialTestWedgeReadsTheActualHorizontalCurvature
open OriginalRadialTestDensityRetainsItsSignedFrameDeterminant
open OriginalPositiveChartPullbackReadsTheSignedVolumeCoefficient
open OriginalPositiveRadialChartReadsTheActualRelativeDensity
open OriginalTheReferenceNormalFrameSuppliesTheActualAbelianRows

open scoped Classical
open CompletionOrientedNormalFrame ASDNormalConventions
open OriginalTheAdaptedNormalChartIdentifiesThePuncturedSourceAndItsInverseDifferential
open OriginalTheReferenceRadialSlopeReadsTheSignedFrameDensity
open OriginalNormalFibresKeepTheActualSurfaceChartSign
open OriginalThePuncturedNormalJacobianHasTheActualAmbientOrientationOnBothSigns
open OriginalThePuncturedDensityReadsTheOrientedSurfaceCoefficient
open OriginalTheAdaptedNormalChartTransportsAbsoluteVolumeAcrossAllOrdinaryCharts

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalCylindersIntegrateTheSignedReferenceDensityAndItsAbsoluteValue

universe u

/-- A transport identity for arbitrary integrable functions can be applied
twice, keeping the absolute density independent of the orientation. -/
private theorem integralPair
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (τ : Model 4 → X) (J : Model 4 → ℝ) (D : Set (Model 4))
    (hm : MeasurableSet D)
    (hpull : ∀ h : X → ℝ, IntegrableOn h (τ '' D) μ →
      IntegrableOn (fun z => h (τ z) * |J z|) D volume ∧
      (∫ q in τ '' D, h q ∂μ) = (∫ z in D, h (τ z) * |J z|))
    (j : X → ℝ) (g v : Model 4 → ℝ)
    (hread : ∀ z ∈ D, j (τ z) * |J z| = g z ∧ |j (τ z)| * |J z| = v z)
    (hi : IntegrableOn j (τ '' D) μ) :
    IntegrableOn g D volume ∧
    IntegrableOn v D volume ∧
    (∫ q in τ '' D, j q ∂μ) = (∫ z in D, g z) ∧
    (∫ q in τ '' D, |j q| ∂μ) = (∫ z in D, v z) ∧
    |∫ z in D, g z| ≤ (∫ z in D, v z) := by
  have ha : IntegrableOn (fun q => |j q|) (τ '' D) μ := hi.integrable.abs
  obtain ⟨hg, he⟩ := hpull j hi
  obtain ⟨hv, he'⟩ := hpull (fun q => |j q|) ha
  have hc : EqOn (fun z => j (τ z) * |J z|) g D :=
    fun z hz => (hread z hz).1
  have hc' : EqOn (fun z => |j (τ z)| * |J z|) v D :=
    fun z hz => (hread z hz).2
  have heq := he.trans (setIntegral_congr_fun hm hc)
  have hnorm := he'.trans (setIntegral_congr_fun hm hc')
  refine ⟨(integrableOn_congr_fun hc hm).mp hg,
    (integrableOn_congr_fun hc' hm).mp hv, heq, hnorm, ?_⟩
  rw [← heq, ← hnorm]
  exact abs_integral_le_integral_abs

/-- Localize in the chart before testing. This also applies to an
unbounded physical multiplier whenever the tested density is integrable. -/
private theorem localizedPair
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (τ : Model 4 → X) (J c ε : Model 4 → ℝ)
    (A : Set (Model 4)) (j : X → ℝ)
    (hi : IntegrableOn j (τ '' A) μ)
    (hread : ∀ z ∈ A, j (τ z) * |J z| = c z * ε z ∧
      |j (τ z)| * |J z| = |c z|)
    (L : Set (Model 4)) (hm : MeasurableSet L) (hl : L ⊆ A)
    (hpull : ∀ h : X → ℝ, IntegrableOn h (τ '' L) μ →
      IntegrableOn (fun z => h (τ z) * |J z|) L volume ∧
      (∫ q in τ '' L, h q ∂μ) = (∫ z in L, h (τ z) * |J z|)) :
    IntegrableOn (fun z => c z * ε z) L volume ∧
    IntegrableOn (fun z => |c z|) L volume ∧
    (∫ q in τ '' L, j q ∂μ) = (∫ z in L, c z * ε z) ∧
    (∫ q in τ '' L, |j q| ∂μ) = (∫ z in L, |c z|) ∧
    |∫ z in L, c z * ε z| ≤ (∫ z in L, |c z|) ∧
    ∀ f : X → ℝ,
      IntegrableOn (fun q => f q * j q) (τ '' L) μ →
      IntegrableOn (fun z => f (τ z) * (c z * ε z)) L volume ∧
      IntegrableOn (fun z => |f (τ z)| * |c z|) L volume ∧
      (∫ q in τ '' L, f q * j q ∂μ) = (∫ z in L, f (τ z) * (c z * ε z)) ∧
      (∫ q in τ '' L, |f q * j q| ∂μ) = (∫ z in L, |f (τ z)| * |c z|) ∧
      |∫ z in L, f (τ z) * (c z * ε z)| ≤ (∫ z in L, |f (τ z)| * |c z|) := by
  obtain ⟨hg, hv, he, ha, hb⟩ :=
    integralPair μ τ J L hm hpull j (fun z => c z * ε z) (fun z => |c z|)
      (fun z hz => hread z (hl hz)) (hi.mono_set (image_mono hl))
  refine ⟨hg, hv, he, ha, hb, ?_⟩
  intro f hf
  refine integralPair μ τ J L hm hpull (fun q => f q * j q)
    (fun z => f (τ z) * (c z * ε z)) (fun z => |f (τ z)| * |c z|) ?_ hf
  intro z hz
  obtain ⟨hs, ht⟩ := hread z (hl hz)
  constructor
  · rw [mul_assoc, hs]
  · rw [abs_mul, mul_assoc, ht]

/-- The omitted physical mass controls the signed error of any
measurable truncation in the normal variables. -/
private theorem truncationEstimate
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (τ : Model 4 → X) (j : X → ℝ) (A L : Set (Model 4))
    (g v : Model 4 → ℝ) (hl : L ⊆ A) (hm : MeasurableSet (τ '' L))
    (hi : IntegrableOn j (τ '' A) μ)
    (hs : (∫ q in τ '' A, j q ∂μ) = (∫ z in A, g z))
    (ha : (∫ q in τ '' A, |j q| ∂μ) = (∫ z in A, v z))
    (hs' : (∫ q in τ '' L, j q ∂μ) = (∫ z in L, g z))
    (ha' : (∫ q in τ '' L, |j q| ∂μ) = (∫ z in L, v z)) :
    (∫ q in (τ '' A) \ (τ '' L), j q ∂μ) =
      (∫ z in A, g z) - (∫ z in L, g z) ∧
    (∫ q in (τ '' A) \ (τ '' L), |j q| ∂μ) =
      (∫ z in A, v z) - (∫ z in L, v z) ∧
    |(∫ z in A, g z) - (∫ z in L, g z)| ≤
      (∫ z in A, v z) - (∫ z in L, v z) := by
  have hv : IntegrableOn (fun q => |j q|) (τ '' A) μ := hi.integrable.abs
  have he := setIntegral_sdiff hm hi (image_mono hl)
  have he' := setIntegral_sdiff hm hv (image_mono hl)
  rw [hs, hs'] at he
  rw [ha, ha'] at he'
  refine ⟨he, he', ?_⟩
  rw [← he, ← he']
  exact abs_integral_le_integral_abs

theorem normalCylindersIntegrateTheSignedReferenceDensityAndItsAbsoluteValue :
∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (FA : ASDClosedGraph.TwoForm S.bundle),
    ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val FA →
    ASDClosedGraph.CurvatureRepresents S.bundle B.val.val 0 →
    S.GeometryConditions →
    S.completion = CompletionGeometryAssembly.geometryData d →
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ (C : AdaptedNormalChart G) (t : Completion.Surface d)
      (U : Set (Model 2)) (a : ℝ),
    let χ := surfaceChart d t
    PositiveNormalChartCondition G C →
    IsOpen U → U ⊆ χ.source → 0 < a →
    C.chart.source = {w | baseCoordinates w ∈ U ∧ normalRadius w < a} →
    (∀ x ∈ U, C.chart (axisCoordinates x) = Completion.surfaceMap d (χ x)) →
    let T := fun x => G.surfaceOrientation.topForm (χ x)
      (fun i => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
        (EuclideanSpace.basisFun (Fin 2) ℝ i))
    ∀ q₀ : ASDGeometry.Complement G,
    let W := {z : Model 4 | z ∈ C.chart.source ∧ ¬ (z 2 = 0 ∧ z 3 = 0)}
    let τ : Model 4 → ASDGeometry.Complement G := fun z =>
      if h : z ∈ W then normalChartPoint G C z h.1 h.2 else q₀
    ∀ (b' : Model 2 → Model 2 →L[ℝ] ℝ)
      (ψ ρ : ASDGeometry.Complement G → ℝ) (ψ₀ : ℝ → ℝ)
      (D : Set (Model 2)) (R : ℝ),
    let A := {z : Model 4 | baseCoordinates z ∈ D ∧
      0 < normalRadius z ∧ normalRadius z ≤ R}
    let F₀ := normalCurvatureRead b'
    let c := fun z : Model 4 => omega / (4 * Real.pi ^ 2) *
      (deriv ψ₀ (normalRadius z) / normalRadius z) * F₀ (baseCoordinates z)
    let ε := fun z : Model 4 => Real.sign (T (baseCoordinates z))
    let j := nativeRelativeDerivativeDensity S S.reference B ψ
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w := fun (z : Model 4) (i : Fin 4) => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) τ z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E i))
    let M : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
      (ASDGeometry.tangentCoordinates S.completion (τ z) (w z j)).ofLp i
    let V := fun z => ASDGeometry.volumeCoefficient S.completion S.metricData.metric (τ z)
    let J := fun z => V z * (M z).det
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    MeasurableSet A → ∀ hA : A ⊆ W,
    (∀ z (h : z ∈ A),
    let hz := (hA h).1
    let hn := (hA h).2
    let q := normalChartPoint S.completion C z hz hn
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w := fun i : Fin 4 => normalChartVector S.completion C z hz hn (E i)
    let F := normalCurvatureRead b' (baseCoordinates z)
    let r := normalRadius z
    ∃ H₀ : S.bundle.Fiber q →L[ℂ] S.bundle.Fiber q,
    H₀ ^ 2 = -1 ∧
    (∀ i j : Fin 4, i < j →
      ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q) (FA q ![w i,w j]) =
        (F * ((E i) 0 * (E j) 1 - (E i) 1 * (E j) 0)) • H₀) ∧
    (∀ (i : Fin 4) (σ : ASDAdjoint.OriginalSection S.bundle),
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model S.bundle.Fiber)) q →
      S.reference.val.val σ q (w i) - B.val.val σ q (w i) =
        ((b' (baseCoordinates z) (baseCoordinates (E i)) -
          omega * angularCoefficient z (E i)) • H₀) (σ q)) ∧
    ρ q = r ∧
    (∀ v : Model 4,
      mvfderiv (𝓡 4) ρ q (normalChartVector S.completion C z hz hn v) =
        fderiv ℝ normalRadius z v ∧
      fderiv ℝ normalRadius z v = radialCoefficient z v) ∧
    mvfderiv (𝓡 4) ψ q = deriv ψ₀ r • mvfderiv (𝓡 4) ρ q) →
    IntegrableOn j (τ '' A) S.measure →
    MeasurableSet (τ '' A) ∧
    (∀ z ∈ A, J z ≠ 0 ∧ Real.sign (J z) = ε z ∧
      j (τ z) * |J z| = c z * ε z ∧ |j (τ z)| * |J z| = |c z| ∧
      |c z * ε z| = |c z|) ∧
    IntegrableOn (fun z => c z * ε z) A volume ∧
    IntegrableOn (fun z => |c z|) A volume ∧
    (∫ q in τ '' A, j q ∂S.measure) = (∫ z in A, c z * ε z) ∧
    (∫ q in τ '' A, |j q| ∂S.measure) = (∫ z in A, |c z|) ∧
    |∫ z in A, c z * ε z| ≤ (∫ z in A, |c z|) ∧
    (∫ z in A, |c z * ε z|) = (∫ z in A, |c z|) ∧
    (∀ L : Set (Model 4), MeasurableSet L → L ⊆ A →
      (∫ q in (τ '' A) \ (τ '' L), j q ∂S.measure) =
        (∫ z in A, c z * ε z) - (∫ z in L, c z * ε z) ∧
      (∫ q in (τ '' A) \ (τ '' L), |j q| ∂S.measure) =
        (∫ z in A, |c z|) - (∫ z in L, |c z|) ∧
      |(∫ z in A, c z * ε z) - (∫ z in L, c z * ε z)| ≤
        (∫ z in A, |c z|) - (∫ z in L, |c z|)) ∧
    ∀ L : Set (Model 4), MeasurableSet L → L ⊆ A →
      MeasurableSet (τ '' L) ∧
      IntegrableOn (fun z => c z * ε z) L volume ∧
      IntegrableOn (fun z => |c z|) L volume ∧
      (∫ q in τ '' L, j q ∂S.measure) = (∫ z in L, c z * ε z) ∧
      (∫ q in τ '' L, |j q| ∂S.measure) = (∫ z in L, |c z|) ∧
      |∫ z in L, c z * ε z| ≤ (∫ z in L, |c z|) ∧
      ∀ f : ASDGeometry.Complement G → ℝ,
        IntegrableOn (fun q => f q * j q) (τ '' L) S.measure →
        IntegrableOn (fun z => f (τ z) * (c z * ε z)) L volume ∧
        IntegrableOn (fun z => |f (τ z)| * |c z|) L volume ∧
        (∫ q in τ '' L, f q * j q ∂S.measure) =
          (∫ z in L, f (τ z) * (c z * ε z)) ∧
        (∫ q in τ '' L, |f q * j q| ∂S.measure) =
          (∫ z in L, |f (τ z)| * |c z|) ∧
        |∫ z in L, f (τ z) * (c z * ε z)| ≤ (∫ z in L, |f (τ z)| * |c z|) := by
  intro K d ν omega S B FA hFA hFB hg he G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  intro C t U a χ hpos ho hU ha hsrc haxis T q₀ W τ b' ψ ρ ψ₀ D R A F₀ c ε j E w M V J
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro hm hA hframe hi
  obtain ⟨_, _, hpoint⟩ :=
    thePuncturedDensityReadsTheOrientedSurfaceCoefficient
      S B FA hFA hFB hg he C t U a hpos ho hU ha hsrc haxis q₀
  have hread (z : Model 4) (hz : z ∈ A) :
      J z ≠ 0 ∧ Real.sign (J z) = ε z ∧
      j (τ z) * |J z| = c z * ε z ∧
      |j (τ z)| * |J z| = |c z| ∧
      |c z * ε z| = |c z| := by
    obtain ⟨H₀, hsq, hcurv, hconn, hρ, hrad, hψ⟩ := hframe z hz
    obtain ⟨_, _, _, _, _, hj, _, _, hsign, _, _, _, _, _, hs, ht, _⟩ :=
      hpoint z (hA hz) b' H₀ hsq hcurv hconn ψ ρ
        (deriv ψ₀ (normalRadius z)) hρ hrad hψ
    have hs' : j (τ z) * |J z| = c z * ε z := hs
    have ht' : |j (τ z)| * |J z| = |c z| := ht
    refine ⟨hj, hsign, hs', ht', ?_⟩
    rw [← hs', abs_mul, abs_abs, ht']
  have hopen : IsOpen W :=
    (the_adapted_normal_chart_identifies_the_punctured_source_and_its_inverse_differential
      G C q₀).1
  have hpieces :
    ∀ L : Set (Model 4), MeasurableSet L → L ⊆ A →
      MeasurableSet (τ '' L) ∧
      IntegrableOn (fun z => c z * ε z) L volume ∧
      IntegrableOn (fun z => |c z|) L volume ∧
      (∫ q in τ '' L, j q ∂S.measure) = (∫ z in L, c z * ε z) ∧
      (∫ q in τ '' L, |j q| ∂S.measure) = (∫ z in L, |c z|) ∧
      |∫ z in L, c z * ε z| ≤ (∫ z in L, |c z|) ∧
      ∀ f : ASDGeometry.Complement G → ℝ,
        IntegrableOn (fun q => f q * j q) (τ '' L) S.measure →
        IntegrableOn (fun z => f (τ z) * (c z * ε z)) L volume ∧
        IntegrableOn (fun z => |f (τ z)| * |c z|) L volume ∧
        (∫ q in τ '' L, f q * j q ∂S.measure) =
          (∫ z in L, f (τ z) * (c z * ε z)) ∧
        (∫ q in τ '' L, |f q * j q| ∂S.measure) =
          (∫ z in L, |f (τ z)| * |c z|) ∧
        |∫ z in L, f (τ z) * (c z * ε z)| ≤ (∫ z in L, |f (τ z)| * |c z|) := by
    intro L hL hl
    obtain ⟨himage, _, _, _, htransfer⟩ :=
      the_adapted_normal_chart_transports_absolute_volume_across_all_ordinary_charts
        S C q₀ W L hg hopen (Subset.refl W) hL (hl.trans hA)
    refine ⟨himage, localizedPair S.measure τ J c ε A j hi ?_ L hL hl ?_⟩
    · intro z hz
      obtain ⟨_, _, hs, ht, _⟩ := hread z hz
      exact ⟨hs, ht⟩
    · intro h hh
      obtain ⟨hi', heq, _⟩ := htransfer h hh
      exact ⟨hi', heq⟩
  obtain ⟨himage, hg', hv, hs, ht, hb, _⟩ := hpieces A hm (Subset.refl A)
  have habs : (∫ z in A, |c z * ε z|) = (∫ z in A, |c z|) := by
    refine setIntegral_congr_fun hm ?_
    intro z hz
    obtain ⟨_, _, _, _, heq⟩ := hread z hz
    exact heq
  refine ⟨himage, hread, hg', hv, hs, ht, hb, habs, ?_, hpieces⟩
  intro L hL hl
  obtain ⟨himage', _, _, hs', ht', _⟩ := hpieces L hL hl
  exact truncationEstimate S.measure τ j A L (fun z => c z * ε z)
    (fun z => |c z|) hl himage' hi hs ht hs' ht'

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (FA : ASDClosedGraph.TwoForm S.bundle),
    ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val FA →
    ASDClosedGraph.CurvatureRepresents S.bundle B.val.val 0 →
    S.GeometryConditions →
    S.completion = CompletionGeometryAssembly.geometryData d →
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ (C : AdaptedNormalChart G) (t : Completion.Surface d)
      (U : Set (Model 2)) (a : ℝ),
    let χ := surfaceChart d t
    PositiveNormalChartCondition G C →
    IsOpen U → U ⊆ χ.source → 0 < a →
    C.chart.source = {w | baseCoordinates w ∈ U ∧ normalRadius w < a} →
    (∀ x ∈ U, C.chart (axisCoordinates x) = Completion.surfaceMap d (χ x)) →
    let T := fun x => G.surfaceOrientation.topForm (χ x)
      (fun i => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
        (EuclideanSpace.basisFun (Fin 2) ℝ i))
    ∀ q₀ : ASDGeometry.Complement G,
    let W := {z : Model 4 | z ∈ C.chart.source ∧ ¬ (z 2 = 0 ∧ z 3 = 0)}
    let τ : Model 4 → ASDGeometry.Complement G := fun z =>
      if h : z ∈ W then normalChartPoint G C z h.1 h.2 else q₀
    ∀ (b' : Model 2 → Model 2 →L[ℝ] ℝ)
      (ψ ρ : ASDGeometry.Complement G → ℝ) (ψ₀ : ℝ → ℝ)
      (D : Set (Model 2)) (R : ℝ),
    let A := {z : Model 4 | baseCoordinates z ∈ D ∧
      0 < normalRadius z ∧ normalRadius z ≤ R}
    let F₀ := normalCurvatureRead b'
    let c := fun z : Model 4 => omega / (4 * Real.pi ^ 2) *
      (deriv ψ₀ (normalRadius z) / normalRadius z) * F₀ (baseCoordinates z)
    let ε := fun z : Model 4 => Real.sign (T (baseCoordinates z))
    let j := nativeRelativeDerivativeDensity S S.reference B ψ
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w := fun (z : Model 4) (i : Fin 4) => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) τ z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E i))
    let M : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
      (ASDGeometry.tangentCoordinates S.completion (τ z) (w z j)).ofLp i
    let V := fun z => ASDGeometry.volumeCoefficient S.completion S.metricData.metric (τ z)
    let J := fun z => V z * (M z).det
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    MeasurableSet A → ∀ hA : A ⊆ W,
    (∀ z (h : z ∈ A),
    let hz := (hA h).1
    let hn := (hA h).2
    let q := normalChartPoint S.completion C z hz hn
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w := fun i : Fin 4 => normalChartVector S.completion C z hz hn (E i)
    let F := normalCurvatureRead b' (baseCoordinates z)
    let r := normalRadius z
    ∃ H₀ : S.bundle.Fiber q →L[ℂ] S.bundle.Fiber q,
    H₀ ^ 2 = -1 ∧
    (∀ i j : Fin 4, i < j →
      ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q) (FA q ![w i,w j]) =
        (F * ((E i) 0 * (E j) 1 - (E i) 1 * (E j) 0)) • H₀) ∧
    (∀ (i : Fin 4) (σ : ASDAdjoint.OriginalSection S.bundle),
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model S.bundle.Fiber)) q →
      S.reference.val.val σ q (w i) - B.val.val σ q (w i) =
        ((b' (baseCoordinates z) (baseCoordinates (E i)) -
          omega * angularCoefficient z (E i)) • H₀) (σ q)) ∧
    ρ q = r ∧
    (∀ v : Model 4,
      mvfderiv (𝓡 4) ρ q (normalChartVector S.completion C z hz hn v) =
        fderiv ℝ normalRadius z v ∧
      fderiv ℝ normalRadius z v = radialCoefficient z v) ∧
    mvfderiv (𝓡 4) ψ q = deriv ψ₀ r • mvfderiv (𝓡 4) ρ q) →
    IntegrableOn j (τ '' A) S.measure →
    MeasurableSet (τ '' A) ∧
    (∀ z ∈ A, J z ≠ 0 ∧ Real.sign (J z) = ε z ∧
      j (τ z) * |J z| = c z * ε z ∧ |j (τ z)| * |J z| = |c z| ∧
      |c z * ε z| = |c z|) ∧
    IntegrableOn (fun z => c z * ε z) A volume ∧
    IntegrableOn (fun z => |c z|) A volume ∧
    (∫ q in τ '' A, j q ∂S.measure) = (∫ z in A, c z * ε z) ∧
    (∫ q in τ '' A, |j q| ∂S.measure) = (∫ z in A, |c z|) ∧
    |∫ z in A, c z * ε z| ≤ (∫ z in A, |c z|) ∧
    (∫ z in A, |c z * ε z|) = (∫ z in A, |c z|) ∧
    (∀ L : Set (Model 4), MeasurableSet L → L ⊆ A →
      (∫ q in (τ '' A) \ (τ '' L), j q ∂S.measure) =
        (∫ z in A, c z * ε z) - (∫ z in L, c z * ε z) ∧
      (∫ q in (τ '' A) \ (τ '' L), |j q| ∂S.measure) =
        (∫ z in A, |c z|) - (∫ z in L, |c z|) ∧
      |(∫ z in A, c z * ε z) - (∫ z in L, c z * ε z)| ≤
        (∫ z in A, |c z|) - (∫ z in L, |c z|)) ∧
    ∀ L : Set (Model 4), MeasurableSet L → L ⊆ A →
      MeasurableSet (τ '' L) ∧
      IntegrableOn (fun z => c z * ε z) L volume ∧
      IntegrableOn (fun z => |c z|) L volume ∧
      (∫ q in τ '' L, j q ∂S.measure) = (∫ z in L, c z * ε z) ∧
      (∫ q in τ '' L, |j q| ∂S.measure) = (∫ z in L, |c z|) ∧
      |∫ z in L, c z * ε z| ≤ (∫ z in L, |c z|) ∧
      ∀ f : ASDGeometry.Complement G → ℝ,
        IntegrableOn (fun q => f q * j q) (τ '' L) S.measure →
        IntegrableOn (fun z => f (τ z) * (c z * ε z)) L volume ∧
        IntegrableOn (fun z => |f (τ z)| * |c z|) L volume ∧
        (∫ q in τ '' L, f q * j q ∂S.measure) =
          (∫ z in L, f (τ z) * (c z * ε z)) ∧
        (∫ q in τ '' L, |f q * j q| ∂S.measure) =
          (∫ z in L, |f (τ z)| * |c z|) ∧
        |∫ z in L, f (τ z) * (c z * ε z)| ≤ (∫ z in L, |f (τ z)| * |c z|) := normalCylindersIntegrateTheSignedReferenceDensityAndItsAbsoluteValue.{u}

end KnotHolonomy.ProofExecution20261113.OriginalNormalCylindersIntegrateTheSignedReferenceDensityAndItsAbsoluteValue
