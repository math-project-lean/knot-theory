import Mathlib.MeasureTheory.Integral.Bochner.Set
import KnotHolonomy.ProofExecution20261113.OriginalThePuncturedDensityReadsTheOrientedSurfaceCoefficient
import KnotHolonomy.ProofExecution20261113.OriginalHighSurfacePointsHaveArbitrarilySmallHighPuncturedFibres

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

open OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Dots.Development.SphereIntegration
open OriginalThePuncturedDensityReadsTheOrientedSurfaceCoefficient
open OriginalHighSurfacePointsHaveArbitrarilySmallHighPuncturedFibres

namespace KnotHolonomy.ProofExecution20261113.OriginalLowNormalFramesDetermineTheOrientedDensityOnTheCore

universe u

/-- Extend a slope away from the region where the physical differential was
computed. Agreement is needed only at points with nonzero coefficient.
This also applies when replacing the slope by a radial profile derivative. -/
private theorem replaceSlope (D : Set (Model 4)) (hm : MeasurableSet D)
    (H F ε slope : Model 4 → ℝ) (omega : ℝ)
    (hzero : ∀ z ∈ D, 1 < H z → F z = 0) :
    let c := fun z => omega / (4 * Real.pi ^ 2) * (slope z / normalRadius z) * F z
    ∀ s : Model 4 → ℝ, (∀ z ∈ D, H z ≤ 1 → F z ≠ 0 → slope z = s z) →
      let b := fun z => omega / (4 * Real.pi ^ 2) * (s z / normalRadius z) * F z
      EqOn c b D ∧
      (IntegrableOn (fun z => c z * ε z) D volume ↔
        IntegrableOn (fun z => b z * ε z) D volume) ∧
      (IntegrableOn (fun z => |c z|) D volume ↔
        IntegrableOn (fun z => |b z|) D volume) ∧
      ∀ f : Model 4 → ℝ,
      (∫ z in D, f z * (c z * ε z)) = (∫ z in D, f z * (b z * ε z)) ∧
      (∫ z in D, |f z| * |c z|) = (∫ z in D, |f z| * |b z|) := by
  intro c s hs b
  have he : EqOn c b D := by
    intro z hz
    by_cases hF : F z = 0
    · simp only [c, b, hF, mul_zero]
    have hl : H z ≤ 1 := le_of_not_gt (fun hh => hF (hzero z hz hh))
    exact congrArg (fun x => omega / (4 * Real.pi ^ 2) * (x / normalRadius z) * F z)
      (hs z hz hl hF)
  have hsgn : EqOn (fun z => c z * ε z) (fun z => b z * ε z) D := by
    intro z hz
    exact congrArg (fun x => x * ε z) (he hz)
  have habs : EqOn (fun z => |c z|) (fun z => |b z|) D := by
    intro z hz
    exact congrArg abs (he hz)
  refine ⟨he, integrableOn_congr_fun hsgn hm, integrableOn_congr_fun habs hm, ?_⟩
  intro f
  constructor
  · refine setIntegral_congr_fun hm ?_
    intro z hz
    exact congrArg (fun y => f z * y) (hsgn hz)
  · refine setIntegral_congr_fun hm ?_
    intro z hz
    exact congrArg (fun y => |f z| * y) (habs hz)

/-- The weight need not be measurable for the pointwise replacement or for
the equivalences of integrability on low measurable subregions. -/
private theorem testLowRegion (L : Set (Model 4)) (hm : MeasurableSet L)
    (d c ε f : Model 4 → ℝ)
    (h : ∀ z ∈ L, d z = c z * ε z ∧ |d z| = |c z|) :
    let g := fun z => f z * d z
    let u := fun z => f z * (c z * ε z)
    let v := fun z => |f z| * |c z|
    EqOn g u L ∧ EqOn (fun z => |g z|) v L ∧
    (IntegrableOn g L volume ↔ IntegrableOn u L volume) ∧
    (IntegrableOn (fun z => |g z|) L volume ↔ IntegrableOn v L volume) ∧
    (∫ z in L, g z) = (∫ z in L, u z) ∧
    (∫ z in L, |g z|) = (∫ z in L, v z) ∧
    |∫ z in L, u z| ≤ (∫ z in L, v z) := by
  intro g u v
  have hs : EqOn g u L := by
    intro z hz
    exact congrArg (fun t => f z * t) (h z hz).1
  have ha : EqOn (fun z => |g z|) v L := by
    intro z hz
    change |f z * d z| = |f z| * |c z|
    rw [abs_mul, (h z hz).2]
  have he := setIntegral_congr_fun (μ := volume) hm hs
  have he' := setIntegral_congr_fun (μ := volume) hm ha
  refine ⟨hs, ha, integrableOn_congr_fun hs hm, integrableOn_congr_fun ha hm,
    he, he', ?_⟩
  rw [← he, ← he']
  exact abs_integral_le_integral_abs

/-- At a low point the frame, local one-form and radius witness can all
depend on the point. Only the scalar readout must agree with the prescribed
base function there. No data are requested outside this height range. -/
theorem lowNormalFramesDetermineTheOrientedDensityOnTheCore :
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
    ∀ (F₀ : Model 2 → ℝ) (ψ : ASDGeometry.Complement G → ℝ)
      (D : Set (Model 4)) (slope : Model 4 → ℝ),
    let H := actualCompletedHeight d
    let c := fun z : Model 4 => omega / (4 * Real.pi ^ 2) *
      (slope z / normalRadius z) * F₀ (baseCoordinates z)
    let ε := fun z : Model 4 => Real.sign (T (baseCoordinates z))
    let j := nativeRelativeDerivativeDensity S S.reference B ψ
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w := fun (z : Model 4) (i : Fin 4) => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) τ z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E i))
    let M : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
      (ASDGeometry.tangentCoordinates S.completion (τ z) (w z j)).ofLp i
    let V := fun z => ASDGeometry.volumeCoefficient S.completion S.metricData.metric (τ z)
    let J := fun z => V z * (M z).det
    ∀ hD : D ⊆ W,
    (∀ z (h : z ∈ D), H (C.chart z) ≤ 1 →
    let hz := (hD h).1
    let hn := (hD h).2
    let q := normalChartPoint S.completion C z hz hn
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w := fun i : Fin 4 => normalChartVector S.completion C z hz hn (E i)
    let F := F₀ (baseCoordinates z)
    let r := normalRadius z
    ∃ (b' : Model 2 → Model 2 →L[ℝ] ℝ) (ρ : ASDGeometry.Complement G → ℝ)
      (H₀ : S.bundle.Fiber q →L[ℂ] S.bundle.Fiber q),
    normalCurvatureRead b' (baseCoordinates z) = F ∧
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
    mvfderiv (𝓡 4) ψ q = slope z • mvfderiv (𝓡 4) ρ q) →
    ContDiffOn ℝ ∞ T U ∧
    (∀ x ∈ U, T x ≠ 0) ∧
    (∀ z ∈ D, H (C.chart z) ≤ 1 →
      j (τ z) * |J z| = c z * ε z ∧ |j (τ z)| * |J z| = |c z|) ∧
    (∀ z ∈ D, H (C.chart z) ≤ 1 →
      let x := baseCoordinates z
      let r := normalRadius z
      let F := F₀ x
      let p := τ z
      x ∈ U ∧ 0 < r ∧ p.val = C.chart z ∧ H p.val ≤ 1 ∧
      V z ≠ 0 ∧ (M z).det ≠ 0 ∧ J z ≠ 0 ∧
      Real.sign (J z) = ε z ∧
      (0 < J z ↔ 0 < T x) ∧ (J z < 0 ↔ T x < 0) ∧
      nativeDifferentialWedgedWithRelative S S.reference B ψ p (w z) = c z ∧
      j p * J z = c z ∧ j p = c z / J z ∧
      j p = (c z * ε z) / |J z| ∧ j p * |J z| * ε z = c z ∧
      (j p = 0 ↔ omega = 0 ∨ slope z = 0 ∨ F = 0) ∧
      (0 < j p ↔ 0 < c z * ε z) ∧ (j p < 0 ↔ c z * ε z < 0) ∧
      j p * |J z| * r = omega / (4 * Real.pi ^ 2) * slope z * F * ε z ∧
      |j p| * |J z| * r = |omega / (4 * Real.pi ^ 2) * slope z * F| ∧
      2 * Real.pi * (j p * |J z| * r) =
        omega / (2 * Real.pi) * slope z * F * ε z ∧
      2 * Real.pi * (|j p| * |J z| * r) =
        |omega / (2 * Real.pi) * slope z * F| ∧
      (∀ η : ℝ → ℝ,
        let k := omega / (4 * Real.pi ^ 2) * (deriv η r / r) * F
        (slope z = deriv η r → j p * J z = k ∧ j p * |J z| = k * ε z) ∧
        (slope z = -deriv η r → j p * J z = -k ∧ j p * |J z| = -k * ε z)) ∧
      (0 < T x → j p * |J z| = c z ∧
        (0 < j p ↔ 0 < c z) ∧ (j p < 0 ↔ c z < 0)) ∧
      (T x < 0 → j p * |J z| = -c z ∧
        (0 < j p ↔ c z < 0) ∧ (j p < 0 ↔ 0 < c z)) ∧
      ∀ b : ASDGeometry.Complement G,
        let e := extChartAt (𝓡 4) b
        let L := fderiv ℝ (e ∘ τ) z
        let δ := AdjointCoordinateDensity.density G S.metricData.metric b (e p)
        p ∈ e.source →
        L.det ≠ 0 ∧ 0 < δ ∧ |L.det| * δ = |J z| ∧ ε z * (|L.det| * δ) = J z ∧
        j p * (|L.det| * δ) = c z * ε z ∧ |j p| * (|L.det| * δ) = |c z| ∧
        j p = (c z * ε z) / (|L.det| * δ) ∧
        j p * δ = (c z * ε z) / |L.det| ∧
        j p * (ε z * (|L.det| * δ)) = c z) ∧
    (MeasurableSet D → (∀ z ∈ D, 1 < H (C.chart z) → F₀ (baseCoordinates z) = 0) →
      ∀ s : Model 4 → ℝ, (∀ z ∈ D, H (C.chart z) ≤ 1 →
        F₀ (baseCoordinates z) ≠ 0 → slope z = s z) →
      let b := fun z => omega / (4 * Real.pi ^ 2) *
        (s z / normalRadius z) * F₀ (baseCoordinates z)
      EqOn c b D ∧
      (IntegrableOn (fun z => c z * ε z) D volume ↔
        IntegrableOn (fun z => b z * ε z) D volume) ∧
      (IntegrableOn (fun z => |c z|) D volume ↔
        IntegrableOn (fun z => |b z|) D volume) ∧
      ∀ f : Model 4 → ℝ,
      (∫ z in D, f z * (c z * ε z)) = (∫ z in D, f z * (b z * ε z)) ∧
      (∫ z in D, |f z| * |c z|) = (∫ z in D, |f z| * |b z|)) ∧
    ∀ L : Set (Model 4), MeasurableSet L → L ⊆ D →
      (∀ z ∈ L, H (C.chart z) ≤ 1) →
      ∀ f : Model 4 → ℝ,
        let g := fun z => f z * (j (τ z) * |J z|)
        let u := fun z => f z * (c z * ε z)
        let v := fun z => |f z| * |c z|
        EqOn g u L ∧ EqOn (fun z => |g z|) v L ∧
        (IntegrableOn g L volume ↔ IntegrableOn u L volume) ∧
        (IntegrableOn (fun z => |g z|) L volume ↔ IntegrableOn v L volume) ∧
        (∫ z in L, g z) = (∫ z in L, u z) ∧
        (∫ z in L, |g z|) = (∫ z in L, v z) ∧
        |∫ z in L, u z| ≤ (∫ z in L, v z) := by
  intro K d ν omega S B FA hFA hFB hg he G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  intro C t U a χ hpos ho hU ha hsrc haxis T q₀ W τ F₀ ψ D slope H c ε j E w M V J hD hframe
  obtain ⟨hsmooth, hT, hpoint⟩ :=
    thePuncturedDensityReadsTheOrientedSurfaceCoefficient
      S B FA hFA hFB hg he C t U a hpos ho hU ha hsrc haxis q₀
  have hread (z : Model 4) (hz : z ∈ D) (hl : H (C.chart z) ≤ 1) :
      j (τ z) * |J z| = c z * ε z ∧ |j (τ z)| * |J z| = |c z| := by
    obtain ⟨b', ρ, H₀, hk, hsq, hc, hd, hρ, hr, hψ⟩ := hframe z hz hl
    rw [← hk] at hc
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hs, ht, _⟩ :=
      hpoint z (hD hz) b' H₀ hsq hc hd ψ ρ (slope z) hρ hr hψ
    change j (τ z) * |J z| =
      omega / (4 * Real.pi ^ 2) * (slope z / normalRadius z) *
        normalCurvatureRead b' (baseCoordinates z) * ε z at hs
    change |j (τ z)| * |J z| =
      |omega / (4 * Real.pi ^ 2) * (slope z / normalRadius z) *
        normalCurvatureRead b' (baseCoordinates z)| at ht
    rw [hk] at hs ht
    exact ⟨hs, ht⟩
  refine ⟨hsmooth, hT, hread, ?_, ?_, ?_⟩
  · intro z hz hl x r F p
    obtain ⟨b', ρ, H₀, hk, hsq, hc, hd, hρ, hr, hψ⟩ := hframe z hz hl
    rw [← hk] at hc
    obtain ⟨hx, hrad, hpq, hV, hM, hJ, _, _, hsign, hp, hn, hw, hprod,
      hquot, _, _, hzero, hdiv, hcancel, hplus, hminus, hforward, hreverse,
      hr₁, hr₂,
      ha₁, ha₂, hprofiles, hcoord⟩ :=
      hpoint z (hD hz) b' H₀ hsq hc hd ψ ρ (slope z) hρ hr hψ
    have heq : p.val = C.chart z := congrArg Subtype.val hpq
    have hheight : H p.val ≤ 1 := by rw [heq]; exact hl
    have hF : F = normalCurvatureRead b' (baseCoordinates z) := hk.symm
    have hc' : c z = omega / (4 * Real.pi ^ 2) * (slope z / r) *
        normalCurvatureRead b' (baseCoordinates z) :=
      congrArg (fun y => omega / (4 * Real.pi ^ 2) * (slope z / r) * y) hF
    rw [hc', hF]
    refine ⟨hx, hrad, heq, hheight, hV, hM, hJ, hsign, hp, hn, hw, hprod, hquot,
      hdiv, hcancel, hzero, hplus, hminus, hr₁, hr₂, ha₁, ha₂,
      hprofiles, hforward, hreverse, ?_⟩
    intro b e L δ hb
    obtain ⟨hL, hδ, hm, ho', _, hs, ht, hdivδ, hscale, hproduct⟩ := hcoord b hb
    exact ⟨hL, hδ, hm, ho', hs, ht, hdivδ, hscale, hproduct⟩
  · intro hm hzero
    exact replaceSlope D hm (fun z => H (C.chart z)) (fun z => F₀ (baseCoordinates z))
      ε slope omega hzero
  · intro L hm hL hl f
    refine testLowRegion L hm (fun z => j (τ z) * |J z|) c ε f ?_
    intro z hz
    obtain ⟨hs, ht⟩ := hread z (hL hz) (hl z hz)
    refine ⟨hs, ?_⟩
    rw [abs_mul, abs_abs, ht]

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
    ∀ (F₀ : Model 2 → ℝ) (ψ : ASDGeometry.Complement G → ℝ)
      (D : Set (Model 4)) (slope : Model 4 → ℝ),
    let H := actualCompletedHeight d
    let c := fun z : Model 4 => omega / (4 * Real.pi ^ 2) *
      (slope z / normalRadius z) * F₀ (baseCoordinates z)
    let ε := fun z : Model 4 => Real.sign (T (baseCoordinates z))
    let j := nativeRelativeDerivativeDensity S S.reference B ψ
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w := fun (z : Model 4) (i : Fin 4) => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) τ z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E i))
    let M : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
      (ASDGeometry.tangentCoordinates S.completion (τ z) (w z j)).ofLp i
    let V := fun z => ASDGeometry.volumeCoefficient S.completion S.metricData.metric (τ z)
    let J := fun z => V z * (M z).det
    ∀ hD : D ⊆ W,
    (∀ z (h : z ∈ D), H (C.chart z) ≤ 1 →
    let hz := (hD h).1
    let hn := (hD h).2
    let q := normalChartPoint S.completion C z hz hn
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w := fun i : Fin 4 => normalChartVector S.completion C z hz hn (E i)
    let F := F₀ (baseCoordinates z)
    let r := normalRadius z
    ∃ (b' : Model 2 → Model 2 →L[ℝ] ℝ) (ρ : ASDGeometry.Complement G → ℝ)
      (H₀ : S.bundle.Fiber q →L[ℂ] S.bundle.Fiber q),
    normalCurvatureRead b' (baseCoordinates z) = F ∧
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
    mvfderiv (𝓡 4) ψ q = slope z • mvfderiv (𝓡 4) ρ q) →
    ContDiffOn ℝ ∞ T U ∧
    (∀ x ∈ U, T x ≠ 0) ∧
    (∀ z ∈ D, H (C.chart z) ≤ 1 →
      j (τ z) * |J z| = c z * ε z ∧ |j (τ z)| * |J z| = |c z|) ∧
    (∀ z ∈ D, H (C.chart z) ≤ 1 →
      let x := baseCoordinates z
      let r := normalRadius z
      let F := F₀ x
      let p := τ z
      x ∈ U ∧ 0 < r ∧ p.val = C.chart z ∧ H p.val ≤ 1 ∧
      V z ≠ 0 ∧ (M z).det ≠ 0 ∧ J z ≠ 0 ∧
      Real.sign (J z) = ε z ∧
      (0 < J z ↔ 0 < T x) ∧ (J z < 0 ↔ T x < 0) ∧
      nativeDifferentialWedgedWithRelative S S.reference B ψ p (w z) = c z ∧
      j p * J z = c z ∧ j p = c z / J z ∧
      j p = (c z * ε z) / |J z| ∧ j p * |J z| * ε z = c z ∧
      (j p = 0 ↔ omega = 0 ∨ slope z = 0 ∨ F = 0) ∧
      (0 < j p ↔ 0 < c z * ε z) ∧ (j p < 0 ↔ c z * ε z < 0) ∧
      j p * |J z| * r = omega / (4 * Real.pi ^ 2) * slope z * F * ε z ∧
      |j p| * |J z| * r = |omega / (4 * Real.pi ^ 2) * slope z * F| ∧
      2 * Real.pi * (j p * |J z| * r) =
        omega / (2 * Real.pi) * slope z * F * ε z ∧
      2 * Real.pi * (|j p| * |J z| * r) =
        |omega / (2 * Real.pi) * slope z * F| ∧
      (∀ η : ℝ → ℝ,
        let k := omega / (4 * Real.pi ^ 2) * (deriv η r / r) * F
        (slope z = deriv η r → j p * J z = k ∧ j p * |J z| = k * ε z) ∧
        (slope z = -deriv η r → j p * J z = -k ∧ j p * |J z| = -k * ε z)) ∧
      (0 < T x → j p * |J z| = c z ∧
        (0 < j p ↔ 0 < c z) ∧ (j p < 0 ↔ c z < 0)) ∧
      (T x < 0 → j p * |J z| = -c z ∧
        (0 < j p ↔ c z < 0) ∧ (j p < 0 ↔ 0 < c z)) ∧
      ∀ b : ASDGeometry.Complement G,
        let e := extChartAt (𝓡 4) b
        let L := fderiv ℝ (e ∘ τ) z
        let δ := AdjointCoordinateDensity.density G S.metricData.metric b (e p)
        p ∈ e.source →
        L.det ≠ 0 ∧ 0 < δ ∧ |L.det| * δ = |J z| ∧ ε z * (|L.det| * δ) = J z ∧
        j p * (|L.det| * δ) = c z * ε z ∧ |j p| * (|L.det| * δ) = |c z| ∧
        j p = (c z * ε z) / (|L.det| * δ) ∧
        j p * δ = (c z * ε z) / |L.det| ∧
        j p * (ε z * (|L.det| * δ)) = c z) ∧
    (MeasurableSet D → (∀ z ∈ D, 1 < H (C.chart z) → F₀ (baseCoordinates z) = 0) →
      ∀ s : Model 4 → ℝ, (∀ z ∈ D, H (C.chart z) ≤ 1 →
        F₀ (baseCoordinates z) ≠ 0 → slope z = s z) →
      let b := fun z => omega / (4 * Real.pi ^ 2) *
        (s z / normalRadius z) * F₀ (baseCoordinates z)
      EqOn c b D ∧
      (IntegrableOn (fun z => c z * ε z) D volume ↔
        IntegrableOn (fun z => b z * ε z) D volume) ∧
      (IntegrableOn (fun z => |c z|) D volume ↔
        IntegrableOn (fun z => |b z|) D volume) ∧
      ∀ f : Model 4 → ℝ,
      (∫ z in D, f z * (c z * ε z)) = (∫ z in D, f z * (b z * ε z)) ∧
      (∫ z in D, |f z| * |c z|) = (∫ z in D, |f z| * |b z|)) ∧
    ∀ L : Set (Model 4), MeasurableSet L → L ⊆ D →
      (∀ z ∈ L, H (C.chart z) ≤ 1) →
      ∀ f : Model 4 → ℝ,
        let g := fun z => f z * (j (τ z) * |J z|)
        let u := fun z => f z * (c z * ε z)
        let v := fun z => |f z| * |c z|
        EqOn g u L ∧ EqOn (fun z => |g z|) v L ∧
        (IntegrableOn g L volume ↔ IntegrableOn u L volume) ∧
        (IntegrableOn (fun z => |g z|) L volume ↔ IntegrableOn v L volume) ∧
        (∫ z in L, g z) = (∫ z in L, u z) ∧
        (∫ z in L, |g z|) = (∫ z in L, v z) ∧
        |∫ z in L, u z| ≤ (∫ z in L, v z) := lowNormalFramesDetermineTheOrientedDensityOnTheCore.{u}

end KnotHolonomy.ProofExecution20261113.OriginalLowNormalFramesDetermineTheOrientedDensityOnTheCore
