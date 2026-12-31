import KnotHolonomy.ProofExecution20261113.OriginalLowNormalFramesDetermineTheOrientedDensityOnTheCore
import KnotHolonomy.ProofExecution20261113.OriginalTheHorizontalCoefficientVanishesAboveTheCore
import KnotHolonomy.ProofExecution20261113.OriginalTheAdaptedNormalChartTransportsAbsoluteVolumeAcrossAllOrdinaryCharts
import KnotHolonomy.ProofExecution20261113.OriginalNormalCylindersIntegrateTheSignedReferenceDensityAndItsAbsoluteValue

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

open OriginalHighSurfacePointsHaveArbitrarilySmallHighPuncturedFibres
open OriginalASDLinearizationToNativeFredholm
open OriginalUnitCutoffCurvatureHasItsActualSixResidueComponents
open KnotHolonomy.Dots.Development.SphereIntegration

open OriginalLowNormalFramesDetermineTheOrientedDensityOnTheCore
open OriginalTheHorizontalCoefficientVanishesAboveTheCore
open OriginalTheAdaptedNormalChartTransportsAbsoluteVolumeAcrossAllOrdinaryCharts
open OriginalNormalCylindersIntegrateTheSignedReferenceDensityAndItsAbsoluteValue

namespace KnotHolonomy.ProofExecution20261113.OriginalCoreFrameDataGiveTheNormalDensityIntegralAtEveryHeight

universe u

open private localizedPair from
  KnotHolonomy.ProofExecution20261113.OriginalNormalCylindersIntegrateTheSignedReferenceDensityAndItsAbsoluteValue
open private truncationEstimate from
  KnotHolonomy.ProofExecution20261113.OriginalNormalCylindersIntegrateTheSignedReferenceDensityAndItsAbsoluteValue

/-- The physical domain is an arbitrary measurable part of a punctured
chart. The frame hypothesis stops at height one. Beyond it the ambient
residue identity near the surface and the vanishing physical fields supply
the two zero factors independently of the chosen slope extension. -/
theorem coreFrameDataGiveTheNormalDensityIntegralAtEveryHeight :
∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
    let G := S.completion; let E := S.bundle; let R := S.normalReduction
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    letI := G.ambientT2
    letI := G.surfaceCharts; letI := G.surfaceManifold
    S.GeometryConditions →
    ∀ (B : ASDConfiguration.SmoothSU2Connection E)
      (FA : ASDClosedGraph.TwoForm E),
    ASDClosedGraph.CurvatureRepresents E S.reference.val.val FA →
    (∀ q : ASDGeometry.Complement G, 1 < actualCompletedHeight d q.val → FA q = 0) →
    let M := Completion.Ambient d
    let D' := S.metricData.normalCharts
    ∀ (W : Completion.Surface d → Set (Model 2)) (s : ℝ)
    (P : M → M) (O : ℝ → Set M)
    (L₀ : Completion.Surface d → Model 2 → M),
  0 < s →
  (∀ t, (surfaceChart d t).symm t ∈ W t ∧ W t ⊆ (surfaceChart d t).source) →
  (∀ a : ℝ, 0 < a → a < s / 2 → EqOn (P ∘ P) P (O a)) →
  (∀ t, L₀ t = Completion.surfaceMap d ∘ surfaceChart d t) →
  (∀ t, (D' t).chart.source =
    {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
  (∀ t, ∀ w ∈ (D' t).chart.source,
    P ((D' t).chart w) = L₀ t (baseCoordinates w) ∧
    (∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a))) →
  let H := actualCompletedHeight d
  (∀ a : ℝ, 0 < a → a < s / 2 →
    ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
    openEndMap (d := d) e p ∈ O a →
    ∃ u : UnitS3, P (openEndMap (d := d) e p) = openEndMap (d := d) e (u, p.2)) →
  ∀ V' : Set M, IsOpen V' → range (Completion.surfaceMap d) ⊆ V' →
  ∀ K₀ : Completion.Surface d → Model 2 → ℝ,
  (∀ t : Completion.Surface d,
    let C := D' t
    ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      C.chart z ∈ V' →
      let q := normalChartPoint G C z hz hn
      (∀ᶠ r in 𝓝 (normalRadius z), S.cutoff r = 1) ∧
      ∃ hR : q.val ∈ R.neighborhood,
          let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          (∀ i j : Fin 4, i < j →
            let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ i))
            let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ j))
            ∀ e : E.AmbientFiber q.val,
              ASDCharacteristicNumbers.ambientCurvatureAction E S.ambientReference
                (FiberBundle.extend (Model 4) uA) (FiberBundle.extend (Model 4) vA)
                (FiberBundle.extend SU2Model e) q.val =
                (K₀ t (baseCoordinates z) * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) •
                  ASDReference.residueAction E R ⟨q.val,hR⟩ e)) →
  let k := fun t x => K₀ t x - omega * normalCurvatureRead (S.metricData.normalConnections t) x
  ASDClosedGraph.CurvatureRepresents E B.val.val 0 →
  S.completion = CompletionGeometryAssembly.geometryData d →
  ∀ (ψ : ASDGeometry.Complement G → ℝ),
  let j := nativeRelativeDerivativeDensity S S.reference B ψ
  (∀ q : ASDGeometry.Complement G, 1 < H q.val → j q = 0) →
  ∀ (t : Completion.Surface d) (q₀ : ASDGeometry.Complement G),
  let C := D' t
  let χ := surfaceChart d t
  let T := fun x => G.surfaceOrientation.topForm (χ x)
    (fun i => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
      (EuclideanSpace.basisFun (Fin 2) ℝ i))
  let Z := {z : Model 4 | z ∈ C.chart.source ∧ ¬ (z 2 = 0 ∧ z 3 = 0)}
  let τ : Model 4 → ASDGeometry.Complement G := fun z =>
    if h : z ∈ Z then normalChartPoint G C z h.1 h.2 else q₀
  let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let v := fun (z : Model 4) (i : Fin 4) => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) τ z
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ i))
  let A : Model 4 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun z i l =>
      (ASDGeometry.tangentCoordinates G (τ z) (v z l)).ofLp i
  let J := fun z => ASDGeometry.volumeCoefficient G S.metricData.metric (τ z) * (A z).det
  let ε := fun z => Real.sign (T (baseCoordinates z))
  let F := fun z => k t (baseCoordinates z)
  IsOpen (W t) →
  PositiveNormalChartCondition G C →
  (∀ x ∈ W t, C.chart (axisCoordinates x) = Completion.surfaceMap d (χ x)) →
  ∀ (D : Set (Model 4)), MeasurableSet D → ∀ hD : D ⊆ Z,
  ∀ slope : Model 4 → ℝ,
  let c := fun z => omega / (4 * Real.pi ^ 2) * (slope z / normalRadius z) * F z
  (∀ z (h : z ∈ D), H (C.chart z) ≤ 1 →
    let hz := (hD h).1
    let hn := (hD h).2
    let q := normalChartPoint S.completion C z hz hn
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w := fun i : Fin 4 => normalChartVector S.completion C z hz hn (E i)
    let F := k t (baseCoordinates z)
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
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  MeasurableSet (τ '' D) ∧
  (∀ z ∈ D, j (τ z) * |J z| = c z * ε z ∧
    |j (τ z)| * |J z| = |c z| ∧ |c z * ε z| = |c z|) ∧
  (∀ z ∈ D,
    let p := τ z
    let r := normalRadius z
    0 < r ∧ p.val = C.chart z ∧ J z ≠ 0 ∧
    j p * J z = c z ∧ j p = c z / J z ∧
    j p = (c z * ε z) / |J z| ∧ j p * |J z| * ε z = c z ∧
    (j p = 0 ↔ omega = 0 ∨ slope z = 0 ∨ F z = 0) ∧
    (j p ≠ 0 → H p.val ≤ 1 ∧ H (L₀ t (baseCoordinates z)) ≤ 1) ∧
    j p * |J z| * r = omega / (4 * Real.pi ^ 2) * slope z * F z * ε z ∧
    |j p| * |J z| * r = |omega / (4 * Real.pi ^ 2) * slope z * F z| ∧
    2 * Real.pi * (j p * |J z| * r) =
      omega / (2 * Real.pi) * slope z * F z * ε z ∧
    2 * Real.pi * (|j p| * |J z| * r) =
      |omega / (2 * Real.pi) * slope z * F z|) ∧
  (∀ f : Model 4 → ℝ,
    (∫ z in D, f z * (j (τ z) * |J z|)) = (∫ z in D, f z * (c z * ε z)) ∧
    (∫ z in D, |f z| * (|j (τ z)| * |J z|)) = (∫ z in D, |f z| * |c z|)) ∧
  (∀ s' : Model 4 → ℝ,
    (∀ z ∈ D, H (C.chart z) ≤ 1 → F z ≠ 0 → slope z = s' z) →
    let b := fun z => omega / (4 * Real.pi ^ 2) * (s' z / normalRadius z) * F z
    EqOn c b D ∧
    (IntegrableOn (fun z => c z * ε z) D volume ↔
      IntegrableOn (fun z => b z * ε z) D volume) ∧
    (IntegrableOn (fun z => |c z|) D volume ↔
      IntegrableOn (fun z => |b z|) D volume) ∧
    ∀ f : Model 4 → ℝ,
    (∫ z in D, f z * (c z * ε z)) = (∫ z in D, f z * (b z * ε z)) ∧
    (∫ z in D, |f z| * |c z|) = (∫ z in D, |f z| * |b z|)) ∧
  (IntegrableOn j (τ '' D) S.measure →
    IntegrableOn (fun z => c z * ε z) D volume ∧
    IntegrableOn (fun z => |c z|) D volume ∧
    (∫ q in τ '' D, j q ∂S.measure) = (∫ z in D, c z * ε z) ∧
    (∫ q in τ '' D, |j q| ∂S.measure) = (∫ z in D, |c z|) ∧
    |∫ z in D, c z * ε z| ≤ (∫ z in D, |c z|) ∧
    (∫ z in D, |c z * ε z|) = (∫ z in D, |c z|) ∧
    (∀ L : Set (Model 4), MeasurableSet L → L ⊆ D →
      (∫ q in (τ '' D) \ (τ '' L), j q ∂S.measure) =
        (∫ z in D, c z * ε z) - (∫ z in L, c z * ε z) ∧
      (∫ q in (τ '' D) \ (τ '' L), |j q| ∂S.measure) =
        (∫ z in D, |c z|) - (∫ z in L, |c z|) ∧
      |(∫ z in D, c z * ε z) - (∫ z in L, c z * ε z)| ≤
        (∫ z in D, |c z|) - (∫ z in L, |c z|)) ∧
    ∀ L : Set (Model 4), MeasurableSet L → L ⊆ D →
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
        |∫ z in L, f (τ z) * (c z * ε z)| ≤ (∫ z in L, |f (τ z)| * |c z|)) := by
  intro K d ν omega S G E R
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := E.bundle.normedFiber
  let _ := E.bundle.hermitianFiber
  let _ := E.bundle.realNormedFiber
  let _ := E.bundle.scalarTower
  let _ := E.bundle.totalTopology
  let _ := E.bundle.fiberBundle
  let _ := E.bundle.complexVectorBundle
  let _ := E.bundle.realVectorBundle
  let _ := E.bundle.smoothVectorBundle
  let _ := G.ambientT2
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  intro hg B FA hFA hhigh M D' W s P O L₀ hs hW hid hL hsrc hread H hend V' ho hsub K₀ hamb k
    hFB he ψ j hj t q₀ C χ T Z τ E₄ v A J ε F hWopen hpos haxis D hm hD slope c hframe
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  obtain ⟨_, hzero, hsupport, hglue⟩ :=
    theHorizontalCoefficientVanishesAboveTheCore S hg B FA hFA hhigh W s P O L₀
      hs hW hid hL hsrc hread hend V' ho hsub K₀ hamb
  obtain ⟨habove, hcombine⟩ := hglue ψ hj t q₀
  obtain ⟨_, _, hlow, hdetail, hreplace, _⟩ :=
    lowNormalFramesDetermineTheOrientedDensityOnTheCore S B FA hFA hFB hg he
      C t (W t) (s / 2) hpos hWopen (hW t).2 (half_pos hs) (hsrc t) haxis
      q₀ (k t) ψ D slope hD hframe
  obtain ⟨hall, htest⟩ := hcombine D hm hD slope hlow
  have hopen : IsOpen Z :=
    (the_adapted_normal_chart_identifies_the_punctured_source_and_its_inverse_differential
      G C q₀).1
  obtain ⟨himage, _, hnz, _, _⟩ :=
    the_adapted_normal_chart_transports_absolute_volume_across_all_ordinary_charts
      S C q₀ Z D hg hopen (Subset.refl Z) hm hD
  refine ⟨himage, hall, ?_, htest, ?_, ?_⟩
  · intro z hz p r
    have hJ : J z ≠ 0 := mul_ne_zero (hnz z (hD hz)).1 (hnz z (hD hz)).2
    rcases le_or_gt (H (C.chart z)) 1 with hl | hh
    · obtain ⟨_, hr, hp, hheight, _, _, _, _, _, _, _, hs', hq, hd, heps, hiff,
        _, _, hr₁, hr₂, ha₁, ha₂, _⟩ := hdetail z hz hl
      refine ⟨hr, hp, hJ, hs', hq, hd, heps, hiff, ?_, hr₁, hr₂, ha₁, ha₂⟩
      intro hj'
      have hF : F z ≠ 0 := fun hf => hj' (hiff.mpr (Or.inr (Or.inr hf)))
      exact ⟨hheight, (hsupport t z (hD hz).1 hF).2⟩
    · obtain ⟨_, hr, hp, _, _, hF, hj', hslope⟩ := habove z (hD hz) hh
      obtain ⟨hs', hq, _, _, _, hd, heps, hr₁, hr₂, ha₁, ha₂, _⟩ := hslope (slope z)
      refine ⟨hr, hp, hJ, hs', hq, hd, heps, ?_, ?_, hr₁, hr₂, ha₁, ha₂⟩
      · exact ⟨fun _ => Or.inr (Or.inr hF), fun _ => hj'⟩
      · exact fun hn => (hn hj').elim
  · refine hreplace hm ?_
    intro z hz hh
    exact (hzero t z (hD hz).1 hh).1
  intro hi
  have hpieces :
    ∀ L : Set (Model 4), MeasurableSet L → L ⊆ D →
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
        S C q₀ Z L hg hopen (Subset.refl Z) hL (hl.trans hD)
    refine ⟨himage, localizedPair S.measure τ J c ε D j hi ?_ L hL hl ?_⟩
    · intro z hz
      obtain ⟨hs, ht, _⟩ := hall z hz
      exact ⟨hs, ht⟩
    · intro h hh
      obtain ⟨hi', heq, _⟩ := htransfer h hh
      exact ⟨hi', heq⟩
  obtain ⟨_, hg', hv, hs, ht, hb, _⟩ := hpieces D hm (Subset.refl D)
  have habs : (∫ z in D, |c z * ε z|) = (∫ z in D, |c z|) := by
    refine setIntegral_congr_fun hm ?_
    intro z hz
    obtain ⟨_, _, heq⟩ := hall z hz
    exact heq
  refine ⟨hg', hv, hs, ht, hb, habs, ?_, hpieces⟩
  intro L hL hl
  obtain ⟨himage', _, _, hs', ht', _⟩ := hpieces L hL hl
  exact truncationEstimate S.measure τ j D L (fun z => c z * ε z)
    (fun z => |c z|) hl himage' hi hs ht hs' ht'

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
    let G := S.completion; let E := S.bundle; let R := S.normalReduction
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    letI := G.ambientT2
    letI := G.surfaceCharts; letI := G.surfaceManifold
    S.GeometryConditions →
    ∀ (B : ASDConfiguration.SmoothSU2Connection E)
      (FA : ASDClosedGraph.TwoForm E),
    ASDClosedGraph.CurvatureRepresents E S.reference.val.val FA →
    (∀ q : ASDGeometry.Complement G, 1 < actualCompletedHeight d q.val → FA q = 0) →
    let M := Completion.Ambient d
    let D' := S.metricData.normalCharts
    ∀ (W : Completion.Surface d → Set (Model 2)) (s : ℝ)
    (P : M → M) (O : ℝ → Set M)
    (L₀ : Completion.Surface d → Model 2 → M),
  0 < s →
  (∀ t, (surfaceChart d t).symm t ∈ W t ∧ W t ⊆ (surfaceChart d t).source) →
  (∀ a : ℝ, 0 < a → a < s / 2 → EqOn (P ∘ P) P (O a)) →
  (∀ t, L₀ t = Completion.surfaceMap d ∘ surfaceChart d t) →
  (∀ t, (D' t).chart.source =
    {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
  (∀ t, ∀ w ∈ (D' t).chart.source,
    P ((D' t).chart w) = L₀ t (baseCoordinates w) ∧
    (∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a))) →
  let H := actualCompletedHeight d
  (∀ a : ℝ, 0 < a → a < s / 2 →
    ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
    openEndMap (d := d) e p ∈ O a →
    ∃ u : UnitS3, P (openEndMap (d := d) e p) = openEndMap (d := d) e (u, p.2)) →
  ∀ V' : Set M, IsOpen V' → range (Completion.surfaceMap d) ⊆ V' →
  ∀ K₀ : Completion.Surface d → Model 2 → ℝ,
  (∀ t : Completion.Surface d,
    let C := D' t
    ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      C.chart z ∈ V' →
      let q := normalChartPoint G C z hz hn
      (∀ᶠ r in 𝓝 (normalRadius z), S.cutoff r = 1) ∧
      ∃ hR : q.val ∈ R.neighborhood,
          let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          (∀ i j : Fin 4, i < j →
            let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ i))
            let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ j))
            ∀ e : E.AmbientFiber q.val,
              ASDCharacteristicNumbers.ambientCurvatureAction E S.ambientReference
                (FiberBundle.extend (Model 4) uA) (FiberBundle.extend (Model 4) vA)
                (FiberBundle.extend SU2Model e) q.val =
                (K₀ t (baseCoordinates z) * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) •
                  ASDReference.residueAction E R ⟨q.val,hR⟩ e)) →
  let k := fun t x => K₀ t x - omega * normalCurvatureRead (S.metricData.normalConnections t) x
  ASDClosedGraph.CurvatureRepresents E B.val.val 0 →
  S.completion = CompletionGeometryAssembly.geometryData d →
  ∀ (ψ : ASDGeometry.Complement G → ℝ),
  let j := nativeRelativeDerivativeDensity S S.reference B ψ
  (∀ q : ASDGeometry.Complement G, 1 < H q.val → j q = 0) →
  ∀ (t : Completion.Surface d) (q₀ : ASDGeometry.Complement G),
  let C := D' t
  let χ := surfaceChart d t
  let T := fun x => G.surfaceOrientation.topForm (χ x)
    (fun i => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
      (EuclideanSpace.basisFun (Fin 2) ℝ i))
  let Z := {z : Model 4 | z ∈ C.chart.source ∧ ¬ (z 2 = 0 ∧ z 3 = 0)}
  let τ : Model 4 → ASDGeometry.Complement G := fun z =>
    if h : z ∈ Z then normalChartPoint G C z h.1 h.2 else q₀
  let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let v := fun (z : Model 4) (i : Fin 4) => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) τ z
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ i))
  let A : Model 4 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun z i l =>
      (ASDGeometry.tangentCoordinates G (τ z) (v z l)).ofLp i
  let J := fun z => ASDGeometry.volumeCoefficient G S.metricData.metric (τ z) * (A z).det
  let ε := fun z => Real.sign (T (baseCoordinates z))
  let F := fun z => k t (baseCoordinates z)
  IsOpen (W t) →
  PositiveNormalChartCondition G C →
  (∀ x ∈ W t, C.chart (axisCoordinates x) = Completion.surfaceMap d (χ x)) →
  ∀ (D : Set (Model 4)), MeasurableSet D → ∀ hD : D ⊆ Z,
  ∀ slope : Model 4 → ℝ,
  let c := fun z => omega / (4 * Real.pi ^ 2) * (slope z / normalRadius z) * F z
  (∀ z (h : z ∈ D), H (C.chart z) ≤ 1 →
    let hz := (hD h).1
    let hn := (hD h).2
    let q := normalChartPoint S.completion C z hz hn
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w := fun i : Fin 4 => normalChartVector S.completion C z hz hn (E i)
    let F := k t (baseCoordinates z)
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
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  MeasurableSet (τ '' D) ∧
  (∀ z ∈ D, j (τ z) * |J z| = c z * ε z ∧
    |j (τ z)| * |J z| = |c z| ∧ |c z * ε z| = |c z|) ∧
  (∀ z ∈ D,
    let p := τ z
    let r := normalRadius z
    0 < r ∧ p.val = C.chart z ∧ J z ≠ 0 ∧
    j p * J z = c z ∧ j p = c z / J z ∧
    j p = (c z * ε z) / |J z| ∧ j p * |J z| * ε z = c z ∧
    (j p = 0 ↔ omega = 0 ∨ slope z = 0 ∨ F z = 0) ∧
    (j p ≠ 0 → H p.val ≤ 1 ∧ H (L₀ t (baseCoordinates z)) ≤ 1) ∧
    j p * |J z| * r = omega / (4 * Real.pi ^ 2) * slope z * F z * ε z ∧
    |j p| * |J z| * r = |omega / (4 * Real.pi ^ 2) * slope z * F z| ∧
    2 * Real.pi * (j p * |J z| * r) =
      omega / (2 * Real.pi) * slope z * F z * ε z ∧
    2 * Real.pi * (|j p| * |J z| * r) =
      |omega / (2 * Real.pi) * slope z * F z|) ∧
  (∀ f : Model 4 → ℝ,
    (∫ z in D, f z * (j (τ z) * |J z|)) = (∫ z in D, f z * (c z * ε z)) ∧
    (∫ z in D, |f z| * (|j (τ z)| * |J z|)) = (∫ z in D, |f z| * |c z|)) ∧
  (∀ s' : Model 4 → ℝ,
    (∀ z ∈ D, H (C.chart z) ≤ 1 → F z ≠ 0 → slope z = s' z) →
    let b := fun z => omega / (4 * Real.pi ^ 2) * (s' z / normalRadius z) * F z
    EqOn c b D ∧
    (IntegrableOn (fun z => c z * ε z) D volume ↔
      IntegrableOn (fun z => b z * ε z) D volume) ∧
    (IntegrableOn (fun z => |c z|) D volume ↔
      IntegrableOn (fun z => |b z|) D volume) ∧
    ∀ f : Model 4 → ℝ,
    (∫ z in D, f z * (c z * ε z)) = (∫ z in D, f z * (b z * ε z)) ∧
    (∫ z in D, |f z| * |c z|) = (∫ z in D, |f z| * |b z|)) ∧
  (IntegrableOn j (τ '' D) S.measure →
    IntegrableOn (fun z => c z * ε z) D volume ∧
    IntegrableOn (fun z => |c z|) D volume ∧
    (∫ q in τ '' D, j q ∂S.measure) = (∫ z in D, c z * ε z) ∧
    (∫ q in τ '' D, |j q| ∂S.measure) = (∫ z in D, |c z|) ∧
    |∫ z in D, c z * ε z| ≤ (∫ z in D, |c z|) ∧
    (∫ z in D, |c z * ε z|) = (∫ z in D, |c z|) ∧
    (∀ L : Set (Model 4), MeasurableSet L → L ⊆ D →
      (∫ q in (τ '' D) \ (τ '' L), j q ∂S.measure) =
        (∫ z in D, c z * ε z) - (∫ z in L, c z * ε z) ∧
      (∫ q in (τ '' D) \ (τ '' L), |j q| ∂S.measure) =
        (∫ z in D, |c z|) - (∫ z in L, |c z|) ∧
      |(∫ z in D, c z * ε z) - (∫ z in L, c z * ε z)| ≤
        (∫ z in D, |c z|) - (∫ z in L, |c z|)) ∧
    ∀ L : Set (Model 4), MeasurableSet L → L ⊆ D →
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
        |∫ z in L, f (τ z) * (c z * ε z)| ≤ (∫ z in L, |f (τ z)| * |c z|)) := coreFrameDataGiveTheNormalDensityIntegralAtEveryHeight.{u}

end KnotHolonomy.ProofExecution20261113.OriginalCoreFrameDataGiveTheNormalDensityIntegralAtEveryHeight
