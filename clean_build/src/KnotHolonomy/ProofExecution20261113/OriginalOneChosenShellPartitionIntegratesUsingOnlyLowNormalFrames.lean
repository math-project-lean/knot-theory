import KnotHolonomy.ProofExecution20261113.OriginalCoreFrameDataGiveTheNormalDensityIntegralAtEveryHeight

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

open OriginalCoreFrameDataGiveTheNormalDensityIntegralAtEveryHeight

namespace KnotHolonomy.ProofExecution20261113.OriginalOneChosenShellPartitionIntegratesUsingOnlyLowNormalFrames

universe u

/-- A finite truncation error is controlled by precisely the mass
left out of that same truncation, even when signs vary by chart. -/
private theorem truncationBound
    (I V : ℕ → ℝ) (a b : ℝ)
    (hs : HasSum I a) (hv : HasSum V b)
    (hb : ∀ n, |I n| ≤ V n) (L : Finset ℕ) :
    |a - ∑ n ∈ L, I n| ≤ b - ∑ n ∈ L, V n := by
  have hs' : Tendsto (fun E : Finset ℕ => ∑ n ∈ E, I n) atTop (𝓝 a) := hs
  have hv' : Tendsto (fun E : Finset ℕ => ∑ n ∈ E, V n) atTop (𝓝 b) := hv
  have ht : Tendsto (fun E : Finset ℕ => (∑ n ∈ E, I n) - ∑ n ∈ L, I n)
      atTop (𝓝 (a - ∑ n ∈ L, I n)) :=
    hs'.sub tendsto_const_nhds
  have ht' : Tendsto (fun E : Finset ℕ => (∑ n ∈ E, V n) - ∑ n ∈ L, V n)
      atTop (𝓝 (b - ∑ n ∈ L, V n)) :=
    hv'.sub tendsto_const_nhds
  have hlim : Tendsto (fun E : Finset ℕ =>
      |(∑ n ∈ E, I n) - ∑ n ∈ L, I n|) atTop (𝓝 |a - ∑ n ∈ L, I n|) := by
    simpa only [Real.norm_eq_abs] using ht.norm
  refine le_of_tendsto_of_tendsto hlim ht' ?_
  filter_upwards [eventually_ge_atTop L] with E hE
  change |(∑ n ∈ E, I n) - ∑ n ∈ L, I n| ≤ (∑ n ∈ E, V n) - ∑ n ∈ L, V n
  rw [← Finset.sum_sdiff_eq_sub hE, ← Finset.sum_sdiff_eq_sub hE]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => hb n)

private theorem sumPhysicalPieces
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (Shell : Set X) (F : ℕ → Set X)
    (hm : ∀ n, MeasurableSet (F n))
    (hd : Pairwise (AEDisjoint μ on F)) (hu : (⋃ n, F n) = Shell)
    (g : X → ℝ) (hi : IntegrableOn g Shell μ)
    (I V : ℕ → ℝ)
    (hs : ∀ n, (∫ q in F n, g q ∂μ) = I n)
    (ha : ∀ n, (∫ q in F n, |g q| ∂μ) = V n)
    (hb : ∀ n, |I n| ≤ V n) :
    HasSum I (∫ q in Shell, g q ∂μ) ∧
    HasSum V (∫ q in Shell, |g q| ∂μ) ∧
    Summable (fun n => |I n|) ∧
    (∀ L : Finset ℕ,
      |(∫ q in Shell, g q ∂μ) - ∑ n ∈ L, I n| ≤
        (∫ q in Shell, |g q| ∂μ) - ∑ n ∈ L, V n) := by
  have h : IntegrableOn g (⋃ n, F n) μ := by
    rw [hu]
    exact hi
  have hv : IntegrableOn (fun q => |g q|) (⋃ n, F n) μ := h.integrable.abs
  have s := hasSum_integral_iUnion_ae (fun n => (hm n).nullMeasurableSet) hd h
  have v := hasSum_integral_iUnion_ae (fun n => (hm n).nullMeasurableSet) hd hv
  rw [funext hs, hu] at s
  rw [funext ha, hu] at v
  refine ⟨s, v, ?_, truncationBound I V _ _ s v hb⟩
  refine Summable.of_norm_bounded v.summable ?_
  intro n
  simpa only [Real.norm_eq_abs, abs_abs] using hb n

theorem oneChosenShellPartitionIntegratesUsingOnlyLowNormalFrames :
∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
    let G := S.completion; let E := S.bundle; let Red := S.normalReduction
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
      ∃ hR : q.val ∈ Red.neighborhood,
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
                  ASDReference.residueAction E Red ⟨q.val,hR⟩ e)) →
  let k := fun t x => K₀ t x - omega * normalCurvatureRead (S.metricData.normalConnections t) x
  ASDClosedGraph.CurvatureRepresents E B.val.val 0 →
  S.completion = CompletionGeometryAssembly.geometryData d →
  ∀ (ψ : ASDGeometry.Complement G → ℝ),
  let j := nativeRelativeDerivativeDensity S S.reference B ψ
  (∀ q : ASDGeometry.Complement G, 1 < H q.val → j q = 0) →
  (∀ t, IsOpen (W t)) →
  (∀ t, PositiveNormalChartCondition G (D' t)) →
  (∀ t, ∀ x ∈ W t,
    (D' t).chart (axisCoordinates x) = Completion.surfaceMap d (surfaceChart d t x)) →
  let X := ASDGeometry.Complement G
  letI : MeasurableSpace X := borel X
  ∀ (e : ℕ → Completion.Surface d) (q₀ : X) (Shell : Set X)
    (F : ℕ → Set X) (D : ℕ → Set (Model 2)) (R : ℝ) (ψ₀ : ℝ → ℝ),
  let Z := fun n => {z : Model 4 | z ∈ (D' (e n)).chart.source ∧
    ¬ (z 2 = 0 ∧ z 3 = 0)}
  let τ := fun (n : ℕ) (z : Model 4) =>
    if h : z ∈ Z n then normalChartPoint G (D' (e n)) z h.1 h.2 else q₀
  let U := fun n => {z : Model 4 | baseCoordinates z ∈ D n ∧
    0 < normalRadius z ∧ normalRadius z ≤ R}
  let T := fun n x =>
    let χ := surfaceChart d (e n)
    G.surfaceOrientation.topForm (χ x)
      (fun i => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
        (EuclideanSpace.basisFun (Fin 2) ℝ i))
  let c := fun n (z : Model 4) => omega / (4 * Real.pi ^ 2) *
    (deriv ψ₀ (normalRadius z) / normalRadius z) * k (e n) (baseCoordinates z)
  let ε := fun n (z : Model 4) => Real.sign (T n (baseCoordinates z))
  let I := fun n => ∫ z in U n, c n z * ε n z
  let V := fun n => ∫ z in U n, |c n z|
  Pairwise (AEDisjoint S.measure on F) →
  (⋃ n, F n) = Shell →
  (∀ n, MeasurableSet (U n)) →
  (∀ n, τ n '' U n = F n) →
  ∀ hU : ∀ n, U n ⊆ Z n,
  (∀ n z (h : z ∈ U n), H ((D' (e n)).chart z) ≤ 1 →
    let C := D' (e n)
    let hz := (hU n h).1
    let hn := (hU n h).2
    let q := normalChartPoint S.completion C z hz hn
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w := fun i : Fin 4 => normalChartVector S.completion C z hz hn (E i)
    let F := k (e n) (baseCoordinates z)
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
    mvfderiv (𝓡 4) ψ q = deriv ψ₀ r • mvfderiv (𝓡 4) ρ q) →
  IntegrableOn j Shell S.measure →
  (∀ n, MeasurableSet (F n) ∧ IntegrableOn j (F n) S.measure ∧
    IntegrableOn (fun z => c n z * ε n z) (U n) volume ∧
    IntegrableOn (fun z => |c n z|) (U n) volume ∧
    (∫ q in F n, j q ∂S.measure) = I n ∧
    (∫ q in F n, |j q| ∂S.measure) = V n ∧
    |I n| ≤ V n ∧
    (∀ L : Set (Model 4), MeasurableSet L → L ⊆ U n →
      MeasurableSet (τ n '' L) ∧
      (∫ q in τ n '' L, j q ∂S.measure) = (∫ z in L, c n z * ε n z) ∧
      (∫ q in τ n '' L, |j q| ∂S.measure) = (∫ z in L, |c n z|) ∧
      |I n - (∫ z in L, c n z * ε n z)| ≤ V n - (∫ z in L, |c n z|)) ∧
    ∀ g : X → ℝ, IntegrableOn (fun q => g q * j q) (F n) S.measure →
      IntegrableOn (fun z => g (τ n z) * (c n z * ε n z)) (U n) volume ∧
      IntegrableOn (fun z => |g (τ n z)| * |c n z|) (U n) volume ∧
      (∫ q in F n, g q * j q ∂S.measure) =
        (∫ z in U n, g (τ n z) * (c n z * ε n z)) ∧
      (∫ q in F n, |g q * j q| ∂S.measure) =
        (∫ z in U n, |g (τ n z)| * |c n z|) ∧
      |∫ z in U n, g (τ n z) * (c n z * ε n z)| ≤ (∫ z in U n, |g (τ n z)| * |c n z|)) ∧
  (HasSum I (∫ q in Shell, j q ∂S.measure) ∧
  HasSum V (∫ q in Shell, |j q| ∂S.measure) ∧
  Summable (fun n => |I n|) ∧
  (∀ L : Finset ℕ,
    |(∫ q in Shell, j q ∂S.measure) - ∑ n ∈ L, I n| ≤
      (∫ q in Shell, |j q| ∂S.measure) - ∑ n ∈ L, V n)) ∧
  ∀ g : X → ℝ, IntegrableOn (fun q => g q * j q) Shell S.measure →
  let A := fun n => ∫ z in U n, g (τ n z) * (c n z * ε n z)
  let B₀ := fun n => ∫ z in U n, |g (τ n z)| * |c n z|
  HasSum A (∫ q in Shell, g q * j q ∂S.measure) ∧
  HasSum B₀ (∫ q in Shell, |g q * j q| ∂S.measure) ∧
  Summable (fun n => |A n|) ∧
  (∀ L : Finset ℕ,
    |(∫ q in Shell, g q * j q ∂S.measure) - ∑ n ∈ L, A n| ≤
      (∫ q in Shell, |g q * j q| ∂S.measure) - ∑ n ∈ L, B₀ n) := by
  intro K d ν omega S G E Red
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
    hFB he ψ j hj hopen hpos haxis X
  let _ : MeasurableSpace X := borel X
  intro e q₀ Shell F D R ψ₀ Z τ U T c ε I V hd hu hm him hU hframe hi
  have hsubF (n : ℕ) : F n ⊆ Shell := by
    rw [← hu]
    exact subset_iUnion F n
  have hall (n : ℕ) :
    MeasurableSet (F n) ∧ IntegrableOn j (F n) S.measure ∧
    IntegrableOn (fun z => c n z * ε n z) (U n) volume ∧
    IntegrableOn (fun z => |c n z|) (U n) volume ∧
    (∫ q in F n, j q ∂S.measure) = I n ∧
    (∫ q in F n, |j q| ∂S.measure) = V n ∧
    |I n| ≤ V n ∧
    (∀ L : Set (Model 4), MeasurableSet L → L ⊆ U n →
      MeasurableSet (τ n '' L) ∧
      (∫ q in τ n '' L, j q ∂S.measure) = (∫ z in L, c n z * ε n z) ∧
      (∫ q in τ n '' L, |j q| ∂S.measure) = (∫ z in L, |c n z|) ∧
      |I n - (∫ z in L, c n z * ε n z)| ≤ V n - (∫ z in L, |c n z|)) ∧
    ∀ g : X → ℝ, IntegrableOn (fun q => g q * j q) (F n) S.measure →
      IntegrableOn (fun z => g (τ n z) * (c n z * ε n z)) (U n) volume ∧
      IntegrableOn (fun z => |g (τ n z)| * |c n z|) (U n) volume ∧
      (∫ q in F n, g q * j q ∂S.measure) =
        (∫ z in U n, g (τ n z) * (c n z * ε n z)) ∧
      (∫ q in F n, |g q * j q| ∂S.measure) =
        (∫ z in U n, |g (τ n z)| * |c n z|) ∧
      |∫ z in U n, g (τ n z) * (c n z * ε n z)| ≤ (∫ z in U n, |g (τ n z)| * |c n z|) := by
    have hiF := hi.mono_set (hsubF n)
    have hiτ : IntegrableOn j (τ n '' U n) S.measure := by
      rw [him n]
      exact hiF
    obtain ⟨himage, _, _, _, _, htransfer⟩ :=
      coreFrameDataGiveTheNormalDensityIntegralAtEveryHeight
        S hg B FA hFA hhigh W s P O L₀ hs hW hid hL hsrc hread hend V' ho hsub
        K₀ hamb hFB he ψ hj (e n) q₀ (hopen (e n)) (hpos (e n)) (haxis (e n))
        (U n) (hm n) (hU n) (fun z => deriv ψ₀ (normalRadius z)) (hframe n)
    obtain ⟨hci, hvi, hsi, hai, hb, _, hdiff, hlocal⟩ := htransfer hiτ
    refine ⟨?_, hiF, hci, hvi, ?_, ?_, hb, ?_, ?_⟩
    · rw [← him n]
      exact himage
    · rw [← him n]
      exact hsi
    · rw [← him n]
      exact hai
    · intro L hL hl
      obtain ⟨hmL, _, _, hsL, haL, _⟩ := hlocal L hL hl
      exact ⟨hmL, hsL, haL, (hdiff L hL hl).2.2⟩
    · intro g
      rw [← him n]
      exact (hlocal (U n) (hm n) (Subset.refl _)).2.2.2.2.2.2 g
  have hmF (n) := (hall n).1
  refine ⟨hall, ?_, ?_⟩
  · exact sumPhysicalPieces S.measure Shell F hmF hd hu j hi I V
      (fun n => (hall n).2.2.2.2.1)
      (fun n => (hall n).2.2.2.2.2.1)
      (fun n => (hall n).2.2.2.2.2.2.1)
  · intro g hg' A B₀
    have hw (n : ℕ) :=
      (hall n).2.2.2.2.2.2.2.2 g (hg'.mono_set (hsubF n))
    exact sumPhysicalPieces S.measure Shell F hmF hd hu (fun q => g q * j q) hg' A B₀
      (fun n => (hw n).2.2.1)
      (fun n => (hw n).2.2.2.1)
      (fun n => (hw n).2.2.2.2)

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
    let G := S.completion; let E := S.bundle; let Red := S.normalReduction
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
      ∃ hR : q.val ∈ Red.neighborhood,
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
                  ASDReference.residueAction E Red ⟨q.val,hR⟩ e)) →
  let k := fun t x => K₀ t x - omega * normalCurvatureRead (S.metricData.normalConnections t) x
  ASDClosedGraph.CurvatureRepresents E B.val.val 0 →
  S.completion = CompletionGeometryAssembly.geometryData d →
  ∀ (ψ : ASDGeometry.Complement G → ℝ),
  let j := nativeRelativeDerivativeDensity S S.reference B ψ
  (∀ q : ASDGeometry.Complement G, 1 < H q.val → j q = 0) →
  (∀ t, IsOpen (W t)) →
  (∀ t, PositiveNormalChartCondition G (D' t)) →
  (∀ t, ∀ x ∈ W t,
    (D' t).chart (axisCoordinates x) = Completion.surfaceMap d (surfaceChart d t x)) →
  let X := ASDGeometry.Complement G
  letI : MeasurableSpace X := borel X
  ∀ (e : ℕ → Completion.Surface d) (q₀ : X) (Shell : Set X)
    (F : ℕ → Set X) (D : ℕ → Set (Model 2)) (R : ℝ) (ψ₀ : ℝ → ℝ),
  let Z := fun n => {z : Model 4 | z ∈ (D' (e n)).chart.source ∧
    ¬ (z 2 = 0 ∧ z 3 = 0)}
  let τ := fun (n : ℕ) (z : Model 4) =>
    if h : z ∈ Z n then normalChartPoint G (D' (e n)) z h.1 h.2 else q₀
  let U := fun n => {z : Model 4 | baseCoordinates z ∈ D n ∧
    0 < normalRadius z ∧ normalRadius z ≤ R}
  let T := fun n x =>
    let χ := surfaceChart d (e n)
    G.surfaceOrientation.topForm (χ x)
      (fun i => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
        (EuclideanSpace.basisFun (Fin 2) ℝ i))
  let c := fun n (z : Model 4) => omega / (4 * Real.pi ^ 2) *
    (deriv ψ₀ (normalRadius z) / normalRadius z) * k (e n) (baseCoordinates z)
  let ε := fun n (z : Model 4) => Real.sign (T n (baseCoordinates z))
  let I := fun n => ∫ z in U n, c n z * ε n z
  let V := fun n => ∫ z in U n, |c n z|
  Pairwise (AEDisjoint S.measure on F) →
  (⋃ n, F n) = Shell →
  (∀ n, MeasurableSet (U n)) →
  (∀ n, τ n '' U n = F n) →
  ∀ hU : ∀ n, U n ⊆ Z n,
  (∀ n z (h : z ∈ U n), H ((D' (e n)).chart z) ≤ 1 →
    let C := D' (e n)
    let hz := (hU n h).1
    let hn := (hU n h).2
    let q := normalChartPoint S.completion C z hz hn
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w := fun i : Fin 4 => normalChartVector S.completion C z hz hn (E i)
    let F := k (e n) (baseCoordinates z)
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
    mvfderiv (𝓡 4) ψ q = deriv ψ₀ r • mvfderiv (𝓡 4) ρ q) →
  IntegrableOn j Shell S.measure →
  (∀ n, MeasurableSet (F n) ∧ IntegrableOn j (F n) S.measure ∧
    IntegrableOn (fun z => c n z * ε n z) (U n) volume ∧
    IntegrableOn (fun z => |c n z|) (U n) volume ∧
    (∫ q in F n, j q ∂S.measure) = I n ∧
    (∫ q in F n, |j q| ∂S.measure) = V n ∧
    |I n| ≤ V n ∧
    (∀ L : Set (Model 4), MeasurableSet L → L ⊆ U n →
      MeasurableSet (τ n '' L) ∧
      (∫ q in τ n '' L, j q ∂S.measure) = (∫ z in L, c n z * ε n z) ∧
      (∫ q in τ n '' L, |j q| ∂S.measure) = (∫ z in L, |c n z|) ∧
      |I n - (∫ z in L, c n z * ε n z)| ≤ V n - (∫ z in L, |c n z|)) ∧
    ∀ g : X → ℝ, IntegrableOn (fun q => g q * j q) (F n) S.measure →
      IntegrableOn (fun z => g (τ n z) * (c n z * ε n z)) (U n) volume ∧
      IntegrableOn (fun z => |g (τ n z)| * |c n z|) (U n) volume ∧
      (∫ q in F n, g q * j q ∂S.measure) =
        (∫ z in U n, g (τ n z) * (c n z * ε n z)) ∧
      (∫ q in F n, |g q * j q| ∂S.measure) =
        (∫ z in U n, |g (τ n z)| * |c n z|) ∧
      |∫ z in U n, g (τ n z) * (c n z * ε n z)| ≤ (∫ z in U n, |g (τ n z)| * |c n z|)) ∧
  (HasSum I (∫ q in Shell, j q ∂S.measure) ∧
  HasSum V (∫ q in Shell, |j q| ∂S.measure) ∧
  Summable (fun n => |I n|) ∧
  (∀ L : Finset ℕ,
    |(∫ q in Shell, j q ∂S.measure) - ∑ n ∈ L, I n| ≤
      (∫ q in Shell, |j q| ∂S.measure) - ∑ n ∈ L, V n)) ∧
  ∀ g : X → ℝ, IntegrableOn (fun q => g q * j q) Shell S.measure →
  let A := fun n => ∫ z in U n, g (τ n z) * (c n z * ε n z)
  let B₀ := fun n => ∫ z in U n, |g (τ n z)| * |c n z|
  HasSum A (∫ q in Shell, g q * j q ∂S.measure) ∧
  HasSum B₀ (∫ q in Shell, |g q * j q| ∂S.measure) ∧
  Summable (fun n => |A n|) ∧
  (∀ L : Finset ℕ,
    |(∫ q in Shell, g q * j q ∂S.measure) - ∑ n ∈ L, A n| ≤
      (∫ q in Shell, |g q * j q| ∂S.measure) - ∑ n ∈ L, B₀ n) := oneChosenShellPartitionIntegratesUsingOnlyLowNormalFrames.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneChosenShellPartitionIntegratesUsingOnlyLowNormalFrames
