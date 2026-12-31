import KnotHolonomy.ProofExecution20261113.OriginalOneChosenShellPartitionIntegratesUsingOnlyLowNormalFrames
import KnotHolonomy.ProofExecution20261113.OriginalNativeKappaIsTheSumOfItsRadialPieces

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

open OriginalOneChosenShellPartitionIntegratesUsingOnlyLowNormalFrames
open OriginalNativeKappaIsTheSumOfItsRadialPieces
open OriginalRadialProductSplitsOverBorelCorePieces
open OriginalRadialCurlPairsWithTheProperSourceMeasure

namespace KnotHolonomy.ProofExecution20261113.OriginalLowNormalFramesAndSourceIntegralsDetermineTheActualCharge

universe u

/-- Truncating the set of indices and the individual cylinders at the
same time costs only the omitted unsigned mass. -/
private theorem simultaneousTruncation
    (I V A B : ℕ → ℝ) (s v : ℝ) (L : Finset ℕ)
    (ht : |s - ∑ n ∈ L, I n| ≤ v - ∑ n ∈ L, V n)
    (he : ∀ n ∈ L, |I n - A n| ≤ V n - B n) :
    |-s + ∑ n ∈ L, A n| ≤ v - ∑ n ∈ L, B n := by
  have hsum : |(∑ n ∈ L, I n) - ∑ n ∈ L, A n| ≤
      (∑ n ∈ L, V n) - ∑ n ∈ L, B n := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum he)
  calc
    |-s + ∑ n ∈ L, A n| =
        |(s - ∑ n ∈ L, I n) + ((∑ n ∈ L, I n) - ∑ n ∈ L, A n)| := by
      rw [← abs_neg (-s + ∑ n ∈ L, A n)]
      congr 1
      ring
    _ ≤ |s - ∑ n ∈ L, I n| + |(∑ n ∈ L, I n) - ∑ n ∈ L, A n| :=
      abs_add_le _ _
    _ ≤ (v - ∑ n ∈ L, V n) + ((∑ n ∈ L, V n) - ∑ n ∈ L, B n) :=
      add_le_add ht hsum
    _ = v - ∑ n ∈ L, B n := by ring

private theorem recoverSignedLimit
    (s v : ℝ) (A B : ℕ → ℝ)
    (hv : Tendsto B atTop (𝓝 v))
    (he : ∀ m, |s + A m| ≤ v - B m) :
    Tendsto A atTop (𝓝 (-s)) := by
  have h₀ : Tendsto (fun m => v - B m) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => v) atTop (𝓝 v) := tendsto_const_nhds
    simpa only [sub_self] using hc.sub hv
  have hd : Tendsto (fun m => dist (A m) (-s)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) ?_ h₀
    intro m
    rw [Real.dist_eq, sub_neg_eq_add, add_comm]
    exact he m
  exact tendsto_iff_dist_tendsto_zero.mpr hd

theorem lowNormalFramesAndSourceIntegralsDetermineTheActualCharge :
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
  ∀ (Ubase : ℕ → Set (PuncturedSource d)) (f : PuncturedSource d → ℝ) (P₀ : ℝ),
  let κ := ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference
  let C := disjointed Ubase
  let μ := properSourceAreaMeasure d
  let unitDisk := Metric.closedBall (0 : ℂ) 1
  let δ := (volume : Measure ℂ).restrict unitDisk
  let μ₀ := μ.prod (volume : Measure ℂ)
  let radial := fun z : ℂ => R ^ 2 * (deriv ψ₀ (R * ‖z‖) / (R * ‖z‖))
  let g := fun x : PuncturedSource d × ℂ => f x.1 * omega / (4 * Real.pi ^ 2) * radial x.2
  let J := fun n => ∫ x in C n ×ˢ unitDisk, g x ∂μ₀
  let mass := ∫ q in Shell, |j q| ∂S.measure
  (∀ n, IsOpen (Ubase n)) → (⋃ n, Ubase n) = univ →
  Integrable f μ → ContDiff ℝ ∞ ψ₀ → (∀ᶠ t in 𝓝 (0 : ℝ), ψ₀ t = 0) →
  0 < R → ψ₀ R = 1 → (∫ p, f p ∂μ) = -(8 * Real.pi) * omega * P₀ →
  κ = -(∫ p in Shell, j p ∂S.measure) →
  (∀ n, (∫ z in U n, c n z * ε n z) = ∫ x in C n ×ˢ unitDisk, g x ∂μ₀) →
  (∀ n, (∫ q in F n, j q ∂S.measure) = I n ∧ I n = J n ∧
    (∫ q in F n, |j q| ∂S.measure) = V n ∧ |J n| ≤ V n) ∧
  HasSum (fun n => ∫ p in F n, j p ∂S.measure) (∫ p in Shell, j p ∂S.measure) ∧
  (∫ p in Shell, j p ∂S.measure) = (∫ x, g x ∂μ.prod δ) ∧
  (∫ p in Shell, j p ∂S.measure) = omega / (2 * Real.pi) * (∫ p, f p ∂μ) ∧
  HasSum (fun n => -I n) κ ∧
  HasSum (fun n => -J n) κ ∧
  HasSum V mass ∧ Summable (fun n => |J n|) ∧
  κ = -(∑' n, J n) ∧ |κ| ≤ mass ∧
  (∀ L : Finset ℕ, |κ + ∑ n ∈ L, J n| ≤ mass - ∑ n ∈ L, V n) ∧
  (∀ (L : Finset ℕ) (A : ℕ → Set (Model 4)),
    (∀ n ∈ L, MeasurableSet (A n) ∧ A n ⊆ U n) →
    |κ + ∑ n ∈ L, (∫ z in A n, c n z * ε n z)| ≤
      mass - ∑ n ∈ L, (∫ z in A n, |c n z|)) ∧
  (∀ (L : ℕ → Finset ℕ) (A : ℕ → ℕ → Set (Model 4)),
    (∀ m, ∀ n ∈ L m, MeasurableSet (A m n) ∧ A m n ⊆ U n) →
    Tendsto (fun m => ∑ n ∈ L m, (∫ z in A m n, |c n z|)) atTop (𝓝 mass) →
    Tendsto (fun m => ∑ n ∈ L m, (∫ z in A m n, c n z * ε n z))
      atTop (𝓝 (-(4 * P₀ * omega ^ 2)))) ∧
  κ = 4 * P₀ * omega ^ 2 := by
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
    Ubase f P₀ κ C μ unitDisk δ μ₀ radial g J mass hbase hcov hf hψ hzero hR htop hflux hκ hchart
  obtain ⟨hall, ⟨hsigned, hv, hsum, ht⟩, _⟩ :=
    oneChosenShellPartitionIntegratesUsingOnlyLowNormalFrames
      S hg B FA hFA hhigh W s P O L₀ hs hW hid hL hsrc hread hend V' ho hsub
      K₀ hamb hFB he ψ hj hopen hpos haxis e q₀ Shell F D R ψ₀ hd hu hm him hU hframe hi
  have hmF (n) := (hall n).1
  have hpiece (n) : (∫ q in F n, j q ∂S.measure) = I n := (hall n).2.2.2.2.1
  have hmatch (n) : (∫ q in F n, j q ∂S.measure) = J n := (hpiece n).trans (hchart n)
  have hae : (⋃ n, F n) =ᵐ[S.measure] Shell := by
    exact Filter.Eventually.of_forall (fun q => congrArg (fun A : Set X => q ∈ A) hu)
  obtain ⟨hphys, hprod, hpair, hvalue⟩ :=
    the_actual_native_kappa_is_the_sum_of_its_radial_pieces
      S S.reference B ψ Shell F Ubase f ψ₀ R P₀ hbase hcov hf hψ hzero hR htop hflux
      hmF hd hae hi hκ hmatch
  have hij : I = J := funext hchart
  have hsource : HasSum J (∫ q in Shell, j q ∂S.measure) := hij ▸ hsigned
  have hfinite (L : Finset ℕ) :
      |κ + ∑ n ∈ L, J n| ≤ mass - ∑ n ∈ L, V n := by
    rw [hκ, ← hij]
    exact simultaneousTruncation I V I V _ mass L (ht L) (fun _ _ => by simp)
  have hcuts (L : Finset ℕ) (A : ℕ → Set (Model 4))
      (ha : ∀ n ∈ L, MeasurableSet (A n) ∧ A n ⊆ U n) :
      |κ + ∑ n ∈ L, (∫ z in A n, c n z * ε n z)| ≤
        mass - ∑ n ∈ L, (∫ z in A n, |c n z|) := by
    rw [hκ]
    refine simultaneousTruncation I V (fun n => ∫ z in A n, c n z * ε n z)
      (fun n => ∫ z in A n, |c n z|) _ mass L (ht L) ?_
    intro n hn
    have hlocal := (hall n).2.2.2.2.2.2.2.1 (A n) (ha n hn).1 (ha n hn).2
    exact hlocal.2.2.2
  refine ⟨?_, hphys, hprod, hpair, ?_, ?_, hv, ?_, ?_, ?_, hfinite, hcuts, ?_, hvalue⟩
  · intro n
    obtain ⟨_, _, _, _, _, ha, hb, _⟩ := hall n
    refine ⟨hpiece n, hchart n, ha, ?_⟩
    rw [← hij]
    exact hb
  · rw [hκ]
    exact hsigned.neg
  · rw [hκ]
    exact hsource.neg
  · rw [← hij]
    exact hsum
  · exact hκ.trans (congrArg Neg.neg hsource.tsum_eq.symm)
  · simpa only [Finset.sum_empty, add_zero, sub_zero] using hfinite ∅
  · intro L A ha hlim
    rw [← hvalue]
    exact recoverSignedLimit κ mass _ _ hlim (fun m => hcuts (L m) (A m) (ha m))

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
  ∀ (Ubase : ℕ → Set (PuncturedSource d)) (f : PuncturedSource d → ℝ) (P₀ : ℝ),
  let κ := ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference
  let C := disjointed Ubase
  let μ := properSourceAreaMeasure d
  let unitDisk := Metric.closedBall (0 : ℂ) 1
  let δ := (volume : Measure ℂ).restrict unitDisk
  let μ₀ := μ.prod (volume : Measure ℂ)
  let radial := fun z : ℂ => R ^ 2 * (deriv ψ₀ (R * ‖z‖) / (R * ‖z‖))
  let g := fun x : PuncturedSource d × ℂ => f x.1 * omega / (4 * Real.pi ^ 2) * radial x.2
  let J := fun n => ∫ x in C n ×ˢ unitDisk, g x ∂μ₀
  let mass := ∫ q in Shell, |j q| ∂S.measure
  (∀ n, IsOpen (Ubase n)) → (⋃ n, Ubase n) = univ →
  Integrable f μ → ContDiff ℝ ∞ ψ₀ → (∀ᶠ t in 𝓝 (0 : ℝ), ψ₀ t = 0) →
  0 < R → ψ₀ R = 1 → (∫ p, f p ∂μ) = -(8 * Real.pi) * omega * P₀ →
  κ = -(∫ p in Shell, j p ∂S.measure) →
  (∀ n, (∫ z in U n, c n z * ε n z) = ∫ x in C n ×ˢ unitDisk, g x ∂μ₀) →
  (∀ n, (∫ q in F n, j q ∂S.measure) = I n ∧ I n = J n ∧
    (∫ q in F n, |j q| ∂S.measure) = V n ∧ |J n| ≤ V n) ∧
  HasSum (fun n => ∫ p in F n, j p ∂S.measure) (∫ p in Shell, j p ∂S.measure) ∧
  (∫ p in Shell, j p ∂S.measure) = (∫ x, g x ∂μ.prod δ) ∧
  (∫ p in Shell, j p ∂S.measure) = omega / (2 * Real.pi) * (∫ p, f p ∂μ) ∧
  HasSum (fun n => -I n) κ ∧
  HasSum (fun n => -J n) κ ∧
  HasSum V mass ∧ Summable (fun n => |J n|) ∧
  κ = -(∑' n, J n) ∧ |κ| ≤ mass ∧
  (∀ L : Finset ℕ, |κ + ∑ n ∈ L, J n| ≤ mass - ∑ n ∈ L, V n) ∧
  (∀ (L : Finset ℕ) (A : ℕ → Set (Model 4)),
    (∀ n ∈ L, MeasurableSet (A n) ∧ A n ⊆ U n) →
    |κ + ∑ n ∈ L, (∫ z in A n, c n z * ε n z)| ≤
      mass - ∑ n ∈ L, (∫ z in A n, |c n z|)) ∧
  (∀ (L : ℕ → Finset ℕ) (A : ℕ → ℕ → Set (Model 4)),
    (∀ m, ∀ n ∈ L m, MeasurableSet (A m n) ∧ A m n ⊆ U n) →
    Tendsto (fun m => ∑ n ∈ L m, (∫ z in A m n, |c n z|)) atTop (𝓝 mass) →
    Tendsto (fun m => ∑ n ∈ L m, (∫ z in A m n, c n z * ε n z))
      atTop (𝓝 (-(4 * P₀ * omega ^ 2)))) ∧
  κ = 4 * P₀ * omega ^ 2 := lowNormalFramesAndSourceIntegralsDetermineTheActualCharge.{u}

end KnotHolonomy.ProofExecution20261113.OriginalLowNormalFramesAndSourceIntegralsDetermineTheActualCharge
