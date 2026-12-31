import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalTestSuppliesAllShiftedLowFramesOnTheChosenShell
import KnotHolonomy.ProofExecution20261113.OriginalLowNormalFramesAndSourceIntegralsDetermineTheActualCharge

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 62000000
open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative

open Module KnotHolonomy.FullContracts20261013.ASDSectors
open scoped MeasureTheory Matrix.Norms.Elementwise Bundle
open KnotHolonomy.ProofExecution20261113.OriginalRelativeCurvatureSuppliesItsActualOrientedBoxStokes
open KnotHolonomy.ProofExecution20261113.OriginalAdaptedAnnuliKeepTheirActualAmbientOrientationSign
open KnotHolonomy.ProofExecution20261113.OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk.NativeWitnessAuxiliary
open KnotHolonomy.ProofExecution20261113.OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression
open KnotHolonomy.ProofExecution20261113.OriginalWeightedRelativeIntegralsKeepTheirActualOrientedChartValues
open KnotHolonomy.ProofExecution20261113.OriginalNativeTwoFrameOverlapHasItsActualRelativeFaceTransfer
open KnotHolonomy.ProofExecution20261113.OriginalSameNativeRelativeThreeFormGluesOnTheRawComplement
open KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsGlobalCompactTestStokes
open KnotHolonomy.ProofExecution20261113.OriginalNormalCutoffReadsTheFullKappaOnItsTransition
open KnotHolonomy.ProofExecution20261113.OriginalSinglePlaneCurvatureKillsTheActualKappaDensity
open KnotHolonomy.ProofExecution20261113.OriginalGlobalNativeRelativeThreeFormReadsItsAbelianCenter
open OriginalSinglePlaneCurvatureSuppliesTheCutoffKappa
open OriginalPhysicalHeightCutoffIsConstantOffTheTwoActualEnds

open OriginalPhysicalHeightSeparatesThePlateauFromThePuncturedRadius
open OriginalAxisAndPhysicalHeightCutoffsReadTheSameCompactKappa
open OriginalNativeAngularCurvatureSquareHasItsActualNormalFiberChernCoefficient
open ASDGeometry
open OriginalNativeRelativeCurvatureHasItsActualAdaptedRadialShell
open OriginalOneTubeRadiusSelectsTheUnitCutoffRegionOnEveryNormalChart
open OriginalAdaptedResidueComponentsGiveTheActualSingleCurvaturePlane

open OriginalTheReferenceSectionLineAndFlatEndsSupplyTheCompactShellKappa
open OriginalTheReferenceCurvatureHasOnePlaneOnTheSelectedRadialRegion
open OriginalOneAmbientCoefficientSuppliesEverySupportedRadialTest
open OriginalTheRelativeChargeIsCarriedByTheLowPartOfThePhysicalTubeShell
open KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Family.KnotTubeMap
open CompletionOrientedNormalFrame
open scoped Matrix Classical
open ASDNormalConventions
open OriginalRadialProductSplitsOverBorelCorePieces
open OriginalRadialCurlPairsWithTheProperSourceMeasure
open OriginalOnePhysicalTestSuppliesAllShiftedLowFramesOnTheChosenShell
open OriginalLowNormalFramesAndSourceIntegralsDetermineTheActualCharge

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalTestDeterminesTheReferenceChargeFromTheSourceFlux

universe u

theorem onePhysicalTestDeterminesTheReferenceChargeFromTheSourceFlux :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion; let E := S.bundle; let Red := S.normalReduction
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    letI := G.ambientT2;
    S.GeometryConditions →
    ∀ (φ φ' : ℝ → ℝ),
    ContDiff ℝ ∞ φ → (∀ t, HasDerivAt φ (φ' t) t) → Continuous φ' →
    (∀ t, φ t ∈ Icc (0 : ℝ) 1) →
    (∀ t ≤ (5 : ℝ) / 4, φ t = 0 ∧ φ' t = 0) →
    (∀ t ≥ (7 : ℝ) / 4, φ t = 1 ∧ φ' t = 0) →
  let M := Completion.Ambient disk
  let X := ASDGeometry.Complement G
  let ι := fun q : X => q.val
  let sigmaSet := range (Completion.surfaceMap disk)
  let D' := S.metricData.normalCharts
    let H := actualCompletedHeight disk
    S.BoundaryIsFlat →
    let Ref := S.reference
    ∀ B : ASDConfiguration.SmoothSU2Connection S.bundle,
    ASDClosedGraph.CurvatureRepresents S.bundle B.val.val 0 →
    ∀ (α : (q : X) → TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (Y : (q : X) → S.bundle.Fiber q → S.bundle.Fiber q),
    (∀ q v σ, Ref.val.val σ q v = B.val.val σ q v + α q v • Y q (σ q)) →
  ∀ (W : Completion.Surface disk → Set (Model 2)) (s : ℝ)
    (P : M → M) (O : ℝ → Set M)
    (L₀ : Completion.Surface disk → Model 2 → M),
  let Ω := ⋃ t, (D' t).chart.target
  0 < s →
  (∀ t, (surfaceChart disk t).symm t ∈ W t ∧ W t ⊆ (surfaceChart disk t).source) →
  (∀ a : ℝ, 0 < a → a < s / 2 → EqOn (P ∘ P) P (O a)) →
  (∀ t, L₀ t = Completion.surfaceMap disk ∘ surfaceChart disk t) →
  (∀ t, (D' t).chart.source =
    {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
  (∀ t, ∀ w ∈ (D' t).chart.source,
    P ((D' t).chart w) = L₀ t (baseCoordinates w) ∧
    (∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a))) →
  (∀ a : ℝ, 0 < a → a < s / 2 →
    ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
    let k := ASDGeometry.endKnot (K := K) e
    let y := openEndMap (d := disk) e p
    (y ∈ O a ↔ ∃ w : Source, ‖w.2‖ < a ∧ tubeMap k w = p.1) ∧
    (y ∈ O a → ∃ w : Source, w ∈ (tubeDomainOpen k : Set Source) ∧
      tubeMap k w = p.1 ∧ P y = openEndMap (d := disk) e (k w.1, p.2))) →
    ∀ (V : Set M), IsOpen V → sigmaSet ⊆ V → V ⊆ Ω →
    ∀ ε : ℝ, 0 < ε → (∀ r : ℝ, 0 ≤ r → r < ε → S.cutoff r = 1) →
    let A := S.metricData.normalConnections
    ∀ a : Completion.Surface disk → Model 2 → Model 2 →L[ℝ] ℝ,
    let K₀ := fun t => normalCurvatureRead (a t)
    let b := fun t y => a t y - omega • A t y
    let k := fun t x => K₀ t x - omega * normalCurvatureRead (A t) x
    (∀ t, ContDiff ℝ ∞ (A t)) →
    (∀ t : Completion.Surface disk,
      let C := D' t
      ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      C.chart z ∈ V →
      let x := baseCoordinates z
      let q := normalChartPoint G C z hz hn
      let K₀ := normalCurvatureRead (a t) x
      let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      let w := fun i : Fin 4 => normalChartVector G C z hz hn (E₄ i)
      ContDiffAt ℝ ∞ (a t) x ∧
      ∃ hR : q.val ∈ Red.neighborhood,
      (∀ i j : Fin 4, i < j →
        let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ i))
        let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ j))
        ∀ e : E.AmbientFiber q.val,
          ASDCharacteristicNumbers.ambientCurvatureAction E S.ambientReference
            (FiberBundle.extend (Model 4) uA) (FiberBundle.extend (Model 4) vA)
            (FiberBundle.extend SU2Model e) q.val =
            (K₀ * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) •
              ASDReference.residueAction E Red ⟨q.val,hR⟩ e) ∧
      ∀ H₀ : E.Fiber q →L[ℂ] E.Fiber q,
        (∀ e : E.Fiber q, H₀ e = ASDReference.residueAction E Red ⟨q.val,hR⟩ e) →
        ∀ (i : Fin 4) (σ : ASDAdjoint.OriginalSection E),
          ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
            (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model E.Fiber)) q →
          S.reference.val.val σ q (w i) - B.val.val σ q (w i) =
            ((b t x (baseCoordinates (E₄ i)) -
              omega * angularCoefficient z (E₄ i)) • H₀) (σ q)) →
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI : MeasurableSpace X := borel X
  S.completion = CompletionGeometryAssembly.geometryData disk →
  (∀ t, IsOpen (W t)) →
  (∀ t, PositiveNormalChartCondition G (D' t)) →
  (∀ t, ∀ x ∈ W t,
    (D' t).chart (axisCoordinates x) = Completion.surfaceMap disk (surfaceChart disk t x)) →
  ∀ (e : ℕ → Completion.Surface disk) (q₀ : X) (D : ℕ → Set (Model 2))
    (R₁ : M → ℝ) (Ubase : ℕ → Set (PuncturedSource disk))
    (f : PuncturedSource disk → ℝ) (P₀ : ℝ),
  (∀ t, ∀ z ∈ (D' t).chart.source, R₁ ((D' t).chart z) = normalRadius z) →
  let κ := ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference
  let C := disjointed Ubase
  let μ := properSourceAreaMeasure disk
  let unitDisk := Metric.closedBall (0 : ℂ) 1
  let δ := (volume : Measure ℂ).restrict unitDisk
  let μ₀ := μ.prod (volume : Measure ℂ)
  (∀ n, IsOpen (Ubase n)) → (⋃ n, Ubase n) = univ →
  Integrable f μ → (∫ p, f p ∂μ) = -(8 * Real.pi) * omega * P₀ →
  let Shell := fun R : ℝ => {q : X | ι q ∈ Ω ∧ 0 < R₁ (ι q) ∧ R₁ (ι q) ≤ R}
  (∀ (R : ℝ) (ψ₀ : ℝ → ℝ), 0 < R → R < s / 2 →
  ContDiff ℝ ∞ ψ₀ → (∀ᶠ t in 𝓝 (0 : ℝ), ψ₀ t = 0) → ψ₀ R = 1 →
  let Z := fun n => {z : Model 4 | z ∈ (D' (e n)).chart.source ∧
    ¬ (z 2 = 0 ∧ z 3 = 0)}
  let τ := fun (n : ℕ) (z : Model 4) =>
    if h : z ∈ Z n then normalChartPoint G (D' (e n)) z h.1 h.2 else q₀
  let U := fun n => {z : Model 4 | baseCoordinates z ∈ D n ∧
    0 < normalRadius z ∧ normalRadius z ≤ R}
  let T := fun n x =>
    let χ := surfaceChart disk (e n)
    G.surfaceOrientation.topForm (χ x)
      (fun i => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
        (EuclideanSpace.basisFun (Fin 2) ℝ i))
  let c := fun n (z : Model 4) => omega / (4 * Real.pi ^ 2) *
    (deriv ψ₀ (normalRadius z) / normalRadius z) * k (e n) (baseCoordinates z)
  let sign := fun n (z : Model 4) => Real.sign (T n (baseCoordinates z))
  let radial := fun z : ℂ => R ^ 2 * (deriv ψ₀ (R * ‖z‖) / (R * ‖z‖))
  let g := fun x : PuncturedSource disk × ℂ => f x.1 * omega / (4 * Real.pi ^ 2) * radial x.2
  ∃ F : ℕ → Set X,
  Pairwise (AEDisjoint S.measure on F) ∧
  (⋃ n, F n) = Shell R ∧
  (∀ n, MeasurableSet (U n)) ∧
  (∀ n, τ n '' U n = F n) ∧
  (∀ n, U n ⊆ Z n) ∧
  (∀ n, (∫ z in U n, c n z * sign n z) = ∫ x in C n ×ˢ unitDisk, g x ∂μ₀)) →
  ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure Ref ∧
  (∃ (R : ℝ) (ψ₀ : ℝ → ℝ) (ψ : X → ℝ) (F : ℕ → Set X),
  0 < R ∧ R < ε ∧ R < s / 2 ∧
  ContDiff ℝ ∞ ψ₀ ∧ (∀ᶠ t in 𝓝 (0 : ℝ), ψ₀ t = 0) ∧ ψ₀ R = 1 ∧
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ ∧
  let j := nativeRelativeDerivativeDensity S Ref B ψ
  let Sh := Shell R
  let Z := fun n => {z : Model 4 | z ∈ (D' (e n)).chart.source ∧
    ¬ (z 2 = 0 ∧ z 3 = 0)}
  let τ := fun (n : ℕ) (z : Model 4) =>
    if h : z ∈ Z n then normalChartPoint G (D' (e n)) z h.1 h.2 else q₀
  let U := fun n => {z : Model 4 | baseCoordinates z ∈ D n ∧
    0 < normalRadius z ∧ normalRadius z ≤ R}
  let T := fun n x =>
    let χ := surfaceChart disk (e n)
    G.surfaceOrientation.topForm (χ x)
      (fun i => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
        (EuclideanSpace.basisFun (Fin 2) ℝ i))
  let c := fun n (z : Model 4) => omega / (4 * Real.pi ^ 2) *
    (deriv ψ₀ (normalRadius z) / normalRadius z) * k (e n) (baseCoordinates z)
  let sign := fun n (z : Model 4) => Real.sign (T n (baseCoordinates z))
  let I := fun n => ∫ z in U n, c n z * sign n z
  let massPiece := fun n => ∫ z in U n, |c n z|
  let radial := fun z : ℂ => R ^ 2 * (deriv ψ₀ (R * ‖z‖) / (R * ‖z‖))
  let g := fun x : PuncturedSource disk × ℂ => f x.1 * omega / (4 * Real.pi ^ 2) * radial x.2
  let J := fun n => ∫ x in C n ×ˢ unitDisk, g x ∂μ₀
  let mass := ∫ q in Sh, |j q| ∂S.measure
  (∀ q : X, 1 < H (ι q) → j q = 0) ∧
  IntegrableOn j Sh S.measure ∧ κ = -(∫ q in Sh, j q ∂S.measure) ∧
  Pairwise (AEDisjoint S.measure on F) ∧
  (⋃ n, F n) = Sh ∧
  (∀ n, MeasurableSet (U n)) ∧
  (∀ n, τ n '' U n = F n) ∧
  (∀ n, U n ⊆ Z n) ∧
  (∀ n, (∫ q in F n, j q ∂S.measure) = I n ∧ I n = J n ∧
    (∫ q in F n, |j q| ∂S.measure) = massPiece n ∧ |J n| ≤ massPiece n) ∧
  HasSum (fun n => ∫ p in F n, j p ∂S.measure) (∫ p in Sh, j p ∂S.measure) ∧
  (∫ p in Sh, j p ∂S.measure) = (∫ x, g x ∂μ.prod δ) ∧
  (∫ p in Sh, j p ∂S.measure) = omega / (2 * Real.pi) * (∫ p, f p ∂μ) ∧
  HasSum (fun n => -I n) κ ∧
  HasSum (fun n => -J n) κ ∧
  HasSum massPiece mass ∧ Summable (fun n => |J n|) ∧
  κ = -(∑' n, J n) ∧ |κ| ≤ mass ∧
  (∀ L : Finset ℕ, |κ + ∑ n ∈ L, J n| ≤ mass - ∑ n ∈ L, massPiece n) ∧
  (∀ (L : Finset ℕ) (A : ℕ → Set (Model 4)),
    (∀ n ∈ L, MeasurableSet (A n) ∧ A n ⊆ U n) →
    |κ + ∑ n ∈ L, (∫ z in A n, c n z * sign n z)| ≤
      mass - ∑ n ∈ L, (∫ z in A n, |c n z|)) ∧
  (∀ (L : ℕ → Finset ℕ) (A : ℕ → ℕ → Set (Model 4)),
    (∀ m, ∀ n ∈ L m, MeasurableSet (A m n) ∧ A m n ⊆ U n) →
    Tendsto (fun m => ∑ n ∈ L m, (∫ z in A m n, |c n z|)) atTop (𝓝 mass) →
    Tendsto (fun m => ∑ n ∈ L m, (∫ z in A m n, c n z * sign n z))
      atTop (𝓝 (-(4 * P₀ * omega ^ 2))))) ∧
  κ = 4 * P₀ * omega ^ 2 := by
  intro K disk ν omega S G E Red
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
  intro hG φ φ' hφ hd hc hbox hlo hhi M X ι sigmaSet D' H hB Ref B hFB α Y hsec
    W s P O L₀ Ω hs hW hid hL hsrc hread hend V hv hzV hvΩ ε hε hcut A a K₀ b k hA hdata
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  let _ : MeasurableSpace X := borel X
  intro he hopen hpos haxis e q₀ D R₁ Ubase f P₀ hR₁ κ C μ unitDisk δ μ₀
    hbase hcov hf hflux Shell hpartition
  obtain ⟨FA, hFA, _, habove, hi, _, R₀, _, _, _, _,
      hu, hzu, _, _, _, hcoeff, σ, _, _, _, _, _, _, _, _, _, _,
      r, hr, _, hrε, hrs, _, _, _, χ, _, _, _, _,
      hg, hgerm, htop, hψ, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, hhigh,
      _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, htransfer, _, _, hframes⟩ :=
    onePhysicalTestSuppliesAllShiftedLowFramesOnTheChosenShell
      S hG φ φ' hφ hd hc hbox hlo hhi hB B hFB α Y hsec
      W s P O L₀ hs hW hid hL hsrc hread hend V hv hzV hvΩ ε hε hcut a hA hdata
  let ψ₀ := fun x => 1 - χ x
  let ψ := fun q : X => 1 - σ (ι q) * χ (R₀ (ι q))
  obtain ⟨_, hint, _, hκ, _⟩ := htransfer R₁ hR₁
  obtain ⟨F, hdis, hall, hmeas, himage, hU, hchart⟩ :=
    hpartition r ψ₀ hr hrs hg hgerm htop
  have hend' :
    (∀ a : ℝ, 0 < a → a < s / 2 →
    ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
    openEndMap (d := disk) e p ∈ O a →
    ∃ u : UnitS3, P (openEndMap (d := disk) e p) = openEndMap (d := disk) e (u, p.2)) := by
    intro x hx hxs side p hp hy
    obtain ⟨w, _, _, hw⟩ := (hend x hx hxs side p hp).2 hy
    exact ⟨ASDGeometry.endKnot (K := K) side w.1, hw⟩
  obtain ⟨hpieces, hsum, hproduct, hpair, hI, hJ, hmass, habs, hseries, hbound,
      hfinite, hrestrict, hlimit, hvalue⟩ :=
    lowNormalFramesAndSourceIntegralsDetermineTheActualCharge
      S hG B FA hFA habove W s P O L₀ hs hW hid hL hsrc hread hend'
      (V ∩ Ω ∩ {y | R₀ y < ε}) hu hzu K₀ hcoeff hFB he ψ hhigh hopen hpos haxis
      e q₀ (Shell r) F D r ψ₀ hdis hall hmeas himage hU (hframes e D hU)
      hint Ubase f P₀ hbase hcov hf hg hgerm hr htop hflux hκ hchart
  refine ⟨hi, ?_, hvalue⟩
  refine ⟨r, ψ₀, ψ, F, hr, hrε, hrs, hg, hgerm, htop, hψ, ?_⟩
  intro j Sh Z τ U T c sign I massPiece radial g J mass
  exact ⟨hhigh, hint, hκ, hdis, hall, hmeas, himage, hU,
    hpieces, hsum, hproduct, hpair, hI, hJ, hmass, habs, hseries, hbound,
    hfinite, hrestrict, hlimit⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion; let E := S.bundle; let Red := S.normalReduction
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    letI := G.ambientT2;
    S.GeometryConditions →
    ∀ (φ φ' : ℝ → ℝ),
    ContDiff ℝ ∞ φ → (∀ t, HasDerivAt φ (φ' t) t) → Continuous φ' →
    (∀ t, φ t ∈ Icc (0 : ℝ) 1) →
    (∀ t ≤ (5 : ℝ) / 4, φ t = 0 ∧ φ' t = 0) →
    (∀ t ≥ (7 : ℝ) / 4, φ t = 1 ∧ φ' t = 0) →
  let M := Completion.Ambient disk
  let X := ASDGeometry.Complement G
  let ι := fun q : X => q.val
  let sigmaSet := range (Completion.surfaceMap disk)
  let D' := S.metricData.normalCharts
    let H := actualCompletedHeight disk
    S.BoundaryIsFlat →
    let Ref := S.reference
    ∀ B : ASDConfiguration.SmoothSU2Connection S.bundle,
    ASDClosedGraph.CurvatureRepresents S.bundle B.val.val 0 →
    ∀ (α : (q : X) → TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (Y : (q : X) → S.bundle.Fiber q → S.bundle.Fiber q),
    (∀ q v σ, Ref.val.val σ q v = B.val.val σ q v + α q v • Y q (σ q)) →
  ∀ (W : Completion.Surface disk → Set (Model 2)) (s : ℝ)
    (P : M → M) (O : ℝ → Set M)
    (L₀ : Completion.Surface disk → Model 2 → M),
  let Ω := ⋃ t, (D' t).chart.target
  0 < s →
  (∀ t, (surfaceChart disk t).symm t ∈ W t ∧ W t ⊆ (surfaceChart disk t).source) →
  (∀ a : ℝ, 0 < a → a < s / 2 → EqOn (P ∘ P) P (O a)) →
  (∀ t, L₀ t = Completion.surfaceMap disk ∘ surfaceChart disk t) →
  (∀ t, (D' t).chart.source =
    {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
  (∀ t, ∀ w ∈ (D' t).chart.source,
    P ((D' t).chart w) = L₀ t (baseCoordinates w) ∧
    (∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a))) →
  (∀ a : ℝ, 0 < a → a < s / 2 →
    ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
    let k := ASDGeometry.endKnot (K := K) e
    let y := openEndMap (d := disk) e p
    (y ∈ O a ↔ ∃ w : Source, ‖w.2‖ < a ∧ tubeMap k w = p.1) ∧
    (y ∈ O a → ∃ w : Source, w ∈ (tubeDomainOpen k : Set Source) ∧
      tubeMap k w = p.1 ∧ P y = openEndMap (d := disk) e (k w.1, p.2))) →
    ∀ (V : Set M), IsOpen V → sigmaSet ⊆ V → V ⊆ Ω →
    ∀ ε : ℝ, 0 < ε → (∀ r : ℝ, 0 ≤ r → r < ε → S.cutoff r = 1) →
    let A := S.metricData.normalConnections
    ∀ a : Completion.Surface disk → Model 2 → Model 2 →L[ℝ] ℝ,
    let K₀ := fun t => normalCurvatureRead (a t)
    let b := fun t y => a t y - omega • A t y
    let k := fun t x => K₀ t x - omega * normalCurvatureRead (A t) x
    (∀ t, ContDiff ℝ ∞ (A t)) →
    (∀ t : Completion.Surface disk,
      let C := D' t
      ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      C.chart z ∈ V →
      let x := baseCoordinates z
      let q := normalChartPoint G C z hz hn
      let K₀ := normalCurvatureRead (a t) x
      let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      let w := fun i : Fin 4 => normalChartVector G C z hz hn (E₄ i)
      ContDiffAt ℝ ∞ (a t) x ∧
      ∃ hR : q.val ∈ Red.neighborhood,
      (∀ i j : Fin 4, i < j →
        let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ i))
        let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ j))
        ∀ e : E.AmbientFiber q.val,
          ASDCharacteristicNumbers.ambientCurvatureAction E S.ambientReference
            (FiberBundle.extend (Model 4) uA) (FiberBundle.extend (Model 4) vA)
            (FiberBundle.extend SU2Model e) q.val =
            (K₀ * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) •
              ASDReference.residueAction E Red ⟨q.val,hR⟩ e) ∧
      ∀ H₀ : E.Fiber q →L[ℂ] E.Fiber q,
        (∀ e : E.Fiber q, H₀ e = ASDReference.residueAction E Red ⟨q.val,hR⟩ e) →
        ∀ (i : Fin 4) (σ : ASDAdjoint.OriginalSection E),
          ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
            (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model E.Fiber)) q →
          S.reference.val.val σ q (w i) - B.val.val σ q (w i) =
            ((b t x (baseCoordinates (E₄ i)) -
              omega * angularCoefficient z (E₄ i)) • H₀) (σ q)) →
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI : MeasurableSpace X := borel X
  S.completion = CompletionGeometryAssembly.geometryData disk →
  (∀ t, IsOpen (W t)) →
  (∀ t, PositiveNormalChartCondition G (D' t)) →
  (∀ t, ∀ x ∈ W t,
    (D' t).chart (axisCoordinates x) = Completion.surfaceMap disk (surfaceChart disk t x)) →
  ∀ (e : ℕ → Completion.Surface disk) (q₀ : X) (D : ℕ → Set (Model 2))
    (R₁ : M → ℝ) (Ubase : ℕ → Set (PuncturedSource disk))
    (f : PuncturedSource disk → ℝ) (P₀ : ℝ),
  (∀ t, ∀ z ∈ (D' t).chart.source, R₁ ((D' t).chart z) = normalRadius z) →
  let κ := ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference
  let C := disjointed Ubase
  let μ := properSourceAreaMeasure disk
  let unitDisk := Metric.closedBall (0 : ℂ) 1
  let δ := (volume : Measure ℂ).restrict unitDisk
  let μ₀ := μ.prod (volume : Measure ℂ)
  (∀ n, IsOpen (Ubase n)) → (⋃ n, Ubase n) = univ →
  Integrable f μ → (∫ p, f p ∂μ) = -(8 * Real.pi) * omega * P₀ →
  let Shell := fun R : ℝ => {q : X | ι q ∈ Ω ∧ 0 < R₁ (ι q) ∧ R₁ (ι q) ≤ R}
  (∀ (R : ℝ) (ψ₀ : ℝ → ℝ), 0 < R → R < s / 2 →
  ContDiff ℝ ∞ ψ₀ → (∀ᶠ t in 𝓝 (0 : ℝ), ψ₀ t = 0) → ψ₀ R = 1 →
  let Z := fun n => {z : Model 4 | z ∈ (D' (e n)).chart.source ∧
    ¬ (z 2 = 0 ∧ z 3 = 0)}
  let τ := fun (n : ℕ) (z : Model 4) =>
    if h : z ∈ Z n then normalChartPoint G (D' (e n)) z h.1 h.2 else q₀
  let U := fun n => {z : Model 4 | baseCoordinates z ∈ D n ∧
    0 < normalRadius z ∧ normalRadius z ≤ R}
  let T := fun n x =>
    let χ := surfaceChart disk (e n)
    G.surfaceOrientation.topForm (χ x)
      (fun i => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
        (EuclideanSpace.basisFun (Fin 2) ℝ i))
  let c := fun n (z : Model 4) => omega / (4 * Real.pi ^ 2) *
    (deriv ψ₀ (normalRadius z) / normalRadius z) * k (e n) (baseCoordinates z)
  let sign := fun n (z : Model 4) => Real.sign (T n (baseCoordinates z))
  let radial := fun z : ℂ => R ^ 2 * (deriv ψ₀ (R * ‖z‖) / (R * ‖z‖))
  let g := fun x : PuncturedSource disk × ℂ => f x.1 * omega / (4 * Real.pi ^ 2) * radial x.2
  ∃ F : ℕ → Set X,
  Pairwise (AEDisjoint S.measure on F) ∧
  (⋃ n, F n) = Shell R ∧
  (∀ n, MeasurableSet (U n)) ∧
  (∀ n, τ n '' U n = F n) ∧
  (∀ n, U n ⊆ Z n) ∧
  (∀ n, (∫ z in U n, c n z * sign n z) = ∫ x in C n ×ˢ unitDisk, g x ∂μ₀)) →
  ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure Ref ∧
  (∃ (R : ℝ) (ψ₀ : ℝ → ℝ) (ψ : X → ℝ) (F : ℕ → Set X),
  0 < R ∧ R < ε ∧ R < s / 2 ∧
  ContDiff ℝ ∞ ψ₀ ∧ (∀ᶠ t in 𝓝 (0 : ℝ), ψ₀ t = 0) ∧ ψ₀ R = 1 ∧
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ ∧
  let j := nativeRelativeDerivativeDensity S Ref B ψ
  let Sh := Shell R
  let Z := fun n => {z : Model 4 | z ∈ (D' (e n)).chart.source ∧
    ¬ (z 2 = 0 ∧ z 3 = 0)}
  let τ := fun (n : ℕ) (z : Model 4) =>
    if h : z ∈ Z n then normalChartPoint G (D' (e n)) z h.1 h.2 else q₀
  let U := fun n => {z : Model 4 | baseCoordinates z ∈ D n ∧
    0 < normalRadius z ∧ normalRadius z ≤ R}
  let T := fun n x =>
    let χ := surfaceChart disk (e n)
    G.surfaceOrientation.topForm (χ x)
      (fun i => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
        (EuclideanSpace.basisFun (Fin 2) ℝ i))
  let c := fun n (z : Model 4) => omega / (4 * Real.pi ^ 2) *
    (deriv ψ₀ (normalRadius z) / normalRadius z) * k (e n) (baseCoordinates z)
  let sign := fun n (z : Model 4) => Real.sign (T n (baseCoordinates z))
  let I := fun n => ∫ z in U n, c n z * sign n z
  let massPiece := fun n => ∫ z in U n, |c n z|
  let radial := fun z : ℂ => R ^ 2 * (deriv ψ₀ (R * ‖z‖) / (R * ‖z‖))
  let g := fun x : PuncturedSource disk × ℂ => f x.1 * omega / (4 * Real.pi ^ 2) * radial x.2
  let J := fun n => ∫ x in C n ×ˢ unitDisk, g x ∂μ₀
  let mass := ∫ q in Sh, |j q| ∂S.measure
  (∀ q : X, 1 < H (ι q) → j q = 0) ∧
  IntegrableOn j Sh S.measure ∧ κ = -(∫ q in Sh, j q ∂S.measure) ∧
  Pairwise (AEDisjoint S.measure on F) ∧
  (⋃ n, F n) = Sh ∧
  (∀ n, MeasurableSet (U n)) ∧
  (∀ n, τ n '' U n = F n) ∧
  (∀ n, U n ⊆ Z n) ∧
  (∀ n, (∫ q in F n, j q ∂S.measure) = I n ∧ I n = J n ∧
    (∫ q in F n, |j q| ∂S.measure) = massPiece n ∧ |J n| ≤ massPiece n) ∧
  HasSum (fun n => ∫ p in F n, j p ∂S.measure) (∫ p in Sh, j p ∂S.measure) ∧
  (∫ p in Sh, j p ∂S.measure) = (∫ x, g x ∂μ.prod δ) ∧
  (∫ p in Sh, j p ∂S.measure) = omega / (2 * Real.pi) * (∫ p, f p ∂μ) ∧
  HasSum (fun n => -I n) κ ∧
  HasSum (fun n => -J n) κ ∧
  HasSum massPiece mass ∧ Summable (fun n => |J n|) ∧
  κ = -(∑' n, J n) ∧ |κ| ≤ mass ∧
  (∀ L : Finset ℕ, |κ + ∑ n ∈ L, J n| ≤ mass - ∑ n ∈ L, massPiece n) ∧
  (∀ (L : Finset ℕ) (A : ℕ → Set (Model 4)),
    (∀ n ∈ L, MeasurableSet (A n) ∧ A n ⊆ U n) →
    |κ + ∑ n ∈ L, (∫ z in A n, c n z * sign n z)| ≤
      mass - ∑ n ∈ L, (∫ z in A n, |c n z|)) ∧
  (∀ (L : ℕ → Finset ℕ) (A : ℕ → ℕ → Set (Model 4)),
    (∀ m, ∀ n ∈ L m, MeasurableSet (A m n) ∧ A m n ⊆ U n) →
    Tendsto (fun m => ∑ n ∈ L m, (∫ z in A m n, |c n z|)) atTop (𝓝 mass) →
    Tendsto (fun m => ∑ n ∈ L m, (∫ z in A m n, c n z * sign n z))
      atTop (𝓝 (-(4 * P₀ * omega ^ 2))))) ∧
  κ = 4 * P₀ * omega ^ 2 := onePhysicalTestDeterminesTheReferenceChargeFromTheSourceFlux.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalTestDeterminesTheReferenceChargeFromTheSourceFlux
