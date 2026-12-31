import KnotHolonomy.ProofExecution20261113.OriginalTheReferenceSectionLineAndFlatEndsSupplyTheCompactShellKappa
import KnotHolonomy.ProofExecution20261113.OriginalTheReferenceCurvatureHasOnePlaneOnTheSelectedRadialRegion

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheAdaptedAmbientComponentsSupplyTheReferenceShellIntegral

universe u

theorem adaptedAmbientComponentsSupplyTheReferenceShellIntegral :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion; let E := S.bundle; let D := S.normalReduction
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    S.GeometryConditions →
    ∀ (φ φ' : ℝ → ℝ),
    ContDiff ℝ ∞ φ → (∀ t, HasDerivAt φ (φ' t) t) → Continuous φ' →
    (∀ t, φ t ∈ Icc (0 : ℝ) 1) →
    (∀ t ≤ (5 : ℝ) / 4, φ t = 0 ∧ φ' t = 0) →
    (∀ t ≥ (7 : ℝ) / 4, φ t = 1 ∧ φ' t = 0) →
  let M := Completion.Ambient disk
  let P := ASDGeometry.Complement G
  let ι := fun q : P => q.val
  let sigmaSet := range (Completion.surfaceMap disk)
  let D' := S.metricData.normalCharts
    let H := actualCompletedHeight disk
    S.BoundaryIsFlat →
    let A := S.reference
    ∀ B : ASDConfiguration.SmoothSU2Connection S.bundle,
    ASDClosedGraph.CurvatureRepresents S.bundle B.val.val 0 →
    ∀ (a : (q : P) → TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (F : (q : P) → S.bundle.Fiber q → S.bundle.Fiber q),
    (∀ q v σ, A.val.val σ q v = B.val.val σ q v + a q v • F q (σ q)) →
  ∀ (W : Completion.Surface disk → Set (Model 2)) (s : ℝ) (O : ℝ → Set M),
  let Ω := ⋃ t, (D' t).chart.target
  0 < s →
  sigmaSet ⊆ Ω →
  (∀ t, (D' t).chart.source =
    {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
  (∀ t, ∀ w ∈ (D' t).chart.source,
    ∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a)) →
    ∃ FA : ASDClosedGraph.TwoForm E,
      ASDClosedGraph.CurvatureRepresents E S.reference.val.val FA ∧
      (∀ F' : ASDClosedGraph.TwoForm E,
        ASDClosedGraph.CurvatureRepresents E S.reference.val.val F' → F' = FA) ∧
      let plane := fun p : P => ∃ w : Fin 4 → TangentSpace (𝓡 4) p, LinearIndependent ℝ w ∧
        ∀ i j, i < j → ¬(i = 0 ∧ j = 1) → FA p ![w i,w j] = 0
    letI : MeasurableSpace P := borel P
    let κ := nativeSignedCurvatureDifference S A B
    let j := nativeRelativeDerivativeDensity S A B
    let T := originalGlobalNativeRelativeThreeForm S.bundle A B
    let k := ASDConfiguration.kappa S.bundle S.metricData.metric S.measure A
    let line := fun p : P =>
      let J := originalRelativeActualCenterTangentEquiv S.bundle p
      let x := originalRelativeNativeChartCenter p
      let A₀ := originalNativeMatrixColumn S.bundle A p
      let B₀ := originalNativeMatrixColumn S.bundle B p
      ∃ H : RankMatrix, ∀ u : TangentSpace (𝓡 4) p, ∃ c : ℝ,
        (∑ l : Fin 4, (J.symm u) l • (A₀ l x - B₀ l x)) = c • H
    (∀ p : P, line p) ∧
    (∀ (q : P) (e : Bool) (p : UnitS3 × Completion.PositiveTime),
      1 < p.2.val → q.val = ASDGeometry.openEndMap (d := disk) e p →
      FA q = 0 ∧ line q) ∧
    let t₀ := fun q : P => H (ι q)
    let w := ASDClosedGraph.traceWedgeCoefficient S.bundle FA
    let ρ := ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric FA
    let f := ASDConfiguration.kappaDensity S.bundle S.metricData.metric A
    let τ₀ := fun q : P => 1 - φ (t₀ q)
    (∀ q : P, 1 < t₀ q → FA q = 0 ∧ line q ∧ f q = 0 ∧
      ∀ i j : Fin 4, rank_curv (originalNativeMatrixColumn S.bundle A q)
        i j (originalRelativeNativeChartCenter q) = 0) ∧
    tsupport w ⊆ {q | t₀ q ≤ 1} ∧ tsupport ρ ⊆ {q | t₀ q ≤ 1} ∧
    tsupport f ⊆ {q | t₀ q ≤ 1} ∧ tsupport f ⊆ nativeCore G ∧
    (∫ q in nativeCore G, f q ∂S.measure) = k ∧
    (∀ q ∈ tsupport f, (τ₀ =ᶠ[𝓝 q] fun _ => 1) ∧ mvfderiv (𝓡 4) τ₀ q = 0) ∧
    τ₀ * w = w ∧ τ₀ * ρ = ρ ∧ τ₀ * f = f ∧
    (∀ q : P, f q • mvfderiv (𝓡 4) τ₀ q = 0) ∧
    (∀ ψ : P → ℝ, (ψ * τ₀) * f = ψ * f) ∧
  IsOpen Ω ∧
  ∃ R₀ : M → ℝ,
    let R := R₀ ∘ ι
    ContinuousOn R₀ Ω ∧
    (∀ y ∈ Ω, 0 ≤ R₀ y ∧ R₀ y < s / 2 ∧ (R₀ y = 0 ↔ y ∈ sigmaSet)) ∧
    (∀ t, ∀ y ∈ (D' t).chart.target, R₀ y = normalRadius ((D' t).chart.symm y)) ∧
    (∀ y ∈ Ω, ∀ a : ℝ, 0 < a → (y ∈ O a ↔ R₀ y < a)) ∧
    (∀ t, ∀ x ∈ (D' t).chart.source, R₀ ((D' t).chart x) = normalRadius x) ∧
    (∀ y ∈ Ω, y ∉ sigmaSet → ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ R₀ y) ∧
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ R (ι ⁻¹' Ω) ∧
    (∀ q, ι q ∈ Ω → 0 < R q) ∧
    (∀ x ∈ sigmaSet, Tendsto R (comap ι (𝓝 x)) (𝓝 0)) ∧
    ∀ (V : Set M), IsOpen V → sigmaSet ⊆ V → V ⊆ Ω →
    ∀ ε : ℝ, 0 < ε → (∀ r : ℝ, 0 ≤ r → r < ε → S.cutoff r = 1) →
    let V' := V ∩ Ω ∩ {y | R₀ y < ε}
    (∀ t : Completion.Surface disk,
      let C := D' t
      ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
        C.chart z ∈ V →
        let q := normalChartPoint G C z hz hn
          ∃ (hR : q.val ∈ D.neighborhood) (K₀ : ℝ),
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
                (K₀ * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) •
                  ASDReference.residueAction E D ⟨q.val,hR⟩ e)) →
    IsOpen V' ∧ sigmaSet ⊆ V' ∧ V' ⊆ V ∧ V' ⊆ Ω ∧ V' = V ∩ O ε ∧
    (∀ a : ℝ, 0 < a → a < ε →
      IsOpen (V ∩ O a) ∧ sigmaSet ⊆ V ∩ O a ∧ V ∩ O a ⊆ V' ∧ closure (V ∩ O a) ∩ V ⊆ V') ∧
    (∀ y ∈ V, y ∈ V' ↔ ∃ a : ℝ, 0 < a ∧ a < ε ∧ y ∈ O a) ∧
    (∀ y ∈ V', (S.cutoff ∘ R₀) =ᶠ[𝓝 y] fun _ => 1) ∧
    (∀ q : P, ι q ∈ V' →
      0 < R q ∧ R q < ε ∧ (∀ᶠ r in 𝓝 (R q), S.cutoff r = 1) ∧
      S.cutoff (R q) = 1 ∧ deriv S.cutoff (R q) = 0 ∧
      (S.cutoff ∘ R) =ᶠ[𝓝 q] fun _ => 1) ∧
    (∀ q : P, ι q ∈ V' → plane q) ∧
    (∀ q : P, ι q ∈ V' → ∀ᶠ p in 𝓝 q, plane p) ∧
    (∀ a : ℝ, 0 < a → a < ε →
      ∀ q : P, ι q ∈ closure (V ∩ O a) ∩ V → plane q) ∧
    (∀ (r : ℝ), 0 < r → r < ε →
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
      (∀ x : ℝ, 0 ≤ x → x ≤ r / 2 → χ x = 1) →
      (∀ x : ℝ, r ≤ x → χ x = 0) →
      ∀ q : P, ι q ∈ V →
        (mvfderiv (𝓡 4) (χ ∘ R) q = 0 ↔ deriv χ (R q) = 0) ∧
        (mvfderiv (𝓡 4) (χ ∘ R) q ≠ 0 →
          plane q ∧ ι q ∈ V' ∧ R q ∈ Icc (r / 2) r ∧ ι q ∉ O (r / 2) ∧
          (∀ b : ℝ, r < b → ι q ∈ O b) ∧
          (∀ᶠ x in 𝓝 (R q), S.cutoff x = 1) ∧
          (S.cutoff ∘ R) =ᶠ[𝓝 q] fun _ => 1)) ∧
    (∀ (r : ℝ), 0 < r → r < ε →
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
      (∀ x : ℝ, 0 ≤ x → x ≤ r / 2 → χ x = 1) →
      (∀ x : ℝ, r ≤ x → χ x = 0) →
      let L := {p : P | ι p ∈ V ∧ mvfderiv (𝓡 4) (χ ∘ R) p ≠ 0}
      ∀ q ∈ closure L, ι q ∈ V →
        ι q ∈ V' ∧ plane q ∧ (∀ᶠ p in 𝓝 q, plane p) ∧
        (S.cutoff ∘ R) =ᶠ[𝓝 q] fun _ => 1) ∧
    (∀ (t : Completion.Surface disk) (z : Model 4)
        (hz : z ∈ (D' t).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      let q := normalChartPoint G (D' t) z hz hn
      let T := normalChartVector G (D' t) z hz hn
      let u : Model 4 := WithLp.toLp 2 ![0, 0, z 2 / normalRadius z, z 3 / normalRadius z]
      let w : Model 4 := WithLp.toLp 2 ![0, 0, -(z 3), z 2]
      (D' t).chart z ∈ V → normalRadius z < ε →
      ι q ∈ V' ∧ plane q ∧ R q = normalRadius z ∧
      (∀ᶠ x in 𝓝 (normalRadius z), S.cutoff x = 1) ∧
      (∀ v : Model 4, mvfderiv (𝓡 4) R q (T v) = radialCoefficient z v) ∧
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
        (∀ v : Model 4, mvfderiv (𝓡 4) (χ ∘ R) q (T v) =
          deriv χ (normalRadius z) * radialCoefficient z v) ∧
        mvfderiv (𝓡 4) (χ ∘ R) q (T u) = deriv χ (normalRadius z) ∧
        mvfderiv (𝓡 4) (χ ∘ R) q (T w) = 0 ∧
        (mvfderiv (𝓡 4) (χ ∘ R) q = 0 ↔ deriv χ (normalRadius z) = 0)) ∧
    (∀ q : P, ι q ∈ V' →
      ∃ (t : Completion.Surface disk) (z : Model 4)
        (hz : z ∈ (D' t).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
        let p := normalChartPoint G (D' t) z hz hn
        let T := normalChartVector G (D' t) z hz hn
        let u : Model 4 := WithLp.toLp 2 ![0, 0, z 2 / normalRadius z, z 3 / normalRadius z]
        let w₀ : Model 4 := WithLp.toLp 2 ![0, 0, -(z 3), z 2]
        p = q ∧ ι q ∈ V ∧ (D' t).chart z ∈ V ∧ ι q ∈ (D' t).chart.target ∧
        z = (D' t).chart.symm (ι q) ∧ baseCoordinates z ∈ W t ∧
        0 < normalRadius z ∧ normalRadius z < s / 2 ∧ normalRadius z < ε ∧
        R q = normalRadius z ∧
        (∀ a : ℝ, 0 < a → (ι q ∈ O a ↔ normalRadius z < a)) ∧
        R =ᶠ[𝓝 q] actualAdaptedRadius (D' t) ∧
        (∀ᶠ r in 𝓝 (normalRadius z), S.cutoff r = 1) ∧
        deriv S.cutoff (normalRadius z) = 0 ∧
        ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ R p ∧
        (∀ v : Model 4, mvfderiv (𝓡 4) R p (T v) = radialCoefficient z v) ∧
        mvfderiv (𝓡 4) R p (T u) = 1 ∧ mvfderiv (𝓡 4) R p (T w₀) = 0 ∧
        (∀ v : Model 4, v 2 = 0 → v 3 = 0 → mvfderiv (𝓡 4) R p (T v) = 0) ∧
        mvfderiv (𝓡 4) R p ≠ 0 ∧
        let C := D' t
          ∃ (hR : p.val ∈ D.neighborhood) (K₀ : ℝ),
          let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          (∀ i j : Fin 4, i < j →
            let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ i))
            let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ j))
            ∀ e : E.AmbientFiber p.val,
              ASDCharacteristicNumbers.ambientCurvatureAction E S.ambientReference
                (FiberBundle.extend (Model 4) uA) (FiberBundle.extend (Model 4) vA)
                (FiberBundle.extend SU2Model e) p.val =
                (K₀ * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) •
                  ASDReference.residueAction E D ⟨p.val,hR⟩ e) ∧
          let w := fun i : Fin 4 => normalChartVector G C z hz hn (E₄ i)
          let k := K₀ - omega * normalCurvatureRead (S.metricData.normalConnections t)
            (baseCoordinates z)
          LinearIndependent ℝ w ∧ plane p ∧
          ∃ H₀ : E.Fiber p →L[ℂ] E.Fiber p,
            H₀ ^ 2 = -1 ∧
            (∀ e : E.Fiber p, H₀ e = ASDReference.residueAction E D ⟨p.val,hR⟩ e) ∧
            (∀ i j : Fin 4, i < j →
              ASDAdjoint.AdjointFiber.toEnd _ (FA p ![w i,w j]) =
                (k * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) • H₀) ∧
            (∀ i j : Fin 4, i < j → ¬(i = 0 ∧ j = 1) → FA p ![w i,w j] = 0) ∧
            ASDAdjoint.AdjointFiber.toEnd _ (FA p ![w 0,w 1]) = k • H₀ ∧
            ∀ o : OrthonormalBasis (Fin 2) ℂ (E.Fiber p),
              let M := fun i j : Fin 4 => LinearMap.toMatrix o.toBasis o.toBasis
                (ASDAdjoint.AdjointFiber.toEnd _ (FA p ![w i,w j])).toLinearMap
              let J := LinearMap.toMatrix o.toBasis o.toBasis H₀.toLinearMap
              M 0 1 = k • J ∧
              (∀ i j : Fin 4, i < j → ¬(i = 0 ∧ j = 1) → M i j = 0) ∧
              (∀ a b : Fin 2,
                M 0 1 a b = k • J a b ∧
                ∀ i j : Fin 4, i < j → ¬(i = 0 ∧ j = 1) → M i j a b = 0) ∧
              (∀ i j : Fin 4, i < j →
                M i j = (k * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) • J) ∧
              ((∀ i j : Fin 4, i < j → M i j = 0) ↔ k = 0)) ∧
    ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure A ∧
    HasCompactSupport κ ∧
    (∀ p, ι p ∈ V' → κ p = 0) ∧
    (∀ p, FA p = 0 → T p = 0) ∧
    (∀ W₀ : Set P, {q | t₀ q ≤ 1} ⊆ W₀ →
      (∫ q in W₀, f q ∂S.measure) = k ∧
      IntegrableOn f W₀ S.measure ∧ |k| ≤ ∫ q in W₀, |f q| ∂S.measure) ∧
    ∃ (σ : M → ℝ) (U : Set M) (δ : ℝ),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ σ ∧
      (∀ y, 0 ≤ σ y ∧ σ y ≤ 1) ∧ tsupport σ ⊆ V' ∧
      IsOpen U ∧ sigmaSet ⊆ U ∧ closure U ⊆ V' ∧
      (∀ y ∈ closure U, σ y = 1) ∧ 0 < δ ∧
      ∀ r : ℝ, 0 < r → r < δ →
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
        (∀ x, 0 ≤ x → x ≤ r / 2 → χ x = 1) →
        (∀ x, r ≤ x → χ x = 0) →
        let t := fun q : P => H (ι q)
        let ψ := fun q : P => 1 - σ (ι q) * χ (R q)
        let τ := fun q : P => 1 - φ (t q)
        let L := {q : P | t q ≤ 1 ∧ ι q ∈ tsupport σ ∧ R q ∈ Icc (r / 2) r}
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ ∧
        ((∀ x, 0 ≤ χ x ∧ χ x ≤ 1) → ∀ q, ψ q ∈ Icc (0 : ℝ) 1) ∧
        (∃ W : Set M, IsOpen W ∧ sigmaSet ⊆ W ∧ W ⊆ U ∧
          ∀ q : P, ι q ∈ W → ψ q = 0 ∧ mvfderiv (𝓡 4) ψ q = 0) ∧
        (∀ q : P, ψ q ≠ 1 → ι q ∈ V' ∧ 0 < R q ∧ R q < r) ∧
        (∀ q : P, t q ≤ 7 / 4 → mvfderiv (𝓡 4) ψ q ≠ 0 →
          ι q ∈ tsupport σ ∧ ι q ∈ U ∧ ι q ∈ V' ∧
          (σ ∘ ι) =ᶠ[𝓝 q] (fun _ => 1) ∧
          R q ∈ Icc (r / 2) r ∧ (ψ =ᶠ[𝓝 q] fun p => 1 - χ (R p)) ∧
          mvfderiv (𝓡 4) ψ q = (-deriv χ (R q)) • mvfderiv (𝓡 4) R q ∧
          ∀ v : TangentSpace (𝓡 4) q,
            mvfderiv (𝓡 4) ψ q v = -deriv χ (R q) * mvfderiv (𝓡 4) R q v) ∧
        IsCompact L ∧ ι '' L ⊆ U ∧ ι '' L ⊆ V' ∧
        (∀ q ∈ L, ψ q = 1 - χ (R q) ∧
          mvfderiv (𝓡 4) ψ q = (-deriv χ (R q)) • mvfderiv (𝓡 4) R q) ∧
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ τ ∧
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (ψ * τ) ∧
        (∀ q ∈ nativeCore G, (ψ * τ) =ᶠ[𝓝 q] ψ) ∧
        (∀ q : P, 7 / 4 < t q → (ψ * τ) =ᶠ[𝓝 q] fun _ => 0) ∧
        HasCompactSupport (ψ * τ) ∧
        IsCompact (closure {q : P | mvfderiv (𝓡 4) (ψ * τ) q ≠ 0}) ∧
        (∀ q ∈ L, ι q ∈ V' ∧ ι q ∈ V ∧ plane q ∧ κ q = 0 ∧
          0 < R q ∧ R q < ε ∧ S.cutoff (R q) = 1 ∧ deriv S.cutoff (R q) = 0 ∧
          (S.cutoff ∘ R) =ᶠ[𝓝 q] fun _ => 1) ∧
        (∀ q ∈ L, ι q ∉ O (r / 2) ∧ (∀ b : ℝ, r < b → ι q ∈ O b)) ∧
        (∀ q ∈ L, deriv χ (R q) = 0 → j ψ q = 0) ∧
        (∀ q : P, j ψ q ≠ 0 →
          q ∈ L ∧ ι q ∈ V' ∧ plane q ∧ κ q = 0 ∧
          S.cutoff (R q) = 1 ∧ deriv S.cutoff (R q) = 0 ∧
          deriv χ (R q) ≠ 0 ∧ mvfderiv (𝓡 4) R q ≠ 0 ∧
          mvfderiv (𝓡 4) ψ q ≠ 0 ∧ T q ≠ 0) ∧
        (k ≠ 0 → ∃ q ∈ L, ι q ∈ V' ∧ plane q ∧ κ q = 0 ∧
          deriv χ (R q) ≠ 0 ∧ mvfderiv (𝓡 4) R q ≠ 0 ∧
          mvfderiv (𝓡 4) ψ q ≠ 0 ∧ T q ≠ 0 ∧ j ψ q ≠ 0) ∧
        IntegrableOn (fun q => |j ψ q|) L S.measure ∧
        |k| ≤ (∫ q in L, |j ψ q| ∂S.measure) ∧
        (∀ g : P → ℝ, IntegrableOn g L S.measure →
          (∀ᵐ q ∂S.measure.restrict L, |j ψ q| ≤ g q) →
          |k| ≤ (∫ q in L, g q ∂S.measure) ∧
          (k ≠ 0 → 0 < (∫ q in L, g q ∂S.measure)) ∧
          ((∫ q in L, g q ∂S.measure) ≤ 0 → k = 0)) ∧
          (∀ p, plane p ∨ FA p = 0 → κ p = 0) ∧
          (∀ p, FA p = 0 ∧ line p → T p = 0) ∧
          (∀ p : P, 1 < t p → κ p = 0 ∧ T p = 0 ∧ j ψ p = 0) ∧
          HasCompactSupport κ ∧ HasCompactSupport (j ψ) ∧
          ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure A ∧
          j (ψ * τ) = j ψ ∧ Integrable (j ψ) S.measure ∧
          k = -(∫ p, j ψ p ∂S.measure) ∧
          (∀ p, mvfderiv (𝓡 4) ψ p = 0 ∨ T p = 0 → j ψ p = 0) ∧
          tsupport (j ψ) ⊆ L ∧
          (∀ q ∉ L, j ψ q = 0) ∧ IntegrableOn (j ψ) L S.measure ∧
          k = -(∫ q in L, j ψ q ∂S.measure) ∧
          (k ≠ 0 → ∃ q ∈ L, mvfderiv (𝓡 4) ψ q ≠ 0 ∧ T q ≠ 0 ∧ j ψ q ≠ 0) ∧
          ∃ D : Set P, D ⊆ L ∧ (∀ q ∈ D, mvfderiv (𝓡 4) ψ q ≠ 0) ∧
            (∀ q ∉ D, j ψ q = 0) ∧ IntegrableOn (j ψ) D S.measure ∧
            k = -(∫ q in D, j ψ q ∂S.measure) ∧
            IntegrableOn (fun q => |j ψ q|) D S.measure ∧
            |k| ≤ (∫ q in D, |j ψ q| ∂S.measure) ∧
            (∀ g : P → ℝ, IntegrableOn g D S.measure →
              (∀ᵐ q ∂S.measure.restrict D, |j ψ q| ≤ g q) →
              |k| ≤ (∫ q in D, g q ∂S.measure)) ∧
            (k ≠ 0 → 0 < (∫ q in D, |j ψ q| ∂S.measure)) := by
  classical
  intro K disk ν omega S G E D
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
  intro hG φ φ' hφ hd hc hbox hlo hhi M P ι sigmaSet D' H hB A B hFB a F hsec
    W s O Ω hs hsurf hsrc htest
  obtain ⟨FA, hFA, huniq, hΩ, R₀, hcont, hbound, hread, hlevels,
      hdirect, hamb, hdiff, hpos, hlim, hregion⟩ :=
    theReferenceCurvatureHasOnePlaneOnTheSelectedRadialRegion S hG W s O hs hsurf hsrc htest
  obtain ⟨_, hline, hends, habove, hw, hρ, hf, hcore, hvalue, hgerm,
      htw, htρ, htf, hzero, hweight, hshell⟩ :=
    referenceSectionLineAndFlatEndsSupplyTheCompactShellKappa
      S hG φ φ' hφ hd hc hbox hlo hhi hB B hFB a F hsec FA hFA
  refine ⟨FA, hFA, huniq, ?_⟩
  intro plane
  let _ : MeasurableSpace P := borel P
  intro κ j T k line
  refine ⟨hline, hends, ?_⟩
  intro t₀ w ρ f τ₀
  refine ⟨habove, hw, hρ, hf, hcore, hvalue, hgerm, htw, htρ, htf,
    hzero, hweight, hΩ, R₀, ?_⟩
  intro R
  refine ⟨hcont, hbound, hread, hlevels, hdirect, hamb, hdiff, hpos, hlim, ?_⟩
  intro V hv hzV hvΩ ε hε hcut V' hdata
  obtain ⟨hu, hzu, huv, huΩ, heq, htubes, hinner, hplateau, hband,
      hplane, hnear, hclosure, hprofile, htransition, hdirections, hinverse⟩ :=
    hregion V hv hzV hvΩ ε hε hcut hdata
  obtain ⟨hi, hcompact, hlocal, hvanish, hrestrict, σ, U, δ, hσ, hb,
      hsub, ho, hsu, hcl, hone, hδ, hall⟩ :=
    hshell V' Ω hu hzu hΩ huΩ R hdiff hpos hlim hplane
  refine ⟨hu, hzu, huv, huΩ, heq, htubes, hinner, hplateau, hband,
    hplane, hnear, hclosure, hprofile, htransition, hdirections, hinverse,
    hi, hcompact, hlocal, hvanish, hrestrict, σ, U, δ, hσ, hb, hsub,
    ho, hsu, hcl, hone, hδ, ?_⟩
  intro r hr hrd χ hχ hl hh t ψ τ L
  obtain ⟨hψ, hbψ, hWψ, hchange, hactive, hL, hLU, hLV, hfull, hτ,
      hprod, hnearτ, hfar, hsupport, hjet, haL, hbL, hmL, hkzero, htzero, hout, hkc,
      hjc, hiκ, hmul, hij, hk, hjzero, hsup, hlz, hli, hlk, hwitness, hD⟩ :=
    hall r hr hrd χ hχ hl hh
  have hqV (q : P) (hq : q ∈ L) : ι q ∈ V' :=
    hLV ⟨q, hq, rfl⟩
  have hshellData (q : P) (hq : q ∈ L) :
      ι q ∈ V' ∧ ι q ∈ V ∧ plane q ∧ κ q = 0 ∧
      0 < R q ∧ R q < ε ∧ S.cutoff (R q) = 1 ∧ deriv S.cutoff (R q) = 0 ∧
      (S.cutoff ∘ R) =ᶠ[𝓝 q] fun _ => 1 := by
    have hy := hqV q hq
    obtain ⟨hp, he, _, hc₁, hc₂, hc₃⟩ := hband q hy
    exact ⟨hy, huv hy, hplane q hy, hlocal q hy, hp, he, hc₁, hc₂, hc₃⟩
  have hzones (q : P) (hq : q ∈ L) :
      ι q ∉ O (r / 2) ∧ (∀ b : ℝ, r < b → ι q ∈ O b) := by
    have hy := huΩ (hqV q hq)
    have hrad : R q ∈ Icc (r / 2) r := hq.2.2
    refine ⟨fun hn => (not_lt_of_ge hrad.1) ((hlevels _ hy _ (half_pos hr)).mp hn), ?_⟩
    intro b hrb
    exact (hlevels _ hy b (lt_trans hr hrb)).mpr (lt_of_le_of_lt hrad.2 hrb)
  have hder (q : P) (hq : q ∈ L) (hz : deriv χ (R q) = 0) : j ψ q = 0 := by
    apply hjzero q
    left
    rw [(hfull q hq).2, hz, neg_zero, zero_smul]
  have hnonzero (q : P) (hne : j ψ q ≠ 0) :
      q ∈ L ∧ ι q ∈ V' ∧ plane q ∧ κ q = 0 ∧
      S.cutoff (R q) = 1 ∧ deriv S.cutoff (R q) = 0 ∧
      deriv χ (R q) ≠ 0 ∧ mvfderiv (𝓡 4) R q ≠ 0 ∧
      mvfderiv (𝓡 4) ψ q ≠ 0 ∧ T q ≠ 0 := by
    have hq : q ∈ L := by
      by_contra hn
      exact hne (hlz q hn)
    obtain ⟨hy, _, hπ, hκ, _, _, hunit, hflat, _⟩ := hshellData q hq
    have hψne : mvfderiv (𝓡 4) ψ q ≠ 0 := fun hz => hne (hjzero q (Or.inl hz))
    have hTne : T q ≠ 0 := fun hz => hne (hjzero q (Or.inr hz))
    refine ⟨hq, hy, hπ, hκ, hunit, hflat, fun hz => hne (hder q hq hz), ?_, hψne, hTne⟩
    intro hz
    apply hψne
    rw [(hfull q hq).2, hz, smul_zero]
  refine ⟨hψ, hbψ, hWψ, hchange, hactive, hL, hLU, hLV, hfull, hτ,
    hprod, hnearτ, hfar, hsupport, hjet, hshellData, hzones, hder, hnonzero,
    ?_, haL, hbL, hmL, hkzero, htzero, hout, hkc, hjc, hiκ, hmul, hij, hk, hjzero, hsup,
    hlz, hli, hlk, hwitness, hD⟩
  intro hn
  obtain ⟨q, hq, hψq, hTq, hjq⟩ := hwitness hn
  obtain ⟨_, hy, hπ, hκ, _, _, hdχ, hdR, _⟩ := hnonzero q hjq
  exact ⟨q, hq, hy, hπ, hκ, hdχ, hdR, hψq, hTq, hjq⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion; let E := S.bundle; let D := S.normalReduction
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    S.GeometryConditions →
    ∀ (φ φ' : ℝ → ℝ),
    ContDiff ℝ ∞ φ → (∀ t, HasDerivAt φ (φ' t) t) → Continuous φ' →
    (∀ t, φ t ∈ Icc (0 : ℝ) 1) →
    (∀ t ≤ (5 : ℝ) / 4, φ t = 0 ∧ φ' t = 0) →
    (∀ t ≥ (7 : ℝ) / 4, φ t = 1 ∧ φ' t = 0) →
  let M := Completion.Ambient disk
  let P := ASDGeometry.Complement G
  let ι := fun q : P => q.val
  let sigmaSet := range (Completion.surfaceMap disk)
  let D' := S.metricData.normalCharts
    let H := actualCompletedHeight disk
    S.BoundaryIsFlat →
    let A := S.reference
    ∀ B : ASDConfiguration.SmoothSU2Connection S.bundle,
    ASDClosedGraph.CurvatureRepresents S.bundle B.val.val 0 →
    ∀ (a : (q : P) → TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (F : (q : P) → S.bundle.Fiber q → S.bundle.Fiber q),
    (∀ q v σ, A.val.val σ q v = B.val.val σ q v + a q v • F q (σ q)) →
  ∀ (W : Completion.Surface disk → Set (Model 2)) (s : ℝ) (O : ℝ → Set M),
  let Ω := ⋃ t, (D' t).chart.target
  0 < s →
  sigmaSet ⊆ Ω →
  (∀ t, (D' t).chart.source =
    {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
  (∀ t, ∀ w ∈ (D' t).chart.source,
    ∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a)) →
    ∃ FA : ASDClosedGraph.TwoForm E,
      ASDClosedGraph.CurvatureRepresents E S.reference.val.val FA ∧
      (∀ F' : ASDClosedGraph.TwoForm E,
        ASDClosedGraph.CurvatureRepresents E S.reference.val.val F' → F' = FA) ∧
      let plane := fun p : P => ∃ w : Fin 4 → TangentSpace (𝓡 4) p, LinearIndependent ℝ w ∧
        ∀ i j, i < j → ¬(i = 0 ∧ j = 1) → FA p ![w i,w j] = 0
    letI : MeasurableSpace P := borel P
    let κ := nativeSignedCurvatureDifference S A B
    let j := nativeRelativeDerivativeDensity S A B
    let T := originalGlobalNativeRelativeThreeForm S.bundle A B
    let k := ASDConfiguration.kappa S.bundle S.metricData.metric S.measure A
    let line := fun p : P =>
      let J := originalRelativeActualCenterTangentEquiv S.bundle p
      let x := originalRelativeNativeChartCenter p
      let A₀ := originalNativeMatrixColumn S.bundle A p
      let B₀ := originalNativeMatrixColumn S.bundle B p
      ∃ H : RankMatrix, ∀ u : TangentSpace (𝓡 4) p, ∃ c : ℝ,
        (∑ l : Fin 4, (J.symm u) l • (A₀ l x - B₀ l x)) = c • H
    (∀ p : P, line p) ∧
    (∀ (q : P) (e : Bool) (p : UnitS3 × Completion.PositiveTime),
      1 < p.2.val → q.val = ASDGeometry.openEndMap (d := disk) e p →
      FA q = 0 ∧ line q) ∧
    let t₀ := fun q : P => H (ι q)
    let w := ASDClosedGraph.traceWedgeCoefficient S.bundle FA
    let ρ := ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric FA
    let f := ASDConfiguration.kappaDensity S.bundle S.metricData.metric A
    let τ₀ := fun q : P => 1 - φ (t₀ q)
    (∀ q : P, 1 < t₀ q → FA q = 0 ∧ line q ∧ f q = 0 ∧
      ∀ i j : Fin 4, rank_curv (originalNativeMatrixColumn S.bundle A q)
        i j (originalRelativeNativeChartCenter q) = 0) ∧
    tsupport w ⊆ {q | t₀ q ≤ 1} ∧ tsupport ρ ⊆ {q | t₀ q ≤ 1} ∧
    tsupport f ⊆ {q | t₀ q ≤ 1} ∧ tsupport f ⊆ nativeCore G ∧
    (∫ q in nativeCore G, f q ∂S.measure) = k ∧
    (∀ q ∈ tsupport f, (τ₀ =ᶠ[𝓝 q] fun _ => 1) ∧ mvfderiv (𝓡 4) τ₀ q = 0) ∧
    τ₀ * w = w ∧ τ₀ * ρ = ρ ∧ τ₀ * f = f ∧
    (∀ q : P, f q • mvfderiv (𝓡 4) τ₀ q = 0) ∧
    (∀ ψ : P → ℝ, (ψ * τ₀) * f = ψ * f) ∧
  IsOpen Ω ∧
  ∃ R₀ : M → ℝ,
    let R := R₀ ∘ ι
    ContinuousOn R₀ Ω ∧
    (∀ y ∈ Ω, 0 ≤ R₀ y ∧ R₀ y < s / 2 ∧ (R₀ y = 0 ↔ y ∈ sigmaSet)) ∧
    (∀ t, ∀ y ∈ (D' t).chart.target, R₀ y = normalRadius ((D' t).chart.symm y)) ∧
    (∀ y ∈ Ω, ∀ a : ℝ, 0 < a → (y ∈ O a ↔ R₀ y < a)) ∧
    (∀ t, ∀ x ∈ (D' t).chart.source, R₀ ((D' t).chart x) = normalRadius x) ∧
    (∀ y ∈ Ω, y ∉ sigmaSet → ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ R₀ y) ∧
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ R (ι ⁻¹' Ω) ∧
    (∀ q, ι q ∈ Ω → 0 < R q) ∧
    (∀ x ∈ sigmaSet, Tendsto R (comap ι (𝓝 x)) (𝓝 0)) ∧
    ∀ (V : Set M), IsOpen V → sigmaSet ⊆ V → V ⊆ Ω →
    ∀ ε : ℝ, 0 < ε → (∀ r : ℝ, 0 ≤ r → r < ε → S.cutoff r = 1) →
    let V' := V ∩ Ω ∩ {y | R₀ y < ε}
    (∀ t : Completion.Surface disk,
      let C := D' t
      ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
        C.chart z ∈ V →
        let q := normalChartPoint G C z hz hn
          ∃ (hR : q.val ∈ D.neighborhood) (K₀ : ℝ),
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
                (K₀ * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) •
                  ASDReference.residueAction E D ⟨q.val,hR⟩ e)) →
    IsOpen V' ∧ sigmaSet ⊆ V' ∧ V' ⊆ V ∧ V' ⊆ Ω ∧ V' = V ∩ O ε ∧
    (∀ a : ℝ, 0 < a → a < ε →
      IsOpen (V ∩ O a) ∧ sigmaSet ⊆ V ∩ O a ∧ V ∩ O a ⊆ V' ∧ closure (V ∩ O a) ∩ V ⊆ V') ∧
    (∀ y ∈ V, y ∈ V' ↔ ∃ a : ℝ, 0 < a ∧ a < ε ∧ y ∈ O a) ∧
    (∀ y ∈ V', (S.cutoff ∘ R₀) =ᶠ[𝓝 y] fun _ => 1) ∧
    (∀ q : P, ι q ∈ V' →
      0 < R q ∧ R q < ε ∧ (∀ᶠ r in 𝓝 (R q), S.cutoff r = 1) ∧
      S.cutoff (R q) = 1 ∧ deriv S.cutoff (R q) = 0 ∧
      (S.cutoff ∘ R) =ᶠ[𝓝 q] fun _ => 1) ∧
    (∀ q : P, ι q ∈ V' → plane q) ∧
    (∀ q : P, ι q ∈ V' → ∀ᶠ p in 𝓝 q, plane p) ∧
    (∀ a : ℝ, 0 < a → a < ε →
      ∀ q : P, ι q ∈ closure (V ∩ O a) ∩ V → plane q) ∧
    (∀ (r : ℝ), 0 < r → r < ε →
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
      (∀ x : ℝ, 0 ≤ x → x ≤ r / 2 → χ x = 1) →
      (∀ x : ℝ, r ≤ x → χ x = 0) →
      ∀ q : P, ι q ∈ V →
        (mvfderiv (𝓡 4) (χ ∘ R) q = 0 ↔ deriv χ (R q) = 0) ∧
        (mvfderiv (𝓡 4) (χ ∘ R) q ≠ 0 →
          plane q ∧ ι q ∈ V' ∧ R q ∈ Icc (r / 2) r ∧ ι q ∉ O (r / 2) ∧
          (∀ b : ℝ, r < b → ι q ∈ O b) ∧
          (∀ᶠ x in 𝓝 (R q), S.cutoff x = 1) ∧
          (S.cutoff ∘ R) =ᶠ[𝓝 q] fun _ => 1)) ∧
    (∀ (r : ℝ), 0 < r → r < ε →
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
      (∀ x : ℝ, 0 ≤ x → x ≤ r / 2 → χ x = 1) →
      (∀ x : ℝ, r ≤ x → χ x = 0) →
      let L := {p : P | ι p ∈ V ∧ mvfderiv (𝓡 4) (χ ∘ R) p ≠ 0}
      ∀ q ∈ closure L, ι q ∈ V →
        ι q ∈ V' ∧ plane q ∧ (∀ᶠ p in 𝓝 q, plane p) ∧
        (S.cutoff ∘ R) =ᶠ[𝓝 q] fun _ => 1) ∧
    (∀ (t : Completion.Surface disk) (z : Model 4)
        (hz : z ∈ (D' t).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      let q := normalChartPoint G (D' t) z hz hn
      let T := normalChartVector G (D' t) z hz hn
      let u : Model 4 := WithLp.toLp 2 ![0, 0, z 2 / normalRadius z, z 3 / normalRadius z]
      let w : Model 4 := WithLp.toLp 2 ![0, 0, -(z 3), z 2]
      (D' t).chart z ∈ V → normalRadius z < ε →
      ι q ∈ V' ∧ plane q ∧ R q = normalRadius z ∧
      (∀ᶠ x in 𝓝 (normalRadius z), S.cutoff x = 1) ∧
      (∀ v : Model 4, mvfderiv (𝓡 4) R q (T v) = radialCoefficient z v) ∧
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
        (∀ v : Model 4, mvfderiv (𝓡 4) (χ ∘ R) q (T v) =
          deriv χ (normalRadius z) * radialCoefficient z v) ∧
        mvfderiv (𝓡 4) (χ ∘ R) q (T u) = deriv χ (normalRadius z) ∧
        mvfderiv (𝓡 4) (χ ∘ R) q (T w) = 0 ∧
        (mvfderiv (𝓡 4) (χ ∘ R) q = 0 ↔ deriv χ (normalRadius z) = 0)) ∧
    (∀ q : P, ι q ∈ V' →
      ∃ (t : Completion.Surface disk) (z : Model 4)
        (hz : z ∈ (D' t).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
        let p := normalChartPoint G (D' t) z hz hn
        let T := normalChartVector G (D' t) z hz hn
        let u : Model 4 := WithLp.toLp 2 ![0, 0, z 2 / normalRadius z, z 3 / normalRadius z]
        let w₀ : Model 4 := WithLp.toLp 2 ![0, 0, -(z 3), z 2]
        p = q ∧ ι q ∈ V ∧ (D' t).chart z ∈ V ∧ ι q ∈ (D' t).chart.target ∧
        z = (D' t).chart.symm (ι q) ∧ baseCoordinates z ∈ W t ∧
        0 < normalRadius z ∧ normalRadius z < s / 2 ∧ normalRadius z < ε ∧
        R q = normalRadius z ∧
        (∀ a : ℝ, 0 < a → (ι q ∈ O a ↔ normalRadius z < a)) ∧
        R =ᶠ[𝓝 q] actualAdaptedRadius (D' t) ∧
        (∀ᶠ r in 𝓝 (normalRadius z), S.cutoff r = 1) ∧
        deriv S.cutoff (normalRadius z) = 0 ∧
        ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ R p ∧
        (∀ v : Model 4, mvfderiv (𝓡 4) R p (T v) = radialCoefficient z v) ∧
        mvfderiv (𝓡 4) R p (T u) = 1 ∧ mvfderiv (𝓡 4) R p (T w₀) = 0 ∧
        (∀ v : Model 4, v 2 = 0 → v 3 = 0 → mvfderiv (𝓡 4) R p (T v) = 0) ∧
        mvfderiv (𝓡 4) R p ≠ 0 ∧
        let C := D' t
          ∃ (hR : p.val ∈ D.neighborhood) (K₀ : ℝ),
          let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          (∀ i j : Fin 4, i < j →
            let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ i))
            let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ j))
            ∀ e : E.AmbientFiber p.val,
              ASDCharacteristicNumbers.ambientCurvatureAction E S.ambientReference
                (FiberBundle.extend (Model 4) uA) (FiberBundle.extend (Model 4) vA)
                (FiberBundle.extend SU2Model e) p.val =
                (K₀ * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) •
                  ASDReference.residueAction E D ⟨p.val,hR⟩ e) ∧
          let w := fun i : Fin 4 => normalChartVector G C z hz hn (E₄ i)
          let k := K₀ - omega * normalCurvatureRead (S.metricData.normalConnections t)
            (baseCoordinates z)
          LinearIndependent ℝ w ∧ plane p ∧
          ∃ H₀ : E.Fiber p →L[ℂ] E.Fiber p,
            H₀ ^ 2 = -1 ∧
            (∀ e : E.Fiber p, H₀ e = ASDReference.residueAction E D ⟨p.val,hR⟩ e) ∧
            (∀ i j : Fin 4, i < j →
              ASDAdjoint.AdjointFiber.toEnd _ (FA p ![w i,w j]) =
                (k * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) • H₀) ∧
            (∀ i j : Fin 4, i < j → ¬(i = 0 ∧ j = 1) → FA p ![w i,w j] = 0) ∧
            ASDAdjoint.AdjointFiber.toEnd _ (FA p ![w 0,w 1]) = k • H₀ ∧
            ∀ o : OrthonormalBasis (Fin 2) ℂ (E.Fiber p),
              let M := fun i j : Fin 4 => LinearMap.toMatrix o.toBasis o.toBasis
                (ASDAdjoint.AdjointFiber.toEnd _ (FA p ![w i,w j])).toLinearMap
              let J := LinearMap.toMatrix o.toBasis o.toBasis H₀.toLinearMap
              M 0 1 = k • J ∧
              (∀ i j : Fin 4, i < j → ¬(i = 0 ∧ j = 1) → M i j = 0) ∧
              (∀ a b : Fin 2,
                M 0 1 a b = k • J a b ∧
                ∀ i j : Fin 4, i < j → ¬(i = 0 ∧ j = 1) → M i j a b = 0) ∧
              (∀ i j : Fin 4, i < j →
                M i j = (k * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) • J) ∧
              ((∀ i j : Fin 4, i < j → M i j = 0) ↔ k = 0)) ∧
    ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure A ∧
    HasCompactSupport κ ∧
    (∀ p, ι p ∈ V' → κ p = 0) ∧
    (∀ p, FA p = 0 → T p = 0) ∧
    (∀ W₀ : Set P, {q | t₀ q ≤ 1} ⊆ W₀ →
      (∫ q in W₀, f q ∂S.measure) = k ∧
      IntegrableOn f W₀ S.measure ∧ |k| ≤ ∫ q in W₀, |f q| ∂S.measure) ∧
    ∃ (σ : M → ℝ) (U : Set M) (δ : ℝ),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ σ ∧
      (∀ y, 0 ≤ σ y ∧ σ y ≤ 1) ∧ tsupport σ ⊆ V' ∧
      IsOpen U ∧ sigmaSet ⊆ U ∧ closure U ⊆ V' ∧
      (∀ y ∈ closure U, σ y = 1) ∧ 0 < δ ∧
      ∀ r : ℝ, 0 < r → r < δ →
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
        (∀ x, 0 ≤ x → x ≤ r / 2 → χ x = 1) →
        (∀ x, r ≤ x → χ x = 0) →
        let t := fun q : P => H (ι q)
        let ψ := fun q : P => 1 - σ (ι q) * χ (R q)
        let τ := fun q : P => 1 - φ (t q)
        let L := {q : P | t q ≤ 1 ∧ ι q ∈ tsupport σ ∧ R q ∈ Icc (r / 2) r}
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ ∧
        ((∀ x, 0 ≤ χ x ∧ χ x ≤ 1) → ∀ q, ψ q ∈ Icc (0 : ℝ) 1) ∧
        (∃ W : Set M, IsOpen W ∧ sigmaSet ⊆ W ∧ W ⊆ U ∧
          ∀ q : P, ι q ∈ W → ψ q = 0 ∧ mvfderiv (𝓡 4) ψ q = 0) ∧
        (∀ q : P, ψ q ≠ 1 → ι q ∈ V' ∧ 0 < R q ∧ R q < r) ∧
        (∀ q : P, t q ≤ 7 / 4 → mvfderiv (𝓡 4) ψ q ≠ 0 →
          ι q ∈ tsupport σ ∧ ι q ∈ U ∧ ι q ∈ V' ∧
          (σ ∘ ι) =ᶠ[𝓝 q] (fun _ => 1) ∧
          R q ∈ Icc (r / 2) r ∧ (ψ =ᶠ[𝓝 q] fun p => 1 - χ (R p)) ∧
          mvfderiv (𝓡 4) ψ q = (-deriv χ (R q)) • mvfderiv (𝓡 4) R q ∧
          ∀ v : TangentSpace (𝓡 4) q,
            mvfderiv (𝓡 4) ψ q v = -deriv χ (R q) * mvfderiv (𝓡 4) R q v) ∧
        IsCompact L ∧ ι '' L ⊆ U ∧ ι '' L ⊆ V' ∧
        (∀ q ∈ L, ψ q = 1 - χ (R q) ∧
          mvfderiv (𝓡 4) ψ q = (-deriv χ (R q)) • mvfderiv (𝓡 4) R q) ∧
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ τ ∧
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (ψ * τ) ∧
        (∀ q ∈ nativeCore G, (ψ * τ) =ᶠ[𝓝 q] ψ) ∧
        (∀ q : P, 7 / 4 < t q → (ψ * τ) =ᶠ[𝓝 q] fun _ => 0) ∧
        HasCompactSupport (ψ * τ) ∧
        IsCompact (closure {q : P | mvfderiv (𝓡 4) (ψ * τ) q ≠ 0}) ∧
        (∀ q ∈ L, ι q ∈ V' ∧ ι q ∈ V ∧ plane q ∧ κ q = 0 ∧
          0 < R q ∧ R q < ε ∧ S.cutoff (R q) = 1 ∧ deriv S.cutoff (R q) = 0 ∧
          (S.cutoff ∘ R) =ᶠ[𝓝 q] fun _ => 1) ∧
        (∀ q ∈ L, ι q ∉ O (r / 2) ∧ (∀ b : ℝ, r < b → ι q ∈ O b)) ∧
        (∀ q ∈ L, deriv χ (R q) = 0 → j ψ q = 0) ∧
        (∀ q : P, j ψ q ≠ 0 →
          q ∈ L ∧ ι q ∈ V' ∧ plane q ∧ κ q = 0 ∧
          S.cutoff (R q) = 1 ∧ deriv S.cutoff (R q) = 0 ∧
          deriv χ (R q) ≠ 0 ∧ mvfderiv (𝓡 4) R q ≠ 0 ∧
          mvfderiv (𝓡 4) ψ q ≠ 0 ∧ T q ≠ 0) ∧
        (k ≠ 0 → ∃ q ∈ L, ι q ∈ V' ∧ plane q ∧ κ q = 0 ∧
          deriv χ (R q) ≠ 0 ∧ mvfderiv (𝓡 4) R q ≠ 0 ∧
          mvfderiv (𝓡 4) ψ q ≠ 0 ∧ T q ≠ 0 ∧ j ψ q ≠ 0) ∧
        IntegrableOn (fun q => |j ψ q|) L S.measure ∧
        |k| ≤ (∫ q in L, |j ψ q| ∂S.measure) ∧
        (∀ g : P → ℝ, IntegrableOn g L S.measure →
          (∀ᵐ q ∂S.measure.restrict L, |j ψ q| ≤ g q) →
          |k| ≤ (∫ q in L, g q ∂S.measure) ∧
          (k ≠ 0 → 0 < (∫ q in L, g q ∂S.measure)) ∧
          ((∫ q in L, g q ∂S.measure) ≤ 0 → k = 0)) ∧
          (∀ p, plane p ∨ FA p = 0 → κ p = 0) ∧
          (∀ p, FA p = 0 ∧ line p → T p = 0) ∧
          (∀ p : P, 1 < t p → κ p = 0 ∧ T p = 0 ∧ j ψ p = 0) ∧
          HasCompactSupport κ ∧ HasCompactSupport (j ψ) ∧
          ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure A ∧
          j (ψ * τ) = j ψ ∧ Integrable (j ψ) S.measure ∧
          k = -(∫ p, j ψ p ∂S.measure) ∧
          (∀ p, mvfderiv (𝓡 4) ψ p = 0 ∨ T p = 0 → j ψ p = 0) ∧
          tsupport (j ψ) ⊆ L ∧
          (∀ q ∉ L, j ψ q = 0) ∧ IntegrableOn (j ψ) L S.measure ∧
          k = -(∫ q in L, j ψ q ∂S.measure) ∧
          (k ≠ 0 → ∃ q ∈ L, mvfderiv (𝓡 4) ψ q ≠ 0 ∧ T q ≠ 0 ∧ j ψ q ≠ 0) ∧
          ∃ D : Set P, D ⊆ L ∧ (∀ q ∈ D, mvfderiv (𝓡 4) ψ q ≠ 0) ∧
            (∀ q ∉ D, j ψ q = 0) ∧ IntegrableOn (j ψ) D S.measure ∧
            k = -(∫ q in D, j ψ q ∂S.measure) ∧
            IntegrableOn (fun q => |j ψ q|) D S.measure ∧
            |k| ≤ (∫ q in D, |j ψ q| ∂S.measure) ∧
            (∀ g : P → ℝ, IntegrableOn g D S.measure →
              (∀ᵐ q ∂S.measure.restrict D, |j ψ q| ≤ g q) →
              |k| ≤ (∫ q in D, g q ∂S.measure)) ∧
            (k ≠ 0 → 0 < (∫ q in D, |j ψ q| ∂S.measure)) := adaptedAmbientComponentsSupplyTheReferenceShellIntegral.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheAdaptedAmbientComponentsSupplyTheReferenceShellIntegral
