import KnotHolonomy.ProofExecution20261113.OriginalOneAmbientCoefficientSuppliesEverySupportedRadialTest
import KnotHolonomy.ProofExecution20261113.OriginalTheRelativeChargeIsCarriedByTheLowPartOfThePhysicalTubeShell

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

namespace KnotHolonomy.ProofExecution20261113.OriginalAChosenPhysicalShellCarriesTheReferenceKappaWithItsFullRadialJet

universe u

private theorem cutoffAtRadius (r : ℝ) (hr : 0 < r) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x, x ≤ r / 2 → χ x = 1) ∧
      (∀ x, r ≤ x → χ x = 0) := by
  let f : ℝ → ℝ := fun x => (r - x) / (r / 2)
  have hf : ContDiff ℝ ∞ f :=
    (contDiff_const.sub contDiff_id).div_const _
  have hp := half_pos hr
  refine ⟨Real.smoothTransition ∘ f, Real.smoothTransition.contDiff.comp hf, ?_, ?_, ?_⟩
  · intro x
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · intro x hx
    apply Real.smoothTransition.one_of_one_le
    change 1 ≤ (r - x) / (r / 2)
    exact (le_div_iff₀ hp).mpr (by linarith)
  · intro x hx
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hp.le

theorem aChosenPhysicalShellCarriesTheReferenceKappaWithItsFullRadialJet :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion; let E := S.bundle; let D := S.normalReduction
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
    let A := S.reference
    ∀ B : ASDConfiguration.SmoothSU2Connection S.bundle,
    ASDClosedGraph.CurvatureRepresents S.bundle B.val.val 0 →
    ∀ (a : (q : X) → TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (F : (q : X) → S.bundle.Fiber q → S.bundle.Fiber q),
    (∀ q v σ, A.val.val σ q v = B.val.val σ q v + a q v • F q (σ q)) →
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
  ∀ K₀ : Completion.Surface disk → Model 2 → ℝ,
  (∀ t : Completion.Surface disk,
    let C := D' t
    ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      C.chart z ∈ V →
      let q := normalChartPoint G C z hz hn
      ∃ hR : q.val ∈ D.neighborhood,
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
                  ASDReference.residueAction E D ⟨q.val,hR⟩ e)) →
    ∃ FA : ASDClosedGraph.TwoForm E,
      ASDClosedGraph.CurvatureRepresents E S.reference.val.val FA ∧
      (∀ F' : ASDClosedGraph.TwoForm E,
        ASDClosedGraph.CurvatureRepresents E S.reference.val.val F' → F' = FA) ∧
      let plane := fun p : X => ∃ w : Fin 4 → TangentSpace (𝓡 4) p, LinearIndependent ℝ w ∧
        ∀ i j, i < j → ¬(i = 0 ∧ j = 1) → FA p ![w i,w j] = 0
    letI : MeasurableSpace X := borel X
    let κ := nativeSignedCurvatureDifference S A B
    let j := nativeRelativeDerivativeDensity S A B
    let T := originalGlobalNativeRelativeThreeForm S.bundle A B
    let k := ASDConfiguration.kappa S.bundle S.metricData.metric S.measure A
    (∀ q : X, 1 < H (ι q) → FA q = 0) ∧
    ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure A ∧
  IsOpen Ω ∧
  ∃ R₀ : M → ℝ,
    let R := R₀ ∘ ι
    (∀ t, ∀ y ∈ (D' t).chart.target, R₀ y = normalRadius ((D' t).chart.symm y)) ∧
    (∀ t, ∀ x ∈ (D' t).chart.source, R₀ ((D' t).chart x) = normalRadius x) ∧
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ R (ι ⁻¹' Ω) ∧
    (∀ q, ι q ∈ Ω → 0 < R q) ∧
    let V' := V ∩ Ω ∩ {y | R₀ y < ε}
    IsOpen V' ∧ sigmaSet ⊆ V' ∧ V' ⊆ V ∧ V' ⊆ Ω ∧ V' = V ∩ O ε ∧
  (∀ t : Completion.Surface disk,
    let C := D' t
    ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      C.chart z ∈ V' →
      let q := normalChartPoint G C z hz hn
      (∀ᶠ r in 𝓝 (normalRadius z), S.cutoff r = 1) ∧
      ∃ hR : q.val ∈ D.neighborhood,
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
                  ASDReference.residueAction E D ⟨q.val,hR⟩ e)) ∧
    ∃ (σ : M → ℝ) (U : Set M) (δ : ℝ),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ σ ∧
      (∀ y, 0 ≤ σ y ∧ σ y ≤ 1) ∧ tsupport σ ⊆ V' ∧
      IsOpen U ∧ sigmaSet ⊆ U ∧ closure U ⊆ V' ∧
      (∀ y ∈ closure U, σ y = 1) ∧ 0 < δ ∧
  ∃ r : ℝ, 0 < r ∧ r < δ ∧ r < ε ∧ r < s / 2 ∧
    let Shell := {q : X | ι q ∈ Ω ∧ 0 < R q ∧ R q ≤ r}
    let Low := {q : X | H (ι q) ≤ 1}
    let L := {q : X | H (ι q) ≤ 1 ∧ ι q ∈ tsupport σ ∧ R q ∈ Icc (r / 2) r}
    L ⊆ Shell ∧
    L = (Shell ∩ Low) ∩ {q | r / 2 ≤ R q} ∧
    (∀ q ∈ Shell ∩ Low, ι q ∈ U ∧ ι q ∈ V' ∧
      ι q ∈ tsupport σ ∧ (σ ∘ ι) =ᶠ[𝓝 q] fun _ => 1) ∧
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x, x ≤ r / 2 → χ x = 1) ∧ (∀ x, r ≤ x → χ x = 0) ∧
      let ψ₀ := fun x => 1 - χ x
      let ψ := fun q : X => 1 - σ (ι q) * χ (R q)
      ContDiff ℝ ∞ ψ₀ ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), ψ₀ t = 0) ∧ ψ₀ r = 1 ∧
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ ∧
      (∀ q, ψ q ∈ Icc (0 : ℝ) 1) ∧
      IsCompact L ∧ HasCompactSupport (j ψ) ∧
      tsupport (j ψ) ⊆ L ∧ tsupport (j ψ) ⊆ Shell ∩ Low ∧
      (∀ x, deriv ψ₀ x = -deriv χ x) ∧
      (∀ x, 0 ≤ x → x ≤ r / 2 → ψ₀ x = 0) ∧
      (∀ x, r ≤ x → ψ₀ x = 1) ∧
      (∀ q ∈ Shell ∩ Low,
        ψ =ᶠ[𝓝 q] ψ₀ ∘ R ∧ ψ q = ψ₀ (R q) ∧
        ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ R q ∧
        mvfderiv (𝓡 4) ψ q = mvfderiv (𝓡 4) (ψ₀ ∘ R) q ∧
        mvfderiv (𝓡 4) ψ q = deriv ψ₀ (R q) • mvfderiv (𝓡 4) R q ∧
        ∀ v : TangentSpace (𝓡 4) q,
          mvfderiv (𝓡 4) ψ q v = deriv ψ₀ (R q) * mvfderiv (𝓡 4) R q v) ∧
      (∀ q ∈ Shell ∩ Low, R q < r / 2 →
        (ψ =ᶠ[𝓝 q] fun _ => 0) ∧ mvfderiv (𝓡 4) ψ q = 0) ∧
      Integrable (j ψ) S.measure ∧ k = -(∫ q, j ψ q ∂S.measure) ∧
      (∀ q ∉ L, j ψ q = 0) ∧
      (∀ q ∉ Shell, j ψ q = 0) ∧
      (∀ᵐ q ∂S.measure, q ∉ Shell → j ψ q = 0) ∧
      (∀ q : X, 1 < H (ι q) → j ψ q = 0) ∧
      (∀ q : X, R q < r / 2 → j ψ q = 0) ∧
      (∀ q : X, j ψ q ≠ 0 →
        q ∈ L ∧ q ∈ Shell ∩ Low ∧ ι q ∈ V' ∧
        R q ∈ Icc (r / 2) r ∧ ψ =ᶠ[𝓝 q] ψ₀ ∘ R ∧
        mvfderiv (𝓡 4) ψ q = deriv ψ₀ (R q) • mvfderiv (𝓡 4) R q) ∧
      IntegrableOn (j ψ) Shell S.measure ∧
      k = -(∫ q in Shell, j ψ q ∂S.measure) ∧
      IntegrableOn (j ψ) (Shell ∩ Low) S.measure ∧
      k = -(∫ q in Shell ∩ Low, j ψ q ∂S.measure) ∧
      (∫ q in Shell, |j ψ q| ∂S.measure) = (∫ q, |j ψ q| ∂S.measure) ∧
      |k| ≤ (∫ q in Shell, |j ψ q| ∂S.measure) ∧
      (∀ q ∈ Shell ∩ Low, j ψ q = j (ψ₀ ∘ R) q) ∧
      j ψ = (Shell ∩ Low).indicator (j (ψ₀ ∘ R)) ∧
      Integrable ((Shell ∩ Low).indicator (j (ψ₀ ∘ R))) S.measure ∧
      k = -(∫ q, (Shell ∩ Low).indicator (j (ψ₀ ∘ R)) q ∂S.measure) ∧
      (∀ q : X, 1 < H (ι q) → FA q = 0 ∧ T q = 0 ∧ j ψ q = 0) ∧
      (∀ q ∈ Shell ∩ Low,
        ι q ∈ V' ∧ ι q ∈ V ∧ plane q ∧ (∀ᶠ p in 𝓝 q, plane p) ∧ κ q = 0 ∧
        0 < R q ∧ R q < ε ∧ (∀ᶠ x in 𝓝 (R q), S.cutoff x = 1) ∧
        deriv S.cutoff (R q) = 0 ∧ (S.cutoff ∘ R) =ᶠ[𝓝 q] fun _ => 1) ∧
      (∀ (t : Completion.Surface disk) (z : Model 4)
        (hz : z ∈ (D' t).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
        let q := normalChartPoint G (D' t) z hz hn
        let T₀ := normalChartVector G (D' t) z hz hn
        normalRadius z ≤ r →
        q ∈ Shell ∧ R q = normalRadius z ∧
        (1 < H ((D' t).chart z) → FA q = 0 ∧ j ψ q = 0) ∧
        (H ((D' t).chart z) ≤ 1 →
          (D' t).chart z ∈ V' ∧ (D' t).chart z ∈ V ∧ plane q ∧
          (∀ᶠ x in 𝓝 (normalRadius z), S.cutoff x = 1) ∧
          deriv S.cutoff (normalRadius z) = 0 ∧ ψ q = ψ₀ (normalRadius z) ∧
          R =ᶠ[𝓝 q] actualAdaptedRadius (D' t) ∧
          (∀ v : Model 4, mvfderiv (𝓡 4) R q (T₀ v) = fderiv ℝ normalRadius z v ∧
            fderiv ℝ normalRadius z v = radialCoefficient z v) ∧
          mvfderiv (𝓡 4) ψ q = deriv ψ₀ (normalRadius z) • mvfderiv (𝓡 4) R q ∧
          ∀ ρ : X → ℝ, ρ =ᶠ[𝓝 q] actualAdaptedRadius (D' t) →
            ρ q = normalRadius z ∧
            (∀ v : Model 4, mvfderiv (𝓡 4) ρ q (T₀ v) = fderiv ℝ normalRadius z v ∧
              fderiv ℝ normalRadius z v = radialCoefficient z v) ∧
            ψ =ᶠ[𝓝 q] ψ₀ ∘ ρ ∧
            mvfderiv (𝓡 4) ψ q = deriv ψ₀ (normalRadius z) • mvfderiv (𝓡 4) ρ q)) ∧
      ∀ R₁ : M → ℝ,
        (∀ t, ∀ z ∈ (D' t).chart.source, R₁ ((D' t).chart z) = normalRadius z) →
        let ρ := R₁ ∘ ι
        let Shell' := {q : X | ι q ∈ Ω ∧ 0 < ρ q ∧ ρ q ≤ r}
        Shell = Shell' ∧
        IntegrableOn (j ψ) Shell' S.measure ∧
        (∀ᵐ q ∂S.measure, q ∉ Shell' → j ψ q = 0) ∧
        k = -(∫ q in Shell', j ψ q ∂S.measure) ∧
        (∀ q ∈ Shell' ∩ Low, ψ =ᶠ[𝓝 q] ψ₀ ∘ ρ ∧
          mvfderiv (𝓡 4) ψ q = deriv ψ₀ (ρ q) • mvfderiv (𝓡 4) ρ q) ∧
        ∀ t, ∀ z ∈ (D' t).chart.source, normalRadius z ≤ r →
          ∀ q : X, ι q = (D' t).chart z →
          q ∈ Shell' ∧ ρ q = normalRadius z ∧
          (H (ι q) ≤ 1 →
            ι q ∈ V' ∧ ψ q = ψ₀ (normalRadius z) ∧
            mvfderiv (𝓡 4) ψ q = deriv ψ₀ (normalRadius z) • mvfderiv (𝓡 4) ρ q) ∧
          (1 < H (ι q) → j ψ q = 0) ∧
          ∀ c : ℝ,
            (H (ι q) ≤ 1 →
              mvfderiv (𝓡 4) ψ q = deriv ψ₀ (normalRadius z) • mvfderiv (𝓡 4) ρ q →
              j ψ q = c) →
            (1 < H (ι q) → c = 0) →
            j ψ q = c := by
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
  let _ := G.ambientT2
  intro hG φ φ' hφ hd hc hbox hlo hhi M X ι sigmaSet D' H hB A B hFB a F hsec
    W s P O L₀ Ω hs hW hid hL hsrc hread hend V hv hzV hvΩ ε hε hcut K₀ hdata
  obtain ⟨FA, hFA, huniq, habove, hi, hΩ, R₀, hrad, hdirect, hdiff, hpos,
      hu, hzu, huv, huΩ, heq, hcoeff, _, hband, hplane, hnear, hchart, _,
      hlocal, hvanish, σ, U, δ, hσ, hb, hsub, ho, hsu, hcl, hone, hδ, hall⟩ :=
    oneAmbientCoefficientSuppliesEverySupportedRadialTest
      S hG φ φ' hφ hd hc hbox hlo hhi hB B hFB a F hsec W s O hs hsrc
      (fun t z hz => (hread t z hz).2) V hv hzV hvΩ ε hε hcut K₀ hdata
  refine ⟨FA, hFA, huniq, ?_⟩
  intro plane
  let _ : MeasurableSpace X := borel X
  intro κ j T k
  refine ⟨habove, hi, hΩ, R₀, ?_⟩
  intro R
  refine ⟨hrad, hdirect, hdiff, hpos, ?_⟩
  intro V'
  refine ⟨hu, hzu, huv, huΩ, heq, hcoeff, σ, U, δ, hσ, hb, hsub, ho, hsu,
    hcl, hone, hδ, ?_⟩
  obtain ⟨r, hr, hrδ, hrε, hrs, hLS, hLiff, hlow, htests⟩ :=
    theRelativeChargeIsCarriedByTheLowPartOfThePhysicalTubeShell
      S B D' W s P O L₀ hs hW hid hL hsrc hread hend R₀ V' U σ δ ε
      hΩ hrad hdiff hpos huΩ hsub ho hsu hcl hone hδ hε (by
        intro r hr hrδ χ hχ hl hh ψ L
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hij, hk,
          _, _, hz, _⟩ := hall r hr hrδ χ hχ hl hh
        exact ⟨hij, hk, hz⟩)
  refine ⟨r, hr, hrδ, hrε, hrs, ?_⟩
  intro Shell Low L
  obtain ⟨χ, hχ, hbχ, hl, hh⟩ := cutoffAtRadius r hr
  have hl' : ∀ x, 0 ≤ x → x ≤ r / 2 → χ x = 1 := fun x _ => hl x
  obtain ⟨hψ, hboxψ, _, hcompact, _, _, _, _, _, _, _, _, _, _, _, hjc, _,
      _, _, _, hsupport, _⟩ := hall r hr hrδ χ hχ hl' hh
  obtain ⟨hg, hdg, hglo, hghi, hjet, hsmall, hint, hk, hz, hoff, hae, hhigh,
      hinner, hactive, hinS, hkS, hinLow, hkLow, habs, hbound, hradial,
      hind, hiind, hkind, _, htransfer⟩ := htests χ hχ hl' hh
  refine ⟨hLS, hLiff, hlow, χ, hχ, hbχ, hl, hh, ?_⟩
  intro ψ₀ ψ
  have hgerm : ∀ᶠ t in 𝓝 (0 : ℝ), ψ₀ t = 0 := by
    filter_upwards [Iio_mem_nhds (half_pos hr)] with t ht
    change t < r / 2 at ht
    change 1 - χ t = 0
    rw [hl t ht.le, sub_self]
  have hsupp : tsupport (j ψ) ⊆ Shell ∩ Low := by
    intro q hq
    have hm : q ∈ L := hsupport hq
    exact ⟨hLS hm, hm.1⟩
  refine ⟨hg, hgerm, hghi r le_rfl, hψ, hboxψ hbχ, hcompact, hjc, hsupport,
    hsupp, hdg, hglo, hghi, hjet, hsmall, hint, hk, hz, hoff, hae, hhigh,
    hinner, hactive, hinS, hkS, hinLow, hkLow, habs, hbound, hradial, hind,
    hiind, hkind, ?_, ?_, ?_, htransfer⟩
  · intro q hq
    exact ⟨habove q hq, hvanish q (habove q hq), hhigh q hq⟩
  · intro q hq
    have hy := (hlow q hq).2.1
    obtain ⟨hp, he, hg₁, _, hd₁, hc₁⟩ := hband q hy
    exact ⟨hy, huv hy, hplane q hy, hnear q hy, hlocal q hy, hp, he, hg₁, hd₁, hc₁⟩
  · intro t z hz hn q T₀ hzr
    have hqΩ : ι q ∈ Ω := mem_iUnion.mpr ⟨t, (D' t).chart.map_source hz⟩
    have he : R q = normalRadius z := hdirect t z hz
    have hS : q ∈ Shell := ⟨hqΩ, hpos q hqΩ, he.le.trans hzr⟩
    refine ⟨hS, he, fun h => ⟨habove q h, hhigh q h⟩, ?_⟩
    intro ht
    have hq : q ∈ Shell ∩ Low := ⟨hS, ht⟩
    have hy : ι q ∈ V' := (hlow q hq).2.1
    obtain ⟨hyV, hπ, _, _, _, germ, hunit, hflat, hvec, hchange⟩ :=
      hchart t z hz hn hy
    obtain ⟨hge, hval, _, _, hder, _⟩ := hjet q hq
    have hdψ : mvfderiv (𝓡 4) ψ q =
        deriv ψ₀ (normalRadius z) • mvfderiv (𝓡 4) R q := by
      rw [← he]
      exact hder
    refine ⟨hy, hyV, hπ, hunit, hflat, hval.trans (congrArg ψ₀ he), germ, hvec, hdψ, ?_⟩
    intro ρ hρ
    obtain ⟨heqρ, hvalρ, hjρ, hvecρ, _⟩ := hchange ρ hρ
    refine ⟨hvalρ, hvecρ, ?_, ?_⟩
    · filter_upwards [hge, heqρ] with p hp hp'
      exact hp.trans (congrArg ψ₀ hp')
    · rw [hdψ, hjρ]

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
    let A := S.reference
    ∀ B : ASDConfiguration.SmoothSU2Connection S.bundle,
    ASDClosedGraph.CurvatureRepresents S.bundle B.val.val 0 →
    ∀ (a : (q : X) → TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (F : (q : X) → S.bundle.Fiber q → S.bundle.Fiber q),
    (∀ q v σ, A.val.val σ q v = B.val.val σ q v + a q v • F q (σ q)) →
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
  ∀ K₀ : Completion.Surface disk → Model 2 → ℝ,
  (∀ t : Completion.Surface disk,
    let C := D' t
    ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      C.chart z ∈ V →
      let q := normalChartPoint G C z hz hn
      ∃ hR : q.val ∈ D.neighborhood,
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
                  ASDReference.residueAction E D ⟨q.val,hR⟩ e)) →
    ∃ FA : ASDClosedGraph.TwoForm E,
      ASDClosedGraph.CurvatureRepresents E S.reference.val.val FA ∧
      (∀ F' : ASDClosedGraph.TwoForm E,
        ASDClosedGraph.CurvatureRepresents E S.reference.val.val F' → F' = FA) ∧
      let plane := fun p : X => ∃ w : Fin 4 → TangentSpace (𝓡 4) p, LinearIndependent ℝ w ∧
        ∀ i j, i < j → ¬(i = 0 ∧ j = 1) → FA p ![w i,w j] = 0
    letI : MeasurableSpace X := borel X
    let κ := nativeSignedCurvatureDifference S A B
    let j := nativeRelativeDerivativeDensity S A B
    let T := originalGlobalNativeRelativeThreeForm S.bundle A B
    let k := ASDConfiguration.kappa S.bundle S.metricData.metric S.measure A
    (∀ q : X, 1 < H (ι q) → FA q = 0) ∧
    ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure A ∧
  IsOpen Ω ∧
  ∃ R₀ : M → ℝ,
    let R := R₀ ∘ ι
    (∀ t, ∀ y ∈ (D' t).chart.target, R₀ y = normalRadius ((D' t).chart.symm y)) ∧
    (∀ t, ∀ x ∈ (D' t).chart.source, R₀ ((D' t).chart x) = normalRadius x) ∧
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ R (ι ⁻¹' Ω) ∧
    (∀ q, ι q ∈ Ω → 0 < R q) ∧
    let V' := V ∩ Ω ∩ {y | R₀ y < ε}
    IsOpen V' ∧ sigmaSet ⊆ V' ∧ V' ⊆ V ∧ V' ⊆ Ω ∧ V' = V ∩ O ε ∧
  (∀ t : Completion.Surface disk,
    let C := D' t
    ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      C.chart z ∈ V' →
      let q := normalChartPoint G C z hz hn
      (∀ᶠ r in 𝓝 (normalRadius z), S.cutoff r = 1) ∧
      ∃ hR : q.val ∈ D.neighborhood,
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
                  ASDReference.residueAction E D ⟨q.val,hR⟩ e)) ∧
    ∃ (σ : M → ℝ) (U : Set M) (δ : ℝ),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ σ ∧
      (∀ y, 0 ≤ σ y ∧ σ y ≤ 1) ∧ tsupport σ ⊆ V' ∧
      IsOpen U ∧ sigmaSet ⊆ U ∧ closure U ⊆ V' ∧
      (∀ y ∈ closure U, σ y = 1) ∧ 0 < δ ∧
  ∃ r : ℝ, 0 < r ∧ r < δ ∧ r < ε ∧ r < s / 2 ∧
    let Shell := {q : X | ι q ∈ Ω ∧ 0 < R q ∧ R q ≤ r}
    let Low := {q : X | H (ι q) ≤ 1}
    let L := {q : X | H (ι q) ≤ 1 ∧ ι q ∈ tsupport σ ∧ R q ∈ Icc (r / 2) r}
    L ⊆ Shell ∧
    L = (Shell ∩ Low) ∩ {q | r / 2 ≤ R q} ∧
    (∀ q ∈ Shell ∩ Low, ι q ∈ U ∧ ι q ∈ V' ∧
      ι q ∈ tsupport σ ∧ (σ ∘ ι) =ᶠ[𝓝 q] fun _ => 1) ∧
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x, x ≤ r / 2 → χ x = 1) ∧ (∀ x, r ≤ x → χ x = 0) ∧
      let ψ₀ := fun x => 1 - χ x
      let ψ := fun q : X => 1 - σ (ι q) * χ (R q)
      ContDiff ℝ ∞ ψ₀ ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), ψ₀ t = 0) ∧ ψ₀ r = 1 ∧
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ ∧
      (∀ q, ψ q ∈ Icc (0 : ℝ) 1) ∧
      IsCompact L ∧ HasCompactSupport (j ψ) ∧
      tsupport (j ψ) ⊆ L ∧ tsupport (j ψ) ⊆ Shell ∩ Low ∧
      (∀ x, deriv ψ₀ x = -deriv χ x) ∧
      (∀ x, 0 ≤ x → x ≤ r / 2 → ψ₀ x = 0) ∧
      (∀ x, r ≤ x → ψ₀ x = 1) ∧
      (∀ q ∈ Shell ∩ Low,
        ψ =ᶠ[𝓝 q] ψ₀ ∘ R ∧ ψ q = ψ₀ (R q) ∧
        ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ R q ∧
        mvfderiv (𝓡 4) ψ q = mvfderiv (𝓡 4) (ψ₀ ∘ R) q ∧
        mvfderiv (𝓡 4) ψ q = deriv ψ₀ (R q) • mvfderiv (𝓡 4) R q ∧
        ∀ v : TangentSpace (𝓡 4) q,
          mvfderiv (𝓡 4) ψ q v = deriv ψ₀ (R q) * mvfderiv (𝓡 4) R q v) ∧
      (∀ q ∈ Shell ∩ Low, R q < r / 2 →
        (ψ =ᶠ[𝓝 q] fun _ => 0) ∧ mvfderiv (𝓡 4) ψ q = 0) ∧
      Integrable (j ψ) S.measure ∧ k = -(∫ q, j ψ q ∂S.measure) ∧
      (∀ q ∉ L, j ψ q = 0) ∧
      (∀ q ∉ Shell, j ψ q = 0) ∧
      (∀ᵐ q ∂S.measure, q ∉ Shell → j ψ q = 0) ∧
      (∀ q : X, 1 < H (ι q) → j ψ q = 0) ∧
      (∀ q : X, R q < r / 2 → j ψ q = 0) ∧
      (∀ q : X, j ψ q ≠ 0 →
        q ∈ L ∧ q ∈ Shell ∩ Low ∧ ι q ∈ V' ∧
        R q ∈ Icc (r / 2) r ∧ ψ =ᶠ[𝓝 q] ψ₀ ∘ R ∧
        mvfderiv (𝓡 4) ψ q = deriv ψ₀ (R q) • mvfderiv (𝓡 4) R q) ∧
      IntegrableOn (j ψ) Shell S.measure ∧
      k = -(∫ q in Shell, j ψ q ∂S.measure) ∧
      IntegrableOn (j ψ) (Shell ∩ Low) S.measure ∧
      k = -(∫ q in Shell ∩ Low, j ψ q ∂S.measure) ∧
      (∫ q in Shell, |j ψ q| ∂S.measure) = (∫ q, |j ψ q| ∂S.measure) ∧
      |k| ≤ (∫ q in Shell, |j ψ q| ∂S.measure) ∧
      (∀ q ∈ Shell ∩ Low, j ψ q = j (ψ₀ ∘ R) q) ∧
      j ψ = (Shell ∩ Low).indicator (j (ψ₀ ∘ R)) ∧
      Integrable ((Shell ∩ Low).indicator (j (ψ₀ ∘ R))) S.measure ∧
      k = -(∫ q, (Shell ∩ Low).indicator (j (ψ₀ ∘ R)) q ∂S.measure) ∧
      (∀ q : X, 1 < H (ι q) → FA q = 0 ∧ T q = 0 ∧ j ψ q = 0) ∧
      (∀ q ∈ Shell ∩ Low,
        ι q ∈ V' ∧ ι q ∈ V ∧ plane q ∧ (∀ᶠ p in 𝓝 q, plane p) ∧ κ q = 0 ∧
        0 < R q ∧ R q < ε ∧ (∀ᶠ x in 𝓝 (R q), S.cutoff x = 1) ∧
        deriv S.cutoff (R q) = 0 ∧ (S.cutoff ∘ R) =ᶠ[𝓝 q] fun _ => 1) ∧
      (∀ (t : Completion.Surface disk) (z : Model 4)
        (hz : z ∈ (D' t).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
        let q := normalChartPoint G (D' t) z hz hn
        let T₀ := normalChartVector G (D' t) z hz hn
        normalRadius z ≤ r →
        q ∈ Shell ∧ R q = normalRadius z ∧
        (1 < H ((D' t).chart z) → FA q = 0 ∧ j ψ q = 0) ∧
        (H ((D' t).chart z) ≤ 1 →
          (D' t).chart z ∈ V' ∧ (D' t).chart z ∈ V ∧ plane q ∧
          (∀ᶠ x in 𝓝 (normalRadius z), S.cutoff x = 1) ∧
          deriv S.cutoff (normalRadius z) = 0 ∧ ψ q = ψ₀ (normalRadius z) ∧
          R =ᶠ[𝓝 q] actualAdaptedRadius (D' t) ∧
          (∀ v : Model 4, mvfderiv (𝓡 4) R q (T₀ v) = fderiv ℝ normalRadius z v ∧
            fderiv ℝ normalRadius z v = radialCoefficient z v) ∧
          mvfderiv (𝓡 4) ψ q = deriv ψ₀ (normalRadius z) • mvfderiv (𝓡 4) R q ∧
          ∀ ρ : X → ℝ, ρ =ᶠ[𝓝 q] actualAdaptedRadius (D' t) →
            ρ q = normalRadius z ∧
            (∀ v : Model 4, mvfderiv (𝓡 4) ρ q (T₀ v) = fderiv ℝ normalRadius z v ∧
              fderiv ℝ normalRadius z v = radialCoefficient z v) ∧
            ψ =ᶠ[𝓝 q] ψ₀ ∘ ρ ∧
            mvfderiv (𝓡 4) ψ q = deriv ψ₀ (normalRadius z) • mvfderiv (𝓡 4) ρ q)) ∧
      ∀ R₁ : M → ℝ,
        (∀ t, ∀ z ∈ (D' t).chart.source, R₁ ((D' t).chart z) = normalRadius z) →
        let ρ := R₁ ∘ ι
        let Shell' := {q : X | ι q ∈ Ω ∧ 0 < ρ q ∧ ρ q ≤ r}
        Shell = Shell' ∧
        IntegrableOn (j ψ) Shell' S.measure ∧
        (∀ᵐ q ∂S.measure, q ∉ Shell' → j ψ q = 0) ∧
        k = -(∫ q in Shell', j ψ q ∂S.measure) ∧
        (∀ q ∈ Shell' ∩ Low, ψ =ᶠ[𝓝 q] ψ₀ ∘ ρ ∧
          mvfderiv (𝓡 4) ψ q = deriv ψ₀ (ρ q) • mvfderiv (𝓡 4) ρ q) ∧
        ∀ t, ∀ z ∈ (D' t).chart.source, normalRadius z ≤ r →
          ∀ q : X, ι q = (D' t).chart z →
          q ∈ Shell' ∧ ρ q = normalRadius z ∧
          (H (ι q) ≤ 1 →
            ι q ∈ V' ∧ ψ q = ψ₀ (normalRadius z) ∧
            mvfderiv (𝓡 4) ψ q = deriv ψ₀ (normalRadius z) • mvfderiv (𝓡 4) ρ q) ∧
          (1 < H (ι q) → j ψ q = 0) ∧
          ∀ c : ℝ,
            (H (ι q) ≤ 1 →
              mvfderiv (𝓡 4) ψ q = deriv ψ₀ (normalRadius z) • mvfderiv (𝓡 4) ρ q →
              j ψ q = c) →
            (1 < H (ι q) → c = 0) →
            j ψ q = c := aChosenPhysicalShellCarriesTheReferenceKappaWithItsFullRadialJet.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAChosenPhysicalShellCarriesTheReferenceKappaWithItsFullRadialJet
