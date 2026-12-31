import KnotHolonomy.ProofExecution20261113.OriginalTheAdaptedAmbientComponentsSupplyTheReferenceShellIntegral
import KnotHolonomy.ProofExecution20261113.OriginalTheSameTubeRadiusReadsEveryPhysicalNormalVector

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
open OriginalTheAdaptedAmbientComponentsSupplyTheReferenceShellIntegral
open OriginalTheSameTubeRadiusReadsEveryPhysicalNormalVector

namespace KnotHolonomy.ProofExecution20261113.OriginalOneAmbientCoefficientSuppliesEverySupportedRadialTest

universe u

open private normalDerivative from
  KnotHolonomy.ProofExecution20261113.OriginalTheSameTubeRadiusReadsEveryPhysicalNormalVector
open private coordinateTests from
  KnotHolonomy.ProofExecution20261113.OriginalSplitNormalChangesRestrictToSmoothFourCoordinateChanges

theorem oneAmbientCoefficientSuppliesEverySupportedRadialTest :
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
  ∀ (W : Completion.Surface disk → Set (Model 2)) (s : ℝ) (O : ℝ → Set M),
  let Ω := ⋃ t, (D' t).chart.target
  0 < s →
  (∀ t, (D' t).chart.source =
    {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
  (∀ t, ∀ w ∈ (D' t).chart.source,
    ∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a)) →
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
    (∀ y ∈ V', (S.cutoff ∘ R₀) =ᶠ[𝓝 y] fun _ => 1) ∧
    (∀ q : X, ι q ∈ V' →
      0 < R q ∧ R q < ε ∧ (∀ᶠ r in 𝓝 (R q), S.cutoff r = 1) ∧
      S.cutoff (R q) = 1 ∧ deriv S.cutoff (R q) = 0 ∧
      (S.cutoff ∘ R) =ᶠ[𝓝 q] fun _ => 1) ∧
    (∀ q : X, ι q ∈ V' → plane q) ∧
    (∀ q : X, ι q ∈ V' → ∀ᶠ p in 𝓝 q, plane p) ∧
    (∀ (t : Completion.Surface disk) (z : Model 4)
        (hz : z ∈ (D' t).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      let q := normalChartPoint G (D' t) z hz hn
      let T := normalChartVector G (D' t) z hz hn
      (D' t).chart z ∈ V' →
      ι q ∈ V ∧ plane q ∧ 0 < normalRadius z ∧ normalRadius z < ε ∧
      R q = normalRadius z ∧ R =ᶠ[𝓝 q] actualAdaptedRadius (D' t) ∧
      (∀ᶠ x in 𝓝 (normalRadius z), S.cutoff x = 1) ∧
      deriv S.cutoff (normalRadius z) = 0 ∧
      (∀ v : Model 4, mvfderiv (𝓡 4) R q (T v) = fderiv ℝ normalRadius z v ∧
        fderiv ℝ normalRadius z v = radialCoefficient z v) ∧
      ∀ ρ : X → ℝ, ρ =ᶠ[𝓝 q] actualAdaptedRadius (D' t) →
        R =ᶠ[𝓝 q] ρ ∧ ρ q = normalRadius z ∧
        mvfderiv (𝓡 4) R q = mvfderiv (𝓡 4) ρ q ∧
        (∀ v : Model 4, mvfderiv (𝓡 4) ρ q (T v) = fderiv ℝ normalRadius z v ∧
          fderiv ℝ normalRadius z v = radialCoefficient z v) ∧
        (∀ g : ℝ → ℝ, ContDiff ℝ ∞ g →
          (∀ v : Model 4, mvfderiv (𝓡 4) (g ∘ ρ) q (T v) =
            deriv g (normalRadius z) * radialCoefficient z v) ∧
          (mvfderiv (𝓡 4) (g ∘ ρ) q = 0 ↔ deriv g (normalRadius z) = 0))) ∧
    HasCompactSupport κ ∧
    (∀ p, ι p ∈ V' → κ p = 0) ∧
    (∀ p, FA p = 0 → T p = 0) ∧
    ∃ (σ : M → ℝ) (U : Set M) (δ : ℝ),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ σ ∧
      (∀ y, 0 ≤ σ y ∧ σ y ≤ 1) ∧ tsupport σ ⊆ V' ∧
      IsOpen U ∧ sigmaSet ⊆ U ∧ closure U ⊆ V' ∧
      (∀ y ∈ closure U, σ y = 1) ∧ 0 < δ ∧
      ∀ r : ℝ, 0 < r → r < δ →
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
        (∀ x, 0 ≤ x → x ≤ r / 2 → χ x = 1) →
        (∀ x, r ≤ x → χ x = 0) →
        let t := fun q : X => H (ι q)
        let ψ := fun q : X => 1 - σ (ι q) * χ (R q)
        let τ := fun q : X => 1 - φ (t q)
        let L := {q : X | t q ≤ 1 ∧ ι q ∈ tsupport σ ∧ R q ∈ Icc (r / 2) r}
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ ∧
        ((∀ x, 0 ≤ χ x ∧ χ x ≤ 1) → ∀ q, ψ q ∈ Icc (0 : ℝ) 1) ∧
        (∃ W : Set M, IsOpen W ∧ sigmaSet ⊆ W ∧ W ⊆ U ∧
          ∀ q : X, ι q ∈ W → ψ q = 0 ∧ mvfderiv (𝓡 4) ψ q = 0) ∧
        IsCompact L ∧ ι '' L ⊆ U ∧ ι '' L ⊆ V' ∧
        (∀ q ∈ L, ψ q = 1 - χ (R q) ∧
          mvfderiv (𝓡 4) ψ q = (-deriv χ (R q)) • mvfderiv (𝓡 4) R q) ∧
        (∀ q ∈ L, ι q ∈ V' ∧ ι q ∈ V ∧ plane q ∧ κ q = 0 ∧
          0 < R q ∧ R q < ε ∧ S.cutoff (R q) = 1 ∧ deriv S.cutoff (R q) = 0 ∧
          (S.cutoff ∘ R) =ᶠ[𝓝 q] fun _ => 1) ∧
        (∀ q ∈ L, ι q ∉ O (r / 2) ∧ (∀ b : ℝ, r < b → ι q ∈ O b)) ∧
        (∀ q ∈ L, deriv χ (R q) = 0 → j ψ q = 0) ∧
        (∀ q : X, j ψ q ≠ 0 →
          q ∈ L ∧ ι q ∈ V' ∧ plane q ∧ κ q = 0 ∧
          S.cutoff (R q) = 1 ∧ deriv S.cutoff (R q) = 0 ∧
          deriv χ (R q) ≠ 0 ∧ mvfderiv (𝓡 4) R q ≠ 0 ∧
          mvfderiv (𝓡 4) ψ q ≠ 0 ∧ T q ≠ 0) ∧
        (k ≠ 0 → ∃ q ∈ L, ι q ∈ V' ∧ plane q ∧ κ q = 0 ∧
          deriv χ (R q) ≠ 0 ∧ mvfderiv (𝓡 4) R q ≠ 0 ∧
          mvfderiv (𝓡 4) ψ q ≠ 0 ∧ T q ≠ 0 ∧ j ψ q ≠ 0) ∧
        IntegrableOn (fun q => |j ψ q|) L S.measure ∧
        |k| ≤ (∫ q in L, |j ψ q| ∂S.measure) ∧
          HasCompactSupport κ ∧ HasCompactSupport (j ψ) ∧
          j (ψ * τ) = j ψ ∧ Integrable (j ψ) S.measure ∧
          k = -(∫ p, j ψ p ∂S.measure) ∧
          (∀ p, mvfderiv (𝓡 4) ψ p = 0 ∨ T p = 0 → j ψ p = 0) ∧
          tsupport (j ψ) ⊆ L ∧
          (∀ q ∉ L, j ψ q = 0) ∧ IntegrableOn (j ψ) L S.measure ∧
          k = -(∫ q in L, j ψ q ∂S.measure) := by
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
  intro hG φ φ' hφ hd hc hbox hlo hhi M X ι sigmaSet D' H hB A B hFB a F hsec
    W s O Ω hs hsrc htest V hv hzV hvΩ ε hε hcut K₀ hdata
  have hsurf : sigmaSet ⊆ Ω := hzV.trans hvΩ
  obtain ⟨FA, hFA, huniq, _, _, habove, _, _, _, _, _, _, _, _, _, _, _,
      hΩ, R₀, _, _, hread, _, hdirect, _, hdiff, hpos, _, hregion⟩ :=
    adaptedAmbientComponentsSupplyTheReferenceShellIntegral
      S hG φ φ' hφ hd hc hbox hlo hhi hB B hFB a F hsec W s O hs hsurf hsrc htest
  obtain ⟨hu, hzu, huv, huΩ, heq, _, _, hplateau, hband,
      hplane, hnear, _, _, _, hdirections, _, hi, hcompact, hlocal, hvanish,
      _, σ, U, δ, hσ, hb, hsub, ho, hsu, hcl, hone, hδ, hall⟩ :=
    hregion V hv hzV hvΩ ε hε hcut (by
      intro t C z hz hn hvz q
      obtain ⟨hr, hK⟩ := hdata t z hz hn hvz
      exact ⟨hr, K₀ t (baseCoordinates z), hK⟩)
  refine ⟨FA, hFA, huniq, ?_⟩
  intro plane
  let _ : MeasurableSpace X := borel X
  intro κ j T k
  refine ⟨fun q h => (habove q h).1, hi, hΩ, R₀, ?_⟩
  intro R
  refine ⟨hread, hdirect, hdiff, hpos, ?_⟩
  intro V'
  refine ⟨hu, hzu, huv, huΩ, heq, ?_, hplateau, hband, hplane, hnear,
    ?_, hcompact, hlocal, hvanish, σ, U, δ, hσ, hb, hsub, ho, hsu, hcl, hone, hδ, ?_⟩
  · intro t C z hz hn hvz q
    have hzε : normalRadius z < ε := by
      rw [← hdirect t z hz]
      exact hvz.2
    exact ⟨(hdirections t z hz hn (huv hvz) hzε).2.2.2.1,
      hdata t z hz hn (huv hvz)⟩
  · intro t z hz hn q T₀ hvz
    have hq : ι q ∈ V' := hvz
    have he : R q = normalRadius z := hdirect t z hz
    obtain ⟨hp, hr, hc₁, _, hc₂, _⟩ := hband q hq
    change 0 < R q at hp
    change R q < ε at hr
    change (∀ᶠ x in 𝓝 (R q), S.cutoff x = 1) at hc₁
    change deriv S.cutoff (R q) = 0 at hc₂
    rw [he] at hp hr hc₁ hc₂
    have hg : R =ᶠ[𝓝 q] actualAdaptedRadius (D' t) := by
      have htarget : ι q ∈ (D' t).chart.target := (D' t).chart.map_source hz
      have hiota : Continuous ι := continuous_subtype_val
      filter_upwards [((D' t).chart.open_target.preimage hiota).mem_nhds
        (show q ∈ ι ⁻¹' (D' t).chart.target from htarget)] with p hp'
      exact (hread t (ι p) hp').trans (coordinateTests ((D' t).chart.symm (ι p))).2.symm
    have hradius := (hdirections t z hz hn (huv hvz) hr).2.2.2.2.1
    have jets (v : Model 4) :
        mvfderiv (𝓡 4) R q (T₀ v) = fderiv ℝ normalRadius z v ∧
        fderiv ℝ normalRadius z v = radialCoefficient z v := by
      have hf := normalDerivative z hp v
      exact ⟨(hradius v).trans hf.symm, hf⟩
    have congrJet (f g : X → ℝ) (h : f =ᶠ[𝓝 q] g) :
        mvfderiv (𝓡 4) f q = mvfderiv (𝓡 4) g q := by
      unfold mvfderiv
      rw [h.eq_of_nhds, h.mfderiv_eq]
      rfl
    refine ⟨huv hq, hplane q hq, hp, hr, he, hg, hc₁, hc₂, jets, ?_⟩
    intro ρ hρ
    have hrho := hg.trans hρ.symm
    have hj := congrJet R ρ hrho
    refine ⟨hrho, hrho.eq_of_nhds.symm.trans he, hj, ?_, ?_⟩
    · intro v
      rw [← hj]
      exact jets v
    · intro g hgs
      have hcomp : g ∘ R =ᶠ[𝓝 q] g ∘ ρ := by
        filter_upwards [hrho] with p h
        exact congrArg g h
      obtain ⟨hv₁, _, _, hz₁⟩ :=
        (hdirections t z hz hn (huv hvz) hr).2.2.2.2.2 g hgs
      rw [← congrJet _ _ hcomp]
      exact ⟨hv₁, hz₁⟩
  · intro r hr hrd χ hχ hl hh t ψ τ L
    obtain ⟨hψ, hbψ, hWψ, _, _, hL, hLU, hLV, hfull, _, _, _, _, _, _,
        hshell, hzones, hder, hnonzero, hwitness, haL, hbL, _, _, _, _, hkc,
        hjc, _, hmul, hij, hk, hjzero, hsup, hlz, hli, hlk, _⟩ :=
      hall r hr hrd χ hχ hl hh
    exact ⟨hψ, hbψ, hWψ, hL, hLU, hLV, hfull, hshell, hzones, hder, hnonzero,
      hwitness, haL, hbL, hkc, hjc, hmul, hij, hk, hjzero, hsup, hlz, hli, hlk⟩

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
  ∀ (W : Completion.Surface disk → Set (Model 2)) (s : ℝ) (O : ℝ → Set M),
  let Ω := ⋃ t, (D' t).chart.target
  0 < s →
  (∀ t, (D' t).chart.source =
    {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
  (∀ t, ∀ w ∈ (D' t).chart.source,
    ∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a)) →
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
    (∀ y ∈ V', (S.cutoff ∘ R₀) =ᶠ[𝓝 y] fun _ => 1) ∧
    (∀ q : X, ι q ∈ V' →
      0 < R q ∧ R q < ε ∧ (∀ᶠ r in 𝓝 (R q), S.cutoff r = 1) ∧
      S.cutoff (R q) = 1 ∧ deriv S.cutoff (R q) = 0 ∧
      (S.cutoff ∘ R) =ᶠ[𝓝 q] fun _ => 1) ∧
    (∀ q : X, ι q ∈ V' → plane q) ∧
    (∀ q : X, ι q ∈ V' → ∀ᶠ p in 𝓝 q, plane p) ∧
    (∀ (t : Completion.Surface disk) (z : Model 4)
        (hz : z ∈ (D' t).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      let q := normalChartPoint G (D' t) z hz hn
      let T := normalChartVector G (D' t) z hz hn
      (D' t).chart z ∈ V' →
      ι q ∈ V ∧ plane q ∧ 0 < normalRadius z ∧ normalRadius z < ε ∧
      R q = normalRadius z ∧ R =ᶠ[𝓝 q] actualAdaptedRadius (D' t) ∧
      (∀ᶠ x in 𝓝 (normalRadius z), S.cutoff x = 1) ∧
      deriv S.cutoff (normalRadius z) = 0 ∧
      (∀ v : Model 4, mvfderiv (𝓡 4) R q (T v) = fderiv ℝ normalRadius z v ∧
        fderiv ℝ normalRadius z v = radialCoefficient z v) ∧
      ∀ ρ : X → ℝ, ρ =ᶠ[𝓝 q] actualAdaptedRadius (D' t) →
        R =ᶠ[𝓝 q] ρ ∧ ρ q = normalRadius z ∧
        mvfderiv (𝓡 4) R q = mvfderiv (𝓡 4) ρ q ∧
        (∀ v : Model 4, mvfderiv (𝓡 4) ρ q (T v) = fderiv ℝ normalRadius z v ∧
          fderiv ℝ normalRadius z v = radialCoefficient z v) ∧
        (∀ g : ℝ → ℝ, ContDiff ℝ ∞ g →
          (∀ v : Model 4, mvfderiv (𝓡 4) (g ∘ ρ) q (T v) =
            deriv g (normalRadius z) * radialCoefficient z v) ∧
          (mvfderiv (𝓡 4) (g ∘ ρ) q = 0 ↔ deriv g (normalRadius z) = 0))) ∧
    HasCompactSupport κ ∧
    (∀ p, ι p ∈ V' → κ p = 0) ∧
    (∀ p, FA p = 0 → T p = 0) ∧
    ∃ (σ : M → ℝ) (U : Set M) (δ : ℝ),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ σ ∧
      (∀ y, 0 ≤ σ y ∧ σ y ≤ 1) ∧ tsupport σ ⊆ V' ∧
      IsOpen U ∧ sigmaSet ⊆ U ∧ closure U ⊆ V' ∧
      (∀ y ∈ closure U, σ y = 1) ∧ 0 < δ ∧
      ∀ r : ℝ, 0 < r → r < δ →
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
        (∀ x, 0 ≤ x → x ≤ r / 2 → χ x = 1) →
        (∀ x, r ≤ x → χ x = 0) →
        let t := fun q : X => H (ι q)
        let ψ := fun q : X => 1 - σ (ι q) * χ (R q)
        let τ := fun q : X => 1 - φ (t q)
        let L := {q : X | t q ≤ 1 ∧ ι q ∈ tsupport σ ∧ R q ∈ Icc (r / 2) r}
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ ∧
        ((∀ x, 0 ≤ χ x ∧ χ x ≤ 1) → ∀ q, ψ q ∈ Icc (0 : ℝ) 1) ∧
        (∃ W : Set M, IsOpen W ∧ sigmaSet ⊆ W ∧ W ⊆ U ∧
          ∀ q : X, ι q ∈ W → ψ q = 0 ∧ mvfderiv (𝓡 4) ψ q = 0) ∧
        IsCompact L ∧ ι '' L ⊆ U ∧ ι '' L ⊆ V' ∧
        (∀ q ∈ L, ψ q = 1 - χ (R q) ∧
          mvfderiv (𝓡 4) ψ q = (-deriv χ (R q)) • mvfderiv (𝓡 4) R q) ∧
        (∀ q ∈ L, ι q ∈ V' ∧ ι q ∈ V ∧ plane q ∧ κ q = 0 ∧
          0 < R q ∧ R q < ε ∧ S.cutoff (R q) = 1 ∧ deriv S.cutoff (R q) = 0 ∧
          (S.cutoff ∘ R) =ᶠ[𝓝 q] fun _ => 1) ∧
        (∀ q ∈ L, ι q ∉ O (r / 2) ∧ (∀ b : ℝ, r < b → ι q ∈ O b)) ∧
        (∀ q ∈ L, deriv χ (R q) = 0 → j ψ q = 0) ∧
        (∀ q : X, j ψ q ≠ 0 →
          q ∈ L ∧ ι q ∈ V' ∧ plane q ∧ κ q = 0 ∧
          S.cutoff (R q) = 1 ∧ deriv S.cutoff (R q) = 0 ∧
          deriv χ (R q) ≠ 0 ∧ mvfderiv (𝓡 4) R q ≠ 0 ∧
          mvfderiv (𝓡 4) ψ q ≠ 0 ∧ T q ≠ 0) ∧
        (k ≠ 0 → ∃ q ∈ L, ι q ∈ V' ∧ plane q ∧ κ q = 0 ∧
          deriv χ (R q) ≠ 0 ∧ mvfderiv (𝓡 4) R q ≠ 0 ∧
          mvfderiv (𝓡 4) ψ q ≠ 0 ∧ T q ≠ 0 ∧ j ψ q ≠ 0) ∧
        IntegrableOn (fun q => |j ψ q|) L S.measure ∧
        |k| ≤ (∫ q in L, |j ψ q| ∂S.measure) ∧
          HasCompactSupport κ ∧ HasCompactSupport (j ψ) ∧
          j (ψ * τ) = j ψ ∧ Integrable (j ψ) S.measure ∧
          k = -(∫ p, j ψ p ∂S.measure) ∧
          (∀ p, mvfderiv (𝓡 4) ψ p = 0 ∨ T p = 0 → j ψ p = 0) ∧
          tsupport (j ψ) ⊆ L ∧
          (∀ q ∉ L, j ψ q = 0) ∧ IntegrableOn (j ψ) L S.measure ∧
          k = -(∫ q in L, j ψ q ∂S.measure) := oneAmbientCoefficientSuppliesEverySupportedRadialTest.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneAmbientCoefficientSuppliesEverySupportedRadialTest
