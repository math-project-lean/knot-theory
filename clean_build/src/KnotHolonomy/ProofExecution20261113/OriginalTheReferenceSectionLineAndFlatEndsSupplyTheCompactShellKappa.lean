import KnotHolonomy.ProofExecution20261113.OriginalTheNativeCenterReadsThePointwiseSectionLine
import KnotHolonomy.ProofExecution20261113.OriginalFlatBoundaryLocalizesThePhysicalReferenceKappaToTheUnitCore
import KnotHolonomy.ProofExecution20261113.OriginalPuncturedRadialShellReadsTheActualCompactKappa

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
open OriginalTheNativeCenterReadsThePointwiseSectionLine
open OriginalFlatBoundaryLocalizesThePhysicalReferenceKappaToTheUnitCore
open OriginalPuncturedRadialShellReadsTheActualCompactKappa

namespace KnotHolonomy.ProofExecution20261113.OriginalTheReferenceSectionLineAndFlatEndsSupplyTheCompactShellKappa

universe u

private theorem shellMajorant {P : Type} [MeasurableSpace P]
    (μ : Measure P) (L : Set P) (f : P → ℝ) (k : ℝ)
    (hi : IntegrableOn f L μ) (hk : k = -(∫ q in L, f q ∂μ)) :
    IntegrableOn (fun q => |f q|) L μ ∧
    |k| ≤ (∫ q in L, |f q| ∂μ) ∧
    (∀ g : P → ℝ, IntegrableOn g L μ →
      (∀ᵐ q ∂μ.restrict L, |f q| ≤ g q) →
      |k| ≤ (∫ q in L, g q ∂μ) ∧
      (k ≠ 0 → 0 < (∫ q in L, g q ∂μ)) ∧
      ((∫ q in L, g q ∂μ) ≤ 0 → k = 0)) := by
  have hi' : Integrable f (μ.restrict L) := hi
  have ha : Integrable (fun q => |f q|) (μ.restrict L) := hi'.abs
  have hb : |k| ≤ (∫ q in L, |f q| ∂μ) := by
    rw [hk, abs_neg]
    exact abs_integral_le_integral_abs
  refine ⟨ha, hb, ?_⟩
  intro g hg hdom
  have hg' : Integrable g (μ.restrict L) := hg
  have hb' := hb.trans (integral_mono_ae ha hg' hdom)
  have hpos (hn : k ≠ 0) : 0 < (∫ q in L, g q ∂μ) :=
    lt_of_lt_of_le (abs_pos.mpr hn) hb'
  refine ⟨hb', hpos, ?_⟩
  intro hn
  by_contra hne
  exact (not_lt_of_ge hn) (hpos hne)

private theorem profileFromHeight (φ φ' : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ)
    (hlo : ∀ t ≤ (5 : ℝ) / 4, φ t = 0 ∧ φ' t = 0)
    (hhi : ∀ t ≥ (7 : ℝ) / 4, φ t = 1 ∧ φ' t = 0)
    (r : ℝ) (hr : 0 < r) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ x, 0 ≤ x → x ≤ r / 2 → χ x = 1) ∧
      (∀ x, r ≤ x → χ x = 0) := by
  let g := fun x : ℝ => (2 * x) / r + 1 / 4
  have hg : ContDiff ℝ ∞ g := by
    unfold g
    fun_prop
  refine ⟨fun x => 1 - φ (g x), contDiff_const.sub (hφ.comp hg), ?_, ?_⟩
  · intro x _ hx
    have h : 2 * x / r ≤ 1 := (div_le_iff₀ hr).mpr (by linarith)
    have hb : g x ≤ 5 / 4 := by unfold g; linarith
    change 1 - φ (g x) = 1
    rw [(hlo _ hb).1, sub_zero]
  · intro x hx
    have h : 2 ≤ 2 * x / r := (le_div_iff₀ hr).mpr (by linarith)
    have hb : 7 / 4 ≤ g x := by unfold g; linarith
    change 1 - φ (g x) = 0
    rw [(hhi _ hb).1, sub_self]

theorem referenceSectionLineAndFlatEndsSupplyTheCompactShellKappa :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hG : S.GeometryConditions)
    (φ φ' : ℝ → ℝ),
    ContDiff ℝ ∞ φ → (∀ t, HasDerivAt φ (φ' t) t) → Continuous φ' →
    (∀ t, φ t ∈ Icc (0 : ℝ) 1) →
    (∀ t ≤ (5 : ℝ) / 4, φ t = 0 ∧ φ' t = 0) →
    (∀ t ≥ (7 : ℝ) / 4, φ t = 1 ∧ φ' t = 0) →
    let G := S.completion
    letI := G.ambientCharts; letI := G.ambientManifold
    let M := Completion.Ambient disk
    let P := ASDGeometry.Complement G
    let H := actualCompletedHeight disk
    let sigmaSet := range (Completion.surfaceMap disk)
    let ι := fun q : P => q.val
    S.BoundaryIsFlat →
    let A := S.reference
    ∀ B : ASDConfiguration.SmoothSU2Connection S.bundle,
    ASDClosedGraph.CurvatureRepresents S.bundle B.val.val 0 →
    ∀ (a : (q : P) → TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (F : (q : P) → S.bundle.Fiber q → S.bundle.Fiber q),
    (∀ q v σ, A.val.val σ q v = B.val.val σ q v + a q v • F q (σ q)) →
    ∀ FA : ASDClosedGraph.TwoForm S.bundle,
    ASDClosedGraph.CurvatureRepresents S.bundle A.val.val FA →
    letI : MeasurableSpace P := borel P
    let κ := nativeSignedCurvatureDifference S A B
    let j := nativeRelativeDerivativeDensity S A B
    let T := originalGlobalNativeRelativeThreeForm S.bundle A B
    let k := ASDConfiguration.kappa S.bundle S.metricData.metric S.measure A
    let plane := fun p : P => ∃ w : Fin 4 → TangentSpace (𝓡 4) p, LinearIndependent ℝ w ∧
      ∀ i j, i < j → ¬(i = 0 ∧ j = 1) → FA p ![w i,w j] = 0
    let line := fun p : P =>
      let J := originalRelativeActualCenterTangentEquiv S.bundle p
      let x := originalRelativeNativeChartCenter p
      let A₀ := originalNativeMatrixColumn S.bundle A p
      let B₀ := originalNativeMatrixColumn S.bundle B p
      ∃ H : RankMatrix, ∀ u : TangentSpace (𝓡 4) p, ∃ c : ℝ,
        (∑ l : Fin 4, (J.symm u) l • (A₀ l x - B₀ l x)) = c • H
    let C := fun (p : P) (v : TangentSpace (𝓡 4) p) =>
      let J := originalRelativeActualCenterTangentEquiv S.bundle p
      let x := originalRelativeNativeChartCenter p
      let A₀ := originalNativeMatrixColumn S.bundle A p
      let B₀ := originalNativeMatrixColumn S.bundle B p
      ∑ l : Fin 4, (J.symm v) l • (A₀ l x - B₀ l x)
    (∀ p : P, ∃ Z : RankMatrix,
      (∀ v, C p v = a p v • Z) ∧
      (∀ v w, C p v * C p w = C p w * C p v) ∧
      (∀ v w, C p (v + w) = C p v + C p w) ∧
      (∀ (r : ℝ) v, C p (r • v) = r • C p v) ∧
      (∀ v, a p v = 0 → C p v = 0) ∧
      (∀ v, a p v ≠ 0 → Z = (a p v)⁻¹ • C p v) ∧
      (∀ N : RankMatrix, (∀ v, C p v = a p v • N) → (∃ v, a p v ≠ 0) → Z = N)) ∧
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
    ∀ V Ω : Set M, IsOpen V → sigmaSet ⊆ V → IsOpen Ω → V ⊆ Ω →
    ∀ R : P → ℝ, ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞ R (ι ⁻¹' Ω) →
    (∀ q, ι q ∈ Ω → 0 < R q) →
    (∀ x ∈ sigmaSet, Tendsto R (comap ι (𝓝 x)) (𝓝 0)) →
    (∀ p, ι p ∈ V → plane p) →
    ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure A ∧
    HasCompactSupport κ ∧
    (∀ p, ι p ∈ V → κ p = 0) ∧
    (∀ p, FA p = 0 → T p = 0) ∧
    (∀ W₀ : Set P, {q | t₀ q ≤ 1} ⊆ W₀ →
      (∫ q in W₀, f q ∂S.measure) = k ∧
      IntegrableOn f W₀ S.measure ∧ |k| ≤ ∫ q in W₀, |f q| ∂S.measure) ∧
    ∃ (σ : M → ℝ) (U : Set M) (δ : ℝ),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ σ ∧
      (∀ y, 0 ≤ σ y ∧ σ y ≤ 1) ∧ tsupport σ ⊆ V ∧
      IsOpen U ∧ sigmaSet ⊆ U ∧ closure U ⊆ V ∧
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
        (∀ q : P, ψ q ≠ 1 → ι q ∈ V ∧ 0 < R q ∧ R q < r) ∧
        (∀ q : P, t q ≤ 7 / 4 → mvfderiv (𝓡 4) ψ q ≠ 0 →
          ι q ∈ tsupport σ ∧ ι q ∈ U ∧ ι q ∈ V ∧
          (σ ∘ ι) =ᶠ[𝓝 q] (fun _ => 1) ∧
          R q ∈ Icc (r / 2) r ∧ (ψ =ᶠ[𝓝 q] fun p => 1 - χ (R p)) ∧
          mvfderiv (𝓡 4) ψ q = (-deriv χ (R q)) • mvfderiv (𝓡 4) R q ∧
          ∀ v : TangentSpace (𝓡 4) q,
            mvfderiv (𝓡 4) ψ q v = -deriv χ (R q) * mvfderiv (𝓡 4) R q v) ∧
        IsCompact L ∧ ι '' L ⊆ U ∧ ι '' L ⊆ V ∧
        (∀ q ∈ L, ψ q = 1 - χ (R q) ∧
          mvfderiv (𝓡 4) ψ q = (-deriv χ (R q)) • mvfderiv (𝓡 4) R q) ∧
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ τ ∧
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (ψ * τ) ∧
        (∀ q ∈ nativeCore G, (ψ * τ) =ᶠ[𝓝 q] ψ) ∧
        (∀ q : P, 7 / 4 < t q → (ψ * τ) =ᶠ[𝓝 q] fun _ => 0) ∧
        HasCompactSupport (ψ * τ) ∧
        IsCompact (closure {q : P | mvfderiv (𝓡 4) (ψ * τ) q ≠ 0}) ∧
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
  intro K disk ν omega S hG φ φ' hφ hd hc hbox hlo hhi G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro M P H sigmaSet ι hB A B hFB a F hsec FA hFA
  let _ : MeasurableSpace P := borel P
  intro κ j T k plane line C
  have hmatrix (p : P) : ∃ Z : RankMatrix,
      (∀ v, C p v = a p v • Z) ∧
      (∀ v w, C p v * C p w = C p w * C p v) ∧
      (∀ v w, C p (v + w) = C p v + C p w) ∧
      (∀ (r : ℝ) v, C p (r • v) = r • C p v) ∧
      (∀ v, a p v = 0 → C p v = 0) ∧
      (∀ v, a p v ≠ 0 → Z = (a p v)⁻¹ • C p v) ∧
      (∀ N : RankMatrix, (∀ v, C p v = a p v • N) → (∃ v, a p v ≠ 0) → Z = N) := by
    obtain ⟨Z, hZ, _, hcomm, hadd, hsmul, hz, hrecover, hunique, _⟩ :=
      theNativeCenterReadsThePointwiseSectionLine S.bundle A B p (F p) (a p)
        (fun σ v => hsec p v σ)
    exact ⟨Z, hZ, hcomm, hadd, hsmul, hz, hrecover, hunique⟩
  have hline (p : P) : line p := by
    obtain ⟨Z, hZ, _⟩ := hmatrix p
    exact ⟨Z, fun v => ⟨a p v, hZ v⟩⟩
  obtain ⟨hout, hend, hw, hρ, hf, hW, htime⟩ :=
    flat_boundary_localizes_the_physical_reference_kappa_to_the_unit_core S hG hB FA hFA
  have hends (q : P) (e : Bool) (p : UnitS3 × Completion.PositiveTime)
      (hp : 1 < p.2.val) (he : q.val = ASDGeometry.openEndMap (d := disk) e p) :
      FA q = 0 ∧ line q :=
    ⟨(hend q e p hp he).1, hline q⟩
  refine ⟨hmatrix, hline, hends, ?_⟩
  intro t₀ w ρ f τ₀
  obtain ⟨_, _, hgerm, hcore, hvalue, htw, htρ, htf, hzero, hweight, _⟩ :=
    htime φ φ' hφ hd hc hbox hlo hhi
  have habove (q : P) (hq : 1 < t₀ q) :
      FA q = 0 ∧ line q ∧ f q = 0 ∧
      ∀ i j : Fin 4, rank_curv (originalNativeMatrixColumn S.bundle A q)
        i j (originalRelativeNativeChartCenter q) = 0 := by
    obtain ⟨hz, _, _, hqf, hrank⟩ := hout q hq
    exact ⟨hz, hline q, hqf, hrank⟩
  refine ⟨habove, hw, hρ, hf, hcore, hvalue, hgerm, htw, htρ, htf,
    hzero, hweight, ?_⟩
  intro V Ω hV hSurface hΩ hVΩ R hR hp hlim hplane
  obtain ⟨σ, U, δ, hσ, hb, hs, ho, hsu, hcl, hone, hδ, hall⟩ :=
    punctured_radial_shell_reads_the_actual_compact_kappa
      S hG φ φ' hφ hd hc hbox hlo hhi V Ω hV hSurface hΩ hVΩ R hR hp hlim
  have hflat (p : P) : (0 : ASDClosedGraph.TwoForm S.bundle) p = 0 := rfl
  -- A concrete radius and profile remove any dependence of integrability
  -- on a future choice of shell.
  obtain ⟨χ₀, hχ₀, hl₀, hh₀⟩ := profileFromHeight φ φ' hφ hlo hhi (δ / 2) (half_pos hδ)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htest⟩ :=
    hall (δ / 2) (half_pos hδ) (half_lt_self hδ) χ₀ hχ₀ hl₀ hh₀
  obtain ⟨hkzero, hTzero, _, hcompact, _, hi, _⟩ :=
    htest A B FA 0 hFA hFB hflat hplane hends
  have hlocal (p : P) (h : ι p ∈ V) : κ p = 0 :=
    hkzero p (Or.inl (hplane p h))
  have hvanish (p : P) (h : FA p = 0) : T p = 0 :=
    hTzero p ⟨h, hline p⟩
  have hrestrict (W₀ : Set P) (h : {q | t₀ q ≤ 1} ⊆ W₀) :
      (∫ q in W₀, f q ∂S.measure) = k ∧
      IntegrableOn f W₀ S.measure ∧ |k| ≤ ∫ q in W₀, |f q| ∂S.measure := by
    obtain ⟨heq, hbound⟩ := hW W₀ h
    exact ⟨heq, hbound hi⟩
  refine ⟨hi, hcompact, hlocal, hvanish, hrestrict,
    σ, U, δ, hσ, hb, hs, ho, hsu, hcl, hone, hδ, ?_⟩
  intro r hr hrd χ hχ hl hh t ψ τ L
  obtain ⟨hψ, hbψ, hWψ, hchange, hactive, hL, hLU, hLV, hfull, hτ,
      hprod, hnear, hfar, hsupport, hjet, hκ⟩ := hall r hr hrd χ hχ hl hh
  have hread := hκ A B FA 0 hFA hFB hflat hplane hends
  have hcopy := hread
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hli, hlk, _⟩ := hcopy
  obtain ⟨ha, hbound, hmajor⟩ := shellMajorant S.measure L (j ψ) k hli hlk
  exact ⟨hψ, hbψ, hWψ, hchange, hactive, hL, hLU, hLV, hfull, hτ,
    hprod, hnear, hfar, hsupport, hjet, ha, hbound, hmajor, hread⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hG : S.GeometryConditions)
    (φ φ' : ℝ → ℝ),
    ContDiff ℝ ∞ φ → (∀ t, HasDerivAt φ (φ' t) t) → Continuous φ' →
    (∀ t, φ t ∈ Icc (0 : ℝ) 1) →
    (∀ t ≤ (5 : ℝ) / 4, φ t = 0 ∧ φ' t = 0) →
    (∀ t ≥ (7 : ℝ) / 4, φ t = 1 ∧ φ' t = 0) →
    let G := S.completion
    letI := G.ambientCharts; letI := G.ambientManifold
    let M := Completion.Ambient disk
    let P := ASDGeometry.Complement G
    let H := actualCompletedHeight disk
    let sigmaSet := range (Completion.surfaceMap disk)
    let ι := fun q : P => q.val
    S.BoundaryIsFlat →
    let A := S.reference
    ∀ B : ASDConfiguration.SmoothSU2Connection S.bundle,
    ASDClosedGraph.CurvatureRepresents S.bundle B.val.val 0 →
    ∀ (a : (q : P) → TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (F : (q : P) → S.bundle.Fiber q → S.bundle.Fiber q),
    (∀ q v σ, A.val.val σ q v = B.val.val σ q v + a q v • F q (σ q)) →
    ∀ FA : ASDClosedGraph.TwoForm S.bundle,
    ASDClosedGraph.CurvatureRepresents S.bundle A.val.val FA →
    letI : MeasurableSpace P := borel P
    let κ := nativeSignedCurvatureDifference S A B
    let j := nativeRelativeDerivativeDensity S A B
    let T := originalGlobalNativeRelativeThreeForm S.bundle A B
    let k := ASDConfiguration.kappa S.bundle S.metricData.metric S.measure A
    let plane := fun p : P => ∃ w : Fin 4 → TangentSpace (𝓡 4) p, LinearIndependent ℝ w ∧
      ∀ i j, i < j → ¬(i = 0 ∧ j = 1) → FA p ![w i,w j] = 0
    let line := fun p : P =>
      let J := originalRelativeActualCenterTangentEquiv S.bundle p
      let x := originalRelativeNativeChartCenter p
      let A₀ := originalNativeMatrixColumn S.bundle A p
      let B₀ := originalNativeMatrixColumn S.bundle B p
      ∃ H : RankMatrix, ∀ u : TangentSpace (𝓡 4) p, ∃ c : ℝ,
        (∑ l : Fin 4, (J.symm u) l • (A₀ l x - B₀ l x)) = c • H
    let C := fun (p : P) (v : TangentSpace (𝓡 4) p) =>
      let J := originalRelativeActualCenterTangentEquiv S.bundle p
      let x := originalRelativeNativeChartCenter p
      let A₀ := originalNativeMatrixColumn S.bundle A p
      let B₀ := originalNativeMatrixColumn S.bundle B p
      ∑ l : Fin 4, (J.symm v) l • (A₀ l x - B₀ l x)
    (∀ p : P, ∃ Z : RankMatrix,
      (∀ v, C p v = a p v • Z) ∧
      (∀ v w, C p v * C p w = C p w * C p v) ∧
      (∀ v w, C p (v + w) = C p v + C p w) ∧
      (∀ (r : ℝ) v, C p (r • v) = r • C p v) ∧
      (∀ v, a p v = 0 → C p v = 0) ∧
      (∀ v, a p v ≠ 0 → Z = (a p v)⁻¹ • C p v) ∧
      (∀ N : RankMatrix, (∀ v, C p v = a p v • N) → (∃ v, a p v ≠ 0) → Z = N)) ∧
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
    ∀ V Ω : Set M, IsOpen V → sigmaSet ⊆ V → IsOpen Ω → V ⊆ Ω →
    ∀ R : P → ℝ, ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞ R (ι ⁻¹' Ω) →
    (∀ q, ι q ∈ Ω → 0 < R q) →
    (∀ x ∈ sigmaSet, Tendsto R (comap ι (𝓝 x)) (𝓝 0)) →
    (∀ p, ι p ∈ V → plane p) →
    ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure A ∧
    HasCompactSupport κ ∧
    (∀ p, ι p ∈ V → κ p = 0) ∧
    (∀ p, FA p = 0 → T p = 0) ∧
    (∀ W₀ : Set P, {q | t₀ q ≤ 1} ⊆ W₀ →
      (∫ q in W₀, f q ∂S.measure) = k ∧
      IntegrableOn f W₀ S.measure ∧ |k| ≤ ∫ q in W₀, |f q| ∂S.measure) ∧
    ∃ (σ : M → ℝ) (U : Set M) (δ : ℝ),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ σ ∧
      (∀ y, 0 ≤ σ y ∧ σ y ≤ 1) ∧ tsupport σ ⊆ V ∧
      IsOpen U ∧ sigmaSet ⊆ U ∧ closure U ⊆ V ∧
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
        (∀ q : P, ψ q ≠ 1 → ι q ∈ V ∧ 0 < R q ∧ R q < r) ∧
        (∀ q : P, t q ≤ 7 / 4 → mvfderiv (𝓡 4) ψ q ≠ 0 →
          ι q ∈ tsupport σ ∧ ι q ∈ U ∧ ι q ∈ V ∧
          (σ ∘ ι) =ᶠ[𝓝 q] (fun _ => 1) ∧
          R q ∈ Icc (r / 2) r ∧ (ψ =ᶠ[𝓝 q] fun p => 1 - χ (R p)) ∧
          mvfderiv (𝓡 4) ψ q = (-deriv χ (R q)) • mvfderiv (𝓡 4) R q ∧
          ∀ v : TangentSpace (𝓡 4) q,
            mvfderiv (𝓡 4) ψ q v = -deriv χ (R q) * mvfderiv (𝓡 4) R q v) ∧
        IsCompact L ∧ ι '' L ⊆ U ∧ ι '' L ⊆ V ∧
        (∀ q ∈ L, ψ q = 1 - χ (R q) ∧
          mvfderiv (𝓡 4) ψ q = (-deriv χ (R q)) • mvfderiv (𝓡 4) R q) ∧
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ τ ∧
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (ψ * τ) ∧
        (∀ q ∈ nativeCore G, (ψ * τ) =ᶠ[𝓝 q] ψ) ∧
        (∀ q : P, 7 / 4 < t q → (ψ * τ) =ᶠ[𝓝 q] fun _ => 0) ∧
        HasCompactSupport (ψ * τ) ∧
        IsCompact (closure {q : P | mvfderiv (𝓡 4) (ψ * τ) q ≠ 0}) ∧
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
            (k ≠ 0 → 0 < (∫ q in D, |j ψ q| ∂S.measure)) := referenceSectionLineAndFlatEndsSupplyTheCompactShellKappa.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheReferenceSectionLineAndFlatEndsSupplyTheCompactShellKappa
