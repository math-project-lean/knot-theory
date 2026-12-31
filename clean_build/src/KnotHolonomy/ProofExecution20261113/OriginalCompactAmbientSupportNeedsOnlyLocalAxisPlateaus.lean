import KnotHolonomy.ProofExecution20261113.OriginalCompactStokesExtendsAcrossFinitelyManyActualAxisTests

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open KnotHolonomy.ProofExecution20261113.OriginalSameReferenceWeakPairHasItsStrongRelativeTransgression
open KnotHolonomy.ProofExecution20261113.OriginalCoreUniformizerSuppliesItsActualRelativeAxisRate
open KnotHolonomy.ProofExecution20261113.OriginalSameNativeRelativeThreeFormGluesOnTheRawComplement
open KnotHolonomy.ProofExecution20261113.OriginalNativePuncturedAnnulusHasItsActualRelativeAxisTrace
open KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsActualAdaptedRadialShell
open KnotHolonomy.ProofExecution20261113.OriginalNativePositiveAdaptedAnnulusHasItsSharpRelativeStokes
open KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsGlobalCompactTestStokes
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoarseAnnuliKeepTheirActualNativeChernBulk
open KnotHolonomy.ProofExecution20261113.OriginalAdaptedAnnuliKeepTheirActualAmbientOrientationSign
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalCoarseAdaptedTubeHasItsActualRelativeBoundaryDecay
open scoped _root_.Topology ContDiff ENNReal Manifold BigOperators Pointwise Matrix MatrixOrder InnerProductSpace
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
open KnotHolonomy.ProofExecution20261113.OriginalSameNativeWeakPairKeepsItsAnchoredAxisFlux
open OriginalNativeAdaptedRadialShellHasItsActualPolarMeasureTransport OriginalPolarAdaptedShellHasItsActualNativeSignedStokes
set_option synthInstance.maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
open private metricOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDAllCovariantJetsHaveTheirActualSelfDualReadout
open OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113.OriginalCompactStokesExtendsAcrossFinitelyManyActualAxisTests

namespace KnotHolonomy.ProofExecution20261113.OriginalCompactAmbientSupportNeedsOnlyLocalAxisPlateaus

universe u

theorem the_actual_compact_ambient_support_needs_only_local_axis_plateaus :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} d ν omega) (_hν : 0 < ν) (_hS : S.GeometryConditions)
      (x y : S.Configuration) (Fref Fa Fb : ASDClosedGraph.TwoForm S.bundle),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let Tan := TangentSpace (𝓡 4) (M := P)
    let Z := Model 4
    (∀ a : P,
      @Measurable P (Z →L[ℝ] Z) (borel P) (borel (Z →L[ℝ] Z))
        (fun q => ((trivializationAt Z Tan a).continuousLinearMapAt ℝ q).comp
          ((trivializationAt Z Tan q).symmL ℝ q))) →
    ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref →
    MemLp (readOriginalFullCurvature S Fref) 2 S.measure →
    sameNativeWeakCurvature S x Fa → sameNativeWeakCurvature S y Fb →
    ∀ (a b : ASDAdjoint.CovariantTensor S.bundle 1),
    originalPairOneRealization S x a → originalPairOneRealization S y b →
    letI := G.ambientT2
    ∀ Q : Set (Completion.Ambient d), IsCompact Q →
    (∀ x₀ ∈ Q, x₀ ∉ range (fun q : P => q.val) →
      ∃ (U : Set (Completion.Ambient d)) (χ : P → ℝ),
        IsOpen U ∧ x₀ ∈ U ∧ (∀ p : P, p.val ∈ U → χ p = 1) ∧ (ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ ∧
          ∃ M : ℝ, 0 ≤ M ∧ (∀ p, |χ p| ≤ M) ∧
          ∀ p, ∀ i : Fin 4, |mvfderiv (𝓡 4) χ p (CovariantSobolev.metricFrame S.metricData.metric p i)| ≤ M) ∧
        ∀ ψ : P → ℝ, tsupport ψ ⊆ tsupport χ → (ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ ∧
          ∃ M : ℝ, 0 ≤ M ∧ (∀ p, |ψ p| ≤ M) ∧
          ∀ p, ∀ i : Fin 4, |mvfderiv (𝓡 4) ψ p (CovariantSobolev.metricFrame S.metricData.metric p i)| ≤ M) →
          let g := originalWeakSameNativeTubeDensity S a b Fa Fb ψ
          Integrable g S.measure ∧ (∫ p, g p ∂S.measure) = 0) →
    ∀ φ : P → ℝ, (ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ ∧
          ∃ M : ℝ, 0 ≤ M ∧ (∀ p, |φ p| ≤ M) ∧
          ∀ p, ∀ i : Fin 4, |mvfderiv (𝓡 4) φ p (CovariantSobolev.metricFrame S.metricData.metric p i)| ≤ M) →
    (∀ p : P, p.val ∉ Q → φ p = 0) →
    let g := originalWeakSameNativeTubeDensity S a b Fa Fb φ
    Integrable g S.measure ∧ (∫ p, g p ∂S.measure) = 0 := by
  classical
  intro K d ν omega S hν hS x y Fref Fa Fb G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  intro Tan Z hBorel hFref iFref hx hy a b ha hb
  letI := G.ambientT2
  intro Q hQ haxis φ hφ hsup
  let v : P → Completion.Ambient d := fun p => p.val
  have hv : Topology.IsOpenEmbedding v :=
    G.complementOpen.isOpen.isOpenEmbedding_subtypeVal
  let R := Q \ range v
  have hR : IsCompact R := hQ.diff hv.isOpen_range
  choose U χ h using fun z : R => haxis z.val z.property.1 z.property.2
  have hcover : R ⊆ ⋃ z : R, U z := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z,hz⟩, (h ⟨z,hz⟩).2.1⟩
  obtain ⟨t,ht⟩ := hR.elim_finite_subcover U (fun z => (h z).1) hcover
  let V := ⋃ z ∈ t, U z
  have hV : IsOpen V := isOpen_biUnion (fun z _ => (h z).1)
  have hrange : Q \ V ⊆ range v := by
    intro z hz
    by_contra hn
    exact hz.2 (ht ⟨hz.1,hn⟩)
  have hc : IsCompact (v ⁻¹' (Q \ V)) :=
    (hv.isEmbedding.isInducing.isCompact_preimage_iff hrange).mpr (hQ.diff hV)
  let e : Fin (Fintype.card ↥t) ≃ ↥t := (Fintype.equivFin ↥t).symm
  let ξ := fun i => χ (e i).val
  refine the_same_original_compact_test_stokes_extends_across_finitely_many_axis_tests
    S hν hS x y Fref Fa Fb hBorel hFref iFref hx hy a b ha hb
    (Fintype.card ↥t) ξ (fun i => (h (e i).val).2.2.2.1)
    (fun i => (h (e i).val).2.2.2.2) φ hφ ?_
  apply HasCompactSupport.of_support_subset_isCompact hc
  intro p hp
  change φ p * (∏ i, (1 - ξ i p)) ≠ 0 at hp
  change v p ∈ Q \ V
  constructor
  · by_contra hn
    exact hp (by rw [hsup p hn, zero_mul])
  · intro hin
    obtain ⟨z,hz,hpz⟩ := mem_iUnion₂.mp hin
    obtain ⟨i,hi⟩ := e.surjective ⟨z,hz⟩
    have hplate : ξ i p = 1 := by
      change χ (e i).val p = 1
      rw [hi]
      exact (h z).2.2.1 p hpz
    apply hp
    refine mul_eq_zero.mpr (Or.inr ?_)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact sub_eq_zero.mpr hplate.symm

end KnotHolonomy.ProofExecution20261113.OriginalCompactAmbientSupportNeedsOnlyLocalAxisPlateaus
