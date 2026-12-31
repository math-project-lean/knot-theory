import KnotHolonomy.ProofExecution20261113.OriginalNativeWeakRelativeCurvatureHasItsGlobalCompactTestStokes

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
open KnotHolonomy.ProofExecution20261113.OriginalNativeWeakRelativeCurvatureHasItsGlobalCompactTestStokes

namespace KnotHolonomy.ProofExecution20261113.OriginalCompactStokesExtendsAcrossFinitelyManyActualAxisTests

universe u

theorem the_same_original_compact_test_stokes_extends_across_finitely_many_axis_tests :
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
    ∀ (n : ℕ) (χ : Fin n → P → ℝ),
    (∀ i, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (χ i) ∧
          ∃ M : ℝ, 0 ≤ M ∧ (∀ p, |(χ i) p| ≤ M) ∧
          ∀ p, ∀ j : Fin 4, |mvfderiv (𝓡 4) (χ i) p (CovariantSobolev.metricFrame S.metricData.metric p j)| ≤ M) →
    (∀ i, ∀ ψ : P → ℝ, tsupport ψ ⊆ tsupport (χ i) → (ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ ∧
          ∃ M : ℝ, 0 ≤ M ∧ (∀ p, |ψ p| ≤ M) ∧
          ∀ p, ∀ i : Fin 4, |mvfderiv (𝓡 4) ψ p (CovariantSobolev.metricFrame S.metricData.metric p i)| ≤ M) →
      let g := originalWeakSameNativeTubeDensity S a b Fa Fb ψ
      Integrable g S.measure ∧ (∫ p, g p ∂S.measure) = 0) →
    ∀ φ : P → ℝ, (ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ ∧
          ∃ M : ℝ, 0 ≤ M ∧ (∀ p, |φ p| ≤ M) ∧
          ∀ p, ∀ i : Fin 4, |mvfderiv (𝓡 4) φ p (CovariantSobolev.metricFrame S.metricData.metric p i)| ≤ M) →
    HasCompactSupport (fun p => φ p * ∏ i, (1 - χ i p)) →
    let g := originalWeakSameNativeTubeDensity S a b Fa Fb φ
    Integrable g S.measure ∧ (∫ p, g p ∂S.measure) = 0 := by
  classical
  intro K d ν omega S hν hS x y Fref Fa Fb G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro Tan Z hBorel hFref iFref hx hy a b ha hb n χ hχ hlocal
  let J : (P → ℝ) → Prop := fun f =>
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f ∧
      ∃ M : ℝ, 0 ≤ M ∧ (∀ p, |f p| ≤ M) ∧
        ∀ p, ∀ i : Fin 4, |mvfderiv (𝓡 4) f p
          (CovariantSobolev.metricFrame S.metricData.metric p i)| ≤ M
  let D := originalWeakSameNativeTubeDensity S a b Fa Fb
  let vanishes : (P → ℝ) → Prop := fun f =>
    Integrable (D f) S.measure ∧ (∫ p, D f p ∂S.measure) = 0
  have hbase (f : P → ℝ) (hf : J f) (hc : HasCompactSupport f) : vanishes f := by
    obtain ⟨_,an,bn,A,B,F,H,_,_,_,_,ht⟩ :=
      the_same_original_native_weak_curvature_pair_has_its_global_compact_test_stokes
        S hν hS x y Fref Fa Fb hBorel hFref iFref hx hy a b ha hb
    obtain ⟨he,hI,hL,_,_,hz⟩ := ht f hf.1 hc
    unfold vanishes D
    rw [← funext he]
    refine ⟨hI.add hL, ?_⟩
    rw [integral_add hI hL, hz, neg_add_cancel]
  have hmul (f g : P → ℝ) (hf : J f) (hg : J g) : J (f * g) := by
    obtain ⟨sf,M,hM,bf,df⟩ := hf
    obtain ⟨sg,N,hN,bg,dg⟩ := hg
    have hm := mul_nonneg hM hN
    refine ⟨sf.mul sg, M * N + M * N, add_nonneg hm hm, ?_, ?_⟩
    · intro p
      rw [Pi.mul_apply, abs_mul]
      exact (mul_le_mul (bf p) (bg p) (abs_nonneg _) hM).trans (le_add_of_nonneg_right hm)
    · intro p j
      rw [mvfderiv_mul (sf.mdifferentiable (by simp) p) (sg.mdifferentiable (by simp) p)]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul (bf p) (dg p j) (abs_nonneg _) hM
      · rw [abs_mul, mul_comm M N]
        exact mul_le_mul (bg p) (df p j) (abs_nonneg _) hN
  have subBound (r t : ℝ) : |r - t| ≤ |r| + |t| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le r (-t)
  have hsub (f g : P → ℝ) (hf : J f) (hg : J g) : J (f - g) := by
    obtain ⟨sf,M,hM,bf,df⟩ := hf
    obtain ⟨sg,N,hN,bg,dg⟩ := hg
    refine ⟨sf.sub sg, M + N, add_nonneg hM hN, ?_, ?_⟩
    · intro p
      rw [Pi.sub_apply]
      exact (subBound _ _).trans (add_le_add (bf p) (bg p))
    · intro p j
      rw [mvfderiv_sub (sf.mdifferentiable (by simp) p) (sg.mdifferentiable (by simp) p),
        _root_.sub_apply]
      exact (subBound _ _).trans (add_le_add (df p j) (dg p j))
  have splitD (f g : P → ℝ) (hf : J f) (hg : J g) : D f = D (f - g) + D g := by
    funext p
    unfold D
    rw [Pi.add_apply]
    unfold originalWeakSameNativeTubeDensity
    rw [mvfderiv_sub (hf.1.mdifferentiable (by simp) p) (hg.1.mdifferentiable (by simp) p)]
    simp only [Pi.sub_apply, _root_.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  have extend (s : Finset (Fin n)) : ∀ f : P → ℝ, J f →
      HasCompactSupport (fun p => f p * ∏ i ∈ s, (1 - χ i p)) → vanishes f := by
    induction s using Finset.induction_on with
    | empty =>
      intro f hf hc
      exact hbase f hf (by simpa only [Finset.prod_empty, mul_one] using hc)
    | @insert i s hi ih =>
      intro f hf hc
      let g := f * χ i
      have hg : J g := hmul f (χ i) hf (hχ i)
      have hs : tsupport g ⊆ tsupport (χ i) :=
        tsupport_mul_subset_right (f := f) (g := χ i)
      obtain ⟨ig,zg⟩ := hlocal i g hs hg
      have hc' : HasCompactSupport (fun p => (f - g) p * ∏ j ∈ s, (1 - χ j p)) := by
        have e : (fun p => (f - g) p * ∏ j ∈ s, (1 - χ j p)) =
            (fun p => f p * ∏ j ∈ insert i s, (1 - χ j p)) := by
          funext p
          rw [Finset.prod_insert hi, Pi.sub_apply]
          simp only [g, Pi.mul_apply]
          ring
        rw [e]
        exact hc
      obtain ⟨ir,zr⟩ := ih (f - g) (hsub f g hf hg) hc'
      unfold vanishes
      rw [splitD f g hf hg]
      refine ⟨ir.add ig, ?_⟩
      simp only [Pi.add_apply]
      rw [integral_add ir ig, zr, zg, add_zero]
  exact extend Finset.univ

end KnotHolonomy.ProofExecution20261113.OriginalCompactStokesExtendsAcrossFinitelyManyActualAxisTests
