import KnotHolonomy.ProofExecution20261113.OriginalScalarRegularChartTestsEnterItsActualSelfDualGraph
import KnotHolonomy.ProofExecution20261113.OriginalScalarActualRegularChartColumnsSpanTheirNativeRows
import KnotHolonomy.ProofExecution20261113.OriginalASDActualCompactProbesSeparateTheirSameNativeWindow

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarActualFullSelfDualGraphHasDenseZeroSlot

universe u

def ExpectedWholeB2300 : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := Completion.Ambient disk;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let V₂ := EuclideanSpace ℝ (Fin 6);
  let V₃ := EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4);
  let V₁ := EuclideanSpace ℝ (Fin 4);
  let H₂ := Lp V₂ 2 μ;
  let H₃ := Lp V₃ 2 μ;
  let H₁ := Lp V₁ 2 μ;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : F) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
  let Core := {β : F //
    (∀ q, hodge β q = β q) ∧
    CovariantSobolev.SmoothTensor ℝ (tensor β) ∧
    (∃ Q : Set M, IsCompact Q ∧ ∀ q : P, q.val ∉ Q → β q = 0) ∧
    (∀ s : Completion.Surface disk,
      let chart := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν chart;
      ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
        ContDiffOn ℝ ∞ lift U ∧
        (∀ z : ASDAdjoint.OffAxisSource ν chart, ∀ v : Fin 2 → Model 4,
          lift z.val v = β (ASDAdjoint.coverPoint ν chart z)
            (fun i => ASDAdjoint.coverTangent ν chart z (v i))) ∧
        ∀ (a : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
          lift (ASDAdjoint.deckCoordinates ν a z)
            (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν a) z (v i)) = lift z v) ∧
    MemLp (readZero β) 2 μ ∧ MemLp (readOne β) 2 μ};
  let graph := fun β : Core => (WithLp.toLp 2
    (β.property.2.2.2.2.1.toLp (readZero β.val), β.property.2.2.2.2.2.toLp (readOne β.val)) :
      WithLp 2 (H₂ × H₃));
  let X := (Submodule.span ℝ (range graph)).topologicalClosure;
  S.GeometryConditions → OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∃ star : H₂ ≃ₗᵢ[ℝ] H₂,
      (∀ x, star (star x) = x) ∧
      (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 6, star x q i = ε q * x q (ASDGeometry.complementaryPair i)) ∧
      (∀ β (hb : MemLp (readZero β) 2 μ), ∃ hh : MemLp (readZero (hodge β)) 2 μ,
        star (hb.toLp (readZero β)) = hh.toLp (readZero (hodge β))) ∧
      let Self := LinearMap.ker (star.toLinearEquiv.toLinearMap - LinearMap.id);
      IsClosed (Self : Set H₂) ∧ IsClosed (X : Set (WithLp 2 (H₂ × H₃))) ∧
      CompleteSpace X ∧ CompleteSpace Self ∧
      ∃ (CTrace : V₃ →L[ℝ] V₁) (J : X →L[ℝ] Self) (δ : X →L[ℝ] H₁),
        (∀ v i, CTrace v i = -(∑ j : Fin 4, v (j,j,i))) ∧ ‖CTrace‖ ≤ 2 ∧
        (∀ x, (J x).val = (WithLp.ofLp x.val).1) ∧
        (∀ x, (fun q : P => δ x q) =ᵐ[μ] fun q => CTrace ((WithLp.ofLp x.val).2 q)) ∧
        (∀ x : X, ‖(J x).val‖ ≤ ‖x‖) ∧ ‖δ‖ ≤ 2 ∧
        (∀ x, ‖x‖ ^ 2 = ‖(J x).val‖ ^ 2 + ‖(WithLp.ofLp x.val).2‖ ^ 2) ∧
        (∀ β : Core, ∃ x : X, x.val = graph β ∧
          (J x).val = β.property.2.2.2.2.1.toLp (readZero β.val) ∧
          (fun q : P => δ x q) =ᵐ[μ] fun q => CTrace (readOne β.val q) ) ∧
        DenseRange J ∧
        ∀ (p : P) (a : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ)),
          let chart := extChartAt (𝓡 4) p;
          ContDiff ℝ ∞ a → HasCompactSupport a → tsupport a ⊆ chart.target →
          let j := fun q : P => mfderiv (𝓡 4) 𝓘(ℝ,Model 4) (fun x : P => chart x) q;
          let C := chart.symm '' tsupport a;
          ∃ (γ : F) (β : Core) (x : X),
            (∀ q : P, q ∉ C → γ q = 0) ∧
            CovariantSobolev.SmoothTensor ℝ (tensor γ) ∧
            (∀ q : P, q ∈ chart.source → γ q = (a (chart q)).compContinuousLinearMap (j q)) ∧
            (∀ (z : Model 4), z ∈ chart.target → ∀ (i k : Fin 4),
              γ (chart.symm z)
                ![KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p z i,
                  KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p z k] =
                a z ![EuclideanSpace.basisFun (Fin 4) ℝ i, EuclideanSpace.basisFun (Fin 4) ℝ k]) ∧
            (∀ q : P, β.val q = (1 / 2 : ℝ) • (γ q + hodge γ q)) ∧
            (∀ q : P, q ∉ C → β.val q = 0) ∧ x.val = graph β ∧
            (J x).val = β.property.2.2.2.2.1.toLp (readZero β.val) ∧
            (fun q : P => δ x q) =ᵐ[μ] fun q => CTrace (readOne β.val q)


open private column_pairing_zero_of_actual_probes from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualCompactProbesSeparateTheirSameNativeWindow

private theorem dense_range_of_inner_separation
    {A H : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : A →L[ℝ] H)
    (separate : ∀ z : H, (∀ x : A, inner ℝ z (J x) = 0) → z = 0) :
    DenseRange J := by
  let W := J.toLinearMap.range.topologicalClosure
  let _ : CompleteSpace W := (Submodule.isClosed_topologicalClosure J.toLinearMap.range).completeSpace_coe
  have hPerp : Wᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro z hz
    apply separate z
    intro x
    exact (W.mem_orthogonal' z).mp hz (J x)
      (Submodule.le_topologicalClosure _ ⟨x, rfl⟩)
  have hW : W = ⊤ := Submodule.orthogonal_eq_bot_iff.mp hPerp
  intro z
  change z ∈ (W : Set H)
  rw [hW]
  trivial

private abbrev V₂ := EuclideanSpace ℝ (Fin 6)

/-- The fiber operation read by the original signed pointwise star. -/
private def project_coefficients (ε : ℝ) : V₂ →ₗ[ℝ] V₂ where
  toFun v := WithLp.toLp 2 (fun i => (v i + ε * v (ASDGeometry.complementaryPair i)) / 2)
  map_add' v w := by
    ext i
    change ((v i + w i) + ε * (v (ASDGeometry.complementaryPair i) +
      w (ASDGeometry.complementaryPair i))) / 2 =
      (v i + ε * v (ASDGeometry.complementaryPair i)) / 2 +
        (w i + ε * w (ASDGeometry.complementaryPair i)) / 2
    ring
  map_smul' c v := by
    ext i
    change (c * v i + ε * (c * v (ASDGeometry.complementaryPair i))) / 2 =
      c * ((v i + ε * v (ASDGeometry.complementaryPair i)) / 2)
    ring

private theorem inner_zero_of_projected_columns
    (ε : ℝ) (v : V₂) (col : Fin 6 → V₂)
    (fixed : ∀ i : Fin 6, v i = ε * v (ASDGeometry.complementaryPair i))
    (span : Submodule.span ℝ (range col) = ⊤)
    (orthogonal : ∀ i : Fin 6, inner ℝ v (project_coefficients ε (col i)) = 0) :
    v = 0 := by
  let L : V₂ →ₗ[ℝ] ℝ := (innerSL ℝ v).toLinearMap.comp (project_coefficients ε)
  have hKer : Submodule.span ℝ (range col) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact orthogonal i
  have hv : v ∈ Submodule.span ℝ (range col) := by
    rw [span]
    trivial
  have hProject : project_coefficients ε v = v := by
    ext i
    change (v i + ε * v (ASDGeometry.complementaryPair i)) / 2 = v i
    rw [← fixed i]
    ring
  have hInner : inner ℝ v (project_coefficients ε v) = 0 := hKer hv
  rw [hProject] at hInner
  exact inner_self_eq_zero.mp hInner

private theorem countable_open_cover_ae_zero
    {P V : Type*} [TopologicalSpace P] [SecondCountableTopology P] [MeasurableSpace P]
    [Zero V] {μ : Measure P} (val : P → V) (U : P → Set P)
    (hOpen : ∀ p, IsOpen (U p)) (hOwn : ∀ p, p ∈ U p)
    (hEach : ∀ p, ∀ᵐ q ∂μ, q ∈ U p → val q = 0) :
    ∀ᵐ q ∂μ, val q = 0 := by
  have hCover : (Set.univ : Set P) ⊆ ⋃ p, U p :=
    fun q _ => mem_iUnion.2 ⟨q, hOwn q⟩
  obtain ⟨r, hr, hrCover⟩ := isLindelof_univ.elim_countable_subcover U hOpen hCover
  filter_upwards [eventually_countable_ball hr |>.2 (fun p _ => hEach p)] with q hq
  obtain ⟨p, hp⟩ := mem_iUnion.1 (hrCover (mem_univ q))
  obtain ⟨hpr, hpq⟩ := mem_iUnion.1 hp
  exact hq p hpr hpq

set_option linter.style.haveILetI false in
/-- The same original scalar self-dual graph has dense range in its zero slot. -/
theorem the_original_scalar_actual_full_self_dual_graph_has_dense_zero_slot :
    ExpectedWholeB2300.{u} := by
  classical
  intro K disk ν omega S G Ambient M
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : SecondCountableTopology (ASDGeometry.Complement G) := inferInstance
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  intro g μ V HJet VOne H₂ H₃ H₁ F ε e Dref tensor hodge readZero readOne Core graph X hGeom hFrames
  have old := OriginalScalarRegularChartTestsEnterItsActualSelfDualGraph.the_original_scalar_regular_chart_tests_enter_its_actual_self_dual_graph S
  dsimp only at old
  obtain ⟨star, hInvol, hStarCoe, hStarRead, hSelfClosed, hXClosed, hXComplete,
    hSelfComplete, CTrace, J, δ, hTrace, hTraceNorm, hJRead, hδRead, hJNorm, hδNorm,
    hNorm, hCore, hTest⟩ := old hGeom hFrames
  let Self : Submodule ℝ H₂ := LinearMap.ker (star.toLinearEquiv.toLinearMap - LinearMap.id)
  letI : CompleteSpace Self := hSelfComplete
  let chart (p : M) := extChartAt (𝓡 4) p
  let U (p : M) : Set M := (chart p).source
  have hOpen (p : M) : IsOpen (U p) := isOpen_extChartAt_source p
  have hOwn (p : M) : p ∈ U p := mem_extChartAt_source p
  have columns := OriginalScalarActualRegularChartColumnsSpanTheirNativeRows.the_original_scalar_actual_regular_chart_columns_span_their_native_rows S
  dsimp only at columns
  obtain ⟨b, _, hColumns⟩ := columns
  let j (p q : M) := mfderiv (𝓡 4) 𝓘(ℝ,Model 4) (fun x : M => chart p x) q
  let col (p : M) (i : Fin 6) (q : M) : V₂ :=
    WithLp.toLp 2 (fun k : Fin 6 =>
      b i ![j p q (e q (ASDGeometry.pairFirst k)), j p q (e q (ASDGeometry.pairSecond k))])
  let pack (x : X) : H₂ := (J x).val
  have hProbe (p : M) (i : Fin 6) (f : M → ℝ)
      (hf : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ((⊤ : ENat) : WithTop ENat) f)
      (hfCompact : HasCompactSupport f) (hfIn : tsupport f ⊆ U p) :
      ∃ x ∈ (univ : Set X), (fun q => pack x q) =ᵐ[μ]
        fun q => f q • project_coefficients (ε q) (col p i q) := by
    obtain ⟨a, ha, haCompact, haSource, haTarget, haRead⟩ :=
      (hColumns p).2 f i hf hfCompact hfIn
    obtain ⟨γ, β, x, _, hγSmooth, hγRead, _, hβProject, hβZero, _, hxRead, _⟩ :=
      hTest p a ha haCompact haTarget
    have hCInside : (chart p).symm '' tsupport a ⊆ U p := by
      rintro q ⟨z, hz, rfl⟩
      exact (chart p).map_target (haTarget hz)
    have hγCol (q : M) (hq : q ∈ U p) :
        readZero γ q = f q • col p i q := by
      ext k
      change γ q ![e q (ASDGeometry.pairFirst k), e q (ASDGeometry.pairSecond k)] = _
      rw [hγRead q hq, haRead (chart p q) ((chart p).map_source hq)]
      rw [(chart p).left_inv hq]
      change f q * b i (fun n => j p q (![e q (ASDGeometry.pairFirst k),
          e q (ASDGeometry.pairSecond k)] n)) =
        f q * b i ![j p q (e q (ASDGeometry.pairFirst k)),
          j p q (e q (ASDGeometry.pairSecond k))]
      congr 2
      funext n
      fin_cases n <;> rfl
    have hProjection := (OriginalScalarPhysicalHodgePreservesTheSameRegularSmoothTests.the_same_original_scalar_physical_hodge_preserves_the_same_regular_smooth_tests
      S γ hγSmooth).2.2.2.2.2
    have hRead (q : M) :
        readZero β.val q = f q • project_coefficients (ε q) (col p i q) := by
      by_cases hq : q ∈ U p
      · ext k
        change β.val q ![e q (ASDGeometry.pairFirst k), e q (ASDGeometry.pairSecond k)] = _
        rw [hβProject q]
        have hv := hProjection q k
        change ((1 / 2 : ℝ) • (γ q + hodge γ q))
            ![e q (ASDGeometry.pairFirst k), e q (ASDGeometry.pairSecond k)] =
          (readZero γ q k + ε q * readZero γ q (ASDGeometry.complementaryPair k)) / 2 at hv
        rw [hv, hγCol q hq]
        change (f q * col p i q k + ε q * (f q * col p i q (ASDGeometry.complementaryPair k))) / 2 =
          f q * ((col p i q k + ε q * col p i q (ASDGeometry.complementaryPair k)) / 2)
        ring
      · have hqC : q ∉ (chart p).symm '' tsupport a := fun hn => hq (hCInside hn)
        have hqf : f q = 0 :=
          Function.notMem_support.mp (fun hn => hq (hfIn (subset_tsupport f hn)))
        ext k
        change β.val q ![e q (ASDGeometry.pairFirst k), e q (ASDGeometry.pairSecond k)] = _
        rw [hβZero q hqC, hqf, zero_smul]
        rfl
    refine ⟨x, mem_univ x, ?_⟩
    change (fun q => (J x).val q) =ᵐ[μ] _
    rw [hxRead]
    filter_upwards [MemLp.coeFn_toLp β.property.2.2.2.2.1] with q hq
    exact hq.trans (hRead q)
  have hDense : DenseRange J := by
    apply dense_range_of_inner_separation
    intro z hz
    have hFixed : star z.val = z.val := by
      have hMem := z.property
      change star z.val - z.val = 0 at hMem
      exact sub_eq_zero.mp hMem
    have hFixedAE : ∀ᵐ q ∂μ, ∀ k : Fin 6,
        z.val q k = ε q * z.val q (ASDGeometry.complementaryPair k) := by
      have hr := hStarCoe z.val
      rw [hFixed] at hr
      exact hr
    have hIntegrals (x : X) (_ : x ∈ (univ : Set X)) :
        (∫ q, inner ℝ (z.val q) (pack x q) ∂μ) = 0 := by
      rw [← L2.inner_def]
      exact hz x
    have hWindow (p : M) : ∀ᵐ q ∂μ, q ∈ U p → z.val q = 0 := by
      have hSigma : IsSigmaCompact (U p) := by
        letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Model 4) M
        letI : LocallyCompactSpace (U p) := (hOpen p).locallyCompactSpace
        exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
      have hEach (i : Fin 6) : ∀ᵐ q ∂μ, q ∈ U p →
          inner ℝ (z.val q) (project_coefficients (ε q) (col p i q)) = 0 :=
        column_pairing_zero_of_actual_probes (𝓡 4) (hOpen p) hSigma pack univ
          (fun q => project_coefficients (ε q) (col p i q)) z.val (hProbe p i)
          (fun x hx _ => hIntegrals x hx)
      filter_upwards [ae_all_iff.mpr hEach, hFixedAE] with q hq hFix hIn
      exact inner_zero_of_projected_columns (ε q) (z.val q) (fun i => col p i q)
        hFix ((hColumns p).1 q hIn) (fun i => hq i hIn)
    have hzAE := countable_open_cover_ae_zero (fun q => z.val q) U hOpen hOwn hWindow
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hzAE, Lp.coeFn_zero V₂ (2 : ℝ≥0∞) μ] with q hq hZero
    exact hq.trans hZero.symm
  exact ⟨star, hInvol, hStarCoe, hStarRead, hSelfClosed, hXClosed, hXComplete,
    hSelfComplete, CTrace, J, δ, hTrace, hTraceNorm, hJRead, hδRead, hJNorm, hδNorm,
    hNorm, hCore, hDense, hTest⟩

end KnotHolonomy.ProofExecution20261113.OriginalScalarActualFullSelfDualGraphHasDenseZeroSlot

