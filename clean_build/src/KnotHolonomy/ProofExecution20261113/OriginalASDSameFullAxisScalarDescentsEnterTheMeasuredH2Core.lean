import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisCutoffsDescendAcrossTheActualAtlas
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullCoverH2ControlsTheActualPhysicalJets
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientLocalH1L4

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameFullAxisScalarDescentsEnterTheMeasuredH2Core

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1151:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_2a3db715bbee_B1151_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"


open KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisCutoffsDescendAcrossTheActualAtlas
open KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullCoverH2ControlsTheActualPhysicalJets
open KnotHolonomy.ProofExecution20261113.OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel

section Locality

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]

private theorem covariant_germ_zero
    (A : CovariantDerivative (𝓡 n) F V) (σ : (x : M) → V x) {x : M}
    (hσ : ∀ᶠ y in 𝓝 x, σ y = 0) : A σ x = 0 := by
  have hd₀ : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,F)) (Bundle.zeroSection F V) x :=
    Bundle.mdifferentiableAt_zeroSection (IB := 𝓡 n) ℝ V
  have hsec : (fun y => (⟨y,σ y⟩ : TotalSpace F V)) =ᶠ[𝓝 x] Bundle.zeroSection F V := by
    filter_upwards [hσ] with y hy
    change (⟨y,σ y⟩ : TotalSpace F V) = ⟨y,0⟩
    rw [hy]
  have hd := hd₀.congr_of_eventuallyEq hsec
  have ha := A.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hd hd₀
    (Filter.univ_mem : Set.univ ∈ 𝓝 x) hσ
  change A σ x = A (0 : (y : M) → V y) x at ha
  rw [ha, CovariantDerivative.zero, Pi.zero_apply]

private theorem jet_sections_zero_on_open
    (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)
    {p : ℕ} (T : CovariantSobolev.Tensor (n := n) (V := V) p)
    {O : Set M} (hO : IsOpen O) (hT : ∀ x ∈ O, T x = 0) :
    ∀ (k : ℕ) (X : Fin (CovariantSobolev.tensorRank p k) →
        CovariantSobolev.VectorField (n := n) (M := M)) (x : M), x ∈ O →
      CovariantSobolev.iteratedCovariantJet F g A T k X x = 0 := by
  intro k
  induction k with
  | zero =>
    intro X x hx
    simp [CovariantSobolev.iteratedCovariantJet, hT x hx]
  | succ k ih =>
    intro X x hx
    let Y := fun i : Fin (CovariantSobolev.tensorRank p k) => X i.succ
    let σ := CovariantSobolev.iteratedCovariantJet F g A T k Y
    have hσ : ∀ᶠ y in 𝓝 x, σ y = 0 :=
      Filter.eventually_of_mem (hO.mem_nhds hx) fun y hy => ih Y y hy
    have ha := covariant_germ_zero A σ hσ
    let z₀ : Fin (CovariantSobolev.tensorRank p (k+1)) := (0 : Fin (CovariantSobolev.tensorRank p k+1))
    change A σ x (X z₀ x) - (∑ i,
      CovariantSobolev.iteratedCovariantJet F g A T k
        (Function.update Y i (CovariantSobolev.leviCivitaFormula g (Y i) (X z₀))) x) = 0
    rw [ha, zero_apply, Finset.sum_eq_zero (fun _ _ => ih _ x hx), sub_zero]

private theorem weighted_jets_zero_on_open
    (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)
    {p r : ℕ} (b : Module.Basis (Fin r) ℝ F)
    (T : CovariantSobolev.Tensor (n := n) (V := V) p) {O : Set M}
    (hO : IsOpen O) (hT : ∀ x ∈ O, T x = 0) (j : ℕ) (x : M) (hx : x ∈ O) :
    CovariantSobolev.weightedJet F g A b (fun _ => 1) T j x = 0 := by
  apply WithLp.ofLp_injective 2
  funext a
  have hz : CovariantSobolev.jetAt F g A T j x (fun i =>
      CovariantSobolev.metricFrame g x (a.1 i)) = 0 :=
    jet_sections_zero_on_open g A T hO hT j _ x hx
  simp [CovariantSobolev.weightedJet, hz]

end Locality

run_cmd recordBoundary "ORIGINAL_NATIVE_JETS_ZERO_ON_OPEN_ZERO_GERM"

attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace
  originalCoverTensorDerivNormedGroup originalCoverTensorDerivNormedSpace

private abbrev M4 := Model 4
private abbrev V0 := OriginalCoverTensorSpace 0
private abbrev dir (i : Fin 4) : M4 := EuclideanSpace.single i (1 : ℝ)

section ScalarAnalysis
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000

private def ordinaryJetNorm (θ : M4 → V0) (z : M4) : ℝ :=
  ‖θ z‖ + (∑ i : Fin 4, ‖fderiv ℝ θ z (dir i)‖) +
    ∑ i : Fin 4, ∑ k : Fin 4, ‖fderiv ℝ (fun x => fderiv ℝ θ x (dir k)) z (dir i)‖

run_cmd recordBoundary "ORDINARY_JET_NORM_DEFINED"

private theorem ordinaryJetNorm_nonneg (θ : M4 → V0) (z : M4) :
    0 ≤ ordinaryJetNorm θ z := by
  exact add_nonneg (add_nonneg (norm_nonneg _)
    (Finset.sum_nonneg fun _ _ => norm_nonneg _))
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)

set_option maxHeartbeats 500000 in
private theorem ordinaryJetNorm_zero_off {θ : M4 → V0} {Q : Set M4}
    (hθ : tsupport θ ⊆ Q) (z : M4) (hz : z ∉ Q) :
    ordinaryJetNorm θ z = 0 := by
  have hnot : z ∉ tsupport θ := fun hm => hz (hθ hm)
  have h₀ : θ z = 0 := image_eq_zero_of_notMem_tsupport hnot
  have h₁ : fderiv ℝ θ z = 0 := fderiv_of_notMem_tsupport ℝ hnot
  have h₂ (k : Fin 4) : fderiv ℝ (fun x => fderiv ℝ θ x (dir k)) z = 0 :=
    fderiv_of_notMem_tsupport ℝ (fun hk => hnot (tsupport_fderiv_apply_subset ℝ (dir k) hk))
  have hx (i : Fin 4) : ‖fderiv ℝ θ z (dir i)‖ = 0 := by rw [h₁, zero_apply, norm_zero]
  have hxx (i k : Fin 4) :
      ‖fderiv ℝ (fun x => fderiv ℝ θ x (dir k)) z (dir i)‖ = 0 := by
    rw [h₂ k, zero_apply, norm_zero]
  simp only [ordinaryJetNorm, h₀, norm_zero, hx, hxx, Finset.sum_const_zero, add_zero]

run_cmd recordBoundary "ORDINARY_JET_NORM_ZERO_OFF_COMPACT"

private theorem lp_sum_le {ι : Type*} [Fintype ι] {μ : Measure M4}
    (f : ι → M4 → ℝ) : eLpNorm (fun z => ∑ i, f i z) 2 μ ≤ ∑ i, eLpNorm (f i) 2 μ := by
  have he : (fun z => ∑ i, f i z) = ∑ i, f i := by
    funext z
    simp only [Finset.sum_apply]
  rw [he]
  exact eLpNorm_sum_le (by norm_num)

private theorem lp_sum_norm_le {ι F : Type*} [Fintype ι] [NormedAddCommGroup F]
    {μ : Measure M4} (f : ι → M4 → F) (hf : ∀ i, AEStronglyMeasurable (f i) μ) :
    eLpNorm (fun z => ∑ i, ‖f i z‖) 2 μ ≤ ∑ i, eLpNorm (f i) 2 μ := by
  calc
    _ ≤ ∑ i, eLpNorm (fun z => ‖f i z‖) 2 μ := lp_sum_le _
    _ = _ := Finset.sum_congr rfl fun i _ => eLpNorm_norm (f i) (hf i)

private theorem continuous_jet_sum_lp {E : Type*} [NormedAddCommGroup E]
    {Q : Set M4} (hQ : IsCompact Q) (f : M4 → E)
    (D : Fin 4 → M4 → E) (DD : Fin 4 → Fin 4 → M4 → E)
    (hf : Continuous f) (hD : ∀ i, Continuous (D i)) (hDD : ∀ i k, Continuous (DD i k)) :
    let μ := (volume : Measure M4).restrict Q;
    let W := fun z => ‖f z‖ + (∑ i, ‖D i z‖) + ∑ i, ∑ k, ‖DD i k z‖;
    MemLp W 2 μ ∧ eLpNorm W 2 μ ≤
      eLpNorm f 2 μ + (∑ i, eLpNorm (D i) 2 μ) + ∑ i, ∑ k, eLpNorm (DD i k) 2 μ := by
  let μ := (volume : Measure M4).restrict Q
  let x₀ : M4 → ℝ := fun z => ‖f z‖
  let x₁ : M4 → ℝ := fun z => ∑ i, ‖D i z‖
  let x₂ : M4 → ℝ := fun z => ∑ i, ∑ k, ‖DD i k z‖
  let W := (x₀+x₁)+x₂
  have hcont : Continuous W :=
    (hf.norm.add (continuous_finsetSum Finset.univ fun i _ => (hD i).norm)).add
      (continuous_finsetSum Finset.univ fun i _ =>
        continuous_finsetSum Finset.univ fun k _ => (hDD i k).norm)
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hQ.measure_lt_top.ne
  obtain ⟨b,hb⟩ := hQ.bddAbove_image hcont.norm.continuousOn
  have hmem : MemLp W 2 μ :=
    MemLp.of_bound hcont.aestronglyMeasurable b
      ((ae_restrict_mem hQ.measurableSet).mono fun z hz => hb ⟨z,hz,rfl⟩)
  change MemLp W 2 μ ∧ eLpNorm W 2 μ ≤ _
  refine ⟨hmem,?_⟩
  have hLp₀ : eLpNorm x₀ 2 μ = eLpNorm f 2 μ := eLpNorm_norm f hf.aestronglyMeasurable
  have hLp₁ : eLpNorm x₁ 2 μ ≤ ∑ i, eLpNorm (D i) 2 μ :=
    lp_sum_norm_le D (fun i => (hD i).aestronglyMeasurable)
  have hLp₂ : eLpNorm x₂ 2 μ ≤ ∑ i, ∑ k, eLpNorm (DD i k) 2 μ := by
    calc
      _ ≤ ∑ i, eLpNorm (fun z => ∑ k, ‖DD i k z‖) 2 μ := lp_sum_le _
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        lp_sum_norm_le (DD i) (fun k => (hDD i k).aestronglyMeasurable)
  have h01 : eLpNorm (x₀+x₁) 2 μ ≤ eLpNorm x₀ 2 μ + eLpNorm x₁ 2 μ :=
    eLpNorm_add_le (by norm_num)
  have h012 : eLpNorm W 2 μ ≤ eLpNorm (x₀+x₁) 2 μ + eLpNorm x₂ 2 μ :=
    eLpNorm_add_le (by norm_num)
  exact h012.trans (add_le_add (h01.trans (add_le_add hLp₀.le hLp₁)) hLp₂)

run_cmd recordBoundary "LP_SUM_OF_ACTUAL_NORMS"

set_option maxHeartbeats 900000 in
private theorem ordinary_jet_lp (θ : M4 → V0) (hθ : ContDiff ℝ ∞ θ)
    {Q : Set M4} (hQ : IsCompact Q) :
    MemLp (ordinaryJetNorm θ) 2 (volume.restrict Q) ∧
    eLpNorm (ordinaryJetNorm θ) 2 (volume.restrict Q) ≤
      eLpNorm θ 2 (volume.restrict Q) +
        (∑ i : Fin 4, eLpNorm (fun z => fderiv ℝ θ z (dir i)) 2 (volume.restrict Q)) +
        ∑ i : Fin 4, ∑ k : Fin 4,
          eLpNorm (fun z => fderiv ℝ (fun x => fderiv ℝ θ x (dir k)) z (dir i))
            2 (volume.restrict Q) := by
  let D : Fin 4 → M4 → V0 := fun i z => fderiv ℝ θ z (dir i)
  let DD : Fin 4 → Fin 4 → M4 → V0 := fun i k z => fderiv ℝ (D k) z (dir i)
  have d₁ (i : Fin 4) : ContDiff ℝ ∞ (D i) :=
    (hθ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have d₂ (i k : Fin 4) : ContDiff ℝ ∞ (DD i k) :=
    ((d₁ k).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact continuous_jet_sum_lp hQ θ D DD hθ.continuous
    (fun i => (d₁ i).continuous) (fun i k => (d₂ i k).continuous)

run_cmd recordBoundary "ORDINARY_COVER_SUPPORT_AND_L2_TRIANGLE"

set_option maxHeartbeats 500000 in
private theorem squared_lintegral_eq {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (f : X → E) (hf : AEStronglyMeasurable f μ) :
    (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ) = eLpNorm f 2 μ ^ 2 := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num) hf
  simpa [ENNReal.ofReal_pow, ofReal_norm] using h.symm

private theorem square_le_iff {a b : ℝ≥0∞} : a^2 ≤ b^2 ↔ a ≤ b := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast]
  apply ENNReal.rpow_le_rpow_iff
  norm_num

private theorem sqrt_square (m : ℝ≥0∞) : (m ^ (1/2 : ℝ))^2 = m := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem squared_cover_integral_controls_norm
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (F : X → E) (hF : AEStronglyMeasurable F μ)
    (Q : Set M4) (hQ : MeasurableSet Q) (f : M4 → ℝ≥0∞)
    (W : M4 → ℝ) (hW : MemLp W 2 (volume.restrict Q))
    (m a : ℝ) (ha : 0 ≤ a)
    (hW₀ : ∀ z ∈ Q, 0 ≤ W z)
    (hcomp : (∫⁻ x, ENNReal.ofReal (‖F x‖ ^ 2) ∂μ) ≤
      ENNReal.ofReal m * ∫⁻ z in Q, f z)
    (hbound : ∀ z ∈ Q, f z ≤ ENNReal.ofReal (a * W z)^2) :
    eLpNorm F 2 μ ≤ (ENNReal.ofReal m ^ (1/2 : ℝ) * ENNReal.ofReal a) *
      eLpNorm W 2 (volume.restrict Q) := by
  apply square_le_iff.mp
  rw [← squared_lintegral_eq μ F hF, mul_pow, mul_pow, sqrt_square,
    ← squared_lintegral_eq (volume.restrict Q) W hW.aestronglyMeasurable, mul_assoc]
  apply hcomp.trans
  apply mul_le_mul' le_rfl
  calc
    _ ≤ ∫⁻ z in Q, (ENNReal.ofReal a)^2 * ENNReal.ofReal (‖W z‖^2) := by
      apply setLIntegral_mono' hQ
      intro z hz
      convert hbound z hz using 1
      rw [Real.norm_of_nonneg (hW₀ z hz), ENNReal.ofReal_mul ha, mul_pow,
        ENNReal.ofReal_pow (hW₀ z hz)]
    _ = _ := lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

end ScalarAnalysis
run_cmd recordBoundary "L2_FROM_LITERAL_SQUARED_INTEGRAL"



private theorem original_volume_transfer_on_chart
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    let P := ASDGeometry.Complement S.completion;
    letI : MeasurableSpace P := borel P;
    ∀ (s : Completion.Surface disk) (Q : Set M4), IsCompact Q →
      Q ⊆ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
      ∃ m : ℝ, 0 < m ∧
      ∀ (F : P → ℝ≥0∞), AEMeasurable F S.measure →
      ∀ (f : M4 → ℝ≥0∞),
        (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart,
          f z.val = F (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) →
        (∀ z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart,
          z ∉ Q → f z = 0) →
        (∀ p : P, p.val ∉ (S.atlas.charts s).chart.chart.target → F p = 0) →
        (∫⁻ p, F p ∂S.measure) ≤ ENNReal.ofReal m * ∫⁻ z in Q, f z := by
  classical
  let P := ASDGeometry.Complement S.completion
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  dsimp only
  intro s Q hQ hQU
  by_cases hP : Nonempty P
  · let q : P := Classical.choice hP
    have hQD : Q ⊆ ASDGeometry.uniformizingSource S.completion ν (S.metricData.normalCharts s) := by
      simpa only [hGeom.atlasReduction.1 s] using hQU
    have hb := original_same_native_integral_le_compact_cover_integral S.completion ν hGeom.metric.1
      S.metricData hGeom.metric.2.1 S.measure hGeom.volume s q Q hQ hQD
    rw [← hGeom.atlasReduction.1 s] at hb
    obtain ⟨m,hm,hmb⟩ := hb
    refine ⟨m,hm,?_⟩
    intro F hF f hf hz hF₀
    let e := originalComplementAdaptedChart S.completion (S.atlas.charts s).chart q
    have hind : e.target.indicator F = F := by
      funext x
      by_cases hx : x ∈ e.target
      · exact Set.indicator_of_mem hx _
      · have hx' : x.val ∉ (S.atlas.charts s).chart.chart.target := by
          rw [original_complement_adapted_chart_target] at hx
          exact hx
        rw [Set.indicator_of_notMem hx, hF₀ x hx']
    calc
      _ = ∫⁻ p, e.target.indicator F p ∂S.measure := by rw [hind]
      _ = ∫⁻ p in e.target, F p ∂S.measure := lintegral_indicator e.open_target.measurableSet _
      _ ≤ _ := hmb F hF f hf hz
  · letI : IsEmpty P := not_nonempty_iff.mp hP
    refine ⟨1,one_pos,?_⟩
    intro F _ f _ _ _
    have hz : (S.measure : Measure P) = 0 := Measure.eq_zero_of_isEmpty _
    rw [hz, lintegral_zero_measure]
    exact zero_le

run_cmd recordBoundary "ORIGINAL_GLOBAL_VOLUME_FROM_SAME_ADAPTED_CHART"


theorem the_actual_smooth_full_axis_scalar_value_has_its_same_native_H2_core_and_norm_bound :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  let μ := S.measure;
  ∀ hGeom : S.GeometryConditions,
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
    ∀ Q : Set (Model 4), IsCompact Q → Q ⊆ U →
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
      ∀ (θ : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) ad),
        ContDiff ℝ ∞ θ → tsupport θ ⊆ Q →
        (∀ (j : ℤ) (z : Model 4) (v : Fin 0 → Model 4),
          θ (ASDAdjoint.deckCoordinates ν j z)
            (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (v o)) =
          C.isotropy j (θ z v)) →
        let V := (volume : Measure (Model 4)).restrict Q;
        let native := actualOriginalCoverTensorDescend S hGeom s 0 θ;
        ∃ a : Core, a.val.val = native ∧
          ∀ j : Fin 3,
            eLpNorm (CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) native j.val) 2 μ ≤
              A * (eLpNorm θ 2 V +
                (∑ i : Fin 4, eLpNorm (fun z => fderiv ℝ θ z (dir i)) 2 V) +
                ∑ i : Fin 4, ∑ k : Fin 4,
                  eLpNorm (fun z => fderiv ℝ (fun x => fderiv ℝ θ x (dir k)) z (dir i)) 2 V)
 := by
  classical
  intro K disk ν omega S
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  dsimp only
  intro hGeom hAdj hTan s Q hQ hQU
  let C := S.atlas.charts s
  let U := ASDGeometry.uniformizingSource G ν C.chart
  let phi := ASDGeometry.uniformizingMap G ν C.chart
  have hpoint := actual_full_axis_scalar_cover_controls_the_same_three_physical_jets_on_compacts S hGeom s
  obtain ⟨a,ha,hab⟩ := hpoint Q hQ hQU
  obtain ⟨m,hm,hmcomp⟩ := original_volume_transfer_on_chart S hGeom s Q hQ hQU
  let bA : ℝ≥0∞ := ENNReal.ofReal m ^ (1/2 : ℝ) * ENNReal.ofReal a
  have hA : bA ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  refine ⟨bA,hA,?_⟩
  intro θ hθ hQθ hDeck
  let T := actualOriginalCoverTensorDescend S hGeom s 0 θ
  let A := phi '' tsupport θ
  have hComp : HasCompactSupport θ := hQ.of_isClosed_subset (isClosed_tsupport θ) hQθ
  obtain ⟨hAc,hTzero,hTs,hTorb,hread⟩ :=
    the_same_full_axis_equivariant_scalar_cutoff_descends_and_is_smooth_in_the_actual_atlas
      S hGeom s θ hθ hComp (hQθ.trans hQU) hDeck
  have hTread (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Fin 0 → M4) :=
    (hread z v).symm
  have hTmeas := the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
    S hAdj hTan 0 T hTs (fun _ => 1) (measurable_const : Measurable (fun _ : P => (1 : ℝ)))
  have hChart (p : P) (hp : p.val ∉ C.chart.chart.target) : p.val ∉ A := by
    rintro ⟨z,hz,hzp⟩
    apply hp
    rw [← hzp]
    exact C.chart.chart.map_source (hQU (hQθ hz))
  let Jt := fun j : ℕ => CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
    S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j
  have hJetsOff (j : ℕ) (p : P) (hp : p.val ∉ C.chart.chart.target) : Jt j p = 0 :=
    weighted_jets_zero_on_open S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
      T ((hAc.isClosed.preimage continuous_subtype_val).isOpen_compl)
      hTzero j p (hChart p hp)
  obtain ⟨hWmem,hWnorm⟩ := ordinary_jet_lp θ hθ hQ
  have hJ (j : Fin 3) :
      MemLp (Jt j.val) 2 S.measure ∧
      eLpNorm (Jt j.val) 2 S.measure ≤ bA * eLpNorm (ordinaryJetNorm θ) 2 (volume.restrict Q) := by
    have hjmeas : AEStronglyMeasurable (Jt j.val) S.measure := by
      let Jet := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 j.val
      letI : MeasurableSpace Jet := borel Jet
      letI : BorelSpace Jet := ⟨rfl⟩
      have hmj : @Measurable P Jet (borel P) (borel Jet) (Jt j.val) := hTmeas j.val
      exact hmj.aestronglyMeasurable
    let F : P → ℝ≥0∞ := fun p => ENNReal.ofReal (‖Jt j.val p‖^2)
    have hF : AEMeasurable F S.measure := (hjmeas.norm.aemeasurable.pow_const 2).ennreal_ofReal
    let f : M4 → ℝ≥0∞ := fun z =>
      if hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart then
        F (ASDAdjoint.coverPoint ν C.chart ⟨z,hz⟩) else 0
    have hf (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) :
        f z.val = F (ASDAdjoint.coverPoint ν C.chart z) := by simp only [f,dite_eq_left z.property]
    have hout (z : M4) (_ : z ∈ U) (hzQ : z ∉ Q) : f z = 0 := by
      by_cases hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
      · have hsingleton : ({z} : Set M4) ⊆ U := Set.singleton_subset_iff.mpr hz.1
        obtain ⟨a',ha',ha'b⟩ := hpoint {z} isCompact_singleton hsingleton
        have hb : ‖Jt j.val (ASDAdjoint.coverPoint ν C.chart ⟨z,hz⟩)‖ ≤
            a' * ordinaryJetNorm θ z :=
          ha'b T θ hTs hθ.contDiffOn hTread j ⟨z,hz⟩ (Set.mem_singleton z)
        rw [ordinaryJetNorm_zero_off hQθ z hzQ, mul_zero] at hb
        have hzero : Jt j.val (ASDAdjoint.coverPoint ν C.chart ⟨z,hz⟩) = 0 :=
          norm_le_zero_iff.mp hb
        rw [hf ⟨z,hz⟩]
        simp [F, hzero]
      · simp only [f,dite_eq_right hz]
    have hFin (p : P) (hp : p.val ∉ C.chart.chart.target) : F p = 0 := by
      simp [F, hJetsOff j.val p hp]
    have hcomp := hmcomp F hF f hf hout hFin
    have hinside (z : M4) (hzQ : z ∈ Q) :
        f z ≤ ENNReal.ofReal (a * ordinaryJetNorm θ z)^2 := by
      by_cases hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
      · have hb : ‖Jt j.val (ASDAdjoint.coverPoint ν C.chart ⟨z,hz⟩)‖ ≤
            a * ordinaryJetNorm θ z :=
          hab T θ hTs hθ.contDiffOn hTread j ⟨z,hz⟩ hzQ
        rw [hf ⟨z,hz⟩]
        change ENNReal.ofReal (‖Jt j.val (ASDAdjoint.coverPoint ν C.chart ⟨z,hz⟩)‖^2) ≤ _
        rw [ENNReal.ofReal_pow (norm_nonneg _)]
        exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal hb) 2
      · simp only [f,dite_eq_right hz,zero_le]
    have hL2 := squared_cover_integral_controls_norm S.measure (Jt j.val) hjmeas
      Q hQ.measurableSet f (ordinaryJetNorm θ) hWmem m a ha.le
      (fun z _ => ordinaryJetNorm_nonneg θ z) hcomp hinside
    refine ⟨?_,hL2⟩
    exact lt_of_le_of_lt hL2 (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hA hWmem.ne))
  let inner : CovariantSobolev.SmoothFiniteNormCore ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val ASDDomains.coefficientBasis S.measure (fun _ => 1) 0 2 :=
    ⟨T,hTs,fun j => (hJ j).1⟩
  let core : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 0 2 := ⟨inner,hTorb⟩
  refine ⟨core,rfl,?_⟩
  intro j
  exact (hJ j).2.trans (mul_le_mul' le_rfl hWnorm)

run_cmd recordBoundary "SAME_ORIGINAL_H2_CORE_AND_ITS_THREE_NORMS"
#print axioms the_actual_smooth_full_axis_scalar_value_has_its_same_native_H2_core_and_norm_bound
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDSameFullAxisScalarDescentsEnterTheMeasuredH2Core
