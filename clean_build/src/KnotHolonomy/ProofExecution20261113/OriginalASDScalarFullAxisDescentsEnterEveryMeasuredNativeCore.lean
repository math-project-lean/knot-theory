import KnotHolonomy.ProofExecution20261113.OriginalASDSameFullAxisScalarDescentsEnterTheMeasuredH2Core
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisCutoffsDescendAcrossTheActualAtlas
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisDescentsEnterEveryMeasuredNativeCore

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1432:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_48903bc628ec_B1432_BOUNDARIES.log" .append fun out => do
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

private abbrev M4 := Model 4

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


private abbrev axis (i : Fin 4) : M4 := EuclideanSpace.single i (1 : ℝ)

private def orderedJet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (word : List (Fin 4)) (f : M4 → F) : M4 → F :=
  word.foldr (fun i g x => fderiv ℝ g x (axis i)) f

private theorem orderedJet_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M4 → F} (hf : ContDiff ℝ ∞ f) (w : List (Fin 4)) :
    ContDiff ℝ ∞ (orderedJet w f) := by
  induction w with
  | nil => exact hf
  | cons i w ih =>
    exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem orderedJet_sum_lp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) {Q : Set M4} (hQ : IsCompact Q) {f : M4 → F} (hf : ContDiff ℝ ∞ f) :
    let flat := (volume : Measure M4).restrict Q
    let H (z : M4) := ∑ j : Fin (k+1), ∑ a : Fin j.val → Fin 4, ‖orderedJet (List.ofFn a) f z‖
    MemLp H 2 flat ∧ eLpNorm H 2 flat ≤
      ∑ j : Fin (k+1), ∑ a : Fin j.val → Fin 4, eLpNorm (orderedJet (List.ofFn a) f) 2 flat := by
  intro flat H
  let u (j : Fin (k+1)) (a : Fin j.val → Fin 4) := orderedJet (List.ofFn a) f
  have hSmooth (j : Fin (k+1)) (a : Fin j.val → Fin 4) : Continuous (u j a) :=
    (orderedJet_smooth hf (List.ofFn a)).continuous
  have hCont : Continuous H := by
    change Continuous (fun z => ∑ j : Fin (k+1), ∑ a : Fin j.val → Fin 4, ‖u j a z‖)
    exact continuous_finsetSum _ (fun j _ => continuous_finsetSum _ (fun a _ => (hSmooth j a).norm))
  letI : IsFiniteMeasure flat :=
    isFiniteMeasure_restrict.mpr (ne_of_lt (hQ.measure_lt_top (μ := (volume : Measure M4))))
  obtain ⟨M,hM⟩ := hQ.exists_bound_of_continuousOn hCont.continuousOn
  have hMem : MemLp H 2 flat := MemLp.of_bound hCont.aestronglyMeasurable M
    ((ae_restrict_mem hQ.measurableSet).mono hM)
  refine ⟨hMem,?_⟩
  calc
    _ ≤ ∑ j : Fin (k+1), eLpNorm (fun z => ∑ a : Fin j.val → Fin 4, ‖u j a z‖) 2 flat :=
      lp_sum_le _
    _ ≤ _ := Finset.sum_le_sum (fun j _ =>
      lp_sum_norm_le (u j) (fun a => (hSmooth j a).aestronglyMeasurable))

run_cmd recordBoundary "ALL_LITERAL_ORDERED_EUCLIDEAN_DERIVATIVES_IN_THE_SAME_FLAT_L2"
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_actual_compact_full_axis_scalar_descents_enter_the_same_native_core_at_every_order :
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
    let V := Model 4;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let phi := ASDGeometry.uniformizingMap G ν C.chart;
    let Z := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    let pc := fun z : Z => ASDAdjoint.coverPoint ν C.chart z;
    let Fc := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => V) ad;
    let A := EuclideanSpace ℝ (TensorHSReadout.Index 4 (Module.finrank ℝ ad) 0);
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let d := fun (i : Fin 4) (f : V → A) (x : V) => fderiv ℝ f x (dir i);
    let iter := fun (word : List (Fin 4)) (f : V → A) => word.foldr d f;
    ∀ Q : Set V, IsCompact Q → Q ⊆ U →
      let flat := (volume : Measure V).restrict Q;
      ∃ m : ℝ≥0∞, 0 < m ∧ m ≠ ⊤ ∧
      ∀ (k : ℕ) (coord : Fc →L[ℝ] A) (θ : V → Fc),
        ContDiff ℝ ∞ θ → tsupport θ ⊆ Q →
        (∀ (j : ℤ) (z : V) (a : Fin 0 → V),
          θ (ASDAdjoint.deckCoordinates ν j z)
            (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (a o)) =
          C.isotropy j (θ z a)) →
        let T := actualOriginalCoverTensorDescend S hGeom s 0 θ;
        let Jt := fun l => CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T l;
        let h := fun (z : V) =>
          ∑ l : Fin (k + 1), ∑ a : Fin l.val → Fin 4, ‖iter (List.ofFn a) (coord ∘ θ) z‖;
        (∀ (l : Fin (k + 1)) (z : Z), z.val ∉ Q → Jt l.val (pc z) = 0) →
        ∀ D : ℝ, 0 ≤ D →
          (∀ (l : Fin (k + 1)) (z : Z), z.val ∈ Q →
            ‖Jt l.val (pc z)‖ ≤ D * h z.val) →
        let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 k;
        ∃ a : Core, a.val.val = T ∧
          (∀ (z : Z) (v : Fin 0 → V),
            C.fiberIsometry z (a.val.val (pc z)
              (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))) = θ z.val v) ∧
          (∀ (l : Fin (k + 1)) (q : P), q.val ∉ phi '' Q → Jt l.val q = 0) ∧
          ∀ l : Fin (k + 1),
            eLpNorm (Jt l.val) 2 μ ≤
              m * ENNReal.ofReal D *
                ∑ j : Fin (k + 1), ∑ a : Fin j.val → Fin 4,
                  eLpNorm (iter (List.ofFn a) (coord ∘ θ)) 2 flat := by
  classical
  intro K disk ν omega S G P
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
  intro E J g Aref Dref b ad μ hGeom Adj Tan AdjMap TanMap hAdj hTan s
    C V U phi Z pc Fc A dir d iter Q hQ hQU flat
  obtain ⟨mass,hMass,hMassComp⟩ := original_volume_transfer_on_chart S hGeom s Q hQ hQU
  let m := ENNReal.ofReal mass ^ (1/2 : ℝ)
  have hM : 0 < m := by
    apply lt_of_le_of_ne zero_le
    intro he
    have h : m ^ 2 = 0 := by rw [← he]; simp
    rw [show m ^ 2 = ENNReal.ofReal mass from sqrt_square _] at h
    exact (ENNReal.ofReal_pos.mpr hMass).ne' h
  have hMtop : m ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  refine ⟨m,hM,hMtop,?_⟩
  run_tac liftM (recordBoundary "FIXED_POSITIVE_FINITE_FACTOR_FROM_THE_ACTUAL_NATIVE_VOLUME")
  intro k coord θ hθ hQθ hDeck T Jt h hOff D hD hInside Core
  let Spt := phi '' tsupport θ
  have hComp : HasCompactSupport θ := hQ.of_isClosed_subset (isClosed_tsupport θ) hQθ
  obtain ⟨hSpt,hZero,hTs,hTorb,hRead⟩ :=
    the_same_full_axis_equivariant_scalar_cutoff_descends_and_is_smooth_in_the_actual_atlas
      S hGeom s θ hθ hComp (hQθ.trans hQU) hDeck
  have hJetsZero (j : ℕ) (q : P) (hq : q.val ∉ Spt) : Jt j q = 0 :=
    weighted_jets_zero_on_open g Dref.val b T
      ((hSpt.isClosed.preimage continuous_subtype_val).isOpen_compl) hZero j q hq
  have hQimage : Spt ⊆ phi '' Q := Set.image_mono hQθ
  have hQtarget : Spt ⊆ C.chart.chart.target := by
    rintro _ ⟨z,hz,rfl⟩
    exact C.chart.chart.map_source (hQU (hQθ hz))
  have hTmeas :=
    the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
      S hAdj hTan 0 T hTs (fun _ => 1) (measurable_const : Measurable (fun _ : P => (1 : ℝ)))
  run_tac liftM (recordBoundary "SAME_DESCENT_MEASURABLE_AND_ALL_NATIVE_JETS_ZERO_OFF_IMAGE")
  have hOrd : ContDiff ℝ ∞ (coord ∘ θ) := coord.contDiff.comp hθ
  obtain ⟨hMem,hNorm⟩ := orderedJet_sum_lp k hQ hOrd
  have hNonneg (z : V) : 0 ≤ h z :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  have hJ (j : Fin (k+1)) :
      MemLp (Jt j.val) 2 μ ∧ eLpNorm (Jt j.val) 2 μ ≤ m * ENNReal.ofReal D * eLpNorm h 2 flat := by
    have hjmeas : AEStronglyMeasurable (Jt j.val) μ := by
      let Jet := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 j.val
      letI : MeasurableSpace Jet := borel Jet
      letI : BorelSpace Jet := ⟨rfl⟩
      have hmj : @Measurable P Jet (borel P) (borel Jet) (Jt j.val) := hTmeas j.val
      exact hmj.aestronglyMeasurable
    let F : P → ENNReal := fun q => ENNReal.ofReal (‖Jt j.val q‖^2)
    have hF : AEMeasurable F μ := (hjmeas.norm.aemeasurable.pow_const 2).ennreal_ofReal
    let f : V → ENNReal := fun z => if hz : z ∈ Z then F (pc ⟨z,hz⟩) else 0
    have hTrace (z : Z) : f z.val = F (pc z) := by simp only [f,dite_eq_left z.property]
    have hOut (z : V) (_ : z ∈ U) (hzQ : z ∉ Q) : f z = 0 := by
      by_cases hz : z ∈ Z
      · rw [hTrace ⟨z,hz⟩]
        simp only [F,hOff j ⟨z,hz⟩ hzQ,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),ENNReal.ofReal_zero]
      · simp only [f,dite_eq_right hz]
    have hFOut (q : P) (hq : q.val ∉ C.chart.chart.target) : F q = 0 := by
      simp [F,hJetsZero j.val q (fun h => hq (hQtarget h))]
    have hComp := hMassComp F hF f hTrace hOut hFOut
    have hB (z : V) (hzQ : z ∈ Q) : f z ≤ ENNReal.ofReal (D * h z)^2 := by
      by_cases hz : z ∈ Z
      · rw [hTrace ⟨z,hz⟩]
        change ENNReal.ofReal (‖Jt j.val (pc ⟨z,hz⟩)‖^2) ≤ _
        rw [ENNReal.ofReal_pow (norm_nonneg _)]
        exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hInside j ⟨z,hz⟩ hzQ)) 2
      · simp only [f,dite_eq_right hz,zero_le]
    have hLp := squared_cover_integral_controls_norm μ (Jt j.val) hjmeas Q hQ.measurableSet f
      h hMem mass D hD (fun z _ => hNonneg z) hComp hB
    have hFin : m * ENNReal.ofReal D * eLpNorm h 2 flat ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top hMtop ENNReal.ofReal_ne_top) hMem.ne
    exact ⟨lt_of_le_of_lt hLp (lt_top_iff_ne_top.mpr hFin), hLp⟩
  let inner : CovariantSobolev.SmoothFiniteNormCore ad g Dref.val b μ (fun _ => 1) 0 k :=
    ⟨T,hTs,fun j => (hJ j).1⟩
  let core : Core := ⟨inner,hTorb⟩
  refine ⟨core,rfl,hRead,?_,?_⟩
  · intro l q hq
    exact hJetsZero l.val q (fun hm => hq (hQimage hm))
  · intro l
    exact (hJ l).2.trans (mul_le_mul' le_rfl hNorm)

run_cmd recordBoundary "ORIGINAL_ALL_ORDER_ORBIFOLD_CORE_EXACT_READ_AND_PHYSICAL_L2"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisDescentsEnterEveryMeasuredNativeCore
