import KnotHolonomy.ProofExecution20261113.OriginalASDClosedExtendedScalarLaplacianHasTrivialActualKernel
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakParallelGraphHasItsActualLocalNormLimits
import KnotHolonomy.ProofExecution20261113.OriginalCompactNativeBlowupIsConnectedOverItsActualPuncturedShell
import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedComplementPreservesNativeCoreConnectedness
import KnotHolonomy.ProofExecution20261113.OriginalFourBallL1GradientLimitIsTheActualConstantMean
import KnotHolonomy.ProofExecution20261113.OriginalASDExtendedScalarVanishesFromItsActualLocalConstantNorms
import KnotHolonomy.ProofExecution20261113.OriginalASDSameCartanExtensionPreservesTheReferenceScalarIndex

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8500000
set_option debug.skipKernelTC false
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
namespace KnotHolonomy.ProofExecution20261113.OriginalASDReferenceExtendedWeakGradientHasTrivialKernel

universe u v


set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 250000
open _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1373:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_61e181b968f2_B1373_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  S.GeometryConditions → S.BoundaryIsFlat →
  S.EndWeightConditions (fun e : Bool => e = false) →
  let P := ASDGeometry.Complement S.completion;
  letI := S.completion.ambientCharts;
  letI := S.completion.ambientManifold;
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
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : MeasurableSpace P := borel P;
  let Adj := ASDAdjoint.AdjointModel;
  let AdjV := ASDAdjoint.Fiber S.bundle;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := Adj →L[ℝ] Adj;
  let TanMap := Model 4 →L[ℝ] Model 4;
  let preferredAdj := fun a q : P =>
    ((trivializationAt Adj AdjV q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV a).symmL ℝ q);
  let fixedAdj := fun a q : P =>
    ((trivializationAt Adj AdjV a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV q).symmL ℝ q);
  let preferredTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan a).symmL ℝ q);
  let fixedTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
    (∀ a : P,
      @Measurable P AdjMap (borel P) (borel AdjMap) (preferredAdj a) ∧
      @Measurable P AdjMap (borel P) (borel AdjMap) (fixedAdj a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (preferredTan a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
    (∀ s : Completion.Surface disk, ∃ f : Model 4 → ℝ,
      ContDiffOn ℝ ∞ f
        (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) ∧
      (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart,
        f z.val = S.weight (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) ∧
      (∀ (k : ℤ) (z : Model 4),
        z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
        f (ASDAdjoint.deckCoordinates ν k z) = f z) ∧
      (∀ z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart, 0 < f z))
    →
  let W := fun (degree k : ℕ) => ASDDomains.Sobolev S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint degree k;
  let Tensor := fun k : ℕ => ASDAdjoint.CovariantTensor S.bundle k;
  let Phys := fun (k j : ℕ) (φ : P → ℝ) (x : W k j) (c : Tensor k) =>
    ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint k j φ x c;
  let cyl := UnitS3 × Completion.PositiveTime;
  let off := fun e (z : cyl) => ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk);
  let g := S.metricData.metric;
  let ad := ASDAdjoint.AdjointModel;
  ∀ (region : Bool → Set P) (r : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = q) →
    (∀ e (z : cyl) (hz : off e z), 1 < z.2.val → r e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
    (∀ e, Measurable (r e)) →
    let Aref := S.reference.val.val;
    let Dref := S.nativeAdjoint;
    ∀ (X : Type v) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      (encX : X ≃ₜ W 0 2) (readX : X → Tensor 0),
      (∀ x, Phys 0 2 S.weight (encX x) (readX x)) →
      (∀ x y (c : ℝ), readX (x+c•y) = readX x+c•readX y) →
      ∀ (ζ : ASDAdjoint.CovariantTensor S.bundle 0),
        ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
          (fun q => (⟨q,ζ q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber S.bundle))) (region false) →
        (∀ q ∈ region false, ∀ i : Fin 4,
          CovariantSobolev.jetAt ad g S.nativeAdjoint.val ζ 1 q
            ![CovariantSobolev.tangentFrame q i] = 0) →
        (∀ q ∈ region false, ‖ζ q 0‖ = 1) →
      let μ := S.measure;
      let b := ASDDomains.coefficientBasis;
      let D := WithLp 2 (X × ℝ);
      ∀ (χR : P → ℝ),
        (∀ q ∉ region false, χR q = 0) →
        (∀ (z : cyl) (hz : off false z), 1 < z.2.val →
          χR (ASDGeometry.endPoint S.completion false z hz) = Real.smoothTransition (z.2.val-2)) →
      let cR : Tensor 0 := fun p => χR p • ζ p;
      let rA := ASDDomains.coefficientDimension;
      let GradF := EuclideanSpace ℝ (Fin (4 * rA));
      let Mid := Lp GradF 2 μ;
      let Core := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas g μ Aref Dref 0 2;
      let GradJ := fun (z : Tensor 0) =>
        CovariantSobolev.weightedJet Adj g Dref.val b (fun _ => 1) z (1 : ℕ);
      let grad := fun (z : Tensor 0) (q : P) =>
        KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.originalScalarGradientCoefficientIsometry rA (GradJ z q);
      let liftCore := fun (a : Core) => encX.symm
        (ASDDomains.ofCore S.bundle S.adjoint S.atlas g μ Aref Dref 0 2 a);
      CovariantSobolev.SmoothTensor Adj cR →
      ∀ (dRefExt : D →L[ℝ] Mid),
        (∀ (t : Core) (c : ℝ), (fun q : P => dRefExt (WithLp.toLp 2 (liftCore t,c)) q) =ᵐ[μ]
          grad ((fun q => S.weight q • t.val.val q) + c • cR)) →
        Function.Injective dRefExt


run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"

private theorem actual_scalar_first_jet_coordinates
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (g : ASDGeometry.Metric G)
      (D : CovariantDerivative (𝓡 4) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))
      (T : ASDAdjoint.CovariantTensor E 0) (q : ASDGeometry.Complement G),
      let ad := ASDAdjoint.AdjointModel
      let b := ASDDomains.coefficientBasis
      let r := ASDDomains.coefficientDimension
      let R := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q b
      ∀ i : CovariantSobolev.JetIndex (n := 4) (r := r) 0 1,
        CovariantSobolev.weightedJet ad g D b (fun _ => 1) T 1 q i =
          R (D (fun p => T p 0) q (CovariantSobolev.metricFrame g q (i.1 ⟨0,by decide⟩))) i.2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  dsimp only
  intro g D T q
  let ad := ASDAdjoint.AdjointModel
  let b := ASDDomains.coefficientBasis
  let R := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q b
  intro i
  let j₀ : Fin (CovariantSobolev.tensorRank 0 1) := ⟨0,by decide⟩
  let v := CovariantSobolev.metricFrame g q (i.1 j₀)
  let slots : Fin (CovariantSobolev.tensorRank 0 1) → TangentSpace (𝓡 4) q :=
    fun j => CovariantSobolev.metricFrame g q (i.1 j)
  change 1 * CovariantSobolev.metricFiberCoefficient ad b q
    (CovariantSobolev.jetAt ad g D T 1 q slots) i.2 =
    R (D (fun p => T p 0) q v) i.2
  rw [one_mul]
  have he : slots = fun _ => v := by
    funext j
    exact congrArg (fun h => CovariantSobolev.metricFrame g q (i.1 h))
      (Subsingleton.elim (show Fin 1 from j) (show Fin 1 from j₀))
  have hv := (congrArg (CovariantSobolev.jetAt ad g D T 1 q) he).trans
    (original_adjoint_scalar_first_native_jet_value E J g D T q v)
  exact congrArg (fun x => R x i.2) hv

open CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry

/-- The chart inverse preserves the restricted physical measure. The Haar
norm is bounded by the same physical norm with one fixed density factor. -/
private theorem local_chart_L2 {M A F : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [NormedAddCommGroup F] {μ : Measure M} {ν m : Measure A} {s : Set M}
    {inv : A → M} {k : ℝ≥0∞} (hk : k ≠ ⊤)
    (hm : m ≤ k • ν) (hi : AEMeasurable inv ν) (hmap : Measure.map inv ν = μ.restrict s)
    {f : M → F} (hf : MemLp f 2 μ) :
    MemLp (f ∘ inv) 2 m ∧ eLpNorm (f ∘ inv) 2 m ≤
      k ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm f 2 μ := by
  have hfr : MemLp f 2 (Measure.map inv ν) := by
    rw [hmap]
    exact hf.mono_measure Measure.restrict_le_self
  refine ⟨(hfr.comp_of_map hi).of_measure_le_smul hk hm, ?_⟩
  calc
    _ ≤ k ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm (f ∘ inv) 2 ν :=
      eLpNorm_le_of_measure_le_smul hm
    _ = k ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm f 2 (μ.restrict s) := by
      rw [← eLpNorm_map_measure hfr.aestronglyMeasurable hi, hmap]
    _ ≤ _ := by gcongr; exact Measure.restrict_le_self

private theorem lower_density_le_map {A : Type*} [MeasurableSpace A]
    (m : Measure A) {B U : Set A} (hB : MeasurableSet B) (hBU : B ⊆ U)
    {r : A → ℝ≥0∞} {k : ℝ≥0∞} (hk0 : k ≠ 0) (hk : k ≠ ⊤)
    (hlower : ∀ z ∈ B, k ≤ r z) :
    m.restrict B ≤ k⁻¹ • (m.restrict U).withDensity r := by
  have h : k • m.restrict B ≤ (m.restrict U).withDensity r := by
    refine Measure.le_intro ?_
    intro s hs _
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs, withDensity_apply _ hs]
    rw [← setLIntegral_const (μ := m) (s := s ∩ B), ← Measure.restrict_restrict hs]
    have hle : m.restrict B ≤ m.restrict U := Measure.restrict_mono hBU le_rfl
    calc
      _ ≤ ∫⁻ z, r z ∂(m.restrict B).restrict s := by
        apply lintegral_mono_ae
        have hAE := ae_restrict_mem (μ := m) hB
        filter_upwards [ae_mono Measure.restrict_le_self hAE] with z hz
        exact hlower z hz
      _ ≤ _ := lintegral_mono' (Measure.restrict_mono Subset.rfl hle) le_rfl
  have hs : k⁻¹ • (k • m.restrict B) ≤ k⁻¹ • (m.restrict U).withDensity r :=
    fun s => by
      change k⁻¹ * (k • m.restrict B) s ≤ k⁻¹ * ((m.restrict U).withDensity r) s
      gcongr
  rwa [smul_smul, ENNReal.inv_mul_cancel hk0 hk, one_smul] at hs

private theorem chart_norm_limit {A F G : Type*} [MeasurableSpace A]
    [NormedAddCommGroup F] [NormedAddCommGroup G]
    {m : Measure A} {f : A → F} {fN : ℕ → A → F} {gN : ℕ → A → G}
    {dN : ℕ → A → ℝ} (hf : MemLp f 2 m)
    (hn : ∀ n, MemLp (fN n) 2 m) (hg : ∀ n, MemLp (gN n) 2 m)
    (hl : Tendsto (fun n => eLpNorm (fN n - f) 2 m) atTop (𝓝 0))
    (hlg : Tendsto (fun n => eLpNorm (gN n) 2 m) atTop (𝓝 0))
    (hMeas : ∀ n, AEStronglyMeasurable (dN n) m) {C : ℝ} (hC : 0 ≤ C)
    (hDer : ∀ n, ∀ᵐ z ∂m, 0 ≤ dN n z ∧ dN n z ≤ C * (‖fN n z‖ * ‖gN n z‖)) :
    Integrable (fun z => ‖f z‖ ^ 2) m ∧
    Tendsto (fun n => ∫ z, |‖fN n z‖ ^ 2 - ‖f z‖ ^ 2| ∂m) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ z, dN n z ∂m) atTop (𝓝 0) := by
  let a := fun n => (eLpNorm (fN n - f) 2 m).toReal
  let b := (eLpNorm f 2 m).toReal
  let c := fun n => (eLpNorm (gN n) 2 m).toReal
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa only [a, ENNReal.toReal_zero, Function.comp_def] using (ENNReal.tendsto_toReal (by simp)).comp hl
  have hc : Tendsto c atTop (𝓝 0) := by
    simpa only [c, ENNReal.toReal_zero, Function.comp_def] using (ENNReal.tendsto_toReal (by simp)).comp hlg
  have hs (n : ℕ) : (eLpNorm (fN n) 2 m).toReal ≤ a n + b := by
    have hh := eLpNorm_add_le (f := fN n - f) (g := f) (μ := m)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hne := ENNReal.add_ne_top.2 ⟨((hn n).sub hf).eLpNorm_ne_top, hf.eLpNorm_ne_top⟩
    have hh' := ENNReal.toReal_mono hne hh
    simpa only [sub_add_cancel, ENNReal.toReal_add ((hn n).sub hf).eLpNorm_ne_top
      hf.eLpNorm_ne_top, a, b] using hh'
  have hprod {U V : A → ℝ} (hU : MemLp U 2 m) (hV : MemLp V 2 m)
      : (∫ z, U z * V z ∂m) ≤ (eLpNorm U 2 m).toReal * (eLpNorm V 2 m).toReal := by
    have he : inner ℝ (hU.toLp U) (hV.toLp V) = ∫ z, U z * V z ∂m := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hU.coeFn_toLp,hV.coeFn_toLp] with z hz hz'
      rw [hz,hz',Real.inner_apply]
    rw [← he, ← Lp.norm_toLp U hU, ← Lp.norm_toLp V hV]
    exact real_inner_le_norm _ _
  refine ⟨hf.norm.integrable_sq, ?_, ?_⟩
  · have hbnd (n : ℕ) :
        (∫ z, |‖fN n z‖ ^ 2 - ‖f z‖ ^ 2| ∂m) ≤ a n * (a n + b + b) := by
      let u := fun z => ‖fN n z - f z‖
      let v := fun z => ‖fN n z‖ + ‖f z‖
      have hu : MemLp u 2 m := ((hn n).sub hf).norm
      have hv : MemLp v 2 m := (hn n).norm.add hf.norm
      have hi : Integrable (u * v) m := hu.integrable_mul hv
      have hp (z : A) : |‖fN n z‖ ^ 2 - ‖f z‖ ^ 2| ≤ u z * v z := by
        rw [show ‖fN n z‖ ^ 2 - ‖f z‖ ^ 2 =
          (‖fN n z‖ - ‖f z‖) * (‖fN n z‖ + ‖f z‖) by ring,
          abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (by positivity)
      have hj : Integrable (fun z => |‖fN n z‖ ^ 2 - ‖f z‖ ^ 2|) m :=
        ((hn n).norm.integrable_sq.sub hf.norm.integrable_sq).abs
      calc
        _ ≤ ∫ z, u z * v z ∂m := integral_mono_ae hj hi (Eventually.of_forall hp)
        _ ≤ a n * (eLpNorm v 2 m).toReal := by
          have hE : eLpNorm u 2 m = eLpNorm (fN n - f) 2 m :=
            eLpNorm_norm (fN n - f) ((hn n).sub hf).aestronglyMeasurable
          simpa only [hE, a] using hprod hu hv
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
          have ht := eLpNorm_add_le (f := fun z => ‖fN n z‖) (g := fun z => ‖f z‖) (μ := m)
            (by norm_num : (1 : ℝ≥0∞) ≤ 2)
          have ht' := ENNReal.toReal_mono
            (ENNReal.add_ne_top.2 ⟨(hn n).norm.eLpNorm_ne_top, hf.norm.eLpNorm_ne_top⟩) ht
          rw [eLpNorm_norm _ (hn n).aestronglyMeasurable, eLpNorm_norm _ hf.aestronglyMeasurable,
            ENNReal.toReal_add (hn n).eLpNorm_ne_top hf.eLpNorm_ne_top] at ht'
          exact ht'.trans (add_le_add (hs n) le_rfl)
    have hlim : Tendsto (fun n => a n * (a n + b + b)) atTop (𝓝 0) := by
      simpa using ha.mul ((ha.add tendsto_const_nhds).add (b := b) tendsto_const_nhds)
    exact squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) hbnd hlim
  · have hbnd (n : ℕ) :
        (∫ z, dN n z ∂m) ≤ C * ((a n + b) * c n) := by
      let u := fun z => ‖fN n z‖
      let v := fun z => ‖gN n z‖
      have hi : Integrable (u * v) m := (hn n).norm.integrable_mul (hg n).norm
      have hi' := hi.const_mul C
      have hj : Integrable (dN n) m :=
        hi'.mono' (hMeas n) ((hDer n).mono fun z hz => by
          simpa only [Real.norm_of_nonneg hz.1, u, v, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] using hz.2)
      calc
        _ ≤ ∫ z, C * (u z * v z) ∂m := integral_mono_ae hj hi' ((hDer n).mono fun _ hz => hz.2)
        _ ≤ _ := by
          rw [integral_const_mul]
          apply mul_le_mul_of_nonneg_left _ hC
          have hh := hprod (hn n).norm (hg n).norm
          simp only [eLpNorm_norm _ (hn n).aestronglyMeasurable,
            eLpNorm_norm _ (hg n).aestronglyMeasurable] at hh
          exact hh.trans (mul_le_mul_of_nonneg_right (hs n) ENNReal.toReal_nonneg)
    have ht : Tendsto (fun n => C * ((a n + b) * c n)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul ((ha.add (b := b) tendsto_const_nhds).mul hc)
    exact squeeze_zero (fun n => integral_nonneg_of_ae ((hDer n).mono fun _ h => h.1)) hbnd ht

run_cmd recordBoundary "LOCAL_HAAR_L2_TO_L1_ESTIMATES"

open PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent

private theorem norm_from_finite_coordinates {ι : Type*} [Fintype ι]
    (x : EuclideanSpace ℝ ι) {m : ℝ} (h : ∀ i, ‖x i‖ ≤ m) :
    ‖x‖ ≤ Fintype.card ι * m := by
  classical
  let B := EuclideanSpace.basisFun ι ℝ
  calc
    ‖x‖ = ‖∑ i, B.repr x i • B i‖ := congrArg norm (B.sum_repr x).symm
    _ ≤ ∑ i, ‖B.repr x i • B i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, m := Finset.sum_le_sum fun i _ => by
      simpa [B, norm_smul, EuclideanSpace.basisFun_repr, B.orthonormal.norm_eq_one] using h i
    _ = _ := by simp

private theorem opNorm_le_of_finite_orthonormal_columns {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : OrthonormalBasis ι ℝ E) (D : E →L[ℝ] F) {m : ℝ} (hm : 0 ≤ m)
    (h : ∀ i, ‖D (b i)‖ ≤ m) : ‖D‖ ≤ Fintype.card ι * m := by
  classical
  refine D.opNorm_le_bound (by positivity) fun x => ?_
  have hcoord (i : ι) : ‖b.repr x i‖ ≤ ‖x‖ :=
    (PiLp.norm_apply_le (b.repr x) i).trans_eq (b.repr.norm_map x)
  calc
    ‖D x‖ = ‖∑ i, b.repr x i • D (b i)‖ := by
      simp only [← map_smul, ← map_sum, b.sum_repr]
    _ ≤ ∑ i, ‖b.repr x i • D (b i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, ‖x‖ * m := Finset.sum_le_sum fun i _ => by
      rw [norm_smul]
      exact mul_le_mul (hcoord i) (h i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

section FixedNativeChart
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
private theorem scalarCoordinate_chain :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (a : ASDGeometry.Complement G) (f : ASDGeometry.Complement G → ℝ)
      (z : Model 4), z ∈ (extChartAt (𝓡 4) a).target →
      MDifferentiableAt (𝓡 4) 𝓘(ℝ) f ((extChartAt (𝓡 4) a).symm z) →
      ∀ (v : Model 4),
      mvfderiv (𝓡 4) f ((extChartAt (𝓡 4) a).symm z)
        (nativeChartCoordinateField (𝓡 4) a v ((extChartAt (𝓡 4) a).symm z)) =
        fderiv ℝ (f ∘ (extChartAt (𝓡 4) a).symm) z v := by
  let := G.ambientCharts; let := G.ambientManifold
  intro a f z hz hf v
  rw [nativeChartCoordinateField_inverseChart (𝓡 4) a v hz]
  have hinv : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4)
      (extChartAt (𝓡 4) a).symm z := by
    exact ((contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) a z hz).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 4) a).mem_nhds hz)).mdifferentiableAt (by simp)
  have h := mvfderiv_comp_apply z hf hinv
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
  rw [mvfderiv_eq_fderiv] at h
  have hv : (NormedSpace.fromTangentSpace (𝕜 := ℝ) z)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v) = v :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).apply_symm_apply v
  simp only [ContinuousLinearMap.comp_apply] at h
  change fderiv ℝ (f ∘ (extChartAt (𝓡 4) a).symm) z
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)) = _ at h
  rw [hv] at h
  exact h.symm

end FixedNativeChart

run_cmd recordBoundary "ACTUAL_CHART_AND_ORTHONORMAL_COLUMN_ESTIMATES"

/-- Transfer an almost-everywhere chart identity on the actual coordinate
ball to its physical open inverse image, with the original metric volume. -/
private theorem pull_ball_ae_const_to_actual_volume
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel P
    ∀ (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G),
      ASDGeometry.MetricVolumeCondition G g μ →
      ∀ (f : P → ℝ) (a : P) (r c : ℝ),
        0 < r →
        let e := extChartAt (𝓡 4) a
        let B := Metric.ball (e a) r
        B ⊆ e.target →
        (∀ᵐ z ∂((volume : Measure (Model 4)).restrict B), f (e.symm z) = c) →
        ∃ U : Set P, IsOpen U ∧ a ∈ U ∧ ∀ᵐ q ∂(μ.restrict U), f q = c := by
  let := G.ambientCharts
  let := G.ambientManifold
  intro P
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  intro g μ hVolume f a r c hr e B hB hAE
  let m : Measure (Model 4) := volume
  let U := e.source ∩ e ⁻¹' B
  let ρ := fun z => ENNReal.ofReal (AdjointCoordinateDensity.density G g a z)
  have hSource : IsOpen e.source := isOpen_extChartAt_source a
  have hBOpen : IsOpen B := Metric.isOpen_ball
  have hU : IsOpen U :=
    (continuousOn_extChartAt (I := 𝓡 4) a).isOpen_inter_preimage hSource hBOpen
  have ha : a ∈ U := ⟨mem_extChartAt_source a, Metric.mem_ball_self hr⟩
  refine ⟨U,hU,ha,?_⟩
  have hChart : AEMeasurable e (μ.restrict e.source) :=
    MetricVolumeChartRestriction.chart_aemeasurable_restrict_source (G := G) a μ
  have hChartU : AEMeasurable e (μ.restrict U) := hChart.mono_ac
    (Measure.absolutelyContinuous_of_le (Measure.restrict_mono Set.inter_subset_left le_rfl))
  have hRestr : (μ.restrict e.source).restrict (e ⁻¹' B) = μ.restrict U := by
    rw [Measure.restrict_restrict' hSource.measurableSet, Set.inter_comm]
  have hMap : Measure.map e (μ.restrict e.source) = (m.restrict e.target).withDensity ρ :=
    AdjointCoordinateDensity.metricVolume_map_density (G := G) g a μ hVolume
  have hExact : Measure.map e (μ.restrict U) = (m.restrict B).withDensity ρ := by
    rw [← hRestr, ← Measure.restrict_map_of_aemeasurable hChart hBOpen.measurableSet, hMap,
      restrict_withDensity hBOpen.measurableSet, Measure.restrict_restrict_of_subset hB]
  have hAE' : ∀ᵐ z ∂Measure.map e (μ.restrict U), f (e.symm z) = c := by
    rw [hExact]
    exact (withDensity_absolutelyContinuous _ _).ae_le hAE
  have hPull : ∀ᵐ q ∂(μ.restrict U), f (e.symm (e q)) = c :=
    ae_of_ae_map hChartU hAE'
  filter_upwards [hPull, ae_restrict_mem (μ := μ) hU.measurableSet] with q hq hqU
  rwa [e.left_inv hqU.1] at hq


set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_same_original_reference_extended_covariant_gradient_is_injective : literalOriginalJudgment.{u,v} := by
  classical
  intro K disk ν omega S hGeom _hFlat hW P
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  intro Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hFrames hLift
    W Tensor Phys cyl off g ad region r hOpen hDisj hRegion hTime hTimeMeas Aref Dref
    X _ _ _ encX readX hPhysX hLinearX ζ hζ hPar hUnit μ b D χR hχOff hχTime
    cR rA GradF Mid JCore jet grad liftCore hcR dRefExt hdCore
  let E := S.bundle
  let Eadj := S.adjoint
  let φ := S.weight
  let readD : D → Tensor 0 := fun x => readX (WithLp.ofLp x).1 + (WithLp.ofLp x).2 • cR
  have hχBound (q : P) : 0 ≤ χR q ∧ χR q ≤ 1 := by
    by_cases hq : q ∈ region false
    · obtain ⟨z,hz,ht,rfl⟩ := (hRegion false q).mp hq
      rw [hχTime z hz ht]
      exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · rw [hχOff q hq]
      exact ⟨le_rfl,zero_le_one⟩
  have hχPlateau (q : P) (hq : q ∈ region false) (ht : 3 ≤ r false q) : χR q = 1 := by
    obtain ⟨z,hz,hzTime,rfl⟩ := (hRegion false q).mp hq
    rw [hχTime z hz hzTime]
    apply Real.smoothTransition.one_of_one_le
    rw [hTime false z hz hzTime] at ht
    linarith
  have hSeq : ∀ (x : D), dRefExt x = 0 →
      let c := (WithLp.ofLp x).2;
      ∃ tN : ℕ → JCore,
        Tendsto (fun n => WithLp.toLp 2 (liftCore (tN n),c)) atTop (𝓝 x) ∧
        let TN := fun n => (fun q : P => S.weight q • (tN n).val.val q) + c • cR;
        ∀ a : P,
          let e := extChartAt (𝓡 4) a;
          let center := e a;
          ∃ r : ℝ, 0 < r ∧
            let B := Metric.ball center r;
            let C := Metric.closedBall center r;
            let μB := (volume : Measure (Model 4)).restrict B;
            let v := fun z : Model 4 => ‖readD x (e.symm z) 0‖ ^ 2;
            let vN := fun (n : ℕ) (z : Model 4) => ‖TN n (e.symm z) 0‖ ^ 2;
            C ⊆ e.target ∧
            Integrable v μB ∧
            (∀ n, ContDiffOn ℝ ∞ (vN n) C) ∧
            Tendsto (fun n => ∫ z : Model 4, |vN n z - v z| ∂μB) atTop (𝓝 0) ∧
            Tendsto (fun n => ∫ z : Model 4, ‖fderivWithin ℝ (vN n) C z‖ ∂μB) atTop (𝓝 0) := by
    intro x hdx c
    let aX := (WithLp.ofLp x).1
    have hDense : DenseRange liftCore :=
      original_core_dense_in_carrier E Eadj S.atlas g μ Aref Dref 0 2 X encX
    obtain ⟨seq,hseq,hlim⟩ := mem_closure_iff_seq_limit.mp (hDense aX)
    choose tN htN using hseq
    have hCoreLimit : Tendsto (fun n => liftCore (tN n)) atTop (𝓝 aX) := by
      simpa only [htN] using hlim
    let xN := fun n => (WithLp.toLp 2 (liftCore (tN n),c) : D)
    have hX : Tendsto xN atTop (𝓝 x) := by
      have ht : Continuous (fun z : X × ℝ => (WithLp.toLp 2 z : D)) :=
        (WithLp.homeomorphProd 2 X ℝ).symm.continuous
      have hh := (ht.continuousAt (x := (aX,c))).tendsto.comp
        (hCoreLimit.prodMk_nhds (tendsto_const_nhds (x := c)))
      change Tendsto xN atTop (𝓝 (WithLp.toLp 2 (aX,c) : D)) at hh
      rwa [show (WithLp.toLp 2 (aX,c) : D) = x from WithLp.toLp_ofLp 2 x] at hh
    refine ⟨tN,hX,?_⟩
    intro TN
    have hRefLimit : Tendsto (fun n => dRefExt (xN n)) atTop (𝓝 0) := by
      rw [← hdx]
      exact dRefExt.continuous.continuousAt.tendsto.comp hX
    let ZF := CovariantSobolev.JetValue (n := 4) (r := rA) 0 0
    let ZL := Lp ZF 2 μ
    let zero : Tensor 0 → P → ZF := CovariantWeakSobolev.weightedTensor Adj g b (fun _ => (1 : ℝ))
    have hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ := hW.1.1
    have hφRange (p : P) : 0 ≤ φ p ∧ φ p ≤ 1 :=
      ⟨(hW.1.2.1 p).1.le,(hW.1.2.1 p).2⟩
    letI := S.completion.ambientT2
    letI := S.completion.ambientSecondCountable
    letI : MeasurableSpace ZF := borel ZF
    letI : BorelSpace ZF := ⟨rfl⟩

    let coreT (t : JCore) : Tensor 0 := fun p => φ p • t.val.val p
    have hCoreSmooth (t : JCore) : CovariantSobolev.SmoothTensor Adj (coreT t) :=
      original_smooth_scalar_mul_tensor E Eadj φ hφ 0 t.val.val t.val.property.1
    have hZeroCFC (T : Tensor 0) (p : P) :
        zero T p = CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0) Adj g p b (T p) := by
      change CovariantWeakSobolev.weightedTensor Adj g b (fun _ => 1) T p = _
      simp only [CovariantWeakSobolev.weightedTensor,CFCMetricReadout.originalTensorReadout_full_value,one_mul]
      rfl
    have hZeroMul (a : P → ℝ) (T : Tensor 0) (p : P) :
        zero (fun q => a q • T q) p = a p • zero T p := by
      rw [hZeroCFC,hZeroCFC,map_smul]
    have hZeroAdd (T V : Tensor 0) (a : ℝ) (p : P) :
        zero (T + a • V) p = zero T p + a • zero V p := by
      rw [hZeroCFC,hZeroCFC,hZeroCFC]
      change CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0) Adj g p b
        (T p + a • V p) = _
      rw [map_add,map_smul]
    let z₀ : W 0 2 → ZL := ASDDomains.zeroJet E Eadj S.atlas g μ Aref Dref 0 2
    have hCorePhys (t : JCore) : Phys 0 2 φ (encX (liftCore t)) (coreT t) := by
      have he : encX (liftCore t) = ASDDomains.ofCore E Eadj S.atlas g μ Aref Dref 0 2 t :=
        encX.apply_symm_apply _
      change zero (coreT t) =ᵐ[μ] fun p => φ p • z₀ (encX (liftCore t)) p
      rw [he]
      filter_upwards [(t.val.property.2 (0 : Fin 3)).coeFn_toLp] with p hp
      change z₀ (ASDDomains.ofCore E Eadj S.atlas g μ Aref Dref 0 2 t) p =
        CovariantSobolev.weightedJet Adj g Dref.val b (fun _ => 1) t.val.val 0 p at hp
      rw [hZeroMul, hp, original_zero_weighted_jet_eq_weighted_tensor E Eadj g Aref Dref]
    have hCartanNorm (p : P) : ‖cR p 0‖ ≤ 1 := by
      change ‖χR p • ζ p 0‖ ≤ 1
      by_cases hp : p ∈ region false
      · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hχBound p).1,hUnit p hp,mul_one]
        exact (hχBound p).2
      · rw [hχOff p hp,zero_smul,norm_zero]
        norm_num

    have hZeroNorm (T : Tensor 0) (q : P) : ‖zero T q‖ = ‖T q 0‖ := by
      rw [hZeroCFC]
      exact original_native_scalar_CFC_readout_norm_eq_actual_fiber_norm E Eadj g q (T q)
    have hZCont : Continuous z₀ := by
      change Continuous (fun y : W 0 2 => y.val (0 : Fin 3))
      exact (PiLp.continuous_apply (p := 2) (β := fun j : Fin 3 =>
        Lp (CovariantSobolev.JetValue (n := 4) (r := rA) 0 j.val) 2 μ) (0 : Fin 3)).comp
        continuous_subtype_val
    have hWeight (y : ZL) : MemLp (fun q => φ q • y q) 2 μ ∧
        eLpNorm (fun q => φ q • y q) 2 μ ≤ eLpNorm y 2 μ := by
      have hm := hφ.continuous.measurable.aestronglyMeasurable.smul (Lp.aestronglyMeasurable y)
      have hnorm : ∀ q, ‖φ q • y q‖ ≤ ‖y q‖ := by
        intro q
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hφRange q).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hφRange q).2
      exact ⟨(Lp.memLp y).of_le hm (Eventually.of_forall hnorm),
        eLpNorm_mono_ae hm (Eventually.of_forall hnorm)⟩
    let y := z₀ (encX aX)
    let yN := fun n => z₀ (encX (liftCore (tN n)))
    have hY : Tendsto yN atTop (𝓝 y) :=
      (hZCont.comp encX.continuous).continuousAt.tendsto.comp hCoreLimit
    have hYDiff : Tendsto (fun n => eLpNorm (fun q : P => (yN n - y) q) 2 μ) atTop (𝓝 0) := by
      have h := (hY.sub (tendsto_const_nhds (x := y)))
      have he (n : ℕ) : ‖yN n - y‖ₑ = eLpNorm (fun q : P => (yN n - y) q) 2 μ :=
        Lp.enorm_def (yN n - y)
      simpa only [sub_self, enorm_zero, he] using h.enorm
    have hGradL : Tendsto (fun n => eLpNorm (grad (TN n)) 2 μ) atTop (𝓝 0) := by
      have h := hRefLimit.enorm
      have he (n : ℕ) : ‖dRefExt (xN n)‖ₑ = eLpNorm (grad (TN n)) 2 μ :=
        (Lp.enorm_def _).trans (eLpNorm_congr_ae (hdCore (tN n) c))
      simpa only [enorm_zero, he] using h
    have hGradM (n : ℕ) : MemLp (grad (TN n)) 2 μ :=
      (memLp_congr_ae (hdCore (tN n) c)).mp (Lp.memLp (dRefExt (xN n)))
    have hZBase : MemLp (zero (readX aX)) 2 μ :=
      (memLp_congr_ae (hPhysX aX)).mpr (hWeight y).1
    have hZN (n : ℕ) : MemLp (zero (coreT (tN n))) 2 μ :=
      (memLp_congr_ae (hCorePhys (tN n))).mpr (hWeight (yN n)).1
    have hZDiff (n : ℕ) : (zero (TN n) - zero (readD x)) =ᵐ[μ]
        fun q => φ q • (yN n - y) q := by
      filter_upwards [hCorePhys (tN n),hPhysX aX,Lp.coeFn_sub (yN n) y] with q hn hq hsub
      change zero (coreT (tN n) + c • cR) q - zero (readX aX + c • cR) q =
        φ q • (yN n - y) q
      change zero (coreT (tN n)) q = φ q • yN n q at hn
      change zero (readX aX) q = φ q • y q at hq
      rw [hZeroAdd,hZeroAdd,hn,hq,hsub,Pi.sub_apply,smul_sub]
      abel
    have hDiffMem (n : ℕ) : MemLp (zero (TN n) - zero (readD x)) 2 μ :=
      (memLp_congr_ae (hZDiff n)).mpr (hWeight (yN n - y)).1
    have hDiffL : Tendsto (fun n => eLpNorm (zero (TN n) - zero (readD x)) 2 μ) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (tendsto_const_nhds (x := (0 : ℝ≥0∞))) hYDiff (fun _ => bot_le) (fun n =>
          (eLpNorm_congr_ae (hZDiff n)).le.trans (hWeight (yN n - y)).2)
    have hCartanMeas : Measurable (zero cR) :=
      original_scalar_metric_readout_measurable E Eadj (fun a => (hFrames a).1) g cR hcR
    have hT (n : ℕ) : CovariantSobolev.SmoothTensor Adj (TN n) := by
      have hSmoothCartan : CovariantSobolev.SmoothTensor Adj (c • cR) :=
        original_smooth_scalar_mul_tensor E Eadj (fun _ => c) contMDiff_const 0 cR hcR
      intro p idx
      refine ((hCoreSmooth (tN n) p idx).add (hSmoothCartan p idx)).congr ?_
      intro z hz
      let q := (extChartAt (𝓡 4) p).symm z
      let args := fun j : Fin 0 => chartFrame p z (idx j)
      let e := (trivializationAt Adj AdjV p).continuousLinearEquivAt ℝ q hz.2
      exact map_add e (coreT (tN n) q args) ((c • cR) q args)
    run_tac liftM (recordBoundary "ACTUAL_CORE_APPROXIMATION_FIXED_CARTAN_CANCELLED")

    intro a e center
    let ρ := AdjointCoordinateDensity.density S.completion g a
    let lower := ρ center / 2
    have hTarget : IsOpen e.target := isOpen_extChartAt_target a
    have hCenter : center ∈ e.target := mem_extChartAt_target a
    have hρ := AdjointCoordinateDensity.density_contDiffOn (G := S.completion) g a
    have hρCenter : 0 < ρ center :=
      AdjointCoordinateDensity.density_pos (G := S.completion) g a center hCenter
    let V := e.target ∩ ρ ⁻¹' Ioi lower
    have hVOpen : IsOpen V := hρ.continuousOn.isOpen_inter_preimage hTarget isOpen_Ioi
    have hVCenter : center ∈ V := ⟨hCenter, half_lt_self hρCenter⟩
    obtain ⟨r₀,hr₀,hrV⟩ := Metric.mem_nhds_iff.mp (hVOpen.mem_nhds hVCenter)
    refine ⟨r₀ / 2,half_pos hr₀,?_⟩
    intro B C μB v vN
    have hBC : B ⊆ C := Metric.ball_subset_closedBall
    have hCV : C ⊆ V := Metric.closedBall_subset_ball (half_lt_self hr₀) |>.trans hrV
    have hC : C ⊆ e.target := fun _ hz => (hCV hz).1
    have hB : B ⊆ e.target := hBC.trans hC
    have hBm : MeasurableSet B := Metric.isOpen_ball.measurableSet
    refine ⟨hC,?_⟩

    let m : Measure (Model 4) := volume
    let η := Measure.map e (μ.restrict e.source)
    let κ : ℝ≥0∞ := ENNReal.ofReal lower
    have hκ₀ : κ ≠ 0 := (ENNReal.ofReal_pos.mpr (half_pos hρCenter)).ne'
    have hκ : κ ≠ ⊤ := ENNReal.ofReal_ne_top
    have hη : η = (m.restrict e.target).withDensity (fun z => ENNReal.ofReal (ρ z)) :=
      AdjointCoordinateDensity.metricVolume_map_density (G := S.completion) g a μ hGeom.volume
    have hmη : μB ≤ κ⁻¹ • η := by
      rw [hη]
      exact lower_density_le_map m hBm hB hκ₀ hκ (fun z hz =>
        ENNReal.ofReal_le_ofReal (hCV (hBC hz)).2.le)
    have hInv : AEMeasurable e.symm η := by
      rw [hη]
      exact ((continuousOn_extChartAt_symm (I := 𝓡 4) a).aemeasurable hTarget.measurableSet).mono_ac
        (withDensity_absolutelyContinuous _ _)
    have hMap : Measure.map e.symm η = μ.restrict e.source := by
      have hChart : AEMeasurable e (μ.restrict e.source) :=
        MetricVolumeChartRestriction.chart_aemeasurable_restrict_source (G := S.completion) a μ
      rw [AEMeasurable.map_map_of_aemeasurable hInv hChart]
      have heq : e.symm ∘ e =ᵐ[μ.restrict e.source] id := by
        filter_upwards [ae_restrict_mem (μ := μ) ((isOpen_extChartAt_source a).measurableSet)] with q hq
        exact e.left_inv hq
      rw [Measure.map_congr heq,Measure.map_id]
    let R := κ⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal
    have hκInv : κ⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hκ₀
    have hR : R ≠ ⊤ := by
      apply ENNReal.rpow_ne_top_of_nonneg _ hκInv
      positivity
    have hRH (F : Type) [NormedAddCommGroup F] {f : P → F} (hf : MemLp f 2 μ) :
        MemLp (f ∘ e.symm) 2 μB ∧ eLpNorm (f ∘ e.symm) 2 μB ≤ R * eLpNorm f 2 μ :=
      local_chart_L2 hκInv hmη hInv hMap hf

    let f := zero (readD x) ∘ e.symm
    let fN := fun n => zero (TN n) ∘ e.symm
    let gN := fun n => grad (TN n) ∘ e.symm
    have hCartanLocal : MemLp (zero cR ∘ e.symm) 2 μB := by
      letI : IsFiniteMeasure μB := ⟨by simpa [μB,Measure.restrict_apply_univ] using
        (measure_ball_lt_top (μ := m) (x := center) (r := r₀ / 2))⟩
      have hmeas : AEStronglyMeasurable (zero cR ∘ e.symm) μB :=
        ((hCartanMeas.comp_aemeasurable hInv).aestronglyMeasurable).mono_ac
          ((Measure.absolutelyContinuous_of_le hmη).trans Measure.smul_absolutelyContinuous)
      exact (memLp_const (1 : ℝ)).of_le hmeas (Eventually.of_forall fun z => by
        simpa only [Function.comp_apply,hZeroNorm, norm_one] using hCartanNorm (e.symm z))
    have hf : MemLp f 2 μB := by
      have h := (hRH ZF hZBase).1.add (hCartanLocal.const_smul c)
      exact (memLp_congr_ae (Eventually.of_forall fun z =>
        (hZeroAdd (readX aX) cR c (e.symm z)).symm)).mp h
    have hfn (n : ℕ) : MemLp (fN n) 2 μB := by
      have h := (hRH ZF (hZN n)).1.add (hCartanLocal.const_smul c)
      exact (memLp_congr_ae (Eventually.of_forall fun z =>
        (hZeroAdd (coreT (tN n)) cR c (e.symm z)).symm)).mp h
    have hgn (n : ℕ) : MemLp (gN n) 2 μB := (hRH GradF (hGradM n)).1
    have hfLim : Tendsto (fun n => eLpNorm (fN n - f) 2 μB) atTop (𝓝 0) := by
      have h := (ENNReal.continuous_const_mul hR).continuousAt.tendsto.comp hDiffL
      have hBnd : Tendsto (fun n => R * eLpNorm (zero (TN n) - zero (readD x)) 2 μ)
          atTop (𝓝 0) := by simpa only [Function.comp_def,mul_zero] using h
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le
        (tendsto_const_nhds (x := (0 : ℝ≥0∞))) hBnd (fun _ => bot_le)
        (fun n => (hRH ZF (hDiffMem n)).2)
    have hgLim : Tendsto (fun n => eLpNorm (gN n) 2 μB) atTop (𝓝 0) := by
      have h := (ENNReal.continuous_const_mul hR).continuousAt.tendsto.comp hGradL
      have hBnd : Tendsto (fun n => R * eLpNorm (grad (TN n)) 2 μ) atTop (𝓝 0) := by
        simpa only [Function.comp_def,mul_zero] using h
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le
        (tendsto_const_nhds (x := (0 : ℝ≥0∞))) hBnd (fun _ => bot_le)
        (fun n => (hRH GradF (hGradM n)).2)
    run_tac liftM (recordBoundary "SAME_PHYSICAL_SCALAR_AND_GRADIENT_LOCAL_HAAR_L2")

    let sN := fun n (q : P) => (TN n) q 0
    let F := fun n (q : P) => ‖sN n q‖ ^ 2
    have hMetric (n : ℕ) :
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (F n) ∧
        ∀ q : P, ∀ w : Tan q,
          mvfderiv (𝓡 4) (F n) q w =
            2 * inner ℝ (Dref.val (sN n) q w) (sN n q) := by
      have hs := original_smooth_scalar_tensor_has_smooth_native_section E Eadj (TN n) (hT n)
      have hh :=
        OriginalASDNativeAdjointConnectionPreservesItsActualInnerProduct.same_original_unitary_connection_derives_the_actual_adjoint_frobenius_pairing
          S S.reference Dref (sN n) (sN n) hs hs
      simp only [real_inner_self_eq_norm_sq] at hh
      refine ⟨hh.1,?_⟩
      intro q w
      rw [hh.2]
      rw [real_inner_comm (sN n q)]
      ring
    have hSmooth (n : ℕ) : ContDiffOn ℝ ∞ (vN n) C :=
      (((hMetric n).1.comp_contMDiffOn
        (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) a)).contDiffOn).mono hC
    have hDiffMeas (n : ℕ) : AEStronglyMeasurable
        (fun z => ‖fderivWithin ℝ (vN n) C z‖) μB := by
      have hU : UniqueDiffOn ℝ C := uniqueDiffOn_convex (convex_closedBall center (r₀ / 2))
        ((Metric.nonempty_ball.mpr (half_pos hr₀)).mono Metric.ball_subset_interior_closedBall)
      exact (((hSmooth n).continuousOn_fderivWithin hU (by simp)).norm.mono hBC).aestronglyMeasurable hBm
    have hGram : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ C, ∀ i : Fin 4,
        (chartMetric g a z) i i ≤ M := by
      classical
      let ϕ := fun z => ∑ i : Fin 4, |(chartMetric g a z) i i|
      have hϕ : ContinuousOn ϕ C := by
        apply continuousOn_finsetSum _ fun i _ => ?_
        exact ((ChartMetricCoefficients.chartMetric_smooth g a i i).continuousOn.mono hC).abs
      obtain ⟨M,hM⟩ := (isCompact_closedBall center (r₀ / 2)).bddAbove_image hϕ
      refine ⟨max 0 M,le_max_left _ _,?_⟩
      intro z hz i
      have hsum : |(chartMetric g a z) i i| ≤ ϕ z :=
        Finset.single_le_sum (f := fun j : Fin 4 => |(chartMetric g a z) j j|)
          (fun j _ => abs_nonneg ((chartMetric g a z) j j)) (Finset.mem_univ i)
      exact ((le_abs_self _).trans hsum).trans
        ((hM (mem_image_of_mem ϕ hz)).trans (le_max_right _ _))
    obtain ⟨M,hM,hGramBound⟩ := hGram
    let K₁ := (4 : ℝ) * (rA : ℝ)
    have hNativeNorm (n : ℕ) (q : P) (w : PhysicalTangent g q) :
        ‖Dref.val (sN n) q (toNative g q w)‖ ≤ K₁ * ‖grad (TN n) q‖ * ‖w‖ := by
      let eM := CFCMetricReadout.originalMetricONB g q
      let Dₙ : PhysicalTangent g q →L[ℝ] ASDAdjoint.Fiber E q :=
        (Dref.val (sN n) q).comp (toNativeCL g q).toContinuousLinearMap
      have hL (j : Fin 4) : ‖Dₙ (eM j)‖ ≤ (rA : ℝ) * ‖grad (TN n) q‖ := by
        let CFC := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) Adj q b
        have he : toNative g q (eM j) = metricFrame g q j := by
          have h := congrFun (CFCMetricReadout.originalMetricONB_full_value g q) j
          exact (congrArg (toNative g q) h).trans ((toNative g q).apply_symm_apply _)
        have hcoord (k : Fin rA) : ‖CFC (Dₙ (eM j)) k‖ ≤ ‖grad (TN n) q‖ := by
          let i : CovariantSobolev.JetIndex (n := 4) (r := rA) 0 1 := (fun _ => j,k)
          have hRead := actual_scalar_first_jet_coordinates E Eadj g Dref.val (TN n) q i
          change ‖CFC (Dref.val (sN n) q (toNative g q (eM j))) k‖ ≤ _
          rw [he]
          change jet (TN n) q i = CFC (Dref.val (sN n) q (metricFrame g q j)) k at hRead
          rw [← hRead]
          exact (PiLp.norm_apply_le (jet (TN n) q) i).trans_eq
            ((originalScalarGradientCoefficientIsometry rA).norm_map (jet (TN n) q)).symm
        calc
          ‖Dₙ (eM j)‖ = ‖CFC (Dₙ (eM j))‖ := (CFC.norm_map _).symm
          _ ≤ _ := by simpa only [Fintype.card_fin] using norm_from_finite_coordinates _ hcoord
      have hb := opNorm_le_of_finite_orthonormal_columns eM Dₙ (by positivity) hL
      exact (Dₙ.le_opNorm w).trans (mul_le_mul_of_nonneg_right
        (by simpa [K₁, mul_assoc] using hb) (norm_nonneg _))

    let K₂ := 4 * (2 * K₁ * Real.sqrt M)
    have hK₂ : 0 ≤ K₂ := by dsimp [K₂,K₁]; positivity
    have hDerivative (n : ℕ) : ∀ᵐ z ∂μB, 0 ≤ ‖fderivWithin ℝ (vN n) C z‖ ∧
        ‖fderivWithin ℝ (vN n) C z‖ ≤ K₂ * (‖fN n z‖ * ‖gN n z‖) := by
      filter_upwards [ae_restrict_mem (μ := m) hBm] with z hz
      have hzE : z ∈ e.target := hB hz
      let q := e.symm z
      have hCnhds : C ∈ 𝓝 z := mem_of_superset (Metric.isOpen_ball.mem_nhds hz) hBC
      refine ⟨norm_nonneg _,?_⟩
      rw [fderivWithin_of_mem_nhds hCnhds]
      let J := EuclideanSpace.basisFun (Fin 4) ℝ
      have hCol (i : Fin 4) : ‖fderiv ℝ (vN n) z (J i)‖ ≤
          (2 * K₁ * Real.sqrt M) * (‖sN n q‖ * ‖grad (TN n) q‖) := by
        let w : PhysicalTangent g q := (toNative g q).symm (chartFrame a z i)
        have hw : ‖w‖ ≤ Real.sqrt M := by
          have h := norm_sq_eq_g g q w
          have h₀ : ‖w‖ ^ 2 = (chartMetric g a z) i i := by
            change ‖w‖ ^ 2 = g.tensor q (chartFrame a z i) (chartFrame a z i)
            have hwval : w.val = chartFrame a z i := rfl
            simpa only [hwval] using h
          exact (Real.le_sqrt (norm_nonneg _) hM).2 (h₀.le.trans (hGramBound z (hBC hz) i))
        have hi : nativeChartCoordinateField (𝓡 4) a (J i) q = chartFrame a z i := by
          rw [nativeChartCoordinateField_inverseChart (𝓡 4) a (J i) hzE]
          rfl
        have hchain := scalarCoordinate_chain (G := S.completion) a (F n) z hzE
          ((hMetric n).1.mdifferentiableAt (by simp)) (J i)
        rw [hi,(hMetric n).2] at hchain
        change 2 * inner ℝ (Dref.val (sN n) q (chartFrame a z i)) (sN n q) =
          fderiv ℝ (vN n) z (J i) at hchain
        rw [← hchain, norm_mul]
        have hd : ‖Dref.val (sN n) q (chartFrame a z i)‖ ≤
            K₁ * ‖grad (TN n) q‖ * Real.sqrt M := by
          have hb := hNativeNorm n q w
          have he : toNative g q w = chartFrame a z i := (toNative g q).apply_symm_apply _
          rw [he] at hb
          exact hb.trans (mul_le_mul_of_nonneg_left hw (by dsimp [K₁]; positivity))
        calc
          _ ≤ ‖(2 : ℝ)‖ * (‖Dref.val (sN n) q (chartFrame a z i)‖ * ‖sN n q‖) :=
            mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
          _ ≤ ‖(2 : ℝ)‖ * ((K₁ * ‖grad (TN n) q‖ * Real.sqrt M) * ‖sN n q‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (norm_nonneg _)) (norm_nonneg _)
          _ = _ := by norm_num; ring
      have hL := opNorm_le_of_finite_orthonormal_columns J (fderiv ℝ (vN n) z)
        (by dsimp [K₁]; positivity) hCol
      simpa only [Fintype.card_fin, Nat.cast_ofNat, ← mul_assoc, K₂, fN, gN,
        Function.comp_apply, hZeroNorm, q, sN] using hL

    have hLimit := chart_norm_limit hf hfn hgn hfLim hgLim hDiffMeas hK₂ hDerivative
    refine ⟨?_,hSmooth,?_,hLimit.2.2⟩
    · simpa only [f,Function.comp_apply,hZeroNorm,v] using hLimit.1
    · simpa only [f,fN,Function.comp_apply,hZeroNorm,v,vN] using hLimit.2.1
  run_tac liftM (recordBoundary "SAME_REFERENCE_GRADIENT_ZERO_GIVES_ALL_LOCAL_NORM_LIMITS")
  have hBlowup : PreconnectedSpace (GlobalBlowup disk) :=
    (OriginalCompactNativeBlowupIsConnectedOverItsActualPuncturedShell.same_actual_global_blowup_is_connected_over_the_same_shell disk).2.2.2.2
  have hConn : PreconnectedSpace P :=
    (OriginalASDCompletedComplementPreservesNativeCoreConnectedness.same_native_completion_and_deleted_axis_are_preconnected_from_the_actual_core S hBlowup).2.2.2
  have hKernel : ∀ x : D, dRefExt x = 0 → x = 0 := by
    intro x hx
    obtain ⟨tN,_,hCharts⟩ := hSeq x hx
    have hLocal : ∀ a : P, ∃ (U : Set P) (c : ℝ), IsOpen U ∧ a ∈ U ∧
        ∀ᵐ q ∂(μ.restrict U), ‖readD x q 0‖ = c := by
      intro a
      let e := extChartAt (𝓡 4) a
      let center := e a
      let f := fun q : P => ‖readD x q 0‖
      let v := fun z : Model 4 => (f (e.symm z)) ^ 2
      let TN := fun n => (fun q : P => S.weight q • (tN n).val.val q) + (WithLp.ofLp x).2 • cR
      let vN := fun n (z : Model 4) => ‖TN n (e.symm z) 0‖ ^ 2
      obtain ⟨radius,hr,hC,hInt,hSmooth,hVal,hGrad⟩ := hCharts a
      let B := Metric.ball center radius
      let m := (volume : Measure (Model 4)).restrict B
      let avg := (∫ z, v z ∂m) / (m Set.univ).toReal
      have hMean : v =ᵐ[m] fun _ => avg :=
        (OriginalFourBallL1GradientLimitIsTheActualConstantMean.same_ball_L1_limit_with_vanishing_gradient_is_its_constant_mean
          center radius hr).2.2 v vN hInt hSmooth hVal hGrad
      have hNorm : ∀ᵐ z ∂m, f (e.symm z) = Real.sqrt avg := by
        filter_upwards [hMean] with z hz
        have hs := congrArg Real.sqrt hz
        change Real.sqrt (‖readD x (e.symm z) 0‖ ^ 2) = Real.sqrt avg at hs
        rw [Real.sqrt_sq (norm_nonneg _)] at hs
        exact hs
      obtain ⟨U,hU,ha,hq⟩ := pull_ball_ae_const_to_actual_volume S.completion g μ hGeom.volume f a radius
        (Real.sqrt avg) hr (Metric.ball_subset_closedBall.trans hC) hNorm
      exact ⟨U,Real.sqrt avg,hU,ha,hq⟩
    run_tac liftM (recordBoundary "SAME_CHART_L1_MEAN_IN_ORIGINAL_PHYSICAL_MEASURE")
    have hZero :=
      OriginalASDExtendedScalarVanishesFromItsActualLocalConstantNorms.same_original_locally_constant_ae_fiber_norm_forces_both_coordinates_to_vanish
        S hConn hGeom hW region r hOpen hRegion hTime hTimeMeas hDisj 2
        ζ χR hUnit hχOff hχPlateau X encX readX hPhysX hLinearX x hLocal
    have hz : WithLp.ofLp x = (0,0) :=
      Prod.ext hZero.2.1 hZero.2.2.1
    apply (WithLp.homeomorphProd 2 X ℝ).injective
    exact hz
  intro x y hxy
  apply sub_eq_zero.mp
  apply hKernel
  rw [map_sub,hxy,sub_self]

run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_same_original_reference_extended_covariant_gradient_is_injective

end KnotHolonomy.ProofExecution20261113.OriginalASDReferenceExtendedWeakGradientHasTrivialKernel
