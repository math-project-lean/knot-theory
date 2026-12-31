import KnotHolonomy.ProofExecution20261113.OriginalASDScalarEndL2HasItsLiteralBoundaryColors
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDScalarCompletionHasItsActualStrongEndRestriction

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1102:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_5ae471709465_B1102_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"


open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open CovariantSobolev

/-- Strong restriction through a measurable inclusion that decreases measure,
when the two pointwise readings have the same norms and distances. -/
private theorem strong_limit_of_restricted_reads
    {P Q E F : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [CompleteSpace F]
    (μ : Measure P) (ν : Measure Q) (i : Q → P) (hi : Measurable i)
    (hm : Measure.map i ν ≤ μ)
    (a : ℕ → P → E) (a₀ : P → E) (b : ℕ → Q → F) (b₀ : Q → F)
    (v : ℕ → Lp E 2 μ) (x : Lp E 2 μ)
    (hb : ∀ n, AEStronglyMeasurable (b n) ν)
    (hva : ∀ n, (fun p => v n p) =ᵐ[μ] a n)
    (hv : Tendsto v atTop (𝓝 x)) (hxa : (fun p => x p) =ᵐ[μ] a₀)
    (hnorm : ∀ n q, ‖b n q‖ = ‖a n (i q)‖)
    (hdist : ∀ n m q, ‖b n q - b m q‖ = ‖a n (i q) - a m (i q)‖)
    (hdist₀ : ∀ n q, ‖b n q - b₀ q‖ = ‖a n (i q) - a₀ (i q)‖) :
    ∃ (u : ℕ → Lp F 2 ν) (y : Lp F 2 ν),
      (∀ n, (fun q => u n q) =ᵐ[ν] b n) ∧
      (∀ n m, ‖u n - u m‖ ≤ ‖v n - v m‖) ∧
      Tendsto u atTop (𝓝 y) ∧ (fun q => y q) =ᵐ[ν] b₀ ∧
      (∀ n, ‖u n - y‖ ≤ ‖v n - x‖) ∧ ‖y‖ ≤ ‖x‖ := by
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hiQ : Measure.QuasiMeasurePreserving i ν μ := ⟨hi, Measure.absolutelyContinuous_of_le hm⟩
  have hPull (z : Lp E 2 μ) : MemLp (fun q => z (i q)) 2 ν ∧
      eLpNorm (fun q => z (i q)) 2 ν ≤ eLpNorm (fun p => z p) 2 μ := by
    have hr := (Lp.memLp z).mono_measure hm
    refine ⟨hr.comp_of_map hi.aemeasurable,?_⟩
    exact (eLpNorm_map_measure hr.aestronglyMeasurable hi.aemeasurable).ge.trans
      (eLpNorm_mono_measure (fun p => z p) hm)
  have hvRead (n : ℕ) : (fun q => v n (i q)) =ᵐ[ν] fun q => a n (i q) :=
    hiQ.ae_eq_comp (hva n)
  have hBNorm (n : ℕ) : ∀ᵐ q ∂ν, ‖b n q‖ ≤ ‖v n (i q)‖ := by
    filter_upwards [hvRead n] with q hq
    rw [hq,hnorm]
  have hBLp (n : ℕ) : MemLp (b n) 2 ν :=
    (hPull (v n)).1.of_le (hb n) (hBNorm n)
  let u := fun n => (hBLp n).toLp (b n)
  have huRead (n : ℕ) : (fun q => u n q) =ᵐ[ν] b n := (hBLp n).coeFn_toLp
  have hNorm (n : ℕ) : ‖u n‖ ≤ ‖v n‖ := by
    rw [Lp.norm_toLp _ (hBLp n), Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top (v n))
      ((eLpNorm_mono_ae (hb n) (hBNorm n)).trans (hPull (v n)).2)
  have hPair (n m : ℕ) : ‖u n - u m‖ ≤ ‖v n - v m‖ := by
    have hpoint : ∀ᵐ q ∂ν, ‖(u n - u m) q‖ ≤ ‖(v n - v m) (i q)‖ := by
      filter_upwards [Lp.coeFn_sub (u n) (u m), hiQ.ae_eq_comp (Lp.coeFn_sub (v n) (v m)),
        huRead n, huRead m, hvRead n, hvRead m] with q hu hv' hun hum hvn hvm
      change (u n - u m) q = u n q - u m q at hu
      change (v n - v m) (i q) = v n (i q) - v m (i q) at hv'
      rw [hu,hv',hun,hum,hvn,hvm,hdist]
    rw [Lp.norm_def,Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top (v n - v m))
      ((eLpNorm_mono_ae (Lp.aestronglyMeasurable (u n - u m)) hpoint).trans
        (hPull (v n - v m)).2)
  have hc : CauchySeq u := by
    apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun p : ℕ × ℕ => ?_)
      (cauchySeq_iff_tendsto_dist_atTop_0.mp hv.cauchySeq)
    simpa only [dist_eq_norm] using hPair p.1 p.2
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hc
  have hn (n : ℕ) : ‖u n - y‖ ≤ ‖v n - x‖ :=
    le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := u n)).sub hy).norm
      ((tendsto_const_nhds (x := v n)).sub hv).norm (Eventually.of_forall (hPair n))
  have hny : ‖y‖ ≤ ‖x‖ :=
    le_of_tendsto_of_tendsto hy.norm hv.norm (Eventually.of_forall hNorm)
  refine ⟨u,y,huRead,hPair,hy,?_,hn,hny⟩
  obtain ⟨seq,hseq,hVae⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  obtain ⟨sub,hsub,hUae⟩ :=
    ((tendstoInMeasure_of_tendsto_Lp hy).comp hseq.tendsto_atTop).exists_seq_tendsto_ae
  have hAll : ∀ᵐ q ∂ν, ∀ n, u n q = b n q ∧ v n (i q) = a n (i q) :=
    ae_all_iff.mpr fun n => (huRead n).and (hvRead n)
  filter_upwards [hiQ.ae hVae,hUae,hAll,hiQ.ae_eq_comp hxa] with q hVq hUq hq hxq
  change x (i q) = a₀ (i q) at hxq
  have hDist : Tendsto (fun k => dist (u (seq (sub k)) q) (b₀ q)) atTop (𝓝 0) := by
    have hVdist := tendsto_iff_dist_tendsto_zero.mp (hVq.comp hsub.tendsto_atTop)
    convert hVdist using 1
    funext k
    change dist (u (seq (sub k)) q) (b₀ q) = dist (v (seq (sub k)) (i q)) (x (i q))
    rw [dist_eq_norm,dist_eq_norm,(hq _).1,(hq _).2,hxq,hdist₀]
  exact tendsto_nhds_unique hUq (tendsto_iff_dist_tendsto_zero.mpr hDist)

run_cmd recordBoundary "STRONG_END_RESTRICTION_AND_COMMON_AE_SUBSEQUENCE"

set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
theorem strong_limits_of_original_scalar_zero_jets_have_the_same_physical_end_values :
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
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let Color := KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2;
  let idColor := AdjointModelIdentification.modelIdentification.val;
  let ad := ASDAdjoint.AdjointModel;
  let D := ASDDomains.coefficientDimension;
  let b := ASDDomains.coefficientBasis;
  let g := S.metricData.metric;
  let μ := S.measure;
  let Tensor := ASDAdjoint.CovariantTensor S.bundle 0;
  let Z := EuclideanSpace ℝ ((Fin 0 → Fin 4) × Fin D);
  let cfc := fun (T : Tensor) => CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) T;
  S.GeometryConditions →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      let physVol := fun e : Bool => Measure.comap (fun q : ↥(region e) => (q.val : P)) (S.measure : Measure P);
      let color := fun (e : Bool) (T : Tensor) (q : region e) => idColor
        (OriginalASDDataToCoulombQuotient.originalActualAdjointEndCoefficient S.bundle e q.val (T q.val 0));
      ∀ (e : Bool) (F : ℕ → Tensor) (T : Tensor) (v : ℕ → Lp Z 2 μ) (x : Lp Z 2 μ),
        (∀ n, CovariantSobolev.SmoothTensor ad (F n)) →
        (∀ n, (fun q => v n q) =ᵐ[μ] cfc (F n)) →
        Tendsto v atTop (𝓝 x) →
        (fun q => x q) =ᵐ[μ] cfc T →
        ∃ (u : ℕ → Lp Color 2 (physVol e)) (y : Lp Color 2 (physVol e)),
          (∀ n, (fun q => u n q) =ᵐ[physVol e] color e (F n)) ∧
          (∀ n m, ‖u n - u m‖ ≤ ‖v n - v m‖) ∧
          Tendsto u atTop (𝓝 y) ∧
          (fun q => y q) =ᵐ[physVol e] color e T ∧
          (∀ n, ‖u n - y‖ ≤ ‖v n - x‖) ∧ ‖y‖ ≤ ‖x‖ := by
  classical
  intro K disk ν omega S G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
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
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  intro endMap Color idColor ad D b g μ Tensor Z cfc hGeom region readTime
    hOpen hRegion hTime physVol color e F T v x hSmooth hRead hLimit hx
  let i : region e → P := Subtype.val
  have hi : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe (hOpen e).measurableSet
  have hmap : Measure.map i (physVol e) ≤ μ := by
    change Measure.map i (Measure.comap i μ) ≤ μ
    rw [map_comap_subtype_coe (hOpen e).measurableSet μ]
    exact Measure.restrict_le_self
  obtain ⟨_,_,_,_,_,_,_,hEnd⟩ :=
    OriginalASDScalarEndL2HasItsLiteralBoundaryColors.actual_end_scalar_color_space_transports_isometrically_with_exact_values
      S hGeom region readTime hOpen hRegion hTime
  have hSmoothRead (n : ℕ) := original_smooth_scalar_tensor_section S.bundle S.adjoint (F n) (hSmooth n)
  have hEndRead (n : ℕ) := hEnd e (fun q => F n q 0) (hSmoothRead n)
  have hMeas (n : ℕ) : AEStronglyMeasurable (color e (F n)) (physVol e) :=
    (hEndRead n).1.aestronglyMeasurable
  run_tac liftM (recordBoundary "SAME_NATIVE_END_COLOR_AND_MEASURE")

  let pad : EuclideanSpace ℝ (Fin D) → Z :=
    fun A => WithLp.toLp 2 (fun p : (Fin 0 → Fin 4) × Fin D => A p.2)
  have hPadNorm (A : EuclideanSpace ℝ (Fin D)) : ‖pad A‖ = ‖A‖ := by
    have hsq : ‖pad A‖ ^ 2 = ‖A‖ ^ 2 := by
      let B : EuclideanSpace ℝ ((Fin 0 → Fin 4) × Fin D) := pad A
      change ‖B‖ ^ 2 = ‖A‖ ^ 2
      rw [EuclideanSpace.real_norm_sq_eq B,EuclideanSpace.real_norm_sq_eq A,Fintype.sum_prod_type]
      change (∑ _i : Fin 0 → Fin 4, ∑ j : Fin D, (A j)^2) = ∑ j : Fin D, (A j)^2
      simp
    simpa only [Real.sqrt_sq (norm_nonneg (pad A)),Real.sqrt_sq (norm_nonneg A)]
      using congrArg Real.sqrt hsq
  have hPadSub (A B : EuclideanSpace ℝ (Fin D)) : pad (A-B) = pad A - pad B := by
    apply PiLp.ext
    intro j
    rfl
  let R (q : P) := CFCMetricReadout.originalFiberIsometry
    (V := ASDAdjoint.Fiber S.bundle) ad q b
  have hCFC (A : Tensor) (q : P) : cfc A q = pad (R q (A q 0)) := by
    apply PiLp.ext
    intro j
    change 1 * metricFiberCoefficient ad b q (A q (fun k => metricFrame g q (j.1 k))) j.2 =
      metricFiberCoefficient ad b q (A q 0) j.2
    have h0 : (fun k : Fin 0 => metricFrame g q (j.1 k)) = 0 := Subsingleton.elim _ _
    rw [one_mul,h0]
  have hCFCNorm (A : Tensor) (q : P) : ‖cfc A q‖ = ‖A q 0‖ := by
    rw [hCFC,hPadNorm,(R q).norm_map]
  have hCFCDist (A B : Tensor) (q : P) : ‖cfc A q - cfc B q‖ = ‖A q 0 - B q 0‖ := by
    rw [hCFC,hCFC,← hPadSub,hPadNorm,← map_sub,(R q).norm_map]
  have hColorDist (A B : Tensor) (q : region e) :
      ‖color e A q - color e B q‖ = ‖A q.val 0 - B q.val 0‖ := by
    obtain ⟨z,hz,_,hPoint⟩ := (hRegion e q.val).mp q.property
    change ‖idColor (originalActualAdjointEndCoefficient S.bundle e q.val (A q.val 0)) -
      idColor (originalActualAdjointEndCoefficient S.bundle e q.val (B q.val 0))‖ =
      ‖A q.val 0 - B q.val 0‖
    rw [← hPoint]
    obtain ⟨V,hV⟩ := original_actual_adjoint_end_coefficient_is_same_unitary_value S.bundle e z hz
    rw [hV,hV,← map_sub,idColor.norm_map,← map_sub,V.norm_map]
  run_tac liftM (recordBoundary "ACTUAL_ZERO_JET_AND_END_COLOR_POINTWISE_ISOMETRIES")
  exact strong_limit_of_restricted_reads μ (physVol e) i hi.measurable hmap (fun n => cfc (F n)) (cfc T)
    (fun n => color e (F n)) (color e T) v x hMeas hRead hLimit hx
    (fun n q => ((hEndRead n).2.1 q).trans (hCFCNorm (F n) q.val).symm)
    (fun n m q => (hColorDist (F n) (F m) q).trans (hCFCDist (F n) (F m) q.val).symm)
    (fun n q => (hColorDist (F n) T q).trans (hCFCDist (F n) T q.val).symm)

run_cmd recordBoundary "ACTUAL_STRONG_L2_END_RESTRICTION"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDScalarCompletionHasItsActualStrongEndRestriction
