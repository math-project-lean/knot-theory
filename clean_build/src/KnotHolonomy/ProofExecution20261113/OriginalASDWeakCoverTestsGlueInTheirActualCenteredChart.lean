import KnotHolonomy.ProofExecution20261113.OriginalASDEndOffAxisChartsGiveTheirActualTensorRecoding
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalCoverHasItsActualSmoothMetricDensity
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndHasItsNormalizedLocalGaugeJetCore
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFullAxisSobolev

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000

open KnotHolonomy.FullContracts20261013.ASDSectors

open Bundle Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold
namespace KnotHolonomy.ProofExecution20261113.OriginalASDWeakCoverTestsGlueInTheirActualCenteredChart
universe u

private def expectedType : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  let E := S.bundle;
  let H := S.endGeometry;
  let V := SU2Model;
  let X := ASDWeightedGauge.EndModel;
  let Y := ASDWeightedGauge.EndFiber E;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : M, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q;
  let Z := Model 4;
  let A := EuclideanSpace ℝ (Fin ASDWeightedGauge.endCoefficientDimension);
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let ofOp := (ASDAdjoint.FrobeniusEnd.operatorEquiv V).symm;
  S.GeometryConditions →
  ∀ (s : Completion.Surface disk),
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    letI : ∀ z : Z, Decidable (z ∈ U₀) := fun _ => Classical.propDecidable _;
    let c := C.chart.chart.symm (Completion.surfaceMap disk s);
    ∀ (r : ℝ), 0 < r → Metric.closedBall c r ⊆ U →
    let O := Metric.ball c r;
    let O₀ := O ∩ U₀;
    let O' := Metric.ball (0 : Z) r;
    let ρ := OriginalASDDataToCoulombQuotient.originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
    let μ := ((volume : Measure Z).restrict O).withDensity (fun z => ENNReal.ofReal (ρ z));
    let ρ' := fun z : Z => ρ (c+z);
    let μ' := ((volume : Measure Z).restrict O').withDensity (fun z => ENNReal.ofReal (ρ' z));
    let Axis := {z : Z | ASDGeometry.normalProjection z = 0};
    ∀ (gc : SmoothMetric (n := 4) Z)
      (D : Z → Z →L[ℝ] X →L[ℝ] X) (R : X ≃ₗᵢ[ℝ] A),
      (∀ v : Z, ContDiffOn ℝ ∞
        (fun z => (D z v : ASDWeightedGauge.EndModel →L[ℝ] ASDWeightedGauge.EndModel)) U) →
    let Γ := OriginalASDDataToCoulombQuotient.originalCoverChristoffelLinear gc;
    let TestX := fun (W : Set Z) (v : Z → X) =>
      ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ W;
    let TestA := fun (W : Set Z) (v : Z → A) =>
      ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ W;
    let δ := fun (i : Fin 4) (v : Z → X) (z : Z) =>
      fderiv ℝ v z (d i) + (fderiv ℝ ρ z (d i) / ρ z) • v z;
    let δ' := fun (i : Fin 4) (v : Z → A) (z : Z) =>
      fderiv ℝ v z (d i) + (fderiv ℝ ρ' z (d i) / ρ' z) • v z;
    ∀ (m : ℕ) (T : ∀ k : ℕ, CovariantSobolev.Tensor (n := 4) (V := Y) k),
      let f := fun (k : ℕ) (w : Fin k → Fin 4) (z : Z) =>
        if hz : z ∈ U₀ then
          let x : U₀ := ⟨z,hz⟩;
          let q := ASDAdjoint.coverPoint ν C.chart x;
          let e := C.unitaryFrame x;
          let t := T k q (fun l => ASDAdjoint.coverTangent ν C.chart x (d (w l)));
          ofOp (e.toContinuousLinearEquiv.toContinuousLinearMap.comp
            ((ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) t).comp
              e.symm.toContinuousLinearEquiv.toContinuousLinearMap))
        else 0;
      (∀ k w, MemLp (f k w) 2 μ) →
      let corr := fun (k : ℕ) (i : Fin 4) (w : Fin k → Fin 4) (z : Z) =>
        D z (d i) (f k w z) -
          ∑ l : Fin k, ∑ j : Fin 4, (Γ z (d i) (d (w l))).ofLp j • f k (Function.update w l j) z;
      (∀ x ∈ O₀, ∃ W : Set Z, IsOpen W ∧ x ∈ W ∧ IsCompact (closure W) ∧ closure W ⊆ O₀ ∧
        ∀ (k : ℕ) (i : Fin 4) (w : Fin k → Fin 4) (v : Z → X), k < m → TestX W v →
          (∫ z : Z, inner ℝ (f (k+1) (Fin.cons i w) z) (v z) ∂(μ.restrict W)) =
            -(∫ z : Z, inner ℝ (f k w z) (δ i v z) ∂(μ.restrict W)) +
            (∫ z : Z, inner ℝ (corr k i w z) (v z) ∂(μ.restrict W))) →
      let D' := fun (i : Fin 4) (z : Z) =>
        R.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((D (c+z) (d i)).comp R.symm.toContinuousLinearEquiv.toContinuousLinearMap);
      let Γ' := fun (z : Z) (i j l : Fin 4) => (Γ (c+z) (d i) (d j)).ofLp l;
      (fun z : Z => c+z) '' (O' \ Axis) = O₀ ∧
      ContDiff ℝ ∞ ρ' ∧ (∀ z, 0 < ρ' z) ∧
      MeasurePreserving (fun z : Z => c+z) μ' μ ∧
      (∀ i, ContDiffOn ℝ ∞ (D' i) O') ∧ ContDiffOn ℝ ∞ Γ' O' ∧
      ∃ J : ∀ k : ℕ, (Fin k → Fin 4) → Lp A 2 μ',
        (∀ k w, (fun z : Z => J k w z) =ᵐ[μ'] (fun z => R (f k w (c+z)))) ∧
        (∀ k w, eLpNorm (fun z : Z => J k w z) 2 μ' = eLpNorm (f k w) 2 μ) ∧
        ∀ (k : ℕ) (i : Fin 4) (w : Fin k → Fin 4) (v : Z → A), k < m →
          TestA (O' \ Axis) v →
          (∫ z : Z, inner ℝ (J (k+1) (Fin.cons i w) z) (v z) ∂μ') =
            -(∫ z : Z, inner ℝ (J k w z) (δ' i v z) ∂μ') +
            (∫ z : Z, inner ℝ (D' i z (J k w z) -
              ∑ l : Fin k, ∑ j : Fin 4, Γ' z i (w l) j • J k (Function.update w l j) z) (v z) ∂μ')


set_option Elab.async false
set_option maxHeartbeats 1000000

private abbrev Z₀ := Model 4
private abbrev Dir (i : Fin 4) : Z₀ := EuclideanSpace.single i (1 : ℝ)
private abbrev Test {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set Z₀) (v : Z₀ → F) : Prop :=
  ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ U

private abbrev weightedDir {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : Z₀ → ℝ) (i : Fin 4) (v : Z₀ → F) (z : Z₀) : F :=
  fderiv ℝ v z (Dir i) + (fderiv ℝ ρ z (Dir i) / ρ z) • v z

private abbrev pair {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (μ : Measure Z₀) (f v : Z₀ → F) : ℝ :=
  ∫ z, inner ℝ (f z) (v z) ∂μ

private theorem dir_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Z₀ → F} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ f x (Dir i)) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem weightedDir_test {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : Z₀ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρpos : ∀ x, 0 < ρ x) (i : Fin 4)
    {U : Set Z₀} {v : Z₀ → F} (hv : Test U v) : Test U (weightedDir ρ i v) := by
  have hSup : tsupport (weightedDir ρ i v) ⊆ tsupport v :=
    (tsupport_add _ _).trans (union_subset (tsupport_fderiv_apply_subset ℝ (Dir i))
      (tsupport_smul_subset_right _ v))
  have hdv : ContDiff ℝ ∞ (fun x => fderiv ℝ v x (Dir i)) := dir_smooth hv.1 i
  have hdρ : ContDiff ℝ ∞ (fun x => fderiv ℝ ρ x (Dir i)) := dir_smooth hρ i
  have hρRatio : ContDiff ℝ ∞ (fun x => fderiv ℝ ρ x (Dir i) / ρ x) :=
    hdρ.div hρ (fun x => (hρpos x).ne')
  refine ⟨?_, hv.2.1.of_isClosed_subset (isClosed_tsupport _) hSup, hSup.trans hv.2.2⟩
  unfold weightedDir
  exact hdv.add (hρRatio.smul hv.1)

private theorem pair_integrable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {μ : Measure Z₀} {f v : Z₀ → F} (hf : MemLp f 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun x => inner ℝ (f x) (v x)) μ := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hv.toLp v)).congr
  filter_upwards [hf.coeFn_toLp, hv.coeFn_toLp] with x hx hy
  rw [hx, hy]

private theorem pair_restrict_test {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {μ : Measure Z₀} {W : Set Z₀} {f v : Z₀ → F} (hv : tsupport v ⊆ W) :
    pair (μ.restrict W) f v = pair μ f v := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport (fun hy => hx (hv hy)), inner_zero_right]

private theorem pair_sum_test {ι F : Type*} [Fintype ι] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {μ : Measure Z₀} {f : Z₀ → F} {v : ι → Z₀ → F}
    (hf : MemLp f 2 μ) (hv : ∀ j, MemLp (v j) 2 μ) :
    pair μ f (fun x => ∑ j, v j x) = ∑ j, pair μ f (v j) := by
  change (∫ x, inner ℝ (f x) (∑ j, v j x) ∂μ) =
    ∑ j, ∫ x, inner ℝ (f x) (v j x) ∂μ
  simp_rw [inner_sum]
  rw [integral_finsetSum _ (fun j _ => pair_integrable hf (hv j))]

private theorem weightedDir_sum {ι F : Type*} [Fintype ι] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (ρ : Z₀ → ℝ) (i : Fin 4) {v : ι → Z₀ → F}
    (hv : ∀ j, ContDiff ℝ ∞ (v j)) :
    weightedDir ρ i (fun x => ∑ j, v j x) = fun x => ∑ j, weightedDir ρ i (v j) x := by
  funext x
  change fderiv ℝ (fun y => ∑ j, v j y) x (Dir i) +
    (fderiv ℝ ρ x (Dir i) / ρ x) • (∑ j, v j x) =
    ∑ j, (fderiv ℝ (v j) x (Dir i) + (fderiv ℝ ρ x (Dir i) / ρ x) • v j x)
  rw [fderiv_fun_sum (fun j _ => (hv j).differentiable (by simp) x),
    _root_.sum_apply, Finset.smul_sum, Finset.sum_add_distrib]

private theorem glue_compact_tests {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {μ : Measure Z₀} [IsFiniteMeasureOnCompacts μ] {Ω : Set Z₀} {ρ : Z₀ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρpos : ∀ x, 0 < ρ x) (i : Fin 4)
    {a b coeff : Z₀ → F} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (hCoe : MemLp coeff 2 μ)
    (hLocal : ∀ x ∈ Ω, ∃ W : Set Z₀, IsOpen W ∧ x ∈ W ∧
      ∀ t : Z₀ → F, Test W t →
        pair (μ.restrict W) b t = -pair (μ.restrict W) a (weightedDir ρ i t) +
          pair (μ.restrict W) coeff t)
    {v : Z₀ → F} (hv : Test Ω v) :
    pair μ b v = -pair μ a (weightedDir ρ i v) + pair μ coeff v := by
  classical
  let K := tsupport v
  have hK : IsCompact K := hv.2.1
  have hCov (x : K) : ∃ W : Set Z₀, IsOpen W ∧ x.val ∈ W ∧
      ∀ t : Z₀ → F, Test W t →
        pair (μ.restrict W) b t = -pair (μ.restrict W) a (weightedDir ρ i t) +
          pair (μ.restrict W) coeff t :=
    hLocal x.val (hv.2.2 x.property)
  choose W hOpen hPoint hEq using hCov
  have hCover : K ⊆ ⋃ j, W j := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hPoint ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover W hOpen hCover
  let U (i : t) := W i.val
  have hSub : K ⊆ ⋃ j : t, U j := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (ht hx)
    obtain ⟨hjt, hxj⟩ := mem_iUnion.mp hj
    exact mem_iUnion.mpr ⟨⟨j, hjt⟩, hxj⟩
  obtain ⟨η, hη⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ,Z₀))
    hK.isClosed U (fun j => hOpen j.val) hSub
  let vj (j : t) (x : Z₀) := η j x • v x
  have hVj (j : t) : Test (U j) (vj j) := by
    have hs := tsupport_smul_subset_right (fun x => η j x) v
    have hu := (tsupport_smul_subset_left (fun x => η j x) v).trans (hη j)
    exact ⟨((η j).contMDiff.contDiff).smul hv.1,
      hv.2.1.of_isClosed_subset (isClosed_tsupport _) hs, hu⟩
  have hSum : (fun x => ∑ j, vj j x) = v := by
    funext x
    change (∑ j : t, η j x • v x) = v x
    by_cases hx : x ∈ K
    · have h := η.sum_eq_one hx
      rw [finsum_eq_sum_of_fintype] at h
      rw [← Finset.sum_smul, h, one_smul]
    · simp only [image_eq_zero_of_notMem_tsupport hx, smul_zero, Finset.sum_const_zero]
  have hDerivSum : weightedDir ρ i v = fun x => ∑ j, weightedDir ρ i (vj j) x := by
    calc
      _ = weightedDir ρ i (fun x => ∑ j, vj j x) := congrArg (weightedDir ρ i) hSum.symm
      _ = _ := weightedDir_sum ρ i (fun j => (hVj j).1)
  have hVjMem (j : t) : MemLp (vj j) 2 μ :=
    (hVj j).1.continuous.memLp_of_hasCompactSupport (hVj j).2.1
  have hDjMem (j : t) : MemLp (weightedDir ρ i (vj j)) 2 μ :=
    let hd := weightedDir_test hρ hρpos i (hVj j)
    hd.1.continuous.memLp_of_hasCompactSupport hd.2.1
  have hPairLocal (j : t) :
      pair μ b (vj j) = -pair μ a (weightedDir ρ i (vj j)) + pair μ coeff (vj j) := by
    have h := hEq j.val (vj j) (hVj j)
    rw [pair_restrict_test (hVj j).2.2,
      pair_restrict_test (weightedDir_test hρ hρpos i (hVj j)).2.2,
      pair_restrict_test (hVj j).2.2] at h
    exact h
  calc
    _ = ∑ j, pair μ b (vj j) := hSum ▸ pair_sum_test hb hVjMem
    _ = ∑ j, (-pair μ a (weightedDir ρ i (vj j)) + pair μ coeff (vj j)) :=
      Finset.sum_congr rfl (fun j _ => hPairLocal j)
    _ = _ := by
      rw [hDerivSum, pair_sum_test ha hDjMem, ← hSum, pair_sum_test hCoe hVjMem,
        Finset.sum_add_distrib, Finset.sum_neg_distrib]




private theorem memLp_bounded_operator {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μ : Measure Z₀} {O : Set Z₀} (hO : IsOpen O) (hOae : ∀ᵐ x ∂μ, x ∈ O)
    (hComp : IsCompact (closure O)) {A : Z₀ → F →L[ℝ] G}
    (hA : ContinuousOn A (closure O)) {f : Z₀ → F} (hf : MemLp f 2 μ) :
    MemLp (fun x => A x (f x)) 2 μ := by
  obtain ⟨C, hC⟩ := hComp.exists_bound_of_continuousOn hA
  have hAM : AEStronglyMeasurable A μ := by
    have hRestr : μ.restrict O = μ := Measure.restrict_eq_self_of_ae_mem hOae
    rw [← hRestr]
    exact (hA.mono subset_closure).aestronglyMeasurable hO.measurableSet
  have happ : Continuous (fun p : (F →L[ℝ] G) × F => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  apply hf.of_le_mul (c := C) (happ.comp_aestronglyMeasurable (hAM.prodMk hf.aestronglyMeasurable))
  filter_upwards [hOae] with x hx
  exact ((A x).le_opNorm (f x)).trans
    (mul_le_mul_of_nonneg_right (hC x (subset_closure hx)) (norm_nonneg _))

private theorem translated_ball (c : Z₀) (r : ℝ) (z : Z₀) :
    c + z ∈ Metric.ball c r ↔ z ∈ Metric.ball (0 : Z₀) r := by
  simp only [Metric.mem_ball, dist_eq_norm, sub_zero]
  rw [show c + z - c = z by abel]

private theorem measurePreserving_weight_pull {M N : Measure Z₀} {g : Z₀ → Z₀}
    (h : MeasurePreserving g M N) {w : Z₀ → ℝ≥0∞} (hw : Measurable w) :
    MeasurePreserving g (M.withDensity (w ∘ g)) (N.withDensity w) := by
  refine ⟨h.measurable, ?_⟩
  ext S hS
  rw [Measure.map_apply h.measurable hS, withDensity_apply _ (hS.preimage h.measurable),
    withDensity_apply _ hS]
  calc
    _ = ∫⁻ x, w x ∂(Measure.map g (M.restrict (g ⁻¹' S))) :=
      (lintegral_map hw h.measurable).symm
    _ = _ := by rw [(h.restrict_preimage hS).map_eq]

private theorem translated_physical (c : Z₀) (r : ℝ) {ρ : Z₀ → ℝ} (hρ : Continuous ρ) :
    MeasurePreserving (fun z : Z₀ => c + z)
      (((volume : Measure Z₀).restrict (Metric.ball 0 r)).withDensity
        (fun z => ENNReal.ofReal (ρ (c + z))))
      (((volume : Measure Z₀).restrict (Metric.ball c r)).withDensity
        (fun z => ENNReal.ofReal (ρ z))) := by
  have hVol : MeasurePreserving (fun z : Z₀ => c + z) volume volume :=
    measurePreserving_add_left volume c
  have hRestr := hVol.restrict_preimage (Metric.isOpen_ball (x := c) (ε := r)).measurableSet
  have hPre : (fun z : Z₀ => c + z) ⁻¹' Metric.ball c r = Metric.ball 0 r :=
    Set.ext (translated_ball c r)
  rw [hPre] at hRestr
  let w : Z₀ → ℝ≥0∞ := fun z => ENNReal.ofReal (ρ z)
  change MeasurePreserving (fun z : Z₀ => c + z)
    (((volume : Measure Z₀).restrict (Metric.ball 0 r)).withDensity
      (w ∘ fun z : Z₀ => c + z))
    (((volume : Measure Z₀).restrict (Metric.ball c r)).withDensity w)
  exact measurePreserving_weight_pull (w := w) hRestr hρ.measurable.ennreal_ofReal

private abbrev toOriginalTest {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (c : Z₀) (R : F ≃ₗᵢ[ℝ] G) (v : Z₀ → G) (x : Z₀) : F :=
  R.symm (v (x - c))

private theorem toOriginalTest_data {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (c : Z₀) (R : F ≃ₗᵢ[ℝ] G) {S O : Set Z₀}
    (hImage : (fun z : Z₀ => c + z) '' S ⊆ O) {v : Z₀ → G} (hv : Test S v) :
    Test O (toOriginalTest c R v) := by
  let τ := Homeomorph.addLeft c
  have hSmooth : ContDiff ℝ ∞ (toOriginalTest c R v) :=
    R.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      (hv.1.comp (contDiff_id.sub contDiff_const))
  have hSupp : tsupport (toOriginalTest c R v) ⊆ τ '' tsupport v := by
    apply closure_minimal _ (τ.isClosedMap _ (isClosed_tsupport v))
    intro x hx
    refine ⟨x - c, ?_, show c + (x - c) = x by abel⟩
    by_contra h
    exact hx (show R.symm (v (x - c)) = 0 by rw [image_eq_zero_of_notMem_tsupport h, map_zero])
  exact ⟨hSmooth, (hv.2.1.image τ.continuous).of_isClosed_subset
    (isClosed_tsupport _) hSupp, hSupp.trans ((image_mono hv.2.2).trans hImage)⟩

private theorem translated_weightedDir {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (c : Z₀) (R : F ≃ₗᵢ[ℝ] G) {ρ : Z₀ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    {v : Z₀ → G} (hv : ContDiff ℝ ∞ v) (i : Fin 4) (z : Z₀) :
    weightedDir ρ i (toOriginalTest c R v) (c + z) =
      R.symm (weightedDir (fun x => ρ (c + x)) i v z) := by
  let L := R.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hz : c + z - c = z := by abel
  have hSub : HasFDerivAt (fun x : Z₀ => x - c) (ContinuousLinearMap.id ℝ Z₀) (c + z) :=
    (hasFDerivAt_id (c + z)).sub_const c
  have hAdd : HasFDerivAt (fun x : Z₀ => c + x) (ContinuousLinearMap.id ℝ Z₀) z :=
    (hasFDerivAt_id z).const_add c
  have hV := (hv.differentiable (by simp) (c + z - c)).hasFDerivAt.comp (c + z) hSub
  have hL : fderiv ℝ (toOriginalTest c R v) (c + z) =
      L.comp (fderiv ℝ v (c + z - c)) := by
    change fderiv ℝ (fun x : Z₀ => L (v (x - c))) (c + z) = _
    simpa only [ContinuousLinearMap.comp_id, Function.comp_def]
      using (L.hasFDerivAt.comp (c + z) hV).fderiv
  have hRho : fderiv ℝ (fun x => ρ (c + x)) z = fderiv ℝ ρ (c + z) := by
    have he := (hρ.differentiable (by simp) (c + z)).hasFDerivAt.comp z hAdd
    simpa only [ContinuousLinearMap.comp_id, Function.comp_def] using he.fderiv
  simp only [weightedDir, hL, hRho, ContinuousLinearMap.comp_apply, map_add, map_smul,
    toOriginalTest, hz]
  rfl

private theorem pair_translate_isometry {F G : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (c : Z₀) (R : F ≃ₗᵢ[ℝ] G) {μ μ' : Measure Z₀}
    (hMP : MeasurePreserving (fun x : Z₀ => c + x) μ' μ)
    (a : Z₀ → F) (t : Z₀ → F) (w : Z₀ → G)
    (hV : ∀ x, t (c + x) = R.symm (w x)) :
    pair μ' (fun z => R (a (c + z))) w = pair μ a t := by
  let τ := (Homeomorph.addLeft c).toMeasurableEquiv
  calc
    _ = ∫ x, inner ℝ (a (c + x)) (t (c + x)) ∂μ' := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => by
        change inner ℝ (R (a (c + x))) (w x) = inner ℝ (a (c + x)) (t (c + x))
        rw [hV, ← R.inner_map_map, R.apply_symm_apply])
    _ = _ :=
      hMP.integral_comp τ.measurableEmbedding (fun y : Z₀ => inner ℝ (a y) (t y))

private theorem pair_ae {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {μ : Measure Z₀} {f f' v : Z₀ → F} (hf : f =ᵐ[μ] f') :
    pair μ f v = pair μ f' v :=
  integral_congr_ae (hf.mono fun x hx => congrArg (fun y => inner ℝ y (v x)) hx)




open OriginalASDDataToCoulombQuotient
open private coverGram baseGram coverGram_det quarter_turn_value
  from KnotHolonomy.ProofExecution20261113.OriginalASDNormalCoverHasItsActualSmoothMetricDensity

private def actualCoverGram (ν : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Z₀) : Matrix (Fin 4) (Fin 4) ℝ :=
  let B := ASDGeometry.baseCoordinates
  let N := ASDGeometry.normalProjection
  let J : Model 2 → Model 2 :=
    fun x => WithLp.toLp 2 (fun (i : Fin 2) => if i = 0 then -x 1 else x 0)
  let shear := fun v : Z₀ => N v + (a (B z) (B v) / (ν : ℝ)) • J (N z)
  fun i j =>
    b.tensor (B z) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (B z)).symm (B (Dir i)))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (B z)).symm (B (Dir j))) +
      inner ℝ (shear (Dir i)) (shear (Dir j))

private theorem density_eq_scaled_coverGram (ν : ℕ)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ) :
    originalConeVolumeDensity ν b =
      fun z => (ν : ℝ)⁻¹ * Real.sqrt (Matrix.det (actualCoverGram ν b a z)) := by
  funext z
  have hShear (v : Z₀) :
      ASDGeometry.normalProjection v +
        (a (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates v) / (ν : ℝ)) •
          (WithLp.toLp 2 (fun (i : Fin 2) =>
            if i = 0 then -(ASDGeometry.normalProjection z) 1 else (ASDGeometry.normalProjection z) 0) :
            Model 2) = originalCoverNormalShear ν a z v := by
    rw [← quarter_turn_value, originalCoverNormalShear, div_eq_mul_inv,
      mul_comm (a (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates v))]
  have hG : actualCoverGram ν b a z = coverGram ν b a z := by
    ext i j
    unfold actualCoverGram coverGram originalFullAxisConePairing
    simp only [hShear]
  have hB : baseGram b (ASDGeometry.baseCoordinates z) =
      originalSurfaceMetricGram b (ASDGeometry.baseCoordinates z) := by
    ext i j
    simp only [baseGram, originalSurfaceMetricGram, EuclideanSpace.basisFun_apply]
  simp only [originalConeVolumeDensity, hG, coverGram_det, hB]

private theorem centered_off_axis (c : Z₀) (r : ℝ)
    (hc : ASDGeometry.normalProjection c = 0) :
    (fun z : Z₀ => c + z) '' (Metric.ball 0 r \ {z | ASDGeometry.normalProjection z = 0}) =
      Metric.ball c r \ {z | ASDGeometry.normalProjection z = 0} := by
  have hN (z : Z₀) : ASDGeometry.normalProjection (c + z) =
      ASDGeometry.normalProjection z := by rw [map_add, hc, zero_add]
  have h (z : Z₀) : c + z ∈ Metric.ball c r \ {z | ASDGeometry.normalProjection z = 0} ↔
      z ∈ Metric.ball 0 r \ {z | ASDGeometry.normalProjection z = 0} := by
    simp only [Set.mem_sdiff, mem_ofPred_eq, translated_ball, hN]
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (h z).2 hz
  · intro hx
    have hEq : c + (x - c) = x := by abel
    refine ⟨x - c, (h (x-c)).1 ?_, hEq⟩
    rwa [hEq]

set_option linter.style.haveILetI false in
set_option maxHeartbeats 1400000 in
theorem the_same_native_cover_tensors_have_the_glued_centered_weak_equations :
    expectedType := by
  classical
  intro K disk ν omega S G M E H V X Y
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) := FramedSU2Bundle.normedFiber E
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) := FramedSU2Bundle.hermitianFiber E
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) := FramedSU2Bundle.realNormedFiber E
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) := FramedSU2Bundle.scalarTower E
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  letI : ∀ q : M, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  intro Z A d ofOp hGeo s C U U₀
  letI : ∀ z : Z, Decidable (z ∈ U₀) := fun _ => Classical.propDecidable _
  intro c r hr hClosed O O₀ O' ρ μ ρ' μ' Axis gc D R hD Γ TestX TestA δ δ'
    m T f hf corr hLocal D' Γ'
  clear_value f
  have hν : 0 < ν := hGeo.metric.1
  let b := S.metricData.surfaceMetrics s
  let a := S.metricData.normalConnections s
  obtain ⟨hOff, _, _, _, _, hGramSmooth, hGramPos, _, _, _⟩ :=
    OriginalASDNormalCoverHasItsActualSmoothMetricDensity.the_same_original_normal_cover_metric_extends_with_its_positive_physical_density
      S hGeo s
  change U₀ = U \ Axis at hOff
  change ContDiff ℝ ∞ (fun z => Real.sqrt (Matrix.det (actualCoverGram ν b a z))) at hGramSmooth
  change (∀ z, 0 < Real.sqrt (Matrix.det (actualCoverGram ν b a z))) at hGramPos
  have hρEq : ρ = fun z => (ν : ℝ)⁻¹ * Real.sqrt (Matrix.det (actualCoverGram ν b a z)) :=
    density_eq_scaled_coverGram ν b a
  have hρ : ContDiff ℝ ∞ ρ := by
    rw [hρEq]
    exact contDiff_const.mul hGramSmooth
  have hρPos (z : Z) : 0 < ρ z := by
    rw [hρEq]
    exact mul_pos (inv_pos.mpr (by exact_mod_cast hν)) (hGramPos z)
  have hO : IsOpen O := Metric.isOpen_ball
  have hOclosed : closure O ⊆ Metric.closedBall c r :=
    closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  have hOcompact : IsCompact (closure O) :=
    (isCompact_closedBall c r).of_isClosed_subset isClosed_closure hOclosed
  have hOin : closure O ⊆ U := hOclosed.trans hClosed
  have hOU : O ⊆ U := subset_closure.trans hOin
  have hCsource : c ∈ C.chart.chart.source :=
    C.chart.chart.map_target (S.atlas.covers_surface s)
  have hcImage : C.chart.chart c = Completion.surfaceMap disk s :=
    C.chart.chart.right_inv (S.atlas.covers_surface s)
  have hc : ASDGeometry.normalProjection c = 0 :=
    (original_normal_projection_zero_iff c).2 ((C.chart.surface_iff c hCsource).1 ⟨s, hcImage.symm⟩)
  have hO₀ : O₀ = O \ Axis := by
    change O ∩ U₀ = _
    rw [hOff]
    ext z
    constructor
    · intro hz
      exact ⟨hz.1, hz.2.2⟩
    · intro hz
      exact ⟨hz.1, hOU hz.1, hz.2⟩
  have hImage : (fun z : Z => c + z) '' (O' \ Axis) = O₀ := by
    rw [hO₀]
    exact centered_off_axis c r hc
  have hTrans : ContDiff ℝ ∞ (fun z : Z => c + z) := contDiff_const.add contDiff_id
  have hρ'Smooth : ContDiff ℝ ∞ ρ' := by
    simpa only [ρ', Function.comp_def] using hρ.comp hTrans
  have hρ'Pos (z : Z) : 0 < ρ' z := hρPos (c+z)
  have hMP : MeasurePreserving (fun z : Z => c + z) μ' μ := by
    change MeasurePreserving (fun z : Z₀ => c + z)
      (((volume : Measure Z₀).restrict (Metric.ball 0 r)).withDensity
        (fun z => ENNReal.ofReal (ρ (c + z))))
      (((volume : Measure Z₀).restrict (Metric.ball c r)).withDensity
        (fun z => ENNReal.ofReal (ρ z)))
    exact translated_physical (ρ := ρ) c r hρ.continuous
  have hMap : MapsTo (fun z : Z => c + z) O' U :=
    fun z hz => hOU ((translated_ball c r z).2 hz)

  have hΓentry (i j l : Fin 4) :
      ContDiff ℝ ∞ (fun z : Z => (Γ z (d i) (d j)).ofLp l) := by
    let proj := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) l
    have h := proj.contDiff.comp (original_cover_christoffel_smooth gc (d i) (d j))
    simpa only [Γ, proj, Function.comp_def, PiLp.proj_apply,
      original_cover_christoffel_linear_value] using h
  have hΓ'Smooth : ContDiffOn ℝ ∞ Γ' O' := by
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    apply contDiffOn_pi.mpr
    intro l
    exact ((hΓentry i j l).comp hTrans).contDiffOn
  let Fwd := R.toContinuousLinearEquiv.toContinuousLinearMap
  let Bwd := R.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hD'Smooth (i : Fin 4) : ContDiffOn ℝ ∞ (D' i) O' := by
    have hTransport : ContDiffOn ℝ ∞ (fun z : Z => D (c+z) (d i)) O' :=
      (hD (d i)).comp hTrans.contDiffOn hMap
    have hBwd : ContDiffOn ℝ ∞ (fun _ : Z => Bwd) O' := contDiffOn_const
    have hRight : ContDiffOn ℝ ∞ (fun z : Z => (D (c+z) (d i)).comp Bwd) O' :=
      hTransport.clm_comp hBwd
    have hFwd : ContDiffOn ℝ ∞ (fun _ : Z => Fwd) O' := contDiffOn_const
    exact hFwd.clm_comp hRight

  letI : IsLocallyFiniteMeasure μ := IsLocallyFiniteMeasure.withDensity_ofReal hρ.continuous
  have hOae : ∀ᵐ z ∂μ, z ∈ O :=
    (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem hO.measurableSet (μ := (volume : Measure Z)))
  have hCorrMem (k : ℕ) (i : Fin 4) (w : Fin k → Fin 4) : MemLp (corr k i w) 2 μ := by
    have hBundle : MemLp (fun z => D z (d i) (f k w z)) 2 μ :=
      memLp_bounded_operator (A := fun z => D z (d i)) hO hOae hOcompact
        ((hD (d i)).continuousOn.mono hOin) (hf k w)
    have hΓterm (l : Fin k) (j : Fin 4) :
        MemLp (fun z => (Γ z (d i) (d (w l))).ofLp j • f k (Function.update w l j) z) 2 μ := by
      let coeff : Z → ℝ := fun z => (Γ z (d i) (d (w l))).ofLp j
      let aΓ (z : Z) : X →L[ℝ] X := coeff z • ContinuousLinearMap.id ℝ X
      have hCoeff : Continuous coeff := (hΓentry i (w l) j).continuous
      have hId : Continuous (fun _ : Z => ContinuousLinearMap.id ℝ X) := continuous_const
      have hAΓ : ContinuousOn aΓ (closure O) := (hCoeff.smul hId).continuousOn
      simpa only [aΓ, coeff, smul_apply, id_apply] using
        (memLp_bounded_operator hO hOae hOcompact hAΓ (hf k (Function.update w l j)))
    have hTangent : MemLp
        (fun z => ∑ l : Fin k, ∑ j : Fin 4,
          (Γ z (d i) (d (w l))).ofLp j • f k (Function.update w l j) z) 2 μ :=
      memLp_finsetSum Finset.univ (fun l _ =>
        memLp_finsetSum Finset.univ (fun j _ => hΓterm l j))
    exact hBundle.sub hTangent
  have hGlue (k : ℕ) (i : Fin 4) (w : Fin k → Fin 4) (hk : k < m)
      (v : Z → X) (hv : TestX O₀ v) :
      pair μ (f (k+1) (Fin.cons i w)) v =
        -pair μ (f k w) (δ i v) + pair μ (corr k i w) v := by
    refine glue_compact_tests hρ hρPos i (hf k w) (hf (k+1) (Fin.cons i w)) (hCorrMem k i w) ?_ hv
    intro x hx
    obtain ⟨W, hOpen, hIn, _, _, hEq⟩ := hLocal x hx
    exact ⟨W, hOpen, hIn, fun t ht => hEq k i w t hk ht⟩

  let F (k : ℕ) (w : Fin k → Fin 4) (z : Z) := R (f k w (c+z))
  have hLift (k : ℕ) (w : Fin k → Fin 4) : MemLp (F k w) 2 μ' :=
    ((hf k w).comp_measurePreserving hMP).continuousLinearMap_comp Fwd
  let J (k : ℕ) (w : Fin k → Fin 4) := (hLift k w).toLp (F k w)
  have hRead (k : ℕ) (w : Fin k → Fin 4) : (fun z : Z => J k w z) =ᵐ[μ'] F k w :=
    (hLift k w).coeFn_toLp
  have hNorm (k : ℕ) (w : Fin k → Fin 4) :
      eLpNorm (fun z : Z => J k w z) 2 μ' = eLpNorm (f k w) 2 μ := by
    rw [eLpNorm_congr_ae (hRead k w)]
    have hraw := (hf k w).comp_measurePreserving hMP
    calc
      _ = eLpNorm ((f k w) ∘ (fun z : Z => c+z)) 2 μ' :=
        eLpNorm_congr_norm_ae (hLift k w).aestronglyMeasurable hraw.aestronglyMeasurable
          (Eventually.of_forall (fun z => R.norm_map _))
      _ = _ := eLpNorm_comp_measurePreserving (hf k w).aestronglyMeasurable hMP
  refine ⟨hImage, hρ'Smooth, hρ'Pos, hMP, hD'Smooth, hΓ'Smooth, J, hRead, hNorm, ?_⟩
  intro k i w v hk hv
  let t := toOriginalTest c R v
  have ht : TestX O₀ t := toOriginalTest_data c R hImage.subset hv
  have hTest (z : Z) : t (c + z) = R.symm (v z) := by
    change R.symm (v (c + z - c)) = _
    rw [show c + z - c = z by abel]
  have hTestD (z : Z) : δ i t (c+z) = R.symm (δ' i v z) :=
    translated_weightedDir c R hρ hv.1 i z
  have hCorrRead :
      (fun z : Z => D' i z (J k w z) -
        ∑ l : Fin k, ∑ j : Fin 4, Γ' z i (w l) j • J k (Function.update w l j) z) =ᵐ[μ']
      (fun z => R (corr k i w (c+z))) := by
    filter_upwards [ae_all_iff.2 (fun a => hRead k a)] with z hz
    simp only [hz, F]
    change R (D (c+z) (d i) (R.symm (R (f k w (c+z))))) -
      (∑ l : Fin k, ∑ j : Fin 4, (Γ (c+z) (d i) (d (w l))).ofLp j •
        R (f k (Function.update w l j) (c+z))) = R (corr k i w (c+z))
    rw [R.symm_apply_apply]
    simp only [corr, map_sub, map_sum, map_smul]
  change pair μ' (fun z => J (k+1) (Fin.cons i w) z) v =
    -pair μ' (fun z => J k w z) (δ' i v) +
      pair μ' (fun z => D' i z (J k w z) -
        ∑ l : Fin k, ∑ j : Fin 4, Γ' z i (w l) j • J k (Function.update w l j) z) v
  rw [pair_ae (hRead (k+1) (Fin.cons i w)), pair_ae (hRead k w), pair_ae hCorrRead]
  rw [pair_translate_isometry c R hMP (f (k+1) (Fin.cons i w)) t v hTest,
    pair_translate_isometry c R hMP (f k w) (δ i t) (δ' i v) hTestD,
    pair_translate_isometry c R hMP (corr k i w) t v hTest]
  exact hGlue k i w hk t ht



end KnotHolonomy.ProofExecution20261113.OriginalASDWeakCoverTestsGlueInTheirActualCenteredChart
