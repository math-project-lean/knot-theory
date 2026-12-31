import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientLocalH1L4
import KnotHolonomy.ProofExecution20261113.S4FourCoordinateLocalSmoothRellich

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 13000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompactRegionsReadTheSameLowerScalarJetsCompactly

universe u v

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  let err ← IO.getStderr
  err.putStrLn s!"B1138:{stage}:NOT_PASS {← IO.monoMsNow}"
  err.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private theorem indicator_multiplier {P F : Type*} [MeasurableSpace P]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure P) (A : Set P) (hA : MeasurableSet A) :
    ∃ I : Lp F 2 μ →L[ℝ] Lp F 2 μ,
      ∀ x, (fun p => I x p) =ᵐ[μ] A.indicator (fun p => x p) := by
  obtain ⟨I, _, hI⟩ := bounded_real_scalar_L2_multiplier μ (F := F)
    (A.indicator fun _ => (1 : ℝ)) (measurable_const.indicator hA) 1 (by norm_num)
    (fun p => by by_cases hp : p ∈ A <;> simp [hp])
  refine ⟨I, fun x => (hI x).trans (.of_forall fun p => ?_)⟩
  by_cases hp : p ∈ A <;> simp [hp]

/-- Split an arbitrary measurable subset along a finite subcover by disjoint indicators. -/
private theorem compact_localization_of_cover {P X F : Type*}
    [TopologicalSpace P] [MeasurableSpace P] [OpensMeasurableSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure P) (J : X →L[ℝ] Lp F 2 μ)
    (hloc : ∀ p : P, ∃ V : Set P, IsOpen V ∧ p ∈ V ∧
      ∀ A : Set P, MeasurableSet A → A ⊆ V →
        ∃ L : X →L[ℝ] Lp F 2 μ, IsCompactOperator L ∧
          ∀ x, (fun q => L x q) =ᵐ[μ] A.indicator (fun q => J x q))
    (s : Set P) (hs : IsCompact s) (A : Set P) (hA : MeasurableSet A) (hAs : A ⊆ s) :
    ∃ L : X →L[ℝ] Lp F 2 μ, IsCompactOperator L ∧
      ∀ x, (fun q => L x q) =ᵐ[μ] A.indicator (fun q => J x q) := by
  classical
  choose V hV hPV hlocal using hloc
  have hc : s ⊆ ⋃ p, V p := fun p _ => Set.mem_iUnion.mpr ⟨p, hPV p⟩
  obtain ⟨t, ht⟩ := hs.elim_finite_subcover V hV hc
  refine (show ∀ (t : Finset P) (A : Set P), MeasurableSet A → A ⊆ ⋃ p ∈ t, V p →
      ∃ L : X →L[ℝ] Lp F 2 μ, IsCompactOperator L ∧
        ∀ x, (fun q => L x q) =ᵐ[μ] A.indicator (fun q => J x q) from ?_) t A hA (hAs.trans ht)
  intro t
  induction t using Finset.induction_on with
  | empty =>
      intro A _ hA
      have he : A = ∅ := by simpa using hA
      subst A
      exact ⟨0, isCompactOperator_zero, fun x => by
        rw [zero_apply, Set.indicator_empty]
        exact Lp.coeFn_zero F 2 μ⟩
  | @insert p t hp ih =>
      intro A hm hA
      obtain ⟨L, hL, hLa⟩ := hlocal p (A ∩ V p) (hm.inter (hV p).measurableSet) inter_subset_right
      have hrem : A \ V p ⊆ ⋃ q ∈ t, V q := by
        intro q hq
        have hall := hA hq.1
        rw [Finset.set_biUnion_insert] at hall
        exact hall.resolve_left hq.2
      obtain ⟨R, hR, hRa⟩ := ih (A \ V p) (hm.diff (hV p).measurableSet) hrem
      refine ⟨L + R, hL.add hR, ?_⟩
      intro x
      filter_upwards [hLa x, hRa x, Lp.coeFn_add (L x) (R x)] with q hl hr ha
      change (L x + R x) q = _
      rw [ha, Pi.add_apply, hl, hr]
      by_cases hq : q ∈ A <;> by_cases hv : q ∈ V p <;> simp [hq, hv]

/-- A compact chart read controls the actual localized values on a dense core. -/
private theorem compact_from_dense_family {X H Y α : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (fromCore : α → X) (hd : DenseRange fromCore) (L : X →L[ℝ] Y)
    (z : α → H) (M : ℝ) (hM : 0 ≤ M)
    (hTot : TotallyBounded (z '' {c | ‖fromCore c‖ ≤ 2}))
    (hb : ∀ c d, ‖L (fromCore c) - L (fromCore d)‖ ≤ M * ‖z c - z d‖) :
    IsCompactOperator L := by
  classical
  let K := z '' {c | ‖fromCore c‖ ≤ 2}
  let g : K → Y := fun w => L (fromCore (Classical.choose w.property))
  have gVal (w : K) (c : α) (hw : z c = w.val) : g w = L (fromCore c) := by
    have he := (Classical.choose_spec w.property).2
    have h := hb (Classical.choose w.property) c
    rw [he, hw, sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  have hg : LipschitzWith ⟨M, hM⟩ g := by
    apply LipschitzWith.of_dist_le_mul
    intro w₁ w₂
    change dist (g w₁) (g w₂) ≤ M * dist w₁.val w₂.val
    rw [dist_eq_norm, dist_eq_norm]
    have h := hb (Classical.choose w₁.property) (Classical.choose w₂.property)
    rwa [(Classical.choose_spec w₁.property).2, (Classical.choose_spec w₂.property).2] at h
  have hs : TotallyBounded (Set.range g) := by
    have hk : TotallyBounded (Set.univ : Set K) := by
      rw [← totallyBounded_image_iff isUniformEmbedding_subtype_val.isUniformInducing, Set.image_univ, Subtype.range_coe]
      exact hTot
    simpa only [Set.image_univ] using hk.image hg.uniformContinuous
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall L.toLinearMap (r := 1) zero_lt_one).2 ?_
  have hComp : IsCompact (closure (Set.range g)) :=
    (totallyBounded_closure.mpr hs).isCompact_of_isClosed isClosed_closure
  apply hComp.of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hδ : 0 < min 1 (ε / (‖L‖ + 1)) := lt_min zero_lt_one (div_pos hε (by positivity))
  obtain ⟨_, ⟨c, rfl⟩, hc⟩ := Metric.mem_closure_iff.mp (hd x) _ hδ
  have hcx : ‖fromCore c‖ ≤ 2 := by
    have htri := norm_add_le (fromCore c - x) x
    rw [sub_add_cancel] at htri
    have hx' : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have hcx' : ‖fromCore c - x‖ < 1 := by
      rw [← dist_eq_norm, dist_comm]
      exact hc.trans_le (min_le_left _ _)
    linarith
  let w : K := ⟨z c, c, hcx, rfl⟩
  refine ⟨g w, Set.mem_range_self w, ?_⟩
  rw [gVal w c rfl, dist_comm, dist_eq_norm]
  change ‖L (fromCore c) - L x‖ < ε
  rw [← map_sub]
  have hdist : ‖fromCore c - x‖ < ε / (‖L‖ + 1) := by
    rw [← dist_eq_norm, dist_comm]
    exact hc.trans_le (min_le_right _ _)
  have hscale : (‖L‖ + 1) * ‖fromCore c - x‖ < ε := by
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp hdist
  exact (L.le_opNorm _).trans_lt (lt_of_le_of_lt (by gcongr; linarith) hscale)

private theorem l2_norm_as_sqrt {P F : Type*} [MeasurableSpace P]
    [NormedAddCommGroup F] {μ : Measure P} {f : P → F} (hf : MemLp f 2 μ) :
    Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖hf.toLp f‖ := by
  rw [Lp.norm_toLp, Real.sqrt_eq_rpow, eLpNorm_eq_lintegral_rpow_enorm_toReal
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num) hf.aestronglyMeasurable, ← ENNReal.toReal_rpow]
  norm_num only [ENNReal.toReal_ofNat, inv_eq_one_div, ENNReal.rpow_natCast]
  congr 1
  rw [← integral_toReal]
  · simp
  · exact hf.aestronglyMeasurable.enorm.pow_const 2
  · exact .of_forall fun x => ENNReal.rpow_lt_top_of_nonneg (by norm_num) (show ‖f x‖ₑ ≠ ⊤ from by simp)

/-- Apply the four-coordinate Rellich theorem to each real output coordinate and reconstruct the finite vector. -/
private theorem coordinate_readouts_rellich {ι α : Type*} [Fintype ι]
    (K : Set (Model 4)) (hK : IsCompact K) (M₀ M₁ : ℝ)
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (F : α → Model 4 → EuclideanSpace ℝ ι)
    (hs : ∀ c, Function.support (F c) ⊆ K) (hF : ∀ c, ContDiff ℝ ∞ (F c))
    (hm : ∀ c, MemLp (F c) 2 volume)
    (hd : ∀ c, MemLp (fderiv ℝ (F c)) 2 volume)
    (h₀ : ∀ c, ‖(hm c).toLp (F c)‖ ≤ M₀)
    (h₁ : ∀ c, ‖(hd c).toLp (fderiv ℝ (F c))‖ ≤ M₁) :
    TotallyBounded (Set.range fun c => (hm c).toLp (F c)) := by
  classical
  let C := EuclideanSpace ℂ (Fin 2 × Fin 2)
  let k : Fin 2 × Fin 2 := (0,0)
  let I : ℝ →L[ℝ] C :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single k 1)
  let E : ι → EuclideanSpace ℝ ι →L[ℝ] C := fun i =>
    I.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) i)
  let D : ι → C →L[ℝ] EuclideanSpace ℝ ι := fun i =>
    (Complex.reCLM.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 × Fin 2 => ℂ) k)).smulRight (EuclideanSpace.single i 1)
  have hDE (x : EuclideanSpace ℝ ι) : ∑ i, D i (E i x) = x := by
    ext i
    have hk : (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 × Fin 2 => ℂ) k) (EuclideanSpace.single k 1) = 1 := by
      change EuclideanSpace.single k (1 : ℂ) k = 1
      simp
    simp [D, E, I, hk, Pi.single_apply]
  let f : ι → α → Model 4 → C := fun i c => E i ∘ F c
  have hfm (i c) : MemLp (f i c) 2 volume := (hm c).continuousLinearMap_comp (E i)
  have hfd (i c) : ∀ x, fderiv ℝ (f i c) x = (E i).comp (fderiv ℝ (F c) x) := by
    intro x
    exact ((E i).hasFDerivAt.comp x ((hF c).differentiable (by simp) x).hasFDerivAt).fderiv
  have hfdm (i c) : MemLp (fderiv ℝ (f i c)) 2 volume := by
    have hh := (hd c).continuousLinearMap_comp ((ContinuousLinearMap.compL ℝ
      (Model 4) (EuclideanSpace ℝ ι) C) (E i))
    convert hh using 1
    exact funext (hfd i c)
  have hi (i) : IsCompact (closure (Set.range fun c => (hfm i c).toLp (f i c))) := by
    obtain ⟨hTot, _⟩ :=
      S4FourCoordinateLocalSmoothRellich.actual_four_coordinate_supported_smooth_rellich
        K (‖E i‖ * M₀) (‖E i‖ * M₁) hK (by positivity) (by positivity)
    apply TotallyBounded.isCompact_of_isClosed _ isClosed_closure
    apply totallyBounded_closure.mpr
    apply hTot.subset
    rintro _ ⟨c, rfl⟩
    refine ⟨f i c, hfm i c, (E i).contDiff.comp (hF c), ?_, ?_, ?_, rfl⟩
    · intro x hx
      apply hs c
      by_contra hn
      have he : F c x = 0 := notMem_support.mp hn
      exact hx (show E i (F c x) = 0 by simp [he])
    · apply le_trans (b := ‖E i‖ * ‖(hm c).toLp (F c)‖) _ (by gcongr; exact h₀ c)
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [(hm c).coeFn_toLp, (hfm i c).coeFn_toLp] with x hₓ hᵢ
      rw [hₓ, hᵢ]
      exact (E i).le_opNorm (F c x)
    · rw [l2_norm_as_sqrt (hfdm i c)]
      apply le_trans (b := ‖E i‖ * ‖(hd c).toLp (fderiv ℝ (F c))‖) _ (by gcongr; exact h₁ c)
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [(hd c).coeFn_toLp, (hfdm i c).coeFn_toLp] with x hₓ hᵢ
      rw [hₓ, hᵢ, hfd i c]
      exact ContinuousLinearMap.opNorm_comp_le _ _
  let combine : (ι → Lp C 2 (volume : Measure (Model 4))) →
      Lp (EuclideanSpace ℝ ι) 2 (volume : Measure (Model 4)) := fun y =>
    ∑ i, (D i).compLpL 2 volume (y i)
  have hcont : Continuous combine := by
    exact continuous_finsetSum _ fun i _ =>
      ((D i).compLpL 2 volume).continuous.comp (continuous_apply i)
  refine ((isCompact_pi_infinite hi).image hcont).totallyBounded.subset ?_
  rintro _ ⟨c, rfl⟩
  refine ⟨fun i => (hfm i c).toLp (f i c), fun i => subset_closure (Set.mem_range_self c), ?_⟩
  apply Lp.ext
  have hcoe (i) : (fun q => ((D i).compLpL 2 volume ((hfm i c).toLp (f i c))) q)
      =ᵐ[volume] fun q => D i (E i (F c q)) :=
    ((D i).coeFn_compLpL ((hfm i c).toLp (f i c))).trans
      ((hfm i c).coeFn_toLp.fun_comp (D i))
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
    (fun i => (D i).compLpL 2 volume ((hfm i c).toLp (f i c))),
    ae_all_iff.2 hcoe, (hm c).coeFn_toLp] with x hsum hx hval
  change (∑ i, (D i).compLpL 2 volume ((hfm i c).toLp (f i c))) x = _
  rw [hsum, hval, Finset.sum_apply]
  simp_rw [hx]
  exact hDE (F c x)

run_cmd recordBoundary "FIXED_CHART_RELLICH_DONE"

set_option linter.style.haveILetI false in
/-- Compare the same cutoff chart difference with the native difference on a measurable plateau subset. -/
private theorem native_chart_reverse_L2
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G)
      (μ : ASDGeometry.VolumeMeasure G), ASDGeometry.MetricVolumeCondition G g μ →
    ∀ (Q : Set (Model 4)), IsCompact Q → Q ⊆ AdjointTensorChartReadout.chartDomain E J a →
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∀ (Ω : Set (ASDGeometry.Complement G)), MeasurableSet Ω →
        Ω ⊆ (extChartAt (𝓡 4) a).source ∩
          (extChartAt (𝓡 4) a) ⁻¹' AdjointTensorChartReadout.chartDomain E J a →
      ∀ {F H : Type*} [NormedAddCommGroup F] [NormedAddCommGroup H]
        (f : Model 4 → F) (h : ASDGeometry.Complement G → H),
        AEStronglyMeasurable f volume → AEStronglyMeasurable h μ →
        Function.support f ⊆ Q →
        (∀ q ∈ Ω, ‖h q‖ = ‖f ((extChartAt (𝓡 4) a) q)‖) →
        eLpNorm (Ω.indicator h) 2 μ ≤ B * eLpNorm f 2 volume := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro g a μ hμ Q hQ hs
  let U := AdjointTensorChartReadout.chartDomain E J a
  let e := extChartAt (𝓡 4) a
  let D := e.source ∩ e ⁻¹' U
  let N := LocalWeightedMatrixIBP.localWeightedVolume U (AdjointCoordinateDensity.density G g a)
  have hU : IsOpen U := AdjointTensorLocalOperator.chartDomain_isOpen E J a
  have hUt : U ⊆ e.target := fun _ hz => hz.1
  obtain ⟨B,hB,hBμ⟩ := original_compact_density_upper_measure_bound U Q hQ hs
    (AdjointCoordinateDensity.density G g a)
    ((AdjointCoordinateDensity.density_contDiffOn g a).continuousOn.mono (fun z hz => (hs hz).1))
  refine ⟨B ^ (1/2 : ℝ), ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB, ?_⟩
  intro Ω hΩ hΩD F H _ _ f h hfvol hhvol hfsupp hpair
  have he : AEMeasurable e (μ.restrict D) :=
    (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a μ).mono_measure
      (Measure.restrict_mono_set μ inter_subset_left)
  have hm : Measure.map e (μ.restrict D) = N :=
    MetricVolumeChartRestriction.metricVolume_map_restrict_open g a μ hμ U hU hUt
  have hf : AEStronglyMeasurable f N :=
    AEStronglyMeasurable.mono_ac (MeasureTheory.withDensity_absolutelyContinuous _ _) hfvol.restrict
  have hfmap : AEStronglyMeasurable f (Measure.map e (μ.restrict D)) := by rw [hm]; exact hf
  have hh : AEStronglyMeasurable (Ω.indicator h) μ := hhvol.indicator hΩ
  have hhsupp : Function.support (Ω.indicator h) ⊆ D := by
    intro q hq
    apply hΩD
    by_contra hn
    exact hq (Set.indicator_of_notMem hn h)
  have hbound : ∀ᵐ q ∂μ.restrict D, ‖Ω.indicator h q‖ ≤ ‖(f ∘ e) q‖ :=
    .of_forall fun q => by
      by_cases hq : q ∈ Ω
      · rw [Set.indicator_of_mem hq]
        exact (hpair q hq).le
      · simp only [Set.indicator_of_notMem hq, norm_zero]
        exact norm_nonneg _
  have hLeb : eLpNorm f 2 (N.restrict Q) ≤
      B ^ (1/2 : ℝ) * eLpNorm f 2 ((volume : Measure (Model 4)).restrict Q) := by
    convert eLpNorm_le_of_measure_le_smul hBμ (f := f) (p := 2) using 1; norm_num
  calc
    _ = eLpNorm (Ω.indicator h) 2 (μ.restrict D) := by
      rw [eLpNorm_restrict_eq_of_support_subset hh hhsupp]
    _ ≤ eLpNorm (f ∘ e) 2 (μ.restrict D) := eLpNorm_mono_ae hh.restrict hbound
    _ = eLpNorm f 2 N := by rw [← hm]; exact (eLpNorm_map_measure hfmap he).symm
    _ = eLpNorm f 2 (N.restrict Q) := by rw [eLpNorm_restrict_eq_of_support_subset hf hfsupp]
    _ ≤ B ^ (1/2 : ℝ) * eLpNorm f 2 ((volume : Measure (Model 4)).restrict Q) := hLeb
    _ ≤ B ^ (1/2 : ℝ) * eLpNorm f 2 volume := by
      gcongr
      exact Measure.restrict_le_self

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 150000 in
theorem original_local_compact_sets_give_compact_reads_of_the_same_two_lower_scalar_jets :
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
  S.GeometryConditions →
  let W := ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 2;
  let Tensor := ASDAdjoint.CovariantTensor E 0;
  let Phys := fun (φ : P → ℝ) (w : W) (T : Tensor) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 0 2 φ w T;
  let JC := fun j : Fin 2 =>
    CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 j.val;
  ∀ (φ : P → ℝ), (∀ p, φ p ≠ 0) →
    ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (enc : X ≃ₜ W) (readX : X → Tensor),
      (∀ x, Phys φ (enc x) (readX x)) →
      (∀ x y (c : ℝ), readX (x+c•y) = readX x + c•readX y) →
      ∃ J2 : (j : Fin 2) → X →L[ℝ] Lp (JC j) 2 μ,
        (∀ (j : Fin 2) (x : X), J2 j x = (enc x).val ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩) ∧
        ∀ (s : Set P), IsCompact s → ∀ (A : Set P), MeasurableSet A → A ⊆ s →
          ∃ Jc : (j : Fin 2) → X →L[ℝ] Lp (JC j) 2 μ,
            (∀ j, IsCompactOperator (Jc j)) ∧
            ∀ (j : Fin 2) (x : X), (fun p => Jc j x p) =ᵐ[μ] A.indicator (fun p => J2 j x p) := by
  classical
  intro K disk ν omega S G P E J g Aref Dref _ _ μ hGeom _ _ _ _ φ hφ X _ _ enc readX hPhys hlin
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  run_tac do
    let err ← IO.getStderr
    err.putStrLn s!"B1138:ACTUAL_RAW_AND_DICTIONARIES_OPEN:NOT_PASS {← IO.monoMsNow}"
    err.flush
  obtain ⟨F, _, hFval, _, _⟩ := original_carrier_full_jet_clm E J S.atlas g μ Aref Dref
    hGeom.volume 0 2 φ hφ X enc readX hPhys hlin
  let idx : Fin 2 → Fin 3 := fun j => ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩
  let JC := fun j : ℕ => CovariantSobolev.JetValue (n := 4)
    (r := ASDDomains.coefficientDimension) 0 j
  let J2 : (j : Fin 2) → X →L[ℝ] Lp (JC j.val) 2 μ := fun j => originalJetComponent μ F (idx j)
  have hJ2 (j : Fin 2) (x : X) : J2 j x = (enc x).val (idx j) := by
    change originalJetComponent μ F (idx j) x = _
    rw [originalJetComponent_value, hFval]
  refine ⟨J2, hJ2, ?_⟩
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2
  let fromCore : Core → X := fun c => enc.symm (ASDDomains.ofCore E J S.atlas g μ Aref Dref 0 2 c)
  have hDense : DenseRange fromCore :=
    original_core_dense_in_carrier E J S.atlas g μ Aref Dref 0 2 X enc
  let Jet (c : Core) (j : ℕ) :=
    AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref (p := 0) c.val.val c.val.property.1 j
  let hJet (c : Core) (j : ℕ) :=
    AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref Dref (p := 0) c.val.val c.val.property.1 j
  let Native := fun (c : Core) (j : ℕ) => fun q =>
    CFCMetricReadout.originalTensorReadout (n := 4) (M := P) (V := ASDAdjoint.Fiber E)
      (p := CovariantSobolev.tensorRank 0 j) ASDAdjoint.AdjointModel
      g q ASDDomains.coefficientBasis (Jet c j q)
  let Weighted := fun (c : Core) (i : ℕ) =>
    CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val
      ASDDomains.coefficientBasis (fun _ => 1) c.val.val i
  have hNativeEq (c : Core) (i : ℕ) : Native c i = Weighted c i :=
    original_smooth_native_jet_readout_is_actual_weighted_jet E J g Aref Dref
      c.val.val c.val.property.1 i
  have hNative (c : Core) (j : Fin 3) : MemLp (Native c j.val) 2 μ :=
    (hNativeEq c j.val).symm ▸ c.val.property.2 j
  have hCoreRead (c : Core) (j : Fin 2) :
      J2 j (fromCore c) = (c.val.property.2 (idx j)).toLp (Weighted c j.val) := by
    rw [hJ2 j (fromCore c)]
    change (enc (enc.symm _)).val (idx j) = _
    rw [enc.apply_symm_apply]
    rfl
  have hNativeAE (c : Core) (j : Fin 2) :
      (fun q => J2 j (fromCore c) q) =ᵐ[μ] Native c j.val := by
    rw [hCoreRead c j, hNativeEq c j.val]
    exact (c.val.property.2 (idx j)).coeFn_toLp
  have hCoreF (c : Core) : F (fromCore c) = ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2 c := by
    rw [hFval (fromCore c)]
    change (enc (enc.symm _)).val = _
    rw [enc.apply_symm_apply]
    rfl
  let Small := {c : Core // ‖fromCore c‖ ≤ 2}
  let M := ‖F‖ * 2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hNativeNorm (c : Small) (i : Fin 3) : eLpNorm (Native c.val i.val) 2 μ ≤ ENNReal.ofReal M := by
    apply (original_core_native_jet_L2_le_actual_full_jet_norm E J S.atlas g μ Aref Dref
      0 2 c.val i).trans
    rw [← hCoreF]
    exact ENNReal.ofReal_le_ofReal ((F.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left c.property (norm_nonneg _)))
  run_tac do
    let err ← IO.getStderr
    err.putStrLn s!"B1138:ORIGINAL_NATIVE_CORE_VALUES_READY:NOT_PASS {← IO.monoMsNow}"
    err.flush
  have hLocal (j : Fin 2) (a : P) : ∃ V : Set P, IsOpen V ∧ a ∈ V ∧
      ∀ A : Set P, MeasurableSet A → A ⊆ V →
        ∃ L : X →L[ℝ] Lp (JC j.val) 2 μ, IsCompactOperator L ∧
          ∀ x, (fun q => L x q) =ᵐ[μ] A.indicator (fun q => J2 j x q) := by
    obtain ⟨χ, V, hχ, hc, hs, _, hV, ha, _, hVsource, hplateau⟩ :=
      original_regular_point_has_chart_cutoff_inside_native_open E J a Set.univ isOpen_univ (Set.mem_univ a)
    let U := AdjointTensorChartReadout.chartDomain E J a
    let Q := tsupport χ
    let e := extChartAt (𝓡 4) a
    have hU : IsOpen U := AdjointTensorLocalOperator.chartDomain_isOpen E J a
    let bF := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
    let r := Module.finrank ℝ ASDAdjoint.AdjointModel
    let p := CovariantSobolev.tensorRank 0 j.val
    let Chart := fun (c : Core) (i : ℕ) =>
      originalActualTensorJetChartFamily E J g Aref Dref a bF 0 c.val.val c.val.property.1 i
    have hChart (c : Core) (i : ℕ) : ContDiffOn ℝ ∞ (Chart c i) U :=
      original_actual_tensor_jet_chart_family_smooth E J g Aref Dref a bF 0 c.val.val c.val.property.1 i
    let Z := fun (c : Core) => fun z => χ z • Chart c j.val z
    have hZ (c : Core) : ContDiff ℝ ∞ (Z c) :=
      original_model_four_supported_scalar_product_smooth U hU χ hχ hs (Chart c j.val) (hChart c j.val)
    have hZts (c : Core) : tsupport (Z c) ⊆ Q := tsupport_smul_subset_left χ (Chart c j.val)
    have hZsup (c : Core) : Function.support (Z c) ⊆ Q := subset_closure.trans (hZts c)
    have hDZsup (c : Core) : Function.support (fderiv ℝ (Z c)) ⊆ Q :=
      subset_closure.trans ((tsupport_fderiv_subset ℝ).trans (hZts c))
    have hZmem (c : Core) : MemLp (Z c) 2 volume :=
      (hZ c).continuous.memLp_of_hasCompactSupport (hc.of_isClosed_subset isClosed_closure (hZts c))
    have hDZmem (c : Core) : MemLp (fderiv ℝ (Z c)) 2 volume :=
      ((hZ c).continuous_fderiv (by simp)).memLp_of_hasCompactSupport
        (hc.of_isClosed_subset isClosed_closure ((tsupport_fderiv_subset ℝ).trans (hZts c)))
    obtain ⟨B, hB, hBbound⟩ := original_actual_compact_chart_L2_readout_bound E J g a μ
      hGeom.volume bF ASDDomains.coefficientBasis Q hc hs
    have hChartNorm (c : Small) (i : Fin 3) :
        eLpNorm (Chart c.val i.val) 2 (volume.restrict Q) ≤ B * ENNReal.ofReal M := by
      exact (hBbound (CovariantSobolev.tensorRank 0 i.val)
        (Jet c.val i.val) (hJet c.val i.val) (hNative c.val i)).trans (by gcongr; exact hNativeNorm c i)
    let i₀ : Fin 3 := idx j
    let i₁ : Fin 3 := ⟨j.val+1, by omega⟩
    obtain ⟨m, hm⟩ := hc.bddAbove_image hχ.continuous.norm.continuousOn
    let L₀ := max m 0
    have hL₀ : 0 ≤ L₀ := le_max_right _ _
    let R := originalActualTensorChartDerivativeRecovery E J g Aref Dref a bF p
    obtain ⟨L₁, hL₁, hDbound⟩ := original_compact_cutoff_full_fderiv_bound_from_same_recovery U R
      (original_actual_tensor_chart_derivative_recovery_smooth E J g Aref Dref a bF p).continuousOn
      χ hχ Q hc hs
    have hDiff (c : Core) (z : Model 4) (hz : z ∈ Q) : DifferentiableAt ℝ (Chart c j.val) z :=
      (((hChart c j.val) z (hs hz)).contDiffAt (hU.mem_nhds (hs hz))).differentiableAt (by simp)
    have hDeriv (c : Core) (z : Model 4) (hz : z ∈ Q) :
        fderiv ℝ (Chart c j.val) z = R z (Chart c (j.val+1) z, Chart c j.val z) := by
      change fderiv ℝ (AdjointTensorChartReadout.localReadout E J g a bF (Jet c j.val)) z =
        R z (AdjointTensorChartReadout.localReadout E J g a bF (Jet c (j.val+1)) z,
          AdjointTensorChartReadout.localReadout E J g a bF (Jet c j.val) z)
      have he := AdjointHigherCovariantJets.smoothJetTensor_succ E J g Aref Dref
        c.val.val c.val.property.1 j.val
      change Jet c (j.val+1) = _ at he
      rw [he]
      exact original_actual_tensor_chart_derivative_recovery_value E J g Aref Dref a bF p
        (Jet c j.val) (hJet c j.val) z (hs hz)
    let N₀ := ENNReal.ofReal L₀ * (B * ENNReal.ofReal M)
    let N₁ := ENNReal.ofReal L₁ * (B * ENNReal.ofReal M + B * ENNReal.ofReal M)
    have hN₀ : N₀ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hB ENNReal.ofReal_ne_top)
    have hN₁ : N₁ ≠ ⊤ := by
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hB ENNReal.ofReal_ne_top,
          ENNReal.mul_ne_top hB ENNReal.ofReal_ne_top⟩)
    have hValueBound (c : Small) : eLpNorm (Z c.val) 2 volume ≤ N₀ := by
      rw [← eLpNorm_restrict_eq_of_support_subset (hZmem c.val).aestronglyMeasurable (hZsup c.val)]
      have hpt : ∀ᵐ z ∂volume.restrict Q, ‖Z c.val z‖ ≤ L₀ * ‖Chart c.val j.val z‖ := by
        filter_upwards [ae_restrict_mem hc.measurableSet] with z hz
        rw [show Z c.val z = χ z • Chart c.val j.val z from rfl, norm_smul]
        exact mul_le_mul_of_nonneg_right ((hm ⟨z,hz,rfl⟩).trans (le_max_left _ _)) (norm_nonneg _)
      have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hZmem c.val).aestronglyMeasurable.restrict hpt 2
      exact h.trans (by dsimp only [N₀]; gcongr; exact hChartNorm c i₀)
    have hDerivBound (c : Small) : eLpNorm (fderiv ℝ (Z c.val)) 2 volume ≤ N₁ := by
      rw [← eLpNorm_restrict_eq_of_support_subset (hDZmem c.val).aestronglyMeasurable (hDZsup c.val)]
      let n₀ := fun y => ‖Chart c.val j.val y‖
      let n₁ := fun y => ‖Chart c.val (j.val+1) y‖
      have hChartMeas (i : ℕ) : AEStronglyMeasurable (Chart c.val i) (volume.restrict Q) :=
        ((hChart c.val i).continuousOn.mono hs).aestronglyMeasurable hc.measurableSet
      have hpt : ∀ᵐ y ∂volume.restrict Q, ‖fderiv ℝ (Z c.val) y‖ ≤ L₁ * ‖(n₀ + n₁) y‖ := by
        filter_upwards [ae_restrict_mem hc.measurableSet] with y hy
        have hn : 0 ≤ n₀ y + n₁ y := add_nonneg (norm_nonneg _) (norm_nonneg _)
        simpa only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg hn, n₀, n₁] using
          hDbound (Chart c.val j.val) (Chart c.val (j.val+1)) (hDiff c.val) (hDeriv c.val) y hy
      have hb := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hDZmem c.val).aestronglyMeasurable.restrict hpt 2
      apply hb.trans
      have hNorm : eLpNorm (n₀ + n₁) 2 (volume.restrict Q) ≤
          eLpNorm (Chart c.val j.val) 2 (volume.restrict Q) +
            eLpNorm (Chart c.val (j.val+1)) 2 (volume.restrict Q) := by
        have ht := eLpNorm_add_le (f := n₀) (g := n₁) (μ := volume.restrict Q)
          (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        have hz₀ : eLpNorm n₀ 2 (volume.restrict Q) =
            eLpNorm (Chart c.val j.val) 2 (volume.restrict Q) :=
          eLpNorm_norm _ (hChartMeas j.val)
        have hz₁ : eLpNorm n₁ 2 (volume.restrict Q) =
            eLpNorm (Chart c.val (j.val+1)) 2 (volume.restrict Q) :=
          eLpNorm_norm _ (hChartMeas (j.val+1))
        rwa [hz₀, hz₁] at ht
      exact mul_le_mul_of_nonneg_left
        (hNorm.trans (add_le_add (hChartNorm c i₀) (hChartNorm c i₁))) (by positivity)
    let z : Core → Lp _ 2 (volume : Measure (Model 4)) := fun c => (hZmem c).toLp (Z c)
    have hTot : TotallyBounded (z '' {c : Core | ‖fromCore c‖ ≤ 2}) := by
      have he : z '' {c : Core | ‖fromCore c‖ ≤ 2} = Set.range (fun c : Small => z c.val) := by
        ext x
        constructor
        · rintro ⟨c, hc', rfl⟩
          exact ⟨⟨c, hc'⟩, rfl⟩
        · rintro ⟨c, rfl⟩
          exact ⟨c.val, c.property, rfl⟩
      rw [he]
      exact coordinate_readouts_rellich Q hc N₀.toReal N₁.toReal ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        (fun c : Small => Z c.val) (fun c => hZsup c.val) (fun c => hZ c.val)
        (fun c => hZmem c.val) (fun c => hDZmem c.val)
        (fun c => by rw [Lp.norm_toLp]; exact ENNReal.toReal_mono hN₀ (hValueBound c))
        (fun c => by rw [Lp.norm_toLp]; exact ENNReal.toReal_mono hN₁ (hDerivBound c))
    run_tac do
      let err ← IO.getStderr
      err.putStrLn s!"B1138:UNIFORM_ACTUAL_CHART_BOUNDS_AND_RELLICH:NOT_PASS {← IO.monoMsNow}"
      err.flush
    obtain ⟨C, hC, hReverse⟩ := native_chart_reverse_L2 E J g a μ hGeom.volume Q hc hs
    refine ⟨V, hV, ha, fun A hA hAV => ?_⟩
    obtain ⟨I, hI⟩ := indicator_multiplier (F := JC j.val) μ A hA
    let L : X →L[ℝ] Lp (JC j.val) 2 μ := I.comp (J2 j)
    have hL (x : X) : (fun q => L x q) =ᵐ[μ] A.indicator (fun q => J2 j x q) := hI (J2 j x)
    refine ⟨L, compact_from_dense_family fromCore hDense L z C.toReal ENNReal.toReal_nonneg hTot ?_, hL⟩
    intro c d
    let f := fun q => Z c q - Z d q
    let n := fun q => Native c j.val q - Native d j.val q
    have hqm (q : P) (hq : q ∈ A) : q ∈ e.source ∩ e ⁻¹' U := by
      have hqV := hAV hq
      have ht : e q ∈ Q := subset_closure (by
        change χ (e q) ≠ 0
        rw [hplateau q hqV]
        exact one_ne_zero)
      exact ⟨hVsource hqV, hs ht⟩
    have hfSupp : Function.support f ⊆ Q := by
      intro q hq
      by_contra hn
      exact hq (by simp [f, notMem_support.mp (fun hz => hn (hZsup c hz)),
        notMem_support.mp (fun hz => hn (hZsup d hz))])
    have hnMeas : AEStronglyMeasurable n μ :=
      (hNative c i₀).aestronglyMeasurable.sub (hNative d i₀).aestronglyMeasurable
    have hfMeas : AEStronglyMeasurable f volume :=
      (hZmem c).aestronglyMeasurable.sub (hZmem d).aestronglyMeasurable
    have hPair (q : P) (hq : q ∈ A) : ‖n q‖ = ‖f (e q)‖ := by
      have he := AdjointTensorChartReadout.localReadout_norm_oldCFC E J g a bF ASDDomains.coefficientBasis
        (Jet c j.val - Jet d j.val) (e q) (hqm q hq).2
      change ‖AdjointTensorChartReadout.localReadout E J g a bF (Jet c j.val - Jet d j.val) (e q)‖ =
        ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
          ASDAdjoint.AdjointModel g (e.symm (e q)) ASDDomains.coefficientBasis
          ((Jet c j.val - Jet d j.val) (e.symm (e q)))‖ at he
      rw [e.left_inv (hqm q hq).1, map_sub, Pi.sub_apply, Pi.sub_apply, map_sub] at he
      have hone : χ (e q) = 1 := hplateau q (hAV hq)
      change ‖Native c j.val q - Native d j.val q‖ =
        ‖χ (e q) • Chart c j.val (e q) - χ (e q) • Chart d j.val (e q)‖
      rw [hone, one_smul, one_smul]
      exact he.symm
    have hb := hReverse A hA hqm f n hfMeas hnMeas hfSupp hPair
    have hfAE : (fun q => (z c - z d) q) =ᵐ[volume] f := by
      filter_upwards [Lp.coeFn_sub (z c) (z d), (hZmem c).coeFn_toLp, (hZmem d).coeFn_toLp] with q hq hqc hqd
      have hqc' : z c q = Z c q := hqc
      have hqd' : z d q = Z d q := hqd
      change (z c - z d) q = Z c q - Z d q
      rw [hq, Pi.sub_apply, hqc', hqd']
    have hnAE : (fun q => (L (fromCore c) - L (fromCore d)) q) =ᵐ[μ] A.indicator n := by
      filter_upwards [Lp.coeFn_sub (L (fromCore c)) (L (fromCore d)),
        hL (fromCore c), hL (fromCore d), hNativeAE c j, hNativeAE d j] with q hq hc' hd' hnc hnd
      by_cases ha' : q ∈ A
      · simp only [Pi.sub_apply, hc', hd', Set.indicator_of_mem ha', hnc, hnd, n] at hq ⊢
        exact hq
      · simpa only [Pi.sub_apply, hc', hd', Set.indicator_of_notMem ha', sub_zero] using hq
    rw [← eLpNorm_congr_ae hnAE, ← eLpNorm_congr_ae hfAE] at hb
    rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hC (Lp.eLpNorm_ne_top _)) hb

  run_tac do
    let err ← IO.getStderr
    err.putStrLn s!"B1138:CORE_LOCALIZATION_DONE:NOT_PASS {← IO.monoMsNow}"
    err.flush
  intro s hs A hA hAs
  have h (j : Fin 2) := compact_localization_of_cover μ (J2 j) (hLocal j) s hs A hA hAs
  choose Jc hCompact hVal using h
  exact ⟨Jc, hCompact, hVal⟩

run_cmd recordBoundary "EXACT_FINITE_NATIVE_LOCALIZATION_DONE"

end KnotHolonomy.ProofExecution20261113.OriginalASDCompactRegionsReadTheSameLowerScalarJetsCompactly
