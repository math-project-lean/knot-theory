import KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndWeakJetsHaveOneActualCovariantAxisApproximation
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactPhysicalEndJetsHaveTheirUniformLimits
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactPhysicalEndJetsHaveStrongL4L8Limits
import KnotHolonomy.ProofExecution20261113.OriginalASDEndGaugeHasItsSmoothGlobalNormalization
import KnotHolonomy.ProofExecution20261113.OriginalASDEndOrderedMultilinearTermsHaveStrongLimits

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000

open KnotHolonomy.FullContracts20261013.ASDSectors

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndHasItsNormalizedLocalGaugeJetCore

private abbrev E := EuclideanSpace ℝ (Fin 4)
private abbrev A := EuclideanSpace ℝ (Fin ASDWeightedGauge.endCoefficientDimension)
private abbrev X := ASDWeightedGauge.EndModel
private abbrev Word := List (Fin 4)
private abbrev Blocks := List Word
private abbrev Mult (bs : Blocks) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin bs.length => A) A

open private Window Window.mk Window.openBall Window.openDomain Window.ballSubset Window.onBall
  Window.densitySmooth Window.densityPos weighted_finite pair pair_left pair_right weighted_test local_supported_test
  delta deltaWord deltaWord_smooth TestOn weightedDelta covDerivative correction reverse reverse_legal
  value value_ae eval_agrees reverse_smooth_value value_tendsto same_of_pairs
  from KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndWeakJetsHaveOneActualCovariantAxisApproximation
open private ordered_chain orderedPartitions insertDirection orderedJet direction blockTerm
  from KnotHolonomy.ProofExecution20261113.OriginalASDEndGaugeHasItsSmoothGlobalNormalization
open private weighted_integral_eq inner_compact_ibp
  from KnotHolonomy.ProofExecution20261113.LocalWeightedMatrixIBP

private theorem tsupport_comp_zero {F G : Type*} [TopologicalSpace F] [Zero G]
    {H : Type*} [Zero H] {f : F → G} {g : G → H} (hg : g 0 = 0) :
    tsupport (g ∘ f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra h
  exact hx (by simp [Function.comp_apply, image_eq_zero_of_notMem_tsupport h, hg])

private theorem compact_global_bound {f : E → A} (hf : Continuous f) {K : Set E}
    (hK : IsCompact K) (hs : tsupport f ⊆ K) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x, ‖f x‖ ≤ c := by
  obtain ⟨c, hc⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max 0 c, le_max_left _ _, fun x => ?_⟩
  by_cases hx : x ∈ K
  · exact (hc x hx).trans (le_max_right _ _)
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), norm_zero]
    exact le_max_left _ _

private theorem uniform_compact_range {raw : ℕ → E → A} {u : E → A} {K : Set E}
    (hK : IsCompact K) (hu : Continuous u) (hsu : tsupport u ⊆ K)
    (hraw : ∀ n, Continuous (raw n)) (hs : ∀ n, tsupport (raw n) ⊆ K)
    (hlim : TendstoUniformly raw u atTop) :
    ∃ M : ℝ, (∀ x, u x ∈ Metric.closedBall (0 : A) M) ∧
      ∀ n x, raw n x ∈ Metric.closedBall (0 : A) M := by
  obtain ⟨U, hU, huU⟩ := compact_global_bound hu hK hsu
  choose c hc hbound using fun n => compact_global_bound (hraw n) hK (hs n)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformly_iff.mp hlim) 1 zero_lt_one)
  let M := U + 1 + ∑ n ∈ Finset.range N, c n
  have hsum : 0 ≤ ∑ n ∈ Finset.range N, c n :=
    Finset.sum_nonneg fun n _ => hc n
  refine ⟨M, fun x => ?_, fun n x => ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact (huU x).trans (by dsimp [M]; linarith)
  · rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hn : N ≤ n
    · have hnear : ‖raw n x - u x‖ < 1 := by
        rw [← dist_eq_norm]
        simpa only [dist_comm] using hN n hn x
      calc
        ‖raw n x‖ = ‖(raw n x - u x) + u x‖ := by rw [sub_add_cancel]
        _ ≤ ‖raw n x - u x‖ + ‖u x‖ := norm_add_le _ _
        _ ≤ M := by dsimp [M]; linarith [huU x]
    · have hcn : c n ≤ ∑ j ∈ Finset.range N, c j :=
        Finset.single_le_sum (fun j _ => hc j) (Finset.mem_range.mpr (by omega))
      exact (hbound n x).trans (by dsimp [M]; linarith)

private theorem coefficient_uniform {G : Type*} [NormedAddCommGroup G]
    {raw : ℕ → E → A} {u : E → A} {M : ℝ}
    (hraw : ∀ n x, raw n x ∈ Metric.closedBall (0 : A) M)
    (hu : ∀ x, u x ∈ Metric.closedBall (0 : A) M)
    (hlim : TendstoUniformly raw u atTop) {g : A → G} (hg : Continuous g) :
    TendstoUniformly (fun n x => g (raw n x)) (fun x => g (u x)) atTop ∧
    ∃ C ≥ (0 : ℝ), (∀ x, ‖g (u x)‖ ≤ C) ∧ ∀ n x, ‖g (raw n x)‖ ≤ C := by
  have hcompact := isCompact_closedBall (0 : A) M
  have huc := hcompact.uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨c, hc⟩ := hcompact.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨?_, max 0 c, le_max_left _ _, fun x => (hc _ (hu x)).trans (le_max_right _ _),
    fun n x => (hc _ (hraw n x)).trans (le_max_right _ _)⟩
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  obtain ⟨s, hs, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hlim s hs] with n hn x
  exact hδ _ (hu x) _ (hraw n x) (hn x)

private theorem modify_block (i : Fin 4) (bs : Blocks) (j : ℕ) (hj : j < bs.length)
    (hpos : ∀ w ∈ bs, 0 < List.length w) :
    (∀ w ∈ bs.modify j (List.cons i), 0 < List.length w) ∧
    ((bs.modify j (List.cons i)).map List.length).sum = (bs.map List.length).sum + 1 := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons w bs ih =>
    cases j with
    | zero =>
      constructor
      · intro v hv
        simp only [List.modify_zero_cons, List.mem_cons] at hv
        rcases hv with rfl | hv
        · simp
        · exact hpos v (List.mem_cons_of_mem _ hv)
      · simp only [List.modify_zero_cons, List.map_cons, List.sum_cons, List.length_cons]
        omega
    | succ j =>
      obtain ⟨h₁, h₂⟩ := ih j (by simpa using hj)
        (fun v hv => hpos v (List.mem_cons_of_mem _ hv))
      constructor
      · intro v hv
        simp only [List.modify_succ_cons, List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact hpos _ List.mem_cons_self
        · exact h₁ _ hv
      · simp only [List.modify_succ_cons, List.map_cons, List.sum_cons, h₂]
        omega

private theorem lengths_of_partition (word : Word) :
    ∀ bs ∈ orderedPartitions word,
      (∀ w ∈ bs, 0 < List.length w) ∧ (bs.map List.length).sum = word.length := by
  induction word with
  | nil => simp [orderedPartitions]
  | cons i word ih =>
    intro bs hbs
    change bs ∈ (orderedPartitions word).flatMap (insertDirection i) at hbs
    obtain ⟨prior, hprior, hb⟩ := List.mem_flatMap.mp hbs
    obtain ⟨hp, hl⟩ := ih prior hprior
    simp only [insertDirection, List.mem_cons] at hb
    rcases hb with rfl | hb
    · constructor
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · simp
        · exact hp w hw
      · simp [hl, Nat.add_comm]
    · obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hb
      obtain ⟨hpos, he⟩ := modify_block i prior j.val j.isLt hp
      exact ⟨hpos, by simp only [he, hl, List.length_cons]⟩

private abbrev Strong (M : Measure E) (p : ℝ≥0∞)
    (v : ℕ → E → A) (u : E → A) : Prop :=
  MemLp u p M ∧ (∀ n, MemLp (v n) p M) ∧
    Tendsto (fun n => eLpNorm (fun x => v n x - u x) p M) atTop (𝓝 0)

private theorem strong_of_read {M : Measure E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : E → A} {v : ℕ → E → A} {f : Lp A p M} {fn : ℕ → Lp A p M}
    (hu : (fun x => f x) =ᵐ[M] u) (hv : ∀ n, (fun x => fn n x) =ᵐ[M] v n)
    (ht : Tendsto fn atTop (𝓝 f)) : Strong M p v u := by
  refine ⟨(Lp.memLp f).ae_eq hu, fun n => (Lp.memLp (fn n)).ae_eq (hv n), ?_⟩
  have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' fn f).mp ht
  convert h using 1
  funext n
  exact eLpNorm_congr_ae ((hv n).sub hu).symm

private theorem uniform_strong_top {M : Measure E} {u : E → A} {v : ℕ → E → A}
    {f : E → A} (hf : Continuous f) (hc : HasCompactSupport f) (he : f =ᵐ[M] u)
    (hv : ∀ n, Continuous (v n)) (hvc : ∀ n, HasCompactSupport (v n))
    (ht : TendstoUniformly v f atTop) : Strong M ∞ v u := by
  refine ⟨(hf.memLp_top_of_hasCompactSupport hc M).ae_eq he,
    fun n => (hv n).memLp_top_of_hasCompactSupport (hvc n) M, ?_⟩
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  by_cases hfin : ε = (⊤ : ℝ≥0∞)
  · exact Eventually.of_forall (by simp [hfin])
  have hε' : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hfin
  filter_upwards [Metric.tendstoUniformly_iff.mp ht _ hε'] with n hn
  have hm : AEStronglyMeasurable (fun x => v n x - u x) M :=
    (hv n).aestronglyMeasurable.sub ((hf.aestronglyMeasurable).congr he)
  rw [eLpNorm_exponent_top hm]
  apply eLpNormEssSup_le_of_ae_enorm_bound
  filter_upwards [he] with x hx
  rw [← hx, ← ofReal_norm]
  calc
    ENNReal.ofReal ‖v n x - f x‖ ≤ ENNReal.ofReal ε.toReal := by
      apply ENNReal.ofReal_le_ofReal
      rw [← dist_eq_norm, dist_comm]
      exact (hn x).le
    _ = ε := ENNReal.ofReal_toReal hfin

private theorem normalized_ordered_limits {M : Measure E} [IsFiniteMeasure M]
    {m : ℕ} (hm : 4 ≤ m) {raw : ℕ → E → A} {u : E → A}
    (hn : ∀ n, ContDiff ℝ ∞ (raw n)) (hu : Continuous u)
    (hunif : TendstoUniformly raw u atTop)
    {jet : Word → E → A}
    (h₂ : ∀ w, w.length ≤ m → Strong M 2 (fun n => deltaWord w (raw n)) (jet w))
    (h₄ : ∀ w, w.length + 1 ≤ m → Strong M 4 (fun n => deltaWord w (raw n)) (jet w))
    (h₈ : ∀ w, w.length + 2 ≤ m → Strong M 8 (fun n => deltaWord w (raw n)) (jet w))
    (hTop : ∀ w, w.length + 4 ≤ m → Strong M ∞ (fun n => deltaWord w (raw n)) (jet w))
    {rad : ℝ} (hRad : ∀ x, u x ∈ Metric.closedBall (0 : A) rad)
    (hRawRad : ∀ n x, raw n x ∈ Metric.closedBall (0 : A) rad)
    (R : A → A) (hR : ContDiff ℝ ∞ R) :
    ∃ (lim : Word → Lp A 2 M) (seq : Word → ℕ → Lp A 2 M),
      ((fun x => lim [] x) =ᵐ[M] fun x => R (u x)) ∧
      ∀ w, w.length ≤ m →
        (∀ n, (fun x => seq w n x) =ᵐ[M] deltaWord w (R ∘ raw n)) ∧
        Tendsto (seq w) atTop (𝓝 (lim w)) := by
  classical
  let v (w : Word) (n : ℕ) := deltaWord w (raw n)
  let d (bs : Blocks) (x : E) : Mult bs := iteratedFDeriv ℝ bs.length R (u x)
  let dn (bs : Blocks) (n : ℕ) (x : E) : Mult bs := iteratedFDeriv ℝ bs.length R (raw n x)
  have hD (bs : Blocks) : Continuous (iteratedFDeriv ℝ bs.length R) :=
    hR.continuous_iteratedFDeriv (by simp)
  have hCoefficients (bs : Blocks) : AEStronglyMeasurable (d bs) M ∧
      (∀ n, AEStronglyMeasurable (dn bs n) M) ∧ TendstoUniformly (dn bs) (d bs) atTop ∧
      ∃ C ≥ (0 : ℝ), (∀ x, ‖d bs x‖ ≤ C) ∧ ∀ n x, ‖dn bs n x‖ ≤ C :=
    ⟨((hD bs).comp hu).aestronglyMeasurable,
      fun n => ((hD bs).comp (hn n).continuous).aestronglyMeasurable,
      coefficient_uniform hRawRad hRad hunif (hD bs)⟩
  let formula (w : Word) (x : E) :=
    ((orderedPartitions w).map (fun bs => d bs x (fun j => jet (bs.get j) x))).sum
  have hEach (w : Word) (hw : w.length ≤ m) :
      ∃ (f : Lp A 2 M) (fn : ℕ → Lp A 2 M),
        ((fun x => f x) =ᵐ[M] formula w) ∧
        (∀ n, (fun x => fn n x) =ᵐ[M] deltaWord w (R ∘ raw n)) ∧
        Tendsto fn atTop (𝓝 f) := by
    obtain ⟨f, fn, hf, hfn, ht⟩ :=
      OriginalASDEndOrderedMultilinearTermsHaveStrongLimits.the_same_original_end_ordered_multilinear_terms_converge_strongly_in_physical_l2
        ASDWeightedGauge.endCoefficientDimension M m hm v jet h₂ h₄ h₈ hTop
        (orderedPartitions w) (fun bs hb =>
          let ⟨hp, hl⟩ := lengths_of_partition w bs hb
          ⟨hp, by rw [hl]; exact hw⟩)
        d dn (fun bs _ => hCoefficients bs)
    refine ⟨f, fn, hf, ?_, ht⟩
    intro n
    apply (hfn n).trans
    exact Eventually.of_forall fun x => (ordered_chain
      (fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)) R hR (raw n) (hn n) w x).symm
  choose f fn hf hfn ht using hEach
  let lim (w : Word) : Lp A 2 M := if h : w.length ≤ m then f w h else 0
  let seq (w : Word) : ℕ → Lp A 2 M := if h : w.length ≤ m then fn w h else fun _ => 0
  refine ⟨lim, seq, ?_, fun w hw => ?_⟩
  · have hzero : ([] : Word).length ≤ m := Nat.zero_le _
    have he : formula [] = fun x => R (u x) := by
      funext x
      simp only [formula, orderedPartitions, List.foldr_nil, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero, d, List.length_nil]
      exact iteratedFDeriv_zero_apply _
    have h := hf [] hzero
    rw [he] at h
    simpa only [lim, dite_eq_left hzero] using h
  · simpa only [lim, seq, dite_eq_left hw] using And.intro (hfn w hw) (ht w hw)

private abbrev localPhys (B : Set E) (ρ : E → ℝ) : Measure E :=
  ((volume : Measure E).restrict B).withDensity (fun x => ENNReal.ofReal (ρ x))

private theorem restrict_local_phys {B S : Set E} (hS : MeasurableSet S) (hSB : S ⊆ B)
    (ρ : E → ℝ) : (localPhys B ρ).restrict S = localPhys S ρ := by
  rw [localPhys, restrict_withDensity hS, Measure.restrict_restrict_of_subset hSB]

private theorem restrict_small_ball {M : Measure E} (hM : M ≪ (volume : Measure E)) (r : ℝ) :
    M.restrict (Metric.closedBall (0 : E) r) = M.restrict (Metric.ball 0 r) := by
  apply Measure.restrict_congr_set
  have hn : M (Metric.sphere (0 : E) r) = 0 :=
    hM (Measure.addHaar_sphere (volume : Measure E) (0 : E) r)
  have h : ∀ᵐ x ∂M, x ∉ Metric.sphere (0 : E) r := by
    rwa [ae_iff, show {x : E | ¬ x ∉ Metric.sphere (0 : E) r} = Metric.sphere 0 r by
      ext x; simp]
  filter_upwards [h] with x hx
  exact propext ⟨fun h => by
    by_contra h'
    apply hx
    rw [← Metric.closedBall_sdiff_ball]
    exact ⟨h, h'⟩, fun h => Metric.ball_subset_closedBall h⟩

private theorem closed_property_on_small_ball {B S : Set E} {ρ : E → ℝ} {r : ℝ}
    (hr : 0 < r) (hSB : Metric.closedBall (0 : E) r ⊆ B)
    (hρ : Measurable ρ) (hpos : ∀ x ∈ B, 0 < ρ x)
    (hS : IsClosed S)
    (h : ∀ᵐ x ∂(localPhys B ρ).restrict (Metric.closedBall 0 r), x ∈ S) :
    Metric.closedBall (0 : E) r ⊆ S := by
  let O := Metric.ball (0 : E) r
  have hOB : O ⊆ B := Metric.ball_subset_closedBall.trans hSB
  have hQ : MeasurableSet (Metric.closedBall (0 : E) r) := Metric.isClosed_closedBall.measurableSet
  rw [restrict_local_phys hQ hSB, localPhys, ae_withDensity_iff hρ.ennreal_ofReal] at h
  have hC : ∀ᵐ x ∂(volume : Measure E).restrict (Metric.closedBall 0 r), x ∈ S := by
    filter_upwards [h, ae_restrict_mem hQ] with x hx hxQ
    exact hx (ENNReal.ofReal_pos.mpr (hpos x (hSB hxQ))).ne'
  have hO : ∀ᵐ x ∂(volume : Measure E).restrict O, x ∈ S :=
    (Measure.restrict_mono Metric.ball_subset_closedBall (le_refl (volume : Measure E))).absolutelyContinuous.ae_le hC
  have hN : (volume : Measure E) (O \ S) = 0 := by
    have hz := ae_iff.mp hO
    change ((volume : Measure E).restrict O) Sᶜ = 0 at hz
    rw [Measure.restrict_apply hS.measurableSet.compl] at hz
    simpa only [Set.sdiff_eq, Set.inter_comm] using hz
  have hOS : O ⊆ S := by
    intro x hx
    by_contra hn
    exact (ne_of_gt ((Metric.isOpen_ball.inter hS.isOpen_compl).measure_pos
      (volume : Measure E) ⟨x, hx, hn⟩)) hN
  rw [← closure_ball (0 : E) hr.ne']
  exact closure_minimal hOS hS

private theorem local_weighted_smooth_ibp {B U S : Set E} {ρ : E → ℝ}
    (win : Window (localPhys B ρ) B U ρ) (hSB : S ⊆ B)
    {f v : E → A} (hf : ContDiff ℝ ∞ f) (hv : TestOn S v) (i : Fin 4) :
    pair (localPhys B ρ) (delta i f) v =
      -pair (localPhys B ρ) f (weightedDelta ρ i v) := by
  let g : E → A := fun x => ρ x • v x
  have hg : TestOn S g := local_supported_test (Window.openBall win) hSB
    ((Window.densitySmooth win).smul hv.1.contDiffOn) hv (tsupport_smul_subset_right ρ v)
  have hLeft : pair (localPhys B ρ) (delta i f) v =
      ∫ x : E, inner ℝ (g x) (delta i f x) := by
    change (∫ x, inner ℝ (delta i f x) (v x) ∂LocalWeightedMatrixIBP.localWeightedVolume B ρ) = _
    rw [weighted_integral_eq B ρ _ (Window.openBall win) (Window.densitySmooth win) (Window.densityPos win)]
    trans ∫ x in B, inner ℝ (g x) (delta i f x)
    · apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        simp [g, real_inner_smul_left, real_inner_comm (v x) (delta i f x)]
    · apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hSB (hg.2.2 h)))]
      simp
  have hRight : pair (localPhys B ρ) f (weightedDelta ρ i v) =
      ∫ x : E, inner ℝ (delta i g x) (f x) := by
    change (∫ x, inner ℝ (f x) (weightedDelta ρ i v x)
      ∂LocalWeightedMatrixIBP.localWeightedVolume B ρ) = _
    rw [weighted_integral_eq B ρ _ (Window.openBall win) (Window.densitySmooth win) (Window.densityPos win)]
    trans ∫ x in B, inner ℝ (delta i g x) (f x)
    · apply integral_congr_ae
      filter_upwards [ae_restrict_mem (Window.openBall win).measurableSet] with x hx
      have hdρ : DifferentiableAt ℝ ρ x :=
        (((Window.densitySmooth win) x hx).contDiffAt ((Window.openBall win).mem_nhds hx)).differentiableAt (by simp)
      have hdv := hv.1.differentiable (by simp) x
      have heq : delta i g x = ρ x • weightedDelta ρ i v x := by
        change fderiv ℝ (fun y => ρ y • v y) x _ = _
        rw [fderiv_fun_smul hdρ hdv]
        simp only [add_apply, smul_apply,
          ContinuousLinearMap.smulRight_apply, weightedDelta, smul_add, smul_smul]
        rw [show ρ x * (fderiv ℝ ρ x (EuclideanSpace.single i 1) / ρ x) =
          fderiv ℝ ρ x (EuclideanSpace.single i 1) by field_simp [((Window.densityPos win) x hx).ne']]
      rw [heq, real_inner_smul_left, real_inner_comm (weightedDelta ρ i v x) (f x)]
    · apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hts : tsupport (delta i g) ⊆ tsupport g :=
        tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hSB (hg.2.2 (hts h))))]
      simp
  rw [hLeft, hRight]
  exact inner_compact_ibp f g (EuclideanSpace.single i 1) hf hg.1 hg.2.1

private theorem tendsto_pair {M : Measure E} {f : Lp A 2 M} {fn : ℕ → Lp A 2 M}
    (ht : Tendsto fn atTop (𝓝 f)) {v : E → A} (hv : MemLp v 2 M) :
    Tendsto (fun n => pair M (fn n) v) atTop (𝓝 (pair M f v)) := by
  have hEq (a : Lp A 2 M) : inner ℝ a (hv.toLp v) = pair M a v := by
    rw [L2.inner_def]
    exact pair_right hv.coeFn_toLp
  have hCont : Continuous (fun a : Lp A 2 M => inner ℝ a (hv.toLp v)) :=
    continuous_id.inner continuous_const
  simpa only [Function.comp_def, hEq] using (hCont.tendsto f).comp ht

private theorem limit_weighted_ibp {B U S : Set E} {ρ : E → ℝ}
    [IsFiniteMeasure (localPhys B ρ)]
    (win : Window (localPhys B ρ) B U ρ) (hSB : S ⊆ B)
    {m : ℕ} {v : ℕ → E → A} (hv : ∀ n, ContDiff ℝ ∞ (v n))
    {f : Word → Lp A 2 (localPhys B ρ)} {fn : Word → ℕ → Lp A 2 (localPhys B ρ)}
    (h : ∀ w, w.length ≤ m →
      (∀ n, (fun x => fn w n x) =ᵐ[localPhys B ρ] deltaWord w (v n)) ∧
      Tendsto (fn w) atTop (𝓝 (f w))) :
    ∀ w (i : Fin 4), w.length < m → ∀ z, TestOn S z →
      pair (localPhys B ρ) (f (i :: w)) z =
        -pair (localPhys B ρ) (f w) (weightedDelta ρ i z) := by
  intro w i hw z hz
  let M := localPhys B ρ
  have hw' : (i :: w).length ≤ m := hw
  have hL := tendsto_pair (h (i :: w) hw').2 (hz.1.continuous.memLp_of_hasCompactSupport hz.2.1)
  have hz' := weighted_test win hSB hz i
  have hR := (tendsto_pair (h w hw.le).2 (hz'.1.continuous.memLp_of_hasCompactSupport hz'.2.1)).neg
  have hEq (n : ℕ) : pair M (fn (i :: w) n) z =
      -pair M (fn w n) (weightedDelta ρ i z) := by
    rw [pair_left ((h (i :: w) hw').1 n), pair_left ((h w hw.le).1 n)]
    exact local_weighted_smooth_ibp win hSB (deltaWord_smooth (v n) (hv n) w) hz i
  exact tendsto_nhds_unique hL (hR.congr (fun n => (hEq n).symm))

private theorem pair_restrict_test {M : Measure E} {S : Set E} {f v : E → A}
    (hS : tsupport v ⊆ S) : pair (M.restrict S) f v = pair M f v := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hS h))]
  simp

private theorem local_ordered_limits_agree {B U S : Set E} {ρ : E → ℝ}
    [IsFiniteMeasure (localPhys B ρ)] (win : Window (localPhys B ρ) B U ρ)
    (hS : IsOpen S) (hSB : S ⊆ B)
    {m : ℕ} {a b : Word → Lp A 2 (localPhys B ρ)}
    (hzero : (fun x => a [] x) =ᵐ[(localPhys B ρ).restrict S] fun x => b [] x)
    (ha : ∀ w (i : Fin 4), w.length < m → ∀ z, TestOn S z →
      pair (localPhys B ρ) (a (i :: w)) z =
        -pair (localPhys B ρ) (a w) (weightedDelta ρ i z))
    (hb : ∀ w (i : Fin 4), w.length < m → ∀ z, TestOn S z →
      pair (localPhys B ρ) (b (i :: w)) z =
        -pair (localPhys B ρ) (b w) (weightedDelta ρ i z)) :
    ∀ w, w.length ≤ m →
      (fun x => a w x) =ᵐ[(localPhys B ρ).restrict S] fun x => b w x := by
  let M := localPhys B ρ
  have hMeasure : M.restrict S = LocalWeightedMatrixIBP.localWeightedVolume S ρ :=
    restrict_local_phys hS.measurableSet hSB ρ
  have hsep (f : E → A) (hf : MemLp f 2 (M.restrict S))
      (ht : ∀ v, TestOn S v → pair (M.restrict S) f v = 0) :
      ∀ᵐ x ∂M.restrict S, f x = 0 := by
    rw [hMeasure] at hf ht ⊢
    exact LocalWeightedTestSeparation.ae_eq_zero_of_smooth_tests S ρ hS
      ((Window.densitySmooth win).continuousOn.mono hSB) f hf (fun v hs hc hsu => ht v ⟨hs, hc, hsu⟩)
  intro w
  induction w with
  | nil => exact fun _ => hzero
  | cons i w ih =>
    intro hw
    have hw' : w.length < m := hw
    refine same_of_pairs hsep ((Lp.memLp (a (i :: w))).restrict S)
      ((Lp.memLp (b (i :: w))).restrict S) (fun z hz => ?_)
    have hz' := weighted_test win hSB hz i
    let dz := weightedDelta ρ i z
    have hPair : pair (M.restrict S) (a w) dz = pair (M.restrict S) (b w) dz :=
      pair_left (ih hw'.le)
    calc
      pair (M.restrict S) (a (i :: w)) z = pair M (a (i :: w)) z :=
        pair_restrict_test hz.2.2
      _ = -pair M (a w) dz := ha w i hw' z hz
      _ = -pair (M.restrict S) (a w) dz :=
        congrArg Neg.neg (pair_restrict_test hz'.2.2).symm
      _ = -pair (M.restrict S) (b w) dz := congrArg Neg.neg hPair
      _ = -pair M (b w) dz := congrArg Neg.neg (pair_restrict_test hz'.2.2)
      _ = pair M (b (i :: w)) z := (hb w i hw' z hz).symm
      _ = pair (M.restrict S) (b (i :: w)) z := (pair_restrict_test hz.2.2).symm

private abbrev W (k : ℕ) := Fin k → Fin 4
private abbrev DFamily := ∀ k, (E → A) → W k → E → A
private abbrev NativeLp (M : Measure E) := ∀ k, W k → Lp A 2 M
private abbrev Conn := Fin 4 → E → A →L[ℝ] A
private abbrev Tang := E → Fin 4 → Fin 4 → Fin 4 → ℝ

private theorem same_covariant_recursion {C : Conn} {Γ : Tang} {D : DFamily}
    (h0 : ∀ v, D 0 v (fun i => Fin.elim0 i) = v)
    (hnext : ∀ k v i w x, D (k+1) v (Fin.cons i w) x =
      delta i (D k v w) x + correction C Γ k i w (fun a => D k v a x) x) :
    ∀ k v w, D k v w = covDerivative C Γ k v w := by
  intro k
  induction k with
  | zero =>
    intro v w
    rw [Subsingleton.elim w (fun i => Fin.elim0 i)]
    exact h0 v
  | succ k ih =>
    intro v w
    funext x
    have hw := Fin.cons_self_tail w
    calc
      D (k+1) v w x = D (k+1) v (Fin.cons (w 0) (Fin.tail w)) x :=
        congrArg (fun a => D (k+1) v a x) hw.symm
      _ = delta (w 0) (D k v (Fin.tail w)) x +
          correction C Γ k (w 0) (Fin.tail w) (fun a => D k v a x) x :=
        hnext _ _ _ _ _
      _ = covDerivative C Γ (k+1) v w x := by
        rw [ih v (Fin.tail w), show (fun a => D k v a x) =
          (fun a => covDerivative C Γ k v a x) from funext (fun a => congrFun (ih v a) x)]
        rfl

private theorem same_native_limits_of_same_local_ordered
    {M : Measure E} {B U Q : Set E} {ρ : E → ℝ} (win : Window M B U ρ)
    {C : Conn} {Γ : Tang}
    (hC : ∀ i, ContDiffOn ℝ ∞ (C i) U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    {m : ℕ} {raw normalized : ℕ → E → A}
    (hraw : ∀ n, ContDiff ℝ ∞ (raw n)) (hnorm : ∀ n, ContDiff ℝ ∞ (normalized n))
    {ord nord : Word → Lp A 2 M} {app napp : Word → ℕ → Lp A 2 M}
    (hOrd : ∀ w, w.length ≤ m →
      (∀ n, (fun x => app w n x) =ᵐ[M] deltaWord w (raw n)) ∧
      Tendsto (app w) atTop (𝓝 (ord w)))
    (hNorm : ∀ w, w.length ≤ m →
      (∀ n, (fun x => napp w n x) =ᵐ[M] deltaWord w (normalized n)) ∧
      Tendsto (napp w) atTop (𝓝 (nord w)))
    (hAgree : ∀ w, w.length ≤ m →
      (fun x => nord w x) =ᵐ[M.restrict Q] fun x => ord w x)
    {T original : NativeLp M} {rawNative : ∀ k, W k → ℕ → Lp A 2 M}
    (hOriginal : ∀ k, k ≤ m → ∀ w : W k,
      ((fun x => original k w x) =ᵐ[M.restrict Q] fun x => T k w x) ∧
      (∀ n, (fun x => rawNative k w n x) =ᵐ[M] covDerivative C Γ k (raw n) w) ∧
      Tendsto (rawNative k w) atTop (𝓝 (original k w))) :
    ∃ (actual : NativeLp M) (normNative : ∀ k, W k → ℕ → Lp A 2 M),
      ∀ k, k ≤ m → ∀ w : W k,
        ((fun x => actual k w x) =ᵐ[M.restrict Q] fun x => T k w x) ∧
        (∀ n, (fun x => normNative k w n x) =ᵐ[M] covDerivative C Γ k (normalized n) w) ∧
        Tendsto (normNative k w) atTop (𝓝 (actual k w)) := by
  let hr := reverse_legal (Window.openDomain win) hC hΓ
  let F (ord : Word → Lp A 2 M) : NativeLp M := fun _ w => ord (List.ofFn w)
  let Z (app : Word → ℕ → Lp A 2 M) (n : ℕ) : NativeLp M := fun _ w => app (List.ofFn w) n
  let J (ord : Word → Lp A 2 M) (k : ℕ) (w : W k) := value win (hr k w) (F ord)
  let Jn (app : Word → ℕ → Lp A 2 M) (k : ℕ) (w : W k) (n : ℕ) :=
    value win (hr k w) (Z app n)
  have hApp {f : ℕ → E → A} (hf : ∀ n, ContDiff ℝ ∞ (f n))
      {a : Word → ℕ → Lp A 2 M}
      (ha : ∀ w, w.length ≤ m → ∀ n, (fun x => a w n x) =ᵐ[M] deltaWord w (f n))
      (k : ℕ) (hk : k ≤ m) (w : W k) (n : ℕ) :
      (fun x => Jn a k w n x) =ᵐ[M] covDerivative C Γ k (f n) w := by
    have hSlots (s : ℕ) (hs : s ≤ k) (a' : W s) :
        (fun x => Z a n s a' x) =ᵐ[M] deltaWord (List.ofFn a') (f n) :=
      ha (List.ofFn a') (by simpa only [List.length_ofFn] using hs.trans hk) n
    have hVal := (value_ae win (hr k w) (Z a n)).trans (eval_agrees (hr k w) hSlots)
    filter_upwards [hVal, Window.onBall win] with x hx hxB
    exact hx.trans (reverse_smooth_value (Window.openDomain win) hC hΓ (f n) (hf n) k w x
      (Window.ballSubset win hxB))
  have hlim {g : Word → Lp A 2 M} {a : Word → ℕ → Lp A 2 M}
      (h : ∀ w, w.length ≤ m → Tendsto (a w) atTop (𝓝 (g w)))
      (k : ℕ) (hk : k ≤ m) (w : W k) :
      Tendsto (Jn a k w) atTop (𝓝 (J g k w)) := by
    apply value_tendsto win (hr k w)
    intro s hs a'
    exact h (List.ofFn a') (by simpa only [List.length_ofFn] using hs.trans hk)
  refine ⟨J nord, Jn napp, fun k hk w => ⟨?_, ?_, ?_⟩⟩
  · have hRawN (n : ℕ) : Jn app k w n = rawNative k w n :=
      Lp.ext ((hApp hraw (fun u hu => (hOrd u hu).1) k hk w n).trans
        ((hOriginal k hk w).2.1 n).symm)
    have hOriginalEq : J ord k w = original k w :=
      tendsto_nhds_unique (hlim (fun u hu => (hOrd u hu).2) k hk w)
        ((hOriginal k hk w).2.2.congr (fun n => (hRawN n).symm))
    have hEq (s : ℕ) (hs : s ≤ k) (a' : W s) :
        (fun x => F nord s a' x) =ᵐ[M.restrict Q] fun x => F ord s a' x :=
      hAgree (List.ofFn a') (by simpa only [List.length_ofFn] using hs.trans hk)
    have hTarget : (fun x => J ord k w x) =ᵐ[M.restrict Q] fun x => T k w x :=
      hOriginalEq.symm ▸ (hOriginal k hk w).1
    have hL := ae_restrict_of_ae (s := Q) (value_ae win (hr k w) (F nord))
    have hR := ae_restrict_of_ae (s := Q) (value_ae win (hr k w) (F ord))
    exact EventuallyEq.trans hL ((eval_agrees (hr k w) hEq).trans
      (EventuallyEq.trans (EventuallyEq.symm hR) hTarget))
  · exact hApp hnorm (fun u hu => (hNorm u hu).1) k hk w
  · exact hlim (fun u hu => (hNorm u hu).2) k hk w

theorem the_original_end_weak_jets_have_one_strong_normalized_local_gauge_core :
  let E := EuclideanSpace ℝ (Fin 4);
  let A := EuclideanSpace ℝ (Fin ASDWeightedGauge.endCoefficientDimension);
  let openBox : Set E := {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
  let vol := (volume : Measure E);
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let δ := fun (v : E → A) (i : Fin 4) x => fderiv ℝ v x (d i);
  let Test := fun (O : Set E) (v : E → A) =>
    ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O;
  let δword := fun (word : List (Fin 4)) (v : E → A) =>
    word.foldr (fun i v => fun x => δ v i x) v;
  ∀ (Gamma : Subgroup ((E ≃ₗᵢ[ℝ] E) × (A ≃ₗᵢ[ℝ] A))) [Fintype Gamma],
  let act := fun (h : Gamma) (f : E → A) (x : E) => h.val.2 (f (h.val.1.symm x));
  let mix := fun (h : Gamma) (k : ℕ) (i a : Fin k → Fin 4) =>
    ∏ j : Fin k, (h.val.1.symm (d (i j))).ofLp (a j);
  let avg := fun (f : E → A) (x : E) =>
    (Fintype.card Gamma : ℝ)⁻¹ • ∑ h : Gamma, act h f x;
  ∀ (radius : ℝ), 0 < radius → Metric.closedBall (0 : E) radius ⊆ openBox →
    let B := Metric.ball (0 : E) radius;
    let μ := vol.restrict B;
    ∀ (split : E ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
    let axis := {x : E | (WithLp.ofLp (split x)).2 = 0};
    ∀ (Q : Set E), IsCompact Q → Q ⊆ B →
      (∀ h : Gamma, MapsTo (h.val.1 : E → E) Q Q) →
    ∀ (ρ : E → ℝ), Measurable ρ → ContDiffOn ℝ ∞ ρ B →
      ContinuousOn ρ (Metric.closedBall (0 : E) radius) →
      (∀ x ∈ Metric.closedBall (0 : E) radius, 0 < ρ x) →
      (∀ h : Gamma, ∀ x ∈ B, ρ (h.val.1 x) = ρ x) →
    let phys := μ.withDensity (fun x => ENNReal.ofReal (ρ x));
    let δphys := fun (v : E → A) (i : Fin 4) x =>
      δ v i x + ((fderiv ℝ ρ x (d i)) / ρ x) • v x;
    let Weak := fun (M : Measure E) (D : (E → A) → Fin 4 → E → A) (U : Set E)
        (m : ℕ) (jets : List (Fin 4) → Lp A 2 M) =>
      ∀ (word : List (Fin 4)) (i : Fin 4), word.length < m → ∀ v, Test U v →
        (∫ x : E, inner ℝ (jets (i :: word) x) (v x) ∂M) =
          -(∫ x : E, inner ℝ (jets word x) (D v i x) ∂M);
    let W := fun k : ℕ => Fin k → Fin 4;
    let w₀ : W 0 := fun i => Fin.elim0 i;
    ∀ (U : Set E), IsOpen U → Metric.closedBall (0 : E) radius ⊆ U →
    ∀ (C : Fin 4 → E → A →L[ℝ] A) (Γ : E → Fin 4 → Fin 4 → Fin 4 → ℝ),
      (∀ i, ContDiffOn ℝ ∞ (C i) U) → ContDiffOn ℝ ∞ Γ U →
      let correction := fun (k : ℕ) (i : Fin 4) (w : W k) (u : W k → A) (x : E) =>
        C i x (u w) - ∑ l : Fin k, ∑ j : Fin 4, Γ x i (w l) j • u (Function.update w l j);
      ∀ (m : ℕ) (T : ∀ k : ℕ, W k → Lp A 2 phys),
        (∀ h : Gamma, act h (fun x : E => T 0 w₀ x) =ᵐ[phys] fun x => T 0 w₀ x) →
        (∀ (k : ℕ), k < m → ∀ (i : Fin 4) (w : W k) (v : E → A), Test (B \ axis) v →
          (∫ x : E, inner ℝ (T (k+1) (Fin.cons i w) x) (v x) ∂phys) =
            -(∫ x : E, inner ℝ (T k w x) (δphys v i x) ∂phys) +
              (∫ x : E, inner ℝ (correction k i w (fun a => T k a x) x) (v x) ∂phys)) →
        4 ≤ m →
        (∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < radius ∧ Q = Metric.closedBall (0 : E) r₀) →
        let V := SU2Model;
        let X := ASDWeightedGauge.EndModel;
        let op := ASDAdjoint.FrobeniusEnd.toEnd V;
        let ofOp := (ASDAdjoint.FrobeniusEnd.operatorEquiv V).symm;
        let twoDet := fun (v w : V) => v 0 * w 1 - v 1 * w 0;
        let SU := fun a : X =>
          (∀ v w : V, inner ℂ (op a v) (op a w) = inner ℂ v w) ∧
          ∀ v w : V, twoDet (op a v) (op a w) = twoDet v w;
        let conj := fun (U : V ≃ₗᵢ[ℂ] V) (a : X) =>
          ofOp (U.toContinuousLinearEquiv.toContinuousLinearMap.comp
            ((op a).comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap));
        ∀ (decode : A ≃L[ℝ] X) (deck : Gamma → V ≃ₗᵢ[ℂ] V),
          (∀ h, SU (ofOp (deck h).toContinuousLinearEquiv.toContinuousLinearMap)) →
          (∀ h a, decode (h.val.2 a) = conj (deck h) (decode a)) →
          (∀ᵐ x ∂phys.restrict Q, SU (decode (T 0 w₀ x))) →
          ∃ (Dcov : ∀ k : ℕ, (E → A) → W k → E → A),
            (∀ v, Dcov 0 v w₀ = v) ∧
            (∀ (k : ℕ) (v : E → A) (i : Fin 4) (w : W k) (x : E),
              Dcov (k+1) v (Fin.cons i w) x = δ (Dcov k v w) i x +
                correction k i w (fun a => Dcov k v a x) x) ∧
            ∃ (P : X →L[ℝ] X) (R : X → X) (χ : ℝ → ℝ),
              ContDiff ℝ ∞ R ∧
              (∀ a, R a = (Real.sqrt (‖P a‖ ^ 2 + χ (‖P a‖ ^ 2)))⁻¹ • P a) ∧
              ∃ (Kc : Set E) (raw normalized : ℕ → E → A) (u : E → A) (n₀ : ℕ),
                IsCompact Kc ∧ Kc ⊆ B ∧
                (∀ n, ContDiff ℝ ∞ (raw n) ∧ HasCompactSupport (raw n) ∧ tsupport (raw n) ⊆ Kc ∧
                  ∀ h : Gamma, act h (raw n) = raw n) ∧
                (∀ n, normalized n = fun x => decode.symm (R (decode (raw n x)))) ∧
                (∀ n, ContDiff ℝ ∞ (normalized n) ∧ HasCompactSupport (normalized n) ∧
                  tsupport (normalized n) ⊆ Kc ∧ ∀ h : Gamma, act h (normalized n) = normalized n) ∧
                Continuous u ∧ TendstoUniformly raw u atTop ∧
                (∀ h : Gamma, act h u = u) ∧
                ((fun x : E => u x) =ᵐ[phys.restrict Q] fun x => T 0 w₀ x) ∧
                (∀ x ∈ Q, SU (decode (u x))) ∧
                (∀ n ≥ n₀, ∀ x ∈ Q, SU (decode (normalized n x))) ∧
                TendstoUniformlyOn normalized u atTop Q ∧
                ∃ (ordinary : List (Fin 4) → Lp A 2 phys)
                  (rawOrd : List (Fin 4) → ℕ → Lp A 2 phys)
                  (actual : ∀ k : ℕ, W k → Lp A 2 phys)
                  (normNative : ∀ k : ℕ, W k → ℕ → Lp A 2 phys),
                  (∀ word, word.length ≤ m →
                    (∀ n, (fun x : E => rawOrd word n x) =ᵐ[phys] δword word (raw n)) ∧
                    Tendsto (rawOrd word) atTop (nhds (ordinary word))) ∧
                  ∀ k, k ≤ m → ∀ w : W k,
                    ((fun x : E => actual k w x) =ᵐ[phys.restrict Q] fun x => T k w x) ∧
                    (∀ n, (fun x : E => normNative k w n x) =ᵐ[phys] Dcov k (normalized n) w) ∧
                    Tendsto (normNative k w) atTop (nhds (actual k w))
:= by
  classical
  intro E A openBox vol d δ Test δword Gamma _ act mix avg radius hrad hBox B μ
    split axis Q hQ hQB hQMap ρ hρ hρSmooth hρClosed hpos hρMap phys δphys Weak
    W w₀ U hU hClosed C Γ hC hΓ corr m T hInv hT hm hQBall
    V X op ofOp twoDet SU conj decode deck hDeckSU hDeck hSU
  obtain ⟨D, hD0, hDnext, Kc, raw, ordinary, rawOrd, rawLimit, rawNative,
    hKc, hKcB, hRaw, hZero, hOrd, hNative⟩ :=
    OriginalASDNativeEndWeakJetsHaveOneActualCovariantAxisApproximation.the_same_native_end_gauge_jets_have_one_covariant_smooth_axis_approximation
      Gamma radius hrad hBox split Q hQ hQB hQMap ρ hρ hρSmooth hρClosed hpos hρMap
      U hU hClosed C Γ hC hΓ m T hInv hT
  let _ : IsFiniteMeasure phys := weighted_finite hρClosed
  have hB : IsOpen B := Metric.isOpen_ball
  have hBU : B ⊆ U := Metric.ball_subset_closedBall.trans hClosed
  have hBC : closure B ⊆ Metric.closedBall (0 : E) radius :=
    closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  have hBallAE : ∀ᵐ x ∂phys, x ∈ B :=
    (withDensity_absolutelyContinuous μ _).ae_le (ae_restrict_mem hB.measurableSet)
  have win : Window phys B U ρ := Window.mk hB hU hBU
    ((isCompact_closedBall (0 : E) radius).of_isClosed_subset isClosed_closure hBC)
    (hBC.trans hClosed) hBallAE hρSmooth fun x hx => hpos x (Metric.ball_subset_closedBall hx)
  have hPhysAC : phys ≪ (volume : Measure E) :=
    (withDensity_absolutelyContinuous μ _).trans Measure.restrict_le_self.absolutelyContinuous
  have hRawSmooth (n : ℕ) := (hRaw n).1
  have hRawSupport (n : ℕ) := (hRaw n).2.2.1
  have hInputs (n : ℕ) := And.intro (hRawSmooth n) (hRawSupport n)
  obtain ⟨_, _, _, hUniform⟩ :=
    OriginalASDCompactPhysicalEndJetsHaveTheirUniformLimits.the_same_physical_end_jet_approximants_converge_uniformly_to_their_stored_values
      ASDWeightedGauge.endCoefficientDimension radius hrad hBox ρ hρ hρClosed hpos
  obtain ⟨uniform, hUniformJets, _⟩ :=
    hUniform m Kc hKc hKcB raw ordinary rawOrd hInputs hOrd
  let u := uniform []
  have hZeroLength : ([] : Word).length + 4 ≤ m := hm
  obtain ⟨hu, huSupport, huOrd, hUniformRaw, _⟩ := hUniformJets [] hZeroLength
  change Continuous u at hu
  change tsupport u ⊆ Kc at huSupport
  change (fun x => u x) =ᵐ[phys] fun x => ordinary [] x at huOrd
  change TendstoUniformly raw u atTop at hUniformRaw
  have huQ : (fun x => u x) =ᵐ[phys.restrict Q] fun x => T 0 w₀ x :=
    EventuallyEq.trans (ae_restrict_of_ae (s := Q) huOrd) hZero
  have huDeck (h : Gamma) : act h u = u := by
    funext x
    have ht := (h.val.2.continuous.tendsto (u (h.val.1.symm x))).comp
      (hUniformRaw.tendsto_at (h.val.1.symm x))
    have he (n : ℕ) : h.val.2 (raw n (h.val.1.symm x)) = raw n x :=
      congrFun ((hRaw n).2.2.2 h) x
    exact tendsto_nhds_unique ht ((hUniformRaw.tendsto_at x).congr fun n => (he n).symm)
  have hEval (v : V) : Continuous (fun x : E => op (decode (u x)) v) :=
    (continuous_eval_const v).comp
      ((ASDAdjoint.FrobeniusEnd.operatorEquiv V).continuous.comp
        (decode.continuous.comp hu))
  have hDet (v w : V) : Continuous (fun x : E => twoDet (op (decode (u x)) v) (op (decode (u x)) w)) := by
    have hCoord (v : V) (i : Fin 2) : Continuous (fun x : E => op (decode (u x)) v i) :=
      (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 2 => ℂ) i).continuous.comp (hEval v)
    exact ((hCoord v 0).mul (hCoord w 1)).sub ((hCoord v 1).mul (hCoord w 0))
  let closedSU : Set E := {x | SU (decode (u x))}
  have hClosedSU : IsClosed closedSU := by
    have hEq : closedSU =
        (⋂ v : V, ⋂ w : V, {x : E | inner ℂ (op (decode (u x)) v) (op (decode (u x)) w) = inner ℂ v w}) ∩
        (⋂ v : V, ⋂ w : V, {x : E | twoDet (op (decode (u x)) v) (op (decode (u x)) w) = twoDet v w}) := by
      ext x
      simp only [closedSU, SU, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [hEq]
    exact (isClosed_iInter fun v => isClosed_iInter fun w =>
      isClosed_eq ((hEval v).inner (hEval w)) continuous_const).inter
      (isClosed_iInter fun v => isClosed_iInter fun w =>
        isClosed_eq (hDet v w) continuous_const)
  obtain ⟨r₀, hr₀, _, hQEq⟩ := hQBall
  let S := Metric.ball (0 : E) r₀
  have hS : IsOpen S := Metric.isOpen_ball
  have hSB : S ⊆ B := Metric.ball_subset_closedBall.trans (hQEq ▸ hQB)
  have hRestrict : phys.restrict Q = phys.restrict S := by
    rw [hQEq]
    exact restrict_small_ball hPhysAC r₀
  have huSUae : ∀ᵐ x ∂phys.restrict Q, x ∈ closedSU := by
    filter_upwards [huQ, hSU] with x hx hs
    change SU (decode (u x))
    rw [hx]
    exact hs
  have huSU : ∀ x ∈ Q, SU (decode (u x)) := by
    intro x hx
    rw [hQEq] at hx huSUae
    exact closed_property_on_small_ball hr₀ (hQEq ▸ hQB) hρ (Window.densityPos win) hClosedSU huSUae hx
  obtain ⟨P, retract, R, χ, lip, _, _, _, _, _, _, hRFormula, hRsmooth, _, _, _, _, hFix,
    hConj, _, hNormalize⟩ :=
    OriginalASDEndGaugeHasItsSmoothGlobalNormalization.the_same_original_end_gauge_has_its_global_smooth_normalization_and_ordered_chain
  let Round : A → A := fun a => decode.symm (R (decode a))
  have hRound : ContDiff ℝ ∞ Round :=
    decode.symm.toContinuousLinearMap.contDiff.comp
      (hRsmooth.comp decode.toContinuousLinearMap.contDiff)
  have hRound0 : Round 0 = 0 := by
    change decode.symm (R (decode 0)) = 0
    rw [map_zero, hRFormula]
    simp
  have hRoundFix (x : E) (hx : x ∈ Q) : Round (u x) = u x := by
    change decode.symm (R (decode (u x))) = u x
    rw [hFix _ (huSU x hx), decode.symm_apply_apply]
  have hRoundDeck (h : Gamma) (a : A) : h.val.2 (Round a) = Round (h.val.2 a) := by
    apply decode.injective
    rw [hDeck]
    change conj (deck h) (decode (decode.symm (R (decode a)))) =
      decode (decode.symm (R (decode (h.val.2 a))))
    simp only [decode.apply_symm_apply]
    rw [hDeck]
    exact (hConj (deck h).toContinuousLinearEquiv (hDeckSU h) _).symm
  let normalized (n : ℕ) : E → A := Round ∘ raw n
  have hNormSmooth (n : ℕ) := hRound.comp (hRawSmooth n)
  have hNormSupport (n : ℕ) : tsupport (normalized n) ⊆ Kc :=
    (tsupport_comp_zero hRound0).trans (hRawSupport n)
  have hNormDeck (n : ℕ) (h : Gamma) : act h (normalized n) = normalized n := by
    funext x
    change h.val.2 (Round (raw n (h.val.1.symm x))) = Round (raw n x)
    rw [hRoundDeck h]
    exact congrArg Round (congrFun ((hRaw n).2.2.2 h) x)
  have hNormData (n : ℕ) : ContDiff ℝ ∞ (normalized n) ∧ HasCompactSupport (normalized n) ∧
      tsupport (normalized n) ⊆ Kc ∧ ∀ h : Gamma, act h (normalized n) = normalized n :=
    ⟨hNormSmooth n, hKc.of_isClosed_subset (isClosed_tsupport _) (hNormSupport n),
      hNormSupport n, hNormDeck n⟩
  have hDecodeUnif : TendstoUniformlyOn (fun n => decode ∘ raw n) (decode ∘ u) atTop Q :=
    decode.toContinuousLinearMap.uniformContinuous.comp_tendstoUniformlyOn
      hUniformRaw.tendstoUniformlyOn
  obtain ⟨n₀, _, hEventuallySU, hDecodedUniform, _⟩ :=
    hNormalize Q phys (decode ∘ u) (fun n => decode ∘ raw n) huSU
      (fun n => decode.toContinuousLinearMap.contDiff.comp (hRawSmooth n)) hDecodeUnif
  have hNormSU (n : ℕ) (hn : n₀ ≤ n) (x : E) (hx : x ∈ Q) :
      SU (decode (normalized n x)) := by
    simpa only [normalized, Function.comp_apply, Round, decode.apply_symm_apply] using
      (hEventuallySU n hn x hx).2
  have hNormUniform : TendstoUniformlyOn normalized u atTop Q := by
    have h := decode.symm.toContinuousLinearMap.uniformContinuous.comp_tendstoUniformlyOn hDecodedUniform
    have he : (decode.symm.toContinuousLinearMap ∘ (decode ∘ u)) = u :=
      funext fun x => decode.symm_apply_apply (u x)
    rw [he] at h
    exact h
  obtain ⟨_, _, _, _, _, hLp⟩ :=
    OriginalASDCompactPhysicalEndJetsHaveStrongL4L8Limits.the_same_compact_physical_end_jets_have_strong_fourth_and_eighth_norm_limits
      ASDWeightedGauge.endCoefficientDimension radius hrad ρ hρ hρClosed hpos
  obtain ⟨hL4, hL8⟩ := hLp m Kc hKc hKcB raw ordinary rawOrd hInputs hOrd
  have hStrong2 (word : Word) (hw : word.length ≤ m) :
      Strong phys 2 (fun n => deltaWord word (raw n)) (ordinary word) :=
    strong_of_read EventuallyEq.rfl (hOrd word hw).1 (hOrd word hw).2
  let _ : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : Fact (1 ≤ (8 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hStrong4 (word : Word) (hw : word.length + 1 ≤ m) :
      Strong phys 4 (fun n => deltaWord word (raw n)) (ordinary word) := by
    obtain ⟨f, fn, hf, hfn, ht, _⟩ := hL4 word hw
    exact strong_of_read hf hfn ht
  have hStrong8 (word : Word) (hw : word.length + 2 ≤ m) :
      Strong phys 8 (fun n => deltaWord word (raw n)) (ordinary word) := by
    obtain ⟨f, fn, hf, hfn, ht, _⟩ := hL8 word hw
    exact strong_of_read hf hfn ht
  have raw_order_support (n : ℕ) (word : Word) : tsupport (deltaWord word (raw n)) ⊆ Kc := by
    induction word with
    | nil => exact hRawSupport n
    | cons i word ih =>
      exact (tsupport_fderiv_apply_subset ℝ (d i)).trans ih
  have hStrongTop (word : Word) (hw : word.length + 4 ≤ m) :
      Strong phys ∞ (fun n => deltaWord word (raw n)) (ordinary word) := by
    obtain ⟨hc, hs, he, ht, _⟩ := hUniformJets word hw
    exact uniform_strong_top hc (hKc.of_isClosed_subset (isClosed_tsupport _) hs) he
      (fun n => (deltaWord_smooth (raw n) (hRawSmooth n) word).continuous)
      (fun n => hKc.of_isClosed_subset (isClosed_tsupport _) (raw_order_support n word)) ht
  obtain ⟨rad, hRad, hRawRad⟩ := uniform_compact_range hKc hu huSupport
    (fun n => (hRawSmooth n).continuous) hRawSupport hUniformRaw
  obtain ⟨nord, napp, hnordZero, hnord⟩ := normalized_ordered_limits hm hRawSmooth hu hUniformRaw
    hStrong2 hStrong4 hStrong8 hStrongTop hRad hRawRad Round hRound
  have hnordZeroLocal : (fun x => nord [] x) =ᵐ[phys.restrict Q] fun x => ordinary [] x := by
    apply EventuallyEq.trans (ae_restrict_of_ae (s := Q) hnordZero)
    filter_upwards [ae_restrict_mem hQ.measurableSet, ae_restrict_of_ae (s := Q) huOrd] with x hx he
    exact (hRoundFix x hx).trans he
  have hOrdWeak := limit_weighted_ibp win hSB hRawSmooth hOrd
  have hNormWeak := limit_weighted_ibp win hSB hNormSmooth hnord
  have hAgree (word : Word) (hw : word.length ≤ m) :
      (fun x => nord word x) =ᵐ[phys.restrict Q] fun x => ordinary word x := by
    rw [hRestrict]
    exact local_ordered_limits_agree win hS hSB (hRestrict ▸ hnordZeroLocal)
      hNormWeak hOrdWeak word hw
  have hD := same_covariant_recursion (C := C) (Γ := Γ) hD0 hDnext
  have hNativeExact (k : ℕ) (hk : k ≤ m) (w : W k) :
      ((fun x => rawLimit k w x) =ᵐ[phys.restrict Q] fun x => T k w x) ∧
      (∀ n, (fun x => rawNative k w n x) =ᵐ[phys] covDerivative C Γ k (raw n) w) ∧
      Tendsto (rawNative k w) atTop (𝓝 (rawLimit k w)) := by
    simpa only [← hD] using hNative k hk w
  obtain ⟨actual, normNative, hNormNative⟩ := same_native_limits_of_same_local_ordered win
    hC hΓ hRawSmooth hNormSmooth hOrd hnord hAgree hNativeExact
  refine ⟨D, hD0, hDnext, P, R, χ, hRsmooth, hRFormula, Kc, raw, normalized, u, n₀,
    hKc, hKcB, hRaw, fun _ => rfl, hNormData, hu, hUniformRaw, huDeck, huQ,
    huSU, hNormSU, hNormUniform, ordinary, rawOrd, actual, normNative, hOrd, ?_⟩
  intro k hk w
  simpa only [hD] using hNormNative k hk w

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndHasItsNormalizedLocalGaugeJetCore
