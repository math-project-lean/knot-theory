import KnotHolonomy.ProofExecution20261113.OriginalClosedUnitBallHasTheActualThirdJetUniformEstimate
import KnotHolonomy.ProofExecution20261113.OriginalNeumannSolutionHasAllGlobalCartesianWeakJets

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalClosedBallWeakJetLimitsHaveTheSameSmoothRepresentative

#eval IO.eprintln "B1019:START:NOT_PASS"

private abbrev E := S4StereographicMetric.E4
private abbrev b := S4StereographicMetric.basis
private abbrev B : Set E := Metric.ball 0 1
private abbrev C : Set E := Metric.closedBall 0 1
private abbrev μ : Measure E := volume.restrict B
private abbrev L2 := Lp ℝ 2 μ
private abbrev Word := List (Fin 4)
private abbrev d (g : E → ℝ) (i : Fin 4) (x : E) : ℝ := fderiv ℝ g x (b i)
private abbrev dC (g : E → ℝ) (i : Fin 4) (x : E) : ℝ := fderivWithin ℝ g C x (b i)
private abbrev word (g : E → ℝ) (w : Word) : E → ℝ := w.foldl d g
private abbrev wordC (g : E → ℝ) (w : Word) : E → ℝ := w.foldl dC g

private instance originalBallFinite : IsFiniteMeasure μ :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩

private theorem ae_closedBall : ∀ᵐ x ∂μ, x ∈ C :=
  (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun _ hx => Metric.ball_subset_closedBall hx

private theorem word_append (g : E → ℝ) (u v : Word) :
    word g (u ++ v) = word (word g u) v := by
  exact List.foldl_append

private theorem wordC_append (g : E → ℝ) (u v : Word) :
    wordC g (u ++ v) = wordC (wordC g u) v := by
  exact List.foldl_append

private theorem d_smooth {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin 4) :
    ContDiff ℝ ∞ (d g i) :=
  (hg.fderiv_right (by simp)).clm_apply contDiff_const

private theorem word_smooth (w : Word) {g : E → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (word g w) := by
  induction w generalizing g with
  | nil => exact hg
  | cons i w ih => exact ih (d_smooth hg i)

private theorem direction_sub {g h : E → ℝ}
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (i : Fin 4) :
    d (g - h) i = d g i - d h i := by
  funext x
  change fderiv ℝ (g - h) x (b i) = fderiv ℝ g x (b i) - fderiv ℝ h x (b i)
  rw [fderiv_sub ((hg.differentiable (by simp)).differentiableAt) ((hh.differentiable (by simp)).differentiableAt)]
  rfl

private theorem word_sub (w : Word) {g h : E → ℝ}
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    word (g - h) w = word g w - word h w := by
  induction w generalizing g h with
  | nil => rfl
  | cons i w ih =>
    change word (d (g - h) i) w = word (d g i) w - word (d h i) w
    rw [direction_sub hg hh i]
    exact ih (d_smooth hg i) (d_smooth hh i)

private theorem basis_sum (v : E) : (∑ i : Fin 4, v i • b i) = v := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, S4StereographicMetric.basis]
    using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v

private theorem coord_le (v : E) (i : Fin 4) : ‖v i‖ ≤ ‖v‖ :=
  PiLp.norm_apply_le v i

private theorem multilinear_coordinates_le {k : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ) :
    ‖L‖ ≤ ∑ i : Fin k → Fin 4, ‖L (fun j => b (i j))‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) ?_
  intro v
  have hExpand :
      L v = ∑ i : Fin k → Fin 4, (∏ j : Fin k, (v j) (i j)) • L (fun j => b (i j)) := by
    calc
      L v = L (fun j => ∑ i : Fin 4, (v j) i • b i) :=
        congrArg L (funext fun j => (basis_sum (v j)).symm)
      _ = ∑ i : Fin k → Fin 4, L (fun j => (v j) (i j) • b (i j)) :=
        L.toMultilinearMap.map_sum (fun j i => (v j) i • b i)
      _ = _ := Finset.sum_congr rfl fun i _ =>
        L.toMultilinearMap.map_smul_univ (fun j => (v j) (i j)) (fun j => b (i j))
  rw [hExpand, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul, norm_prod]
  rw [mul_comm (‖L _‖)]
  exact mul_le_mul_of_nonneg_right
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => coord_le (v j) (i j)) (norm_nonneg _)

private def tupleWord : (k : ℕ) → (Fin k → Fin 4) → Word
  | 0, _ => []
  | k + 1, i => tupleWord k (Fin.tail i) ++ [i 0]

private theorem iterated_coordinates {g : E → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∀ (k : ℕ) (i : Fin k → Fin 4) (x : E),
      iteratedFDeriv ℝ k g x (fun j => b (i j)) = word g (tupleWord k i) x := by
  intro k
  induction k with
  | zero => intro i x; exact iteratedFDeriv_zero_apply _
  | succ k ih =>
    intro i x
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k g) x :=
      hg.contDiffAt.differentiableAt_iteratedFDeriv (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))
    rw [hdiff.iteratedFDeriv_succ_apply_left']
    have hfun : (fun y => iteratedFDeriv ℝ k g y (Fin.tail (fun j => b (i j)))) =
        word g (tupleWord k (Fin.tail i)) := funext fun y => ih (Fin.tail i) y
    rw [hfun, tupleWord, word_append]
    rfl

private theorem continuous_memLp {F : Type*} [NormedAddCommGroup F] {g : E → F}
    (hg : Continuous g) : MemLp g 2 μ := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable M (ae_closedBall.mono fun x hx => hM x hx)

private theorem norm_two_integral {F : Type*} [NormedAddCommGroup F] {g : E → F}
    (hg : MemLp g 2 μ) :
    (eLpNorm g 2 μ).toReal = Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have hnonneg : 0 ≤ ∫ x, ‖g x‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [hg.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp), Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, one_div]
  exact ENNReal.toReal_ofReal (Real.rpow_nonneg hnonneg _)

private theorem l2_of_coordinate_bound {ι : Type*} [Fintype ι] {F : Type*}
    [NormedAddCommGroup F] {g : E → F} (hg : MemLp g 2 μ) (a : ι → L2)
    (hBound : ∀ᵐ x ∂μ, ‖g x‖ ≤ ∑ i, ‖a i x‖) :
    Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) ≤ ∑ i, ‖a i‖ := by
  classical
  let G : ι → E → ℝ := fun i x => ‖a i x‖
  have hm : (eLpNorm g 2 μ) ≤ eLpNorm (∑ i, G i) 2 μ :=
    eLpNorm_mono_ae_real hg.aestronglyMeasurable (by simpa only [Finset.sum_apply, G] using hBound)
  have hSum : eLpNorm (∑ i, G i) 2 μ ≤ ∑ i, eLpNorm (G i) 2 μ :=
    eLpNorm_sum_le (by norm_num)
  have hFin : ∀ i ∈ (Finset.univ : Finset ι), eLpNorm (G i) 2 μ ≠ ⊤ :=
    fun i _ => (Lp.memLp (a i)).norm.eLpNorm_ne_top
  have hTop : ∑ i, eLpNorm (G i) 2 μ ≠ ⊤ := ENNReal.sum_ne_top.mpr hFin
  rw [← norm_two_integral hg]
  exact (ENNReal.toReal_mono hTop (hm.trans hSum)).trans_eq (by
    rw [ENNReal.toReal_sum hFin]
    apply Finset.sum_congr rfl
    intro i _
    rw [show eLpNorm (G i) 2 μ = eLpNorm (fun x => a i x) 2 μ from
      eLpNorm_norm _ (Lp.aestronglyMeasurable (a i)), Lp.norm_def])

#eval IO.eprintln "B1019:ORIGINAL_BASIS_AND_L2_COORDINATES:NOT_PASS"

private theorem iterated_l2_difference {f : ℕ → E → ℝ} (hf : ∀ n, ContDiff ℝ ∞ (f n))
    {A : ℕ → Word → L2} (hA : ∀ n w, (fun x => A n w x) =ᵐ[μ] word (f n) w)
    (w : Word) (k n m : ℕ) :
    Real.sqrt (∫ x, ‖iteratedFDeriv ℝ k (word (f n) w - word (f m) w) x‖ ^ 2 ∂μ) ≤
      ∑ i : Fin k → Fin 4, ‖A n (w ++ tupleWord k i) - A m (w ++ tupleWord k i)‖ := by
  classical
  let g := word (f n) w - word (f m) w
  have hg : ContDiff ℝ ∞ g := (word_smooth w (hf n)).sub (word_smooth w (hf m))
  let a := fun i : Fin k → Fin 4 => A n (w ++ tupleWord k i) - A m (w ++ tupleWord k i)
  refine l2_of_coordinate_bound (continuous_memLp (hg.continuous_iteratedFDeriv (by simp))) a ?_
  have hPair : ∀ i : Fin k → Fin 4, ∀ᵐ x ∂μ,
      a i x = word (f n) (w ++ tupleWord k i) x - word (f m) (w ++ tupleWord k i) x := by
    intro i
    filter_upwards [Lp.coeFn_sub (A n (w ++ tupleWord k i)) (A m (w ++ tupleWord k i)),
      hA n (w ++ tupleWord k i), hA m (w ++ tupleWord k i)] with x hsub hn hm
    exact hsub.trans (congrArg₂ Sub.sub hn hm)
  filter_upwards [eventually_all.mpr hPair] with x hx
  refine (multilinear_coordinates_le (iteratedFDeriv ℝ k g x)).trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [iterated_coordinates hg, hx i, word_append (f n), word_append (f m)]
  change ‖word (word (f n) w - word (f m) w) (tupleWord k i) x‖ = _
  rw [word_sub _ (word_smooth w (hf n)) (word_smooth w (hf m))]
  rfl

private abbrev pairFilter : Filter (ℕ × ℕ) := (atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)

private theorem finite_difference_tendsto {Z : Word → L2} {A : ℕ → Word → L2}
    (hZ : ∀ w, Tendsto (fun n => A n w) atTop (𝓝 (Z w))) (w : Word) :
    Tendsto (fun nm : ℕ × ℕ => ∑ k ∈ Finset.range 4,
        ∑ i : Fin k → Fin 4, ‖A nm.1 (w ++ tupleWord k i) - A nm.2 (w ++ tupleWord k i)‖)
      pairFilter (𝓝 0) := by
  have h (k : ℕ) (i : Fin k → Fin 4) :
      Tendsto (fun nm : ℕ × ℕ => ‖A nm.1 (w ++ tupleWord k i) - A nm.2 (w ++ tupleWord k i)‖)
        pairFilter (𝓝 0) := by
    let l := w ++ tupleWord k i
    simpa only [sub_self, norm_zero, Function.comp_apply, l] using (((hZ l).comp tendsto_fst).sub ((hZ l).comp tendsto_snd)).norm
  have hi (k : ℕ) : Tendsto (fun nm : ℕ × ℕ => ∑ i : Fin k → Fin 4,
      ‖A nm.1 (w ++ tupleWord k i) - A nm.2 (w ++ tupleWord k i)‖) pairFilter (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => h k i)
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.range 4) (fun k _ => hi k)

private theorem smooth_word_uniform_cauchy {f : ℕ → E → ℝ} (hf : ∀ n, ContDiff ℝ ∞ (f n))
    {A : ℕ → Word → L2} (hA : ∀ n w, (fun x => A n w x) =ᵐ[μ] word (f n) w)
    {Z : Word → L2} (hZ : ∀ w, Tendsto (fun n => A n w) atTop (𝓝 (Z w))) (w : Word) :
    UniformCauchySeqOn (fun n => word (f n) w) atTop C := by
  obtain ⟨K, hK, hEstimate⟩ :=
    OriginalClosedUnitBallHasTheActualThirdJetUniformEstimate.smooth_functions_have_a_uniform_closed_ball_bound_from_the_same_open_ball_jets
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε hε
  have hT := (finite_difference_tendsto hZ w).const_mul K
  rw [mul_zero] at hT
  have hSmall := hT.eventually (gt_mem_nhds hε)
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.mp hSmall
  obtain ⟨N, hN⟩ := eventually_atTop.mp hP
  obtain ⟨M, hM⟩ := eventually_atTop.mp hQ
  refine ⟨max N M, fun n hn m hm x hx => ?_⟩
  rw [dist_eq_norm]
  have hs := hPQ (hN n ((le_max_left _ _).trans hn)) (hM m ((le_max_right _ _).trans hm))
  have hSmooth : ContDiff ℝ ∞ (word (f n) w - word (f m) w) :=
    (word_smooth w (hf n)).sub (word_smooth w (hf m))
  exact (hEstimate _ hSmooth x hx).trans_lt
    ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
      iterated_l2_difference hf hA w k n m) hK.le).trans_lt hs)

#eval IO.eprintln "B1019:ALL_WORDS_UNIFORM_CAUCHY:NOT_PASS"


private theorem closed_ball_limit {F : ℕ → E → ℝ} (hF : ∀ n, Continuous (F n))
    (hc : UniformCauchySeqOn F atTop C) :
    ∃ U : E → ℝ, ContinuousOn U C ∧ TendstoUniformlyOn F U atTop C := by
  classical
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) 1)
  let g : ℕ → C(C, ℝ) := fun n => ⟨fun x => F n x, (hF n).comp continuous_subtype_val⟩
  have hcg : CauchySeq g := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hc (ε / 2) (by positivity)
    refine ⟨N, fun n hn m hm => lt_of_le_of_lt ?_ (show ε / 2 < ε by linarith)⟩
    exact (ContinuousMap.dist_le (show 0 ≤ ε / 2 by positivity)).mpr
      (fun x => (hN n hn m hm x x.property).le)
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hcg
  let U (x : E) : ℝ := if hx : x ∈ C then u ⟨x, hx⟩ else 0
  have hU : TendstoUniformlyOn F U atTop C := by
    apply tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
    have hEq : U ∘ (Subtype.val : C → E) = ⇑u := by
      funext x
      exact dite_eq_left x.property
    rw [hEq]
    exact ContinuousMap.tendsto_iff_tendstoUniformly.mp hu
  exact ⟨U, hU.continuousOn (Eventually.of_forall fun n => (hF n).continuousOn).frequently, hU⟩

private theorem ae_original_limit {F : ℕ → E → ℝ} {U : E → ℝ} {a : ℕ → L2} {z : L2}
    (hU : TendstoUniformlyOn F U atTop C) (ha : ∀ n, (fun x => a n x) =ᵐ[μ] F n)
    (hz : Tendsto a atTop (𝓝 z)) : U =ᵐ[μ] fun x => z x := by
  obtain ⟨s, hs, hSub⟩ := (tendstoInMeasure_of_tendsto_Lp hz).exists_seq_tendsto_ae
  have hAll : ∀ᵐ x ∂μ, ∀ n : ℕ, a n x = F n x := ae_all_iff.mpr ha
  filter_upwards [ae_closedBall, hSub, hAll] with x hx hSubx hAx
  have hseq := (hU.tendsto_at hx).comp hs.tendsto_atTop
  have hSame : (fun n => F (s n) x) = (fun n => a (s n) x) :=
    funext fun n => (hAx (s n)).symm
  change Tendsto (fun n => F (s n) x) atTop (𝓝 (U x)) at hseq
  rw [hSame] at hseq
  exact tendsto_nhds_unique hseq hSubx

private def covector (a : Fin 4 → ℝ) : E →L[ℝ] ℝ :=
  ∑ i : Fin 4, a i • EuclideanSpace.proj i

private theorem covector_basis (a : Fin 4 → ℝ) (i : Fin 4) :
    covector a (b i) = a i := by
  classical
  rw [covector, sum_apply]
  simp only [smul_apply, smul_eq_mul]
  have hCoord (j : Fin 4) : EuclideanSpace.proj j (b i) = if j = i then 1 else 0 := by
    change (EuclideanSpace.single i (1 : ℝ)) j = _
    simp
  simp [hCoord, mul_ite]

private theorem linear_norm_le (L : E →L[ℝ] ℝ) :
    ‖L‖ ≤ ∑ i : Fin 4, ‖L (b i)‖ := by
  apply L.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro x
  calc
    ‖L x‖ = ‖L (∑ i : Fin 4, x i • b i)‖ := congrArg (fun y => ‖L y‖) (basis_sum x).symm
    _ = ‖∑ i : Fin 4, x i • L (b i)‖ := by simp only [map_sum, map_smul]
    _ ≤ ∑ i : Fin 4, ‖x i • L (b i)‖ := norm_sum_le _ _
    _ ≤ (∑ i : Fin 4, ‖L (b i)‖) * ‖x‖ := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, mul_comm ‖x i‖]
      exact mul_le_mul_of_nonneg_left (coord_le x i) (norm_nonneg _)

private theorem uniform_fderiv_limit {f : ℕ → E → ℝ} {U : Word → E → ℝ}
    (hU : ∀ w, TendstoUniformlyOn (fun n => word (f n) w) (U w) atTop C) (w : Word) :
    TendstoUniformlyOn (fun n => fderiv ℝ (word (f n) w))
      (fun x => covector (fun i => U (w ++ [i]) x)) atTop C := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hAll : ∀ᶠ n in atTop, ∀ (i : Fin 4) (x : E), x ∈ C →
      dist (U (w ++ [i]) x) (word (f n) (w ++ [i]) x) < ε / 8 :=
    eventually_all.mpr fun i => Metric.tendstoUniformlyOn_iff.mp (hU (w ++ [i])) (ε / 8) (by positivity)
  filter_upwards [hAll] with n hn x hx
  rw [dist_eq_norm]
  refine (linear_norm_le _).trans_lt ?_
  have hb (i : Fin 4) :
      ‖(covector (fun j => U (w ++ [j]) x) - fderiv ℝ (word (f n) w) x) (b i)‖ ≤ ε / 8 := by
    have hRead : word (f n) (w ++ [i]) x = fderiv ℝ (word (f n) w) x (b i) := by
      rw [word_append]
      rfl
    have he := (hn i x hx).le
    rw [dist_eq_norm, hRead] at he
    rw [sub_apply, covector_basis]
    exact he
  calc
    _ ≤ ∑ _ : Fin 4, ε / 8 := Finset.sum_le_sum fun i _ => hb i
    _ < ε := by simp; linarith

private theorem within_derivative_of_uniform_limits {F : ℕ → E → ℝ} {F' : ℕ → E → E →L[ℝ] ℝ}
    {U : E → ℝ} {D : E → E →L[ℝ] ℝ}
    (hF : ∀ n x, HasFDerivAt (F n) (F' n x) x)
    (hU : TendstoUniformlyOn F U atTop C) (hD : TendstoUniformlyOn F' D atTop C)
    {x : E} (hx : x ∈ C) : HasFDerivWithinAt U (D x) C x := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hSmall : ∀ᶠ n in atTop, ∀ y ∈ C, ‖D y - F' n y‖ < ε / 4 := by
    simpa only [dist_eq_norm] using Metric.tendstoUniformlyOn_iff.mp hD (ε / 4) (by positivity)
  obtain ⟨n, hn⟩ := hSmall.exists
  have hResidual (y : E) (hy : y ∈ C) :
      ‖(U y - F n y) - (U x - F n x)‖ ≤ (ε / 2) * ‖y - x‖ := by
    have hLim : Tendsto (fun m => ‖(F m y - F n y) - (F m x - F n x)‖)
        atTop (𝓝 ‖(U y - F n y) - (U x - F n x)‖) :=
      (((hU.tendsto_at hy).sub tendsto_const_nhds).sub
        ((hU.tendsto_at hx).sub tendsto_const_nhds)).norm
    apply le_of_tendsto hLim
    filter_upwards [hSmall] with m hm
    have hBnd (z : E) (hz : z ∈ C) : ‖F' m z - F' n z‖ ≤ ε / 2 := by
      calc
        ‖F' m z - F' n z‖ =
            ‖(F' m z - D z) + (D z - F' n z)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖F' m z - D z‖ + ‖D z - F' n z‖ := norm_add_le _ _
        _ ≤ ε / 2 := by
          rw [norm_sub_rev (F' m z)]
          linarith [hm z hz, hn z hz]
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := F m - F n) (fun z _ => ((hF m z).sub (hF n z)).hasFDerivWithinAt)
      hBnd (convex_closedBall (0 : E) 1) hx hy
  have hWithin : HasFDerivWithinAt (F n) (F' n x) C x := (hF n x).hasFDerivWithinAt
  have hMiddle := (Asymptotics.isLittleO_iff.mp hWithin.isLittleO)
    (show 0 < ε / 4 by positivity)
  filter_upwards [self_mem_nhdsWithin (a := x) (s := C), hMiddle] with y hy hMy
  change ‖F n y - F n x - F' n x (y - x)‖ ≤ ε / 4 * ‖y - x‖ at hMy
  change ‖U y - U x - D x (y - x)‖ ≤ ε * ‖y - x‖
  have hOp : ‖(F' n x - D x) (y - x)‖ ≤ ε / 4 * ‖y - x‖ := by
    apply ((F' n x - D x).le_opNorm (y - x)).trans
    rw [norm_sub_rev (F' n x)]
    exact mul_le_mul_of_nonneg_right (hn x hx).le (norm_nonneg _)
  calc
    ‖U y - U x - D x (y - x)‖ =
        ‖(((U y - F n y) - (U x - F n x)) + (F n y - F n x - F' n x (y - x))) +
          (F' n x - D x) (y - x)‖ := by
      congr 1
      rw [sub_apply]
      ring
    _ ≤ ‖(U y - F n y) - (U x - F n x)‖ + ‖F n y - F n x - F' n x (y - x)‖ +
        ‖(F' n x - D x) (y - x)‖ := (norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ε * ‖y - x‖ := by linarith [hResidual y hy, hMy, hOp]

#eval IO.eprintln "B1019:DERIVATIVE_WITHIN_THE_ORIGINAL_SPHERE:NOT_PASS"

private theorem uniqueDiff_C : UniqueDiffOn ℝ C := by
  apply uniqueDiffOn_convex (convex_closedBall (0 : E) 1)
  exact ⟨0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self zero_lt_one)⟩

private theorem all_order_on_closed_ball {U : Word → E → ℝ}
    (hU : ∀ w, ContinuousOn (U w) C)
    (hD : ∀ w x, x ∈ C →
      HasFDerivWithinAt (U w) (covector (fun i => U (w ++ [i]) x)) C x) :
    ∀ w, ContDiffOn ℝ ∞ (U w) C := by
  suffices hFinite : ∀ k : ℕ, ∀ w, ContDiffOn ℝ k (U w) C by
    exact fun w => contDiffOn_infty.mpr fun k => hFinite k w
  intro k
  induction k with
  | zero => exact fun w => contDiffOn_zero.mpr (hU w)
  | succ k ih =>
    intro w
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin uniqueDiff_C]
    refine ⟨fun x hx => (hD w x hx).differentiableWithinAt, by simp, ?_⟩
    have hCov : ContDiffOn ℝ k (fun x => covector (fun i => U (w ++ [i]) x)) C := by
      unfold covector
      simpa only [Finset.sum_apply] using
        (ContDiffOn.sum (s := Finset.univ)
          (f := fun i : Fin 4 => fun x : E => U (w ++ [i]) x • EuclideanSpace.proj i)
          fun i _ => (ih (w ++ [i])).smul contDiffOn_const)
    exact hCov.congr fun x hx => (hD w x hx).fderivWithin (uniqueDiff_C x hx)

private theorem within_words_are_same {U : Word → E → ℝ}
    (hD : ∀ w x, x ∈ C →
      HasFDerivWithinAt (U w) (covector (fun i => U (w ++ [i]) x)) C x) :
    ∀ w, EqOn (wordC (U []) w) (U w) C := by
  intro w
  induction w using List.reverseRecOn with
  | nil => exact fun _ _ => rfl
  | append_singleton w i ih =>
    intro x hx
    rw [wordC_append]
    change fderivWithin ℝ (wordC (U []) w) C x (b i) = U (w ++ [i]) x
    rw [fderivWithin_congr' ih hx, (hD w x hx).fderivWithin (uniqueDiff_C x hx), covector_basis]

private theorem representative_unique {u v : E → ℝ} (hu : ContinuousOn u C)
    (hv : ContinuousOn v C) (h : v =ᵐ[μ] u) : EqOn v u C := by
  have hsub : B ⊆ C := Metric.ball_subset_closedBall
  have hOn : EqOn v u B :=
    Measure.eqOn_open_of_ae_eq h Metric.isOpen_ball (hv.mono hsub) (hu.mono hsub)
  have hCl : closure B = C := closure_ball (0 : E) (by norm_num)
  exact hOn.of_subset_closure hv hu hsub hCl.symm.subset

#eval IO.eprintln "B1019:WITHIN_WORDS_AND_UNIQUENESS:NOT_PASS"


theorem same_original_all_order_l2_jet_limits_have_their_unique_smooth_closed_ball_values :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let d := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ u x (b i);
  let m : Measure E4 := volume;
  let B := Metric.ball (0 : E4) 1;
  let μ := m.restrict B;
  let LpB := Lp ℝ 2 μ;
  let C := Metric.closedBall (0 : E4) 1;
  let word := fun (f : E4 → ℝ) (w : List (Fin 4)) => w.foldl (fun g j => d g j) f;
  let wordC := fun (f : E4 → ℝ) (w : List (Fin 4)) =>
    w.foldl (fun g j x => fderivWithin ℝ g C x (b j)) f;
  ∀ (Z : List (Fin 4) → LpB) (f : ℕ → E4 → ℝ)
    (A : ℕ → List (Fin 4) → LpB),
    (∀ n, ContDiff ℝ ∞ (f n)) →
    (∀ n w, (fun x => A n w x) =ᵐ[μ] word (f n) w) →
    (∀ w, Tendsto (fun n => A n w) atTop (𝓝 (Z w))) →
    ∃ u : E4 → ℝ, ContDiffOn ℝ ∞ u C ∧
      (∀ w : List (Fin 4), wordC u w =ᵐ[μ] fun x => Z w x) ∧
      (∀ w : List (Fin 4), TendstoUniformlyOn (fun n => word (f n) w) (wordC u w) atTop C) ∧
      (∀ v : E4 → ℝ, ContinuousOn v C → v =ᵐ[μ] (fun x => Z [] x) → EqOn v u C)
:= by
  classical
  dsimp only
  intro Z f A hf hA hZ
  have hEx (w : Word) :
      ∃ U : E → ℝ, ContinuousOn U C ∧
        TendstoUniformlyOn (fun n => word (f n) w) U atTop C :=
    closed_ball_limit (fun n => (word_smooth w (hf n)).continuous)
      (smooth_word_uniform_cauchy hf hA hZ w)
  choose U hU hlim using hEx
  have hAE (w : Word) : U w =ᵐ[μ] fun x => Z w x :=
    ae_original_limit (hlim w) (fun n => hA n w) (hZ w)
  have hD (w : Word) (x : E) (hx : x ∈ C) :
      HasFDerivWithinAt (U w) (covector (fun i => U (w ++ [i]) x)) C x :=
    within_derivative_of_uniform_limits
      (fun n y => ((word_smooth w (hf n)).differentiable (by simp)).differentiableAt.hasFDerivAt)
      (hlim w) (uniform_fderiv_limit hlim w) hx
  have hWord := within_words_are_same hD
  refine ⟨U [], all_order_on_closed_ball hU hD [], ?_, ?_, ?_⟩
  · intro w
    filter_upwards [ae_closedBall, hAE w] with x hx hAx
    exact (hWord w hx).trans hAx
  · intro w
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hlim w) ε hε] with n hn x hx
    change dist (wordC (U []) w x) (word (f n) w x) < ε
    rw [hWord w hx]
    exact hn x hx
  · intro v hv hvAE
    exact representative_unique (hU []) hv (hvAE.trans (hAE []).symm)

#eval IO.eprintln "B1019:SOURCE_EOF:NOT_PASS"

end KnotHolonomy.ProofExecution20261113.OriginalClosedBallWeakJetLimitsHaveTheSameSmoothRepresentative
