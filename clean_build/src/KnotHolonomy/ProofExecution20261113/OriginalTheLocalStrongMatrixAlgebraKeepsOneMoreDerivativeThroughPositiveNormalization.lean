import KnotHolonomy.ProofExecution20261113.OriginalTheActualMatrixTransitionEquationGivesAllFourStrongOrdersWithoutAnyNewSubsequence
import KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Function
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace BigOperators Classical
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
set_option maxHeartbeats 580000000
set_option maxRecDepth 134000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalLocalStrongPhysicalWordsAreAnAlgebraAtEveryOrderOnNormalizedGaugeWindows OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts OriginalTheActualMatrixTransitionEquationGivesAllFourStrongOrdersWithoutAnyNewSubsequence
set_option maxHeartbeats 810000000
set_option maxRecDepth 159000
def KnotHolonomy.ProofExecution20261113.OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization.StrongWithRowsAt
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (x : V) (f : ℕ → V → E) : Prop :=
  (∃ U : Set V, IsOpen U ∧ x ∈ U ∧ ∀ n, ContDiffOn ℝ 1 (f n) U) ∧
  StrongReadAt (k+1) x f ∧
  ∀ i : Fin 4, StrongReadAt k x (fun n z =>
    fderiv ℝ (f n) z (EuclideanSpace.single i (1 : ℝ)))

namespace KnotHolonomy.ProofExecution20261113.OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization

private theorem fixedRead {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : V} (hx : x ∈ Metric.ball (0 : V) 1) (k : ℕ) (f : V → E)
    {U : Set V} (hU : IsOpen U) (hxU : x ∈ U) (hf : ContDiffOn ℝ ∞ f U) :
    StrongReadAt k x (fun _ => f) := by
  obtain ⟨he, hc, _, _, hp⟩ := local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation k x hx
  let I := ContinuousLinearMap.id ℝ ℝ
  let A : E →L[ℝ] ℝ →L[ℝ] ℝ →L[ℝ] E :=
    (ContinuousLinearMap.smulRightL ℝ ℝ (ℝ →L[ℝ] E) I).comp
      (ContinuousLinearMap.smulRightL ℝ ℝ E I)
  have hA : ContDiff ℝ ∞ (fun y : E => A y) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E) (F := ℝ →L[ℝ] ℝ →L[ℝ] E) A
  refine he _ _ (hp _ _ U (fun z => A (f z)) (hc (1 : ℝ)) (hc (1 : ℝ))
    hU hxU (hA.comp_contDiffOn hf)) ?_
  refine Eventually.of_forall fun z n => ?_
  change (1 : ℝ) • (1 : ℝ) • f z = f z
  simp

private theorem prodRead {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : V} (hx : x ∈ Metric.ball (0 : V) 1) {k : ℕ} (T : E →L[ℝ] F →L[ℝ] G)
    {f : ℕ → V → E} {g : ℕ → V → F} (hf : StrongReadAt k x f) (hg : StrongReadAt k x g) :
    StrongReadAt k x (fun n z => T (f n z) (g n z)) :=
  (local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation k x hx).2.2.2.2 f g univ (fun _ => T) hf hg isOpen_univ (mem_univ _) contDiffOn_const

private theorem mulRead {x : V} (hx : x ∈ Metric.ball (0 : V) 1) {k : ℕ}
    {f g : ℕ → V → ℝ} (hf : StrongReadAt k x f) (hg : StrongReadAt k x g) :
    StrongReadAt k x (fun n z => f n z * g n z) :=
  prodRead hx (ContinuousLinearMap.mul ℝ ℝ) hf hg

private theorem realCauchy {x : V} {k : ℕ} {a : ℕ → V → ℝ} (ha : StrongReadAt k x a) :
    ∀ᶠ z in 𝓝 x, CauchySeq (fun n => a n z) := by
  let L : ℝ →L[ℝ] C := (ContinuousLinearMap.id ℝ ℝ).smulRight
    (EuclideanSpace.single (0,0) (1 : ℝ))
  let P : C →L[ℝ] ℝ := EuclideanSpace.proj (0,0)
  have hPL (r : ℝ) : P (L r) = r := by
    have h : P (EuclideanSpace.single (0,0) 1) = 1 := by
      change (EuclideanSpace.single (0,0) (1 : ℝ) : C) (0,0) = 1
      simp
    change P (r • (EuclideanSpace.single (0,0) (1 : ℝ) : C)) = r
    rw [map_smul, h, smul_eq_mul, mul_one]
  obtain ⟨R, hR, _, _, _, hc, _⟩ := ha L
  filter_upwards [Metric.ball_mem_nhds x hR] with z hz
  have hc' : CauchySeq (fun n => P (L (a n z))) := P.lipschitzWith.cauchySeq_comp (hc z hz)
  simpa only [hPL] using hc'

private theorem rootRow {a : V → ℝ} {z : V} (ha : DifferentiableAt ℝ a z)
    (hp : 0 < a z) (v : V) :
    fderiv ℝ (fun y => (Real.sqrt (a y))⁻¹) z v =
      (-1 / 2 : ℝ) * (Real.sqrt (a z))⁻¹ * (Real.sqrt (a z))⁻¹ *
        (Real.sqrt (a z))⁻¹ * fderiv ℝ a z v := by
  have hd := (hasDerivAt_inv (Real.sqrt_pos.2 hp).ne').comp_hasFDerivAt z
    (ha.hasFDerivAt.sqrt hp.ne')
  refine Eq.trans (congrArg (fun L : V →L[ℝ] ℝ => L v) hd.fderiv) ?_
  simp only [smul_apply, smul_eq_mul]
  have hs := (Real.sqrt_pos.2 hp).ne'
  field_simp

private theorem rootStrong {x : V} (hx : x ∈ Metric.ball (0 : V) 1)
    {k : ℕ} (a : ℕ → V → ℝ) (ha : StrongWithRowsAt k x a)
    (hp : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ z in 𝓝 x, ∀ n, δ ≤ a n z) :
    StrongWithRowsAt k x (fun n z => (Real.sqrt (a n z))⁻¹) := by
  obtain ⟨⟨U, hU, hxU, hA⟩, ha', hD⟩ := ha
  obtain ⟨δ, hδ, hp⟩ := hp
  obtain ⟨O, hO, ho, hxO⟩ := mem_nhds_iff.mp
    (inter_mem (hU.mem_nhds hxU) (show {z | ∀ n, δ ≤ a n z} ∩
      {z | CauchySeq (fun n => a n z)} ∈ 𝓝 x from inter_mem hp (realCauchy ha')))
  have hsub : O ⊆ U := fun _ hz => (hO hz).1
  have hl : ∀ z ∈ O, ∀ n, δ ≤ a n z := fun _ hz => (hO hz).2.1
  have hpos : ∀ z ∈ O, ∀ n, 0 < a n z := fun z hz n => hδ.trans_le (hl z hz n)
  let b := fun n z => (Real.sqrt (a n z))⁻¹
  have hb (n : ℕ) : ContDiffOn ℝ 1 (b n) O :=
    (((hA n).mono hsub).sqrt (fun z hz => (hpos z hz n).ne')).inv
      (fun z hz => (Real.sqrt_pos.2 (hpos z hz n)).ne')
  have hbound : ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ∀ z ∈ O, ‖b n z‖ ≤ B := by
    refine ⟨(Real.sqrt δ)⁻¹, inv_nonneg.mpr (Real.sqrt_nonneg _), fun n z hz => ?_⟩
    dsimp [b]
    rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    simpa only [one_div] using one_div_le_one_div_of_le (Real.sqrt_pos.2 hδ) (Real.sqrt_le_sqrt (hl z hz n))
  have hc (z : V) (hz : z ∈ O) : CauchySeq (fun n => b n z) := by
    have hc' : CauchySeq (fun n => a n z) := (hO hz).2.2
    obtain ⟨l, ht⟩ := cauchySeq_tendsto_of_complete hc'
    have hl' : δ ≤ l := ge_of_tendsto ht (Eventually.of_forall (hl z hz))
    exact (ht.sqrt.inv₀ (Real.sqrt_pos.2 (hδ.trans_le hl')).ne').cauchySeq
  have rows (i : ℕ) (hi : i ≤ k) (hs : StrongReadAt i x b) (j : Fin 4) :
      StrongReadAt i x (fun n z => fderiv ℝ (b n) z (EuclideanSpace.single j (1 : ℝ))) := by
    have hd := (local_matrix_readings_gain_every_order_from_the_actual_first_derivatives_and_the_same_coefficients k x hx).1 _ (hD j) i hi
    obtain ⟨he, hconst, _⟩ := local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation i x hx
    have hr := mulRead hx (mulRead hx (mulRead hx (mulRead hx (hconst (-1 / 2 : ℝ)) hs) hs) hs) hd
    refine he _ _ hr ?_
    filter_upwards [ho.mem_nhds hxO] with z hz
    intro n
    exact (rootRow (((hA n).contDiffAt (hU.mem_nhds (hsub hz))).differentiableAt one_ne_zero)
      (hpos z hz n) (EuclideanSpace.single j (1 : ℝ))).symm
  have hnext : StrongReadAt (k+1) x b :=
    ((local_matrix_readings_gain_every_order_from_the_actual_first_derivatives_and_the_same_coefficients k x hx).2.2 b O ho hxO hb hbound hc).1 rows
  exact ⟨⟨O, ho, hxO, hb⟩, hnext, rows k le_rfl ((local_matrix_readings_gain_every_order_from_the_actual_first_derivatives_and_the_same_coefficients (k+1) x hx).1 b hnext k (Nat.le_succ k))⟩

theorem the_actual_classical_rows_keep_their_strong_order_under_sums_products_and_inverse_square_root :
  ∀ (k : ℕ) (x : V), x ∈ Metric.ball (0 : V) 1 →
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f g : ℕ → V → E), StrongWithRowsAt k x f →
      (∀ᶠ z in 𝓝 x, ∀ n, f n z = g n z) → StrongWithRowsAt k x g) ∧
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : V → E) (U : Set V), IsOpen U → x ∈ U → ContDiffOn ℝ ∞ f U →
      StrongWithRowsAt k x (fun _ => f)) ∧
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {ι : Type} [Fintype ι] (f : ι → ℕ → V → E),
      (∀ i, StrongWithRowsAt k x (f i)) →
      StrongWithRowsAt k x (fun n z => ∑ i, f i n z)) ∧
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
      (f : ℕ → V → E) (g : ℕ → V → F) (T : E →L[ℝ] F →L[ℝ] G),
      StrongWithRowsAt k x f → StrongWithRowsAt k x g →
      StrongWithRowsAt k x (fun n z => T (f n z) (g n z))) ∧
    ∀ (a : ℕ → V → ℝ), StrongWithRowsAt k x a →
      (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ z in 𝓝 x, ∀ n, δ ≤ a n z) →
      StrongWithRowsAt k x (fun n z => (Real.sqrt (a n z))⁻¹) := by
  intro k x hx
  obtain ⟨he, _, hmap, hsum, _⟩ := local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation k x hx
  obtain ⟨he', _, _, hsum', _⟩ := local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation (k+1) x hx
  obtain ⟨hdown, _, _⟩ := local_matrix_readings_gain_every_order_from_the_actual_first_derivatives_and_the_same_coefficients (k+1) x hx
  refine ⟨?_, ?_, ?_, ?_, rootStrong hx⟩
  · intro E _ _ f g hf hfg
    obtain ⟨⟨U, hU, hxU, hF⟩, hs, hd⟩ := hf
    obtain ⟨O, hO, ho, hxO⟩ := mem_nhds_iff.mp (show {z | ∀ n, f n z = g n z} ∈ 𝓝 x from hfg)
    refine ⟨⟨U ∩ O, hU.inter ho, ⟨hxU, hxO⟩, fun n =>
      ((hF n).mono inter_subset_left).congr fun z hz => (hO hz.2 n).symm⟩,
      he' f g hs hfg, fun i => he _ _ (hd i) ?_⟩
    filter_upwards [ho.mem_nhds hxO] with z hz
    intro n
    have e : f n =ᶠ[𝓝 z] g n := by
      filter_upwards [ho.mem_nhds hz] with y hy
      exact hO hy n
    rw [e.fderiv_eq (𝕜 := ℝ)]
  · intro E _ _ f U hU hxU hf
    refine ⟨⟨U, hU, hxU, fun _ => hf.of_le (by simp)⟩, fixedRead hx (k+1) f hU hxU hf, ?_⟩
    intro i
    have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
    exact fixedRead hx k _ hU hxU (hd.clm_apply contDiffOn_const)
  · intro E _ _ ι _ f hf
    choose U hU hxU hF using fun i => (hf i).1
    let O := ⋂ i, U i
    have ho : IsOpen O := isOpen_iInter_of_finite hU
    have hxO : x ∈ O := mem_iInter.mpr hxU
    refine ⟨⟨O, ho, hxO, fun n => ContDiffOn.sum (f := fun i => f i n)
      fun i _ => (hF i n).mono (iInter_subset U i)⟩, hsum' f (fun i => (hf i).2.1), ?_⟩
    intro j
    refine he _ _ (hsum (fun i n z => fderiv ℝ (f i n) z (EuclideanSpace.single j (1 : ℝ)))
      (fun i => (hf i).2.2 j)) ?_
    filter_upwards [ho.mem_nhds hxO] with z hz
    intro n
    have hd (i : ι) (_ : i ∈ (Finset.univ : Finset ι)) : DifferentiableAt ℝ (f i n) z :=
      ((hF i n).contDiffAt ((hU i).mem_nhds (mem_iInter.mp hz i))).differentiableAt one_ne_zero
    rw [fderiv_fun_sum (A := fun i => f i n) hd, _root_.sum_apply]
  · intro E _ _ _ F _ _ _ G _ _ f g T hf hg
    obtain ⟨⟨U, hU, hxU, hF⟩, sf, df⟩ := hf
    obtain ⟨⟨W, hW, hxW, hG⟩, sg, dg⟩ := hg
    have hT : ContDiff ℝ 1 (fun u : E => T u) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E) (F := F →L[ℝ] G) T
    refine ⟨⟨U ∩ W, hU.inter hW, ⟨hxU, hxW⟩, fun n =>
      (hT.comp_contDiffOn ((hF n).mono inter_subset_left)).clm_apply
        ((hG n).mono inter_subset_right)⟩, prodRead hx T sf sg, ?_⟩
    intro j
    have h1 := prodRead hx T (hdown f sf k (Nat.le_succ k)) (dg j)
    have h2 := prodRead hx T (df j) (hdown g sg k (Nat.le_succ k))
    have hp := (local_matrix_readings_gain_every_order_from_the_actual_first_derivatives_and_the_same_coefficients k x hx).2.1 _ _ h1 h2
    refine he _ _ (hmap (ContinuousLinearMap.fst ℝ G G + ContinuousLinearMap.snd ℝ G G) _ hp) ?_
    filter_upwards [hU.mem_nhds hxU, hW.mem_nhds hxW] with z hz hw
    intro n
    have du := ((hF n).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
    have dw := ((hG n).contDiffAt (hW.mem_nhds hw)).differentiableAt one_ne_zero
    have ht : HasFDerivAt (fun y => T (f n y)) (T.comp (fderiv ℝ (f n) z)) z :=
      T.hasFDerivAt.comp z du.hasFDerivAt
    rw [(ht.clm_apply dw.hasFDerivAt).fderiv]
    rfl

end KnotHolonomy.ProofExecution20261113.OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization
