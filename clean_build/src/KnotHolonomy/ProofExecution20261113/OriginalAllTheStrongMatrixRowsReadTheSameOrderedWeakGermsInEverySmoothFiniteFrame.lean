import KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
import KnotHolonomy.ProofExecution20261113.OriginalLocalStrongPhysicalWordsAreAnAlgebraAtEveryOrderOnNormalizedGaugeWindows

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
open OriginalLocalStrongPhysicalWordsAreAnAlgebraAtEveryOrderOnNormalizedGaugeWindows OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
  (same_fixed_linear_read_preserves_every_actual_ordered_weak_jet)
open private shrink from KnotHolonomy.ProofExecution20261113.OriginalLocalStrongPhysicalWordsAreAnAlgebraAtEveryOrderOnNormalizedGaugeWindows
set_option maxHeartbeats 780000000
set_option maxRecDepth 159000

namespace KnotHolonomy.ProofExecution20261113.OriginalAllTheStrongMatrixRowsReadTheSameOrderedWeakGermsInEverySmoothFiniteFrame

private theorem variableRead {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {x : V} {U : Set V} (hx : x ∈ Metric.ball (0 : V) 1)
    (hU : IsOpen U) (hxU : x ∈ U) (A : V → E →L[ℝ] F) (f : ℕ → V → E)
    (hA : ContDiffOn ℝ ∞ A U) (hf : StrongReadAt k x f) :
    StrongReadAt k x (fun n z => A z (f n z)) := by
  obtain ⟨he, hc, _, _, hp⟩ :=
    local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation k x hx
  let S := ContinuousLinearMap.smulRightL ℝ ℝ (E →L[ℝ] F) (ContinuousLinearMap.id ℝ ℝ)
  have hs : ContDiff ℝ ∞ (fun a : E →L[ℝ] F => S a) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E →L[ℝ] F) (F := ℝ →L[ℝ] E →L[ℝ] F) S
  refine he _ _ (hp _ f U (fun z => S (A z)) (hc (1 : ℝ)) hf hU hxU
    (hs.comp_contDiffOn hA)) ?_
  refine Eventually.of_forall fun z n => ?_
  change (1 : ℝ) • A z (f n z) = A z (f n z)
  exact one_smul ℝ _

private theorem retractUnique {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (inc : F →L[ℝ] C) (proj : C →L[ℝ] F)
    (hi : ∀ y, proj (inc y) = y) (O : Set V) (ho : IsOpen O) (hc : IsCompact (closure O))
    (k : ℕ) (u v : List (Fin 4) → Lp F 2 ((volume : Measure V).restrict O))
    (hu : OrderedWeakJets O k u) (hv : OrderedWeakJets O k v) (hz : u [] = v []) :
    ∀ l : List (Fin 4), l.length ≤ k → u l = v l := by
  let μ := (volume : Measure V).restrict O
  let I := inc.compLpL 2 μ
  intro l hl
  have he : I (u l) = I (v l) :=
    same_original_zero_read_determines_every_available_physical_weak_word O ho hc k
      (fun w => I (u w)) (fun w => I (v w))
      (same_fixed_linear_read_preserves_every_actual_ordered_weak_jet inc O k u hu)
      (same_fixed_linear_read_preserves_every_actual_ordered_weak_jet inc O k v hv)
      (congrArg I hz) l hl
  have hpoint : (fun z => inc (u l z)) =ᵐ[μ] (fun z => inc (v l z)) := by
    refine (inc.coeFn_compLpL (u l)).symm.trans ?_
    change (fun z => I (u l) z) =ᵐ[μ] _
    rw [he]
    exact inc.coeFn_compLpL (v l)
  apply Lp.ext
  filter_upwards [hpoint] with z hz'
  exact (hi _).symm.trans ((congrArg proj hz').trans (hi _))

theorem the_same_finite_smooth_affine_read_of_all_strong_rows_has_its_actual_ordered_weak_words :
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {ι : Type} [Fintype ι] (k : ℕ) (x : V) (U : Set V)
    (f : ι → ℕ → V → E) (A : ι → V → E →L[ℝ] F) (b : V → F)
    (inc : F →L[ℝ] C) (proj : C →L[ℝ] F),
    x ∈ Metric.ball (0 : V) 1 → IsOpen U → x ∈ U →
    (∀ i, StrongReadAt k x (f i)) → (∀ i, ContDiffOn ℝ ∞ (A i) U) →
    ContDiffOn ℝ ∞ b U → (∀ y, proj (inc y) = y) →
    let h := fun n z => b z + ∑ i, A i z (f i n z)
    StrongReadAt k x h ∧
    ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      let O := Metric.ball x r
      let μ := (volume : Measure V).restrict O
      Metric.closedBall x r ⊆ U ∧
      ∃ a : ℕ → List (Fin 4) → Lp F 2 μ,
        (∀ n, OrderedWeakJets O k (a n) ∧ ((fun z => a n [] z) =ᵐ[μ] h n)) ∧
        (∀ l : List (Fin 4), l.length ≤ k → CauchySeq (fun n => a n l)) ∧
        ∀ d : ℕ → List (Fin 4) → Lp F 2 μ,
          (∀ n, OrderedWeakJets O k (d n) ∧ ((fun z => d n [] z) =ᵐ[μ] h n)) →
          ∀ l : List (Fin 4), l.length ≤ k → ∀ n, d n l = a n l := by
  intro E _ _ _ F _ _ _ ι _ k x U f A b inc proj hx hU hxU hf hA hb hi
  let h := fun n z => b z + ∑ i, A i z (f i n z)
  have hh : StrongReadAt k x h := by
    obtain ⟨he, hc, _, hs, _⟩ :=
      local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation k x hx
    let S := ContinuousLinearMap.smulRightL ℝ ℝ F (ContinuousLinearMap.id ℝ ℝ)
    have ht : ContDiff ℝ ∞ (fun y : F => S y) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := F) (F := ℝ →L[ℝ] F) S
    let g : Option ι → ℕ → V → F := fun j => match j with
      | none => fun _ => b
      | some i => fun n z => A i z (f i n z)
    have hg : ∀ i, StrongReadAt k x (g i) := by
      intro j
      cases j with
      | none =>
        refine he _ _ (variableRead hx hU hxU (fun z => S (b z)) _
          (ht.comp_contDiffOn hb) (hc (1 : ℝ))) ?_
        refine Eventually.of_forall fun z n => ?_
        change (1 : ℝ) • b z = b z
        exact one_smul ℝ _
      | some i => exact variableRead hx hU hxU (A i) (f i) (hA i) (hf i)
    refine he _ _ (hs g hg) (Eventually.of_forall fun z n => ?_)
    simp only [Fintype.sum_option, g, h]
  refine ⟨hh, ?_⟩
  obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hxU)
  have hs : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r < R :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR)
  filter_upwards [hs, shrink (hh inc)] with r hr hdata
  obtain ⟨c, hw, hca⟩ := hdata.2.2.2
  let O := Metric.ball x r
  let μ := (volume : Measure V).restrict O
  let P := proj.compLpL 2 μ
  let a := fun n l => P (c n l)
  have ha : ∀ n, OrderedWeakJets O k (a n) ∧ ((fun z => a n [] z) =ᵐ[μ] h n) := by
    intro n
    refine ⟨same_fixed_linear_read_preserves_every_actual_ordered_weak_jet proj O k (c n) (hw n).1,
      (proj.coeFn_compLpL (c n [])).trans ?_⟩
    filter_upwards [(hw n).2] with z hz
    exact (congrArg proj hz).trans (hi _)
  refine ⟨(Metric.closedBall_subset_closedBall hr.le).trans hsub, a, ha,
    fun l hl => P.uniformContinuous.comp_cauchySeq (hca l hl), ?_⟩
  intro d hd l hl n
  exact retractUnique inc proj hi O Metric.isOpen_ball
    ((isCompact_closedBall x r).of_isClosed_subset isClosed_closure Metric.closure_ball_subset_closedBall)
    k (d n) (a n) (hd n).1 (ha n).1 (Lp.ext ((hd n).2.trans (ha n).2.symm)) l hl

end KnotHolonomy.ProofExecution20261113.OriginalAllTheStrongMatrixRowsReadTheSameOrderedWeakGermsInEverySmoothFiniteFrame
