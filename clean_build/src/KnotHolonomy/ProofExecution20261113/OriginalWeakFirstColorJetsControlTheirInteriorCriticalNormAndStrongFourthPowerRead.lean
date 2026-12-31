import KnotHolonomy.ProofExecution20261113.OriginalAllTwelveOrderedPhysicalSlotsShareOneSupportedSmoothApproximationAndLocalBound
import KnotHolonomy.ProofExecution20261113.OriginalCompactFourDimensionalJetsControlTheirActualProducts

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace BigOperators
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
  (OrderedWeakJets same_fixed_linear_read_preserves_every_actual_ordered_weak_jet)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
open OriginalASDCompactLocalWeakJetsHaveOneSmoothPhysicalCore
  (the_same_cutoff_local_weak_jets_have_one_compact_smooth_physical_core)
set_option maxHeartbeats 132000000
set_option maxRecDepth 50000
set_option synthInstance.maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalAllTwelveOrderedPhysicalSlotsShareOneSupportedSmoothApproximationAndLocalBound
open OriginalCompactFourDimensionalJetsControlTheirActualProducts
  (the_actual_compact_four_dimensional_jets_control_their_l4_and_uniform_values)
set_option maxHeartbeats 187000000

namespace KnotHolonomy.ProofExecution20261113.OriginalWeakFirstColorJetsControlTheirInteriorCriticalNormAndStrongFourthPowerRead

/-- Each derivative is zero outside the ball. Thus a slot norm computed
on the ball also computes the full derivative norm used in Sobolev. -/
private theorem derivative_norm_on_ball
    (O : Set V)
    (f : V → C) (hs : ContDiff ℝ ∞ f) (ht : tsupport f ⊆ O)
    (i : Fin 4)
    (w : Lp C 2 ((volume : Measure V).restrict O))
    (hw : (fun x => w x) =ᵐ[(volume : Measure V).restrict O]
      fun x => fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))) :
    (eLpNorm (fun x => fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)))
      2 volume).toReal = ‖w‖ := by
  let d := EuclideanSpace.single i (1 : ℝ)
  let g : V → C := fun x => fderiv ℝ f x d
  have hg : ContDiff ℝ ∞ g :=
    (hs.fderiv_right (by simp)).clm_apply contDiff_const
  have hgm : AEStronglyMeasurable g volume :=
    hg.continuous.aestronglyMeasurable
  have hgt : tsupport g ⊆ tsupport f :=
    tsupport_fderiv_apply_subset ℝ d
  have hgo : Function.support g ⊆ O := by
    intro x hx
    exact ht (hgt (subset_closure hx))
  have heq : eLpNorm g 2 ((volume : Measure V).restrict O) =
      eLpNorm g 2 volume :=
    eLpNorm_restrict_eq_of_support_subset hgm hgo
  have hwg : eLpNorm w 2 ((volume : Measure V).restrict O) =
      eLpNorm g 2 ((volume : Measure V).restrict O) :=
    eLpNorm_congr_ae hw
  change (eLpNorm g 2 volume).toReal = ‖w‖
  rw [← heq, ← hwg, Lp.norm_def]

/-- Work with extended norms before taking a limit. In particular the
limit is proved finite before it is converted to a real number. -/
private theorem fourth_bound_from_second_limit
    (μ : Measure V)
    (w : ℕ → Lp C 2 μ) (h : Lp C 2 μ)
    (hw : Tendsto w atTop (𝓝 h))
    (b : ℕ → ℝ) (B : ℝ)
    (hb : Tendsto b atTop (𝓝 B))
    (hbound : ∀ n, eLpNorm (w n) 4 μ ≤ ENNReal.ofReal (b n)) :
    eLpNorm h 4 μ ≤ ENNReal.ofReal B := by
  obtain ⟨σ, hσ, hpoint⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hw).exists_seq_tendsto_ae
  let g : ℕ → V → C := fun n x => w (σ n) x
  have hgm : ∀ n, AEStronglyMeasurable (g n) μ :=
    fun n => Lp.aestronglyMeasurable (w (σ n))
  have hpt : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (h x)) :=
    hpoint
  have hsub : Tendsto (fun n => b (σ n)) atTop (𝓝 B) :=
    hb.comp hσ.tendsto_atTop
  have hext : Tendsto (fun n => ENNReal.ofReal (b (σ n))) atTop
      (𝓝 (ENNReal.ofReal B)) :=
    ENNReal.tendsto_ofReal hsub
  calc
    eLpNorm h 4 μ ≤ atTop.liminf (fun n => eLpNorm (g n) 4 μ) :=
      Lp.eLpNorm_lim_le_liminf_eLpNorm hgm h (Lp.aestronglyMeasurable h) hpt
    _ ≤ atTop.liminf (fun n => ENNReal.ofReal (b (σ n))) :=
      liminf_le_liminf (Eventually.of_forall (fun n => hbound (σ n)))
    _ = ENNReal.ofReal B := hext.liminf_eq

/-- Restrict the bounded representative and identify it with the given
field on the compact set. No representative of the original field
outside the ball enters the fourth-power norm. -/
private theorem fourth_representative_on_subset [Fact (1 ≤ (4 : ℝ≥0∞))]
    (μ ν : Measure V) (hle : ν ≤ μ)
    (h u : Lp C 2 μ)
    (heq : (fun x => h x) =ᵐ[ν] fun x => u x)
    (B : ℝ) (hB : 0 ≤ B)
    (hbound : eLpNorm h 4 μ ≤ ENNReal.ofReal B) :
    ∃ z : Lp C 4 ν,
      ((fun x => z x) =ᵐ[ν] fun x => u x) ∧ ‖z‖ ≤ B := by
  have hsmall : eLpNorm h 4 ν ≤ ENNReal.ofReal B :=
    (eLpNorm_mono_measure h hle).trans hbound
  have hfin : eLpNorm h 4 ν < (⊤ : ℝ≥0∞) :=
    lt_of_le_of_lt hsmall ENNReal.ofReal_lt_top
  have hmem : MemLp (fun x => h x) 4 ν := hfin
  let z := hmem.toLp (fun x => h x)
  have hz : (fun x => z x) =ᵐ[ν] fun x => h x := hmem.coeFn_toLp
  refine ⟨z, hz.trans heq, ?_⟩
  have hzbound : eLpNorm z 4 ν ≤ ENNReal.ofReal B :=
    (eLpNorm_congr_ae hz).le.trans hsmall
  calc
    ‖z‖ = (eLpNorm z 4 ν).toReal := Lp.norm_def z
    _ ≤ (ENNReal.ofReal B).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hzbound
    _ = B := ENNReal.toReal_ofReal hB

/-- Apply the compact smooth estimate at a single approximation index.
The left hand side is taken on the ball while the smooth result uses
the full space. Monotonicity is sufficient for this direction. -/
private theorem bound_one_approximation
    (O : Set V) (hunit : O ⊆ Metric.ball (0 : V) 1)
    (A : ℝ)
    (hest : ∀ f : V → C, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ Metric.ball (0 : V) 1 →
      (eLpNorm f 4 volume).toReal ≤ A *
        ∑ i : Fin 4, (eLpNorm (fun x =>
          fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))) 2 volume).toReal)
    (f : V → C) (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (ht : tsupport f ⊆ O)
    (v : Slots O)
    (hv : (fun x => v [] x) =ᵐ[(volume : Measure V).restrict O] f)
    (hd : ∀ i : Fin 4,
      (fun x => v [i] x) =ᵐ[(volume : Measure V).restrict O] fun x =>
        fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))) :
    eLpNorm (v []) 4 ((volume : Measure V).restrict O) ≤
      ENNReal.ofReal (A * ∑ i : Fin 4, ‖v [i]‖) := by
  let μ := (volume : Measure V).restrict O
  have hmem : MemLp f 4 volume :=
    hs.continuous.memLp_of_hasCompactSupport hc
  have hsum :
      (∑ i : Fin 4, (eLpNorm (fun x =>
        fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))) 2 volume).toReal) =
        ∑ i : Fin 4, ‖v [i]‖ := by
    refine Finset.sum_congr rfl ?_
    intro i _
    exact derivative_norm_on_ball O f hs ht i (v [i]) (hd i)
  have hfull := hest f hs hc (ht.trans hunit)
  rw [hsum] at hfull
  calc
    eLpNorm (v []) 4 μ = eLpNorm f 4 μ := eLpNorm_congr_ae hv
    _ ≤ eLpNorm f 4 volume :=
      eLpNorm_mono_measure f Measure.restrict_le_self
    _ = ENNReal.ofReal (eLpNorm f 4 volume).toReal :=
      (ENNReal.ofReal_toReal hmem.eLpNorm_lt_top.ne).symm
    _ ≤ ENNReal.ofReal (A * ∑ i : Fin 4, ‖v [i]‖) :=
      ENNReal.ofReal_le_ofReal hfull

/-- Apply the same estimate to the difference of two weak jets. The
L4 difference is determined by its values on the smaller set, even
when each of the three representatives was chosen separately. -/
private theorem critical_cauchy_from_difference [Fact (1 ≤ (4 : ℝ≥0∞))]
    (O : Set V) (hO : IsCompact (closure O))
    (ν : Measure V) (hle : ν ≤ (volume : Measure V).restrict O)
    (D : ℝ)
    (hest : ∀ u : Slots O, OrderedWeakJets O 1 u →
      ∃ z : Lp C 4 ν,
        ((fun x => z x) =ᵐ[ν] fun x => u [] x) ∧
        ‖z‖ ≤ D * ∑ j : Fin (1+1), ∑ a : Fin j.val → Fin 4, ‖u (List.ofFn a)‖)
    (u : ℕ → Slots O) (hu : ∀ n, OrderedWeakJets O 1 (u n))
    (hc : ∀ l : List (Fin 4), l.length ≤ 1 → CauchySeq (fun n => u n l)) :
    ∃ z : ℕ → Lp C 4 ν, CauchySeq z ∧
      ∀ n, (fun x => z n x) =ᵐ[ν] fun x => u n [] x := by
  choose z hz _hnorm using fun n => hest (u n) (hu n)
  let diff : ℕ × ℕ → Slots O :=
    fun p l => u p.1 l - u p.2 l
  let total : ℕ × ℕ → ℝ :=
    fun p => ∑ j : Fin (1+1), ∑ a : Fin j.val → Fin 4, ‖diff p (List.ofFn a)‖
  have hweak (p : ℕ × ℕ) : OrderedWeakJets O 1 (diff p) :=
    same_original_physical_weak_jets_subtract_at_the_current_order
      O hO 1 (u p.1) (u p.2) (hu p.1) (hu p.2)
  have hdist (p : ℕ × ℕ) : dist (z p.1) (z p.2) ≤ D * total p := by
    obtain ⟨w, hw, hwbound⟩ := hest (diff p) (hweak p)
    have heq : z p.1 - z p.2 = w := by
      apply Lp.ext
      have hslot := ae_mono hle (Lp.coeFn_sub (u p.1 []) (u p.2 []))
      filter_upwards [Lp.coeFn_sub (z p.1) (z p.2), hz p.1, hz p.2,
        hslot, hw] with x h1 h2 h3 h4 h5
      change (z p.1 - z p.2) x = z p.1 x - z p.2 x at h1
      change z p.1 x = u p.1 [] x at h2
      change z p.2 x = u p.2 [] x at h3
      change (u p.1 [] - u p.2 []) x = u p.1 [] x - u p.2 [] x at h4
      change w x = (u p.1 [] - u p.2 []) x at h5
      exact h1.trans ((congrArg₂ (· - ·) h2 h3).trans (h5.trans h4).symm)
    rw [dist_eq_norm, heq]
    exact hwbound
  have hword (l : List (Fin 4)) (hl : l.length ≤ 1) :
      Tendsto (fun p : ℕ × ℕ => ‖diff p l‖) atTop (𝓝 0) := by
    have h := cauchySeq_iff_tendsto_dist_atTop_0.mp (hc l hl)
    simp only [dist_eq_norm] at h
    exact h
  have hrow (j : Fin (1+1)) :
      Tendsto (fun p : ℕ × ℕ =>
        ∑ a : Fin j.val → Fin 4, ‖diff p (List.ofFn a)‖) atTop (𝓝 0) := by
    have ha (a : Fin j.val → Fin 4) :
        Tendsto (fun p : ℕ × ℕ => ‖diff p (List.ofFn a)‖) atTop (𝓝 0) := by
      apply hword
      rw [List.length_ofFn]
      exact Nat.le_of_lt_succ j.isLt
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun a _ => ha a)
  have htotal : Tendsto total atTop (𝓝 0) := by
    simpa only [total, Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun j _ => hrow j)
  have hupper : Tendsto (fun p => D * total p) atTop (𝓝 0) := by
    simpa only [mul_zero] using htotal.const_mul D
  refine ⟨z, ?_, hz⟩
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hupper (fun _ => dist_nonneg) hdist

theorem the_actual_twelve_color_first_jets_control_the_same_critical_read_and_its_strong_convergence :
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (x₀ : V) (R : ℝ), 0 < R →
    Metric.closedBall x₀ R ⊆ {x : V | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi} →
    Metric.closedBall x₀ R ⊆ Metric.ball (0 : V) 1 →
    let O := Metric.ball x₀ R
    let muO := (volume : Measure V).restrict O
    ∀ K : Set V, IsCompact K → K ⊆ O →
    let muK := (volume : Measure V).restrict K
    (∃ D : ℝ, 0 < D ∧ ∀ u : Slots O, OrderedWeakJets O 1 u →
      ∃ z : Lp C 4 muK,
        ((fun x => z x) =ᵐ[muK] fun x => u [] x) ∧
        ‖z‖ ≤ D * ∑ j : Fin (1+1), ∑ a : Fin j.val → Fin 4, ‖u (List.ofFn a)‖) ∧
    ∀ u : ℕ → Slots O, (∀ n, OrderedWeakJets O 1 (u n)) →
      (∀ l : List (Fin 4), l.length ≤ 1 → CauchySeq (fun n => u n l)) →
      ∃ z : ℕ → Lp C 4 muK, CauchySeq z ∧
        ∀ n, (fun x => z n x) =ᵐ[muK] fun x => u n [] x := by
  intro x₀ R hR hbox hunit O muO K hK hKO muK
  let _ : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hle : muK ≤ muO :=
    Measure.restrict_mono hKO le_rfl
  have hOunit : O ⊆ Metric.ball (0 : V) 1 :=
    Metric.ball_subset_closedBall.trans hunit
  have hO : IsCompact (closure O) :=
    (isCompact_closedBall x₀ R).of_isClosed_subset isClosed_closure
      (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
  obtain ⟨A, hA, hSob⟩ :=
    the_actual_compact_four_dimensional_jets_control_their_l4_and_uniform_values C
  obtain ⟨D, hD, hcore⟩ :=
    each_order_of_the_actual_twelve_color_weak_field_has_one_bounded_smooth_approximation_on_the_smaller_compact_set
      x₀ R hR hbox K hK hKO 1
  let M := A * (4 * D)
  have hM : 0 < M :=
    mul_pos hA (mul_pos (by norm_num) hD)
  have hest : ∀ u : Slots O, OrderedWeakJets O 1 u →
      ∃ z : Lp C 4 muK,
        ((fun x => z x) =ᵐ[muK] fun x => u [] x) ∧
        ‖z‖ ≤ M * ∑ j : Fin (1+1), ∑ a : Fin j.val → Fin 4, ‖u (List.ofFn a)‖ := by
    intro u hu
    let S := ∑ j : Fin (1+1), ∑ a : Fin j.val → Fin 4, ‖u (List.ofFn a)‖
    obtain ⟨h, f, v, htest, hjet⟩ := hcore u hu
    obtain ⟨heq, hval, hlim, _⟩ := hjet [] (by decide)
    have hfirst (i : Fin 4) :
        (∀ n, (fun x => v n [i] x) =ᵐ[muO] fun x =>
          fderiv ℝ (f n) x (EuclideanSpace.single i (1 : ℝ))) ∧
        Tendsto (fun n => v n [i]) atTop (𝓝 (h [i])) ∧
        ‖h [i]‖ ≤ D * S :=
      (hjet [i] (by simp)).2
    let b : ℕ → ℝ := fun n => A * ∑ i : Fin 4, ‖v n [i]‖
    let B := A * ∑ i : Fin 4, ‖h [i]‖
    have hb : Tendsto b atTop (𝓝 B) := by
      have hrow (i : Fin 4) :
          Tendsto (fun n => ‖v n [i]‖) atTop (𝓝 ‖h [i]‖) :=
        (hfirst i).2.1.norm
      have hsum := tendsto_finsetSum Finset.univ (fun i _ => hrow i)
      exact hsum.const_mul A
    have hbound (n : ℕ) : eLpNorm (v n []) 4 muO ≤ ENNReal.ofReal (b n) := by
      obtain ⟨hs, hc, ht⟩ := htest n
      exact bound_one_approximation O hOunit A
        (fun g hgs hgc hgt => (hSob g hgs hgc hgt).1)
        (f n) hs hc ht (v n) (hval n) (fun i => (hfirst i).1 n)
    have hfour : eLpNorm (h []) 4 muO ≤ ENNReal.ofReal B :=
      fourth_bound_from_second_limit muO (fun n => v n []) (h [])
        hlim b B hb hbound
    have hB : 0 ≤ B :=
      mul_nonneg hA.le (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    obtain ⟨z, hz, hzn⟩ :=
      fourth_representative_on_subset muO muK hle (h []) (u []) heq B hB hfour
    have htotal : (∑ i : Fin 4, ‖h [i]‖) ≤ 4 * (D * S) := by
      calc
        _ ≤ ∑ _i : Fin 4, D * S :=
          Finset.sum_le_sum fun i _ => (hfirst i).2.2
        _ = 4 * (D * S) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num
    refine ⟨z, hz, hzn.trans ?_⟩
    calc
      B ≤ A * (4 * (D * S)) :=
        mul_le_mul_of_nonneg_left htotal hA.le
      _ = M * S := by
        unfold M
        ring
  exact ⟨⟨M, hM, hest⟩, critical_cauchy_from_difference O hO muK hle M hest⟩

end KnotHolonomy.ProofExecution20261113.OriginalWeakFirstColorJetsControlTheirInteriorCriticalNormAndStrongFourthPowerRead
