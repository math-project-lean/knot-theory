import KnotHolonomy.ProofExecution20261113.OriginalAllTwelveOrderedPhysicalSlotsShareOneSupportedSmoothApproximationAndLocalBound
import KnotHolonomy.ProofExecution20261113.OriginalTheFourActualClassicalDerivativesRecoverOneMoreStrongOrderWithoutChangingSequences
import KnotHolonomy.ProofExecution20261113.OriginalLocalStrongPhysicalWordsAreAnAlgebraAtEveryOrderOnNormalizedGaugeWindows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSmoothApproximation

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
open OriginalLocalStrongPhysicalWordsAreAnAlgebraAtEveryOrderOnNormalizedGaugeWindows OriginalAllTwelveOrderedPhysicalSlotsShareOneSupportedSmoothApproximationAndLocalBound
open private testIdentity from KnotHolonomy.ProofExecution20261113.OriginalTheFourActualClassicalDerivativesRecoverOneMoreStrongOrderWithoutChangingSequences
open OriginalASDRegularSourcePRO002HigherFullAxisSmoothApproximation (axisOrdered)
set_option maxHeartbeats 920000000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSmoothColorSequenceRealizesTheActualClassicalFirstValuesAndEveryLocalWeakWord

theorem the_actual_classical_read_and_all_its_ordered_local_weak_words_share_one_smooth_approximation :
  ∀ (x : V) (k : ℕ) (f : V → C) (D : Set V),
    IsOpen D → x ∈ D → ContDiffOn ℝ 1 f D →
    StrongColorAt (k+1) x (fun _ => f) →
    ∃ R : ℝ, 0 < R ∧ Metric.closedBall x R ⊆ D ∧
      let K := Metric.closedBall x R
      let μ := (volume : Measure V).restrict K
      ∃ (A : ℕ → V → C) (u : List (Fin 4) → V → C),
        (∀ n, ContDiff ℝ ∞ (A n)) ∧
        u [] = f ∧ (∀ i, u [i] = axisOrdered [i] f) ∧
        ∀ l : List (Fin 4), l.length ≤ k+1 →
          MemLp (u l) 2 μ ∧ (∀ n, MemLp (axisOrdered l (A n)) 2 μ) ∧
          Tendsto (fun n => eLpNorm (fun z => axisOrdered l (A n) z - u l z) 2 μ)
            atTop (𝓝 0) := by
  intro x k f D hD hx hf hs
  obtain ⟨s, hs, hunit, _, _, _, a, ha, _⟩ := hs
  let U := Metric.ball x s
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (hD.mem_nhds hx) (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hs : x ∈ U)))
  let O := Metric.ball x r
  let ν := (volume : Measure V).restrict O
  have hOD : O ⊆ D := Metric.ball_subset_closedBall.trans (hsub.trans inter_subset_left)
  have hOU : O ⊆ U := Metric.ball_subset_closedBall.trans (hsub.trans inter_subset_right)
  have hbox : Metric.closedBall x r ⊆
      {z : V | ∀ j : Fin 4, z.ofLp j ∈ Ioo (-Real.pi) Real.pi} := by
    intro z hz j
    have hz1 : ‖z‖ < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using
        hunit (Metric.ball_subset_closedBall (hsub hz).2)
    have hcoord : |z.ofLp j| ≤ ‖z‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z j
    exact abs_lt.mp (hcoord.trans_lt (hz1.trans (by linarith [Real.pi_gt_three])))
  let w : Slots O := fun l => physicalRestriction U O hOU (a 0 l)
  have hw : OrderedWeakJets O (k+1) w :=
    same_actual_ordered_weak_jets_restrict_to_the_smaller_patch U O hOU (k+1) (a 0) (ha 0).1
  have hzero : (fun z => w [] z) =ᵐ[ν] f :=
    (same_physical_restriction_has_the_literal_read U O hOU (a 0 [])).trans
      (ae_mono (Measure.restrict_mono hOU le_rfl) (ha 0).2)
  have hmem (i : Fin 4) : MemLp (axisOrdered [i] f) 2 ν := by
    let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr
      ((measure_mono Metric.ball_subset_closedBall).trans_lt
        (isCompact_closedBall x r).measure_lt_top).ne
    have hc : ContinuousOn (axisOrdered [i] f) D :=
      (hf.continuousOn_fderiv_of_isOpen hD le_rfl).clm_apply
        (continuousOn_const (c := EuclideanSpace.single i (1 : ℝ)))
    obtain ⟨M, hM⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn
      (hc.mono (hsub.trans inter_subset_left))
    apply MemLp.of_bound ((hc.mono hOD).aestronglyMeasurable Metric.isOpen_ball.measurableSet) M
    filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet : MeasurableSet O)]
      with z hz using hM z (Metric.ball_subset_closedBall hz)
  let b : Slots O := fun l => match l with
    | [] => w []
    | i :: _ => (hmem i).toLp (axisOrdered [i] f)
  have hb (i : Fin 4) : (fun z => b [i] z) =ᵐ[ν] axisOrdered [i] f :=
    (hmem i).coeFn_toLp
  have hjet : OrderedWeakJets O 1 b := by
    intro l i hl φ hφ hc ht
    have he : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hl))
    subst l
    let e : V := EuclideanSpace.single i (1 : ℝ)
    calc
      _ = ∫ z in O, inner ℝ (fderiv ℝ f z e) (φ z) := by
        apply integral_congr_ae
        filter_upwards [hb i] with z hz
        exact congrArg (fun y => inner ℝ y (φ z)) hz
      _ = -(∫ z in O, inner ℝ (f z) (fderiv ℝ φ z e)) :=
        testIdentity D O hD hOD f φ e hf hφ hc ht
      _ = _ := by
        apply congrArg Neg.neg
        apply integral_congr_ae
        filter_upwards [hzero] with z hz
        exact congrArg (fun y => inner ℝ y (fderiv ℝ φ z e)) hz.symm
  have hfirst (i : Fin 4) : (fun z => w [i] z) =ᵐ[ν] axisOrdered [i] f := by
    have eq := same_original_zero_read_determines_every_available_physical_weak_word
      O Metric.isOpen_ball ((isCompact_closedBall x r).of_isClosed_subset
        isClosed_closure Metric.closure_ball_subset_closedBall) 1 w b
      (same_original_ordered_weak_jets_restrict_in_order O 1 (k+1) (Nat.succ_pos k) w hw)
      hjet rfl [i] le_rfl
    rw [eq]
    exact hb i
  have hhalf := half_lt_self hr
  refine ⟨r/2, half_pos hr, (Metric.closedBall_subset_closedBall hhalf.le).trans
    (hsub.trans inter_subset_left), ?_⟩
  intro K μ
  have hKO : K ⊆ O := Metric.closedBall_subset_ball hhalf
  have hμ : μ ≤ ν := Measure.restrict_mono hKO le_rfl
  obtain ⟨_, _, hap⟩ :=
    each_order_of_the_actual_twelve_color_weak_field_has_one_bounded_smooth_approximation_on_the_smaller_compact_set
      x r hr hbox K (isCompact_closedBall x (r/2)) hKO (k+1)
  obtain ⟨h, A, v, hA, hv⟩ := hap w hw
  let u : List (Fin 4) → V → C := fun l => match l with
    | [] => f
    | [i] => axisOrdered [i] f
    | _ => fun z => w l z
  have hu (l : List (Fin 4)) : (fun z => w l z) =ᵐ[ν] u l := by
    match l with
    | [] => exact hzero
    | [i] => exact hfirst i
    | _ :: _ :: _ => exact EventuallyEq.rfl
  refine ⟨A, u, fun n => (hA n).1, rfl, fun i => rfl, ?_⟩
  intro l hl
  obtain ⟨hh, he, ht, _⟩ := hv l hl
  let P := physicalRestriction O K hKO
  have hp : (fun z => P (h l) z) =ᵐ[μ] u l :=
    (same_physical_restriction_has_the_literal_read O K hKO (h l)).trans
      (hh.trans (ae_mono hμ (hu l)))
  have hq (n : ℕ) : (fun z => P (v n l) z) =ᵐ[μ] axisOrdered l (A n) :=
    (same_physical_restriction_has_the_literal_read O K hKO (v n l)).trans
      (ae_mono hμ (he n))
  refine ⟨(memLp_congr_ae hp).mp (Lp.memLp (P (h l))),
    fun n => (memLp_congr_ae (hq n)).mp (Lp.memLp (P (v n l))), ?_⟩
  have hlim : Tendsto (fun n => P (v n l)) atTop (𝓝 (P (h l))) :=
    (P.continuous.tendsto _).comp ht
  apply ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun n => P (v n l)) (P (h l))).mp hlim).congr'
  exact Eventually.of_forall fun n => eLpNorm_congr_ae ((hq n).sub hp)

end KnotHolonomy.ProofExecution20261113.OriginalOneSmoothColorSequenceRealizesTheActualClassicalFirstValuesAndEveryLocalWeakWord
