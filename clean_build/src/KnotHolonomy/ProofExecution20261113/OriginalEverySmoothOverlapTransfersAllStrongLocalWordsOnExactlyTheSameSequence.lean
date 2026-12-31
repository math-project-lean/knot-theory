import KnotHolonomy.ProofExecution20261113.OriginalACompactSmoothOverlapTransfersTheActualFirstTestOfEveryOrderedColorSlotAtOnce
import KnotHolonomy.ProofExecution20261113.OriginalLocalStrongPhysicalWordsAreAnAlgebraAtEveryOrderOnNormalizedGaugeWindows
import KnotHolonomy.ProofExecution20261113.OriginalStrongOrderedWeakColorJetsAssembledFromTheActualThreeFirstDerivativeRows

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
open OriginalACompactSmoothOverlapTransfersTheActualFirstTestOfEveryOrderedColorSlotAtOnce OriginalLocalStrongPhysicalWordsAreAnAlgebraAtEveryOrderOnNormalizedGaugeWindows OriginalStrongOrderedWeakColorJetsAssembledFromTheActualThreeFirstDerivativeRows
set_option maxHeartbeats 875000000
set_option maxRecDepth 153000

namespace KnotHolonomy.ProofExecution20261113.OriginalEverySmoothOverlapTransfersAllStrongLocalWordsOnExactlyTheSameSequence

private theorem sumCauchy {E : Type} [NormedAddCommGroup E] [CompleteSpace E]
    (a : Fin 4 → ℕ → E) (h : ∀ i, CauchySeq (a i)) :
    CauchySeq (fun n => ∑ i, a i n) := by
  choose b hb using fun i => cauchySeq_tendsto_of_complete (h i)
  have ht : Tendsto (fun n => ∑ i, a i n) atTop (𝓝 (∑ i, b i)) :=
    tendsto_finsetSum _ fun i _ => hb i
  exact ht.cauchySeq

private theorem pullWords (F : OpenPartialHomeomorph V V)
    (hF : ContDiffOn ℝ ∞ F F.source) (hi : ContDiffOn ℝ ∞ F.symm F.target)
    (O : Set V) (ho : IsOpen O) (hb : O ⊆ Metric.ball (0 : V) 1)
    (hs : closure O ⊆ F.source)
    (y : V) (R : ℝ) (hR : 0 < R) (hy : Metric.closedBall y R ⊆ Metric.ball (0 : V) 1)
    (hw : F '' closure O ⊆ Metric.ball y R)
    (k : ℕ) (u : ℕ → Slots (Metric.ball y R))
    (hu : ∀ n, OrderedWeakJets (Metric.ball y R) k (u n))
    (hc : ∀ l : List (Fin 4), l.length ≤ k → CauchySeq (fun n => u n l)) :
    ∀ (d : ℕ) (l : List (Fin 4)), d + l.length ≤ k →
      ∀ (a : V → ℝ), ContDiffOn ℝ ∞ a F.source →
        ∃ v : ℕ → Slots O,
          (∀ n, OrderedWeakJets O d (v n) ∧
            ((fun z => v n [] z) =ᵐ[(volume : Measure V).restrict O]
              fun z => a z • u n l (F z))) ∧
          ∀ m : List (Fin 4), m.length ≤ d → CauchySeq (fun n => v n m) := by
  obtain ⟨_, weight, test⟩ :=
    all_available_color_slots_pull_to_the_same_interior_overlap_with_every_smooth_weight_and_first_test
      F O hF hi ho hb hs y R hR hy hw
  let ν := (volume : Measure V).restrict O
  have hk : IsCompact (closure O) := (Metric.isBounded_ball.subset hb).isCompact_closure
  intro d
  induction d with
  | zero =>
    intro l hl a ha
    obtain ⟨p, hp, he⟩ := weight a ha _ (hc l (by omega))
    refine ⟨fun n _ => p n, fun n => ⟨?_, he n⟩, fun _ _ => hp⟩
    intro m i hm
    exact False.elim (Nat.not_lt_zero _ hm)
  | succ d ih =>
    intro l hl a ha
    have hlt : l.length < k := by omega
    obtain ⟨p, hp, he⟩ := weight a ha _ (hc l hlt.le)
    let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
    let b := fun (i : Fin 4) z => fderiv ℝ a z (e i)
    let q := fun (i j : Fin 4) z =>
      a z * (fderiv ℝ (fun w => F w) z (e i)).ofLp j
    have hb' (i : Fin 4) : ContDiffOn ℝ ∞ (b i) F.source :=
      (ha.fderiv_of_isOpen F.open_source (m := ∞) (by simp)).clm_apply contDiffOn_const
    have hq (i j : Fin 4) : ContDiffOn ℝ ∞ (q i j) F.source := by
      have hv : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (fun w => F w) z (e i)) F.source :=
        (hF.fderiv_of_isOpen F.open_source (m := ∞) (by simp)).clm_apply contDiffOn_const
      let πj : V →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) j
      have hj : ContDiffOn ℝ ∞ (fun z => πj (fderiv ℝ (fun w => F w) z (e i))) F.source :=
        πj.contDiff.comp_contDiffOn hv
      exact ha.mul hj
    have hm (j : Fin 4) : d + (j::l).length ≤ k := by
      rw [List.length_cons]
      omega
    choose r hr cr using fun i => ih l (by omega) (b i) (hb' i)
    choose s ht ct using fun i j => ih (j::l) (hm j) (q i j) (hq i j)
    let t : Fin 4 → ℕ → Slots O := fun i n w => ∑ j, s i j n w
    let z : Fin 4 → Fin 3 → ℕ → Slots O :=
      fun i m => if m = 0 then r i else if m = 1 then t i else fun _ _ => 0
    have hz (i : Fin 4) (m : Fin 3) (n : ℕ) : OrderedWeakJets O d (z i m n) := by
      unfold z
      split
      · exact (hr i n).1
      split
      · exact same_finite_sum_of_original_twelve_coordinate_weak_jets O hk d
          (fun j => s i j n) (fun j => (ht i j n).1)
      · simpa only [sub_self] using
          same_original_physical_weak_jets_subtract_at_the_current_order O hk d
            (r i n) (r i n) (hr i n).1 (hr i n).1
    have cz (i : Fin 4) (m : Fin 3) (w : List (Fin 4)) (hw' : w.length ≤ d) :
        CauchySeq (fun n => z i m n w) := by
      by_cases h0 : m = 0
      · simp only [z, ite_eq_left h0]
        exact cr i w hw'
      by_cases h1 : m = 1
      · simp only [z, ite_eq_right h0, ite_eq_left h1]
        exact sumCauchy (fun j n => s i j n w) (fun j => ct i j w hw')
      · simp only [z, ite_eq_right h0, ite_eq_right h1]
        exact cauchySeq_const _
    have row (i : Fin 4) (n : ℕ) :
        (fun x => z i 0 n [] x + z i 1 n [] x + z i 2 n [] x) =ᵐ[ν]
          fun x => b i x • u n l (F x) + ∑ j : Fin 4, q i j x • u n (j::l) (F x) := by
      change (fun x => r i n [] x + (∑ j, s i j n []) x + (0 : Lp C 2 ν) x) =ᵐ[ν] _
      filter_upwards [(hr i n).2, Lp.coeFn_fun_finsetSum Finset.univ (fun j => s i j n []),
        ae_all_iff.mpr (fun j => (ht i j n).2), Lp.coeFn_zero C 2 ν] with x hx ht' hj h0
      simp only [hx, ht', hj, h0, Pi.zero_apply, add_zero]
    have ibp (i : Fin 4) (n : ℕ) (φ : V → C)
        (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ O) :
        (∫ x, inner ℝ (z i 0 n [] x + z i 1 n [] x + z i 2 n [] x) (φ x) ∂ν) =
          -(∫ x, inner ℝ (p n x) (fderiv ℝ φ x (e i)) ∂ν) := by
      refine Eq.trans ?_ ((test k (u n) (hu n) l hlt i a ha φ hφ hφc hφs).trans ?_)
      · apply integral_congr_ae
        filter_upwards [row i n] with x hx using congrArg (fun y => inner ℝ y (φ x)) hx
      · apply congrArg Neg.neg
        apply integral_congr_ae
        filter_upwards [he n] with x hx using
          congrArg (fun y => inner ℝ y (fderiv ℝ φ x (e i))) hx.symm
    obtain ⟨v, hv, cv⟩ :=
      all_actual_three_term_first_derivatives_assemble_one_more_strong_ordered_weak_color_jet
        O d p z hp hz cz ibp
    refine ⟨v, fun n => ⟨(hv n).1, ?_⟩, cv⟩
    rw [(hv n).2]
    exact he n


theorem a_smooth_physical_change_of_chart_pulls_back_every_ordered_strong_color_germ_without_extraction :
  ∀ (F : OpenPartialHomeomorph V V),
    ContDiffOn ℝ ∞ F F.source → ContDiffOn ℝ ∞ F.symm F.target →
    ∀ (x : V), x ∈ Metric.ball (0 : V) 1 → x ∈ F.source →
    ∀ (k : ℕ) (f : ℕ → V → C),
      StrongColorAt k (F x) f → StrongColorAt k x (fun n z => f n (F z)) := by
  intro F hF hi x hx hxs k f hf
  obtain ⟨R,hR,hy,hc,⟨B,hB,hb⟩,ht,u,hu,cu⟩ := hf
  let W := Metric.ball (F x) R
  have hw : F ⁻¹' W ∈ 𝓝 x :=
    (F.continuousAt hxs).preimage_mem_nhds (Metric.ball_mem_nhds _ hR)
  have hn : Metric.ball (0 : V) 1 ∩ (F.source ∩ (F ⁻¹' W)) ∈ 𝓝 x :=
    inter_mem (Metric.isOpen_ball.mem_nhds hx) (inter_mem (F.open_source.mem_nhds hxs) hw)
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
  let O := Metric.ball x r
  have hs : closure O ⊆ F.source :=
    fun z hz => (hsub (Metric.closure_ball_subset_closedBall hz)).2.1
  have hW : F '' closure O ⊆ W := by
    rintro _ ⟨z,hz,rfl⟩
    exact (hsub (Metric.closure_ball_subset_closedBall hz)).2.2
  have hO : Metric.closedBall x r ⊆ Metric.ball (0 : V) 1 := fun z hz => (hsub hz).1
  have ho : O ⊆ Metric.ball (0 : V) 1 := Metric.ball_subset_closedBall.trans hO
  have hm : MapsTo F O W := fun z hz => hW ⟨z, subset_closure hz, rfl⟩
  have hcont : ContinuousOn F O := F.continuousOn.mono (subset_closure.trans hs)
  obtain ⟨v,hv,cv⟩ := pullWords F hF hi O Metric.isOpen_ball ho hs (F x) R hR hy hW
    k u (fun n => (hu n).1) cu k [] (by simp) (fun _ => 1) contDiffOn_const
  obtain ⟨hnul,_,_⟩ :=
    all_available_color_slots_pull_to_the_same_interior_overlap_with_every_smooth_weight_and_first_test
      F O hF hi Metric.isOpen_ball ho hs (F x) R hR hy hW
  refine ⟨r,hr,hO,fun n => (hc n).comp hcont hm,
    ⟨B,hB,fun n z hz => hb n _ (hm hz)⟩, fun z hz => ht _ (hm hz), v, ?_, cv⟩
  intro n
  refine ⟨(hv n).1, (hv n).2.trans ?_⟩
  filter_upwards [hnul (fun y => u n [] y = f n y) (hu n).2] with z hz
  exact (one_smul ℝ (u n [] (F z))).trans hz

end KnotHolonomy.ProofExecution20261113.OriginalEverySmoothOverlapTransfersAllStrongLocalWordsOnExactlyTheSameSequence
