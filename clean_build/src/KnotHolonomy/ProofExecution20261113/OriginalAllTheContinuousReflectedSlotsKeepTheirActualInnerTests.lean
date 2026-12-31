import KnotHolonomy.ProofExecution20261113.OriginalEveryReflectedJetOnOneSmallerBallHasItsActualContinuousSlot

noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff ENNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
  (E4 Flat OrderedWeakJets)

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 900000

local notation "C" => EuclideanSpace ℝ (Fin 3 × Fin 4)
open KnotHolonomy.ProofExecution20261113.OriginalEveryReflectedJetOnOneSmallerBallHasItsActualContinuousSlot

namespace KnotHolonomy.ProofExecution20261113.OriginalAllTheContinuousReflectedSlotsKeepTheirActualInnerTests

/-- Read the ambient pairing of a continuous slot using its original
weak row. Equality of the functions is needed only on the inner ball. -/
private theorem ambient_pairing
    {O V : Set E4} (hVO : V ⊆ O)
    (g f v : E4 → C) (he : g =ᵐ[Flat V] f) (hs : tsupport v ⊆ V) :
    (∫ z, inner ℝ (g z) (v z)) =
      ∫ z, inner ℝ (f z) (v z) ∂(Flat O) := by
  have hfull (U : Set E4) (hU : V ⊆ U) (a : E4 → C) :
      (∫ z in U, inner ℝ (a z) (v z)) = ∫ z, inner ℝ (a z) (v z) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hout : z ∉ tsupport v := fun h => hz (hU (hs h))
    rw [image_eq_zero_of_notMem_tsupport hout, inner_zero_right]
  calc
    _ = ∫ z in V, inner ℝ (g z) (v z) :=
      (hfull V (Subset.refl V) g).symm
    _ = ∫ z in V, inner ℝ (f z) (v z) := by
      apply integral_congr_ae
      filter_upwards [he] with z hz
      rw [hz]
    _ = ∫ z, inner ℝ (f z) (v z) :=
      hfull V (Subset.refl V) f
    _ = ∫ z, inner ℝ (f z) (v z) ∂(Flat O) :=
      (hfull O hVO f).symm

private theorem keep_inner_tests
    {O V : Set E4} (hVO : V ⊆ O) (k : ℕ)
    (jets : List (Fin 4) → Lp C 2 (Flat O))
    (hj : OrderedWeakJets O (k + 3) jets)
    (G : List (Fin 4) → E4 → C)
    (he : ∀ w : List (Fin 4), w.length ≤ k →
      G w =ᵐ[Flat V] fun z => jets w z) :
    ∀ (w : List (Fin 4)) (i : Fin 4), w.length < k →
      ∀ v : E4 → C, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ V →
        (∫ z, inner ℝ (G (i :: w) z) (v z)) =
          -(∫ z, inner ℝ (G w z) (fderiv ℝ v z (EuclideanSpace.single i (1 : ℝ)))) := by
  intro w i hw v hv hc hs
  let e : E4 := EuclideanSpace.single i (1 : ℝ)
  let dv : E4 → C := fun z => fderiv ℝ v z e
  have hd : tsupport dv ⊆ tsupport v :=
    tsupport_fderiv_apply_subset ℝ e
  have hnext : (i :: w).length ≤ k := by
    rw [List.length_cons]
    exact hw
  have houter : w.length < k + 3 := by omega
  calc
    _ = ∫ z, inner ℝ (jets (i :: w) z) (v z) ∂(Flat O) :=
      ambient_pairing hVO (G (i :: w)) (jets (i :: w)) v (he (i :: w) hnext) hs
    _ = -(∫ z, inner ℝ (jets w z) (dv z) ∂(Flat O)) :=
      hj w i houter v hv hc (hs.trans hVO)
    _ = -(∫ z, inner ℝ (G w z) (dv z)) :=
      congrArg Neg.neg
        (ambient_pairing hVO (G w) (jets w) dv (he w hw.le) (hd.trans hs)).symm

theorem all_the_continuous_reflected_slots_keep_their_actual_inner_tests :
  ∀ t : ℝ, 0 < t → ∀ Y : E4 → C,
    let O := Metric.ball (0 : E4) (3 * t)
    let L := Metric.closedBall (0 : E4) t
    let μ := Flat O
    (∀ n : ℕ, ∃ jets : List (Fin 4) → Lp C 2 μ,
      OrderedWeakJets O (n + 1) jets ∧ ((fun z => jets [] z) =ᵐ[μ.restrict L] Y)) →
    ∃ s : ℝ, 0 < s ∧ s < t ∧
      let V := Metric.ball (0 : E4) s
      ∀ k : ℕ, ∃ G : List (Fin 4) → E4 → C,
        (G [] =ᵐ[Flat V] Y) ∧
        (∀ w : List (Fin 4), w.length ≤ k → Continuous (G w)) ∧
        ∀ (w : List (Fin 4)) (i : Fin 4), w.length < k →
          ∀ v : E4 → C, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ V →
            (∫ z, inner ℝ (G (i :: w) z) (v z)) =
              -(∫ z, inner ℝ (G w z) (fderiv ℝ v z (EuclideanSpace.single i (1 : ℝ)))) := by
  intro t ht Y O L μ h
  obtain ⟨s, hs, hst, hslots⟩ :=
    every_reflected_jet_on_one_smaller_ball_has_its_actual_continuous_slot t ht
  refine ⟨s, hs, hst, ?_⟩
  intro V k
  have hLO : L ⊆ O :=
    Metric.closedBall_subset_ball (by linarith : t < 3 * t)
  have hVL : V ⊆ L :=
    (Metric.ball_subset_ball hst.le).trans Metric.ball_subset_closedBall
  have hVO : V ⊆ O := hVL.trans hLO
  have hμ : Flat V ≤ μ.restrict L := by
    change Flat V ≤ ((volume : Measure E4).restrict O).restrict L
    rw [Measure.restrict_restrict_of_subset hLO]
    exact Measure.restrict_mono hVL le_rfl
  obtain ⟨jets, hj, hy⟩ := h (k + 2)
  have hweak : OrderedWeakJets O (k + 3) jets := hj
  obtain ⟨G, hg⟩ := hslots k jets hweak
  refine ⟨G, ?_, fun w hw => (hg w hw).1, ?_⟩
  · have he : (fun z => jets [] z) =ᵐ[Flat V] Y :=
      hy.filter_mono (ae_mono hμ)
    exact (hg [] (Nat.zero_le k)).2.trans he
  · exact keep_inner_tests hVO k jets hweak G (fun w hw => (hg w hw).2)

private theorem checkedExpected :
  ∀ t : ℝ, 0 < t → ∀ Y : E4 → C,
    let O := Metric.ball (0 : E4) (3 * t)
    let L := Metric.closedBall (0 : E4) t
    let μ := Flat O
    (∀ n : ℕ, ∃ jets : List (Fin 4) → Lp C 2 μ,
      OrderedWeakJets O (n + 1) jets ∧ ((fun z => jets [] z) =ᵐ[μ.restrict L] Y)) →
    ∃ s : ℝ, 0 < s ∧ s < t ∧
      let V := Metric.ball (0 : E4) s
      ∀ k : ℕ, ∃ G : List (Fin 4) → E4 → C,
        (G [] =ᵐ[Flat V] Y) ∧
        (∀ w : List (Fin 4), w.length ≤ k → Continuous (G w)) ∧
        ∀ (w : List (Fin 4)) (i : Fin 4), w.length < k →
          ∀ v : E4 → C, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ V →
            (∫ z, inner ℝ (G (i :: w) z) (v z)) =
              -(∫ z, inner ℝ (G w z) (fderiv ℝ v z (EuclideanSpace.single i (1 : ℝ)))) := all_the_continuous_reflected_slots_keep_their_actual_inner_tests

end KnotHolonomy.ProofExecution20261113.OriginalAllTheContinuousReflectedSlotsKeepTheirActualInnerTests
