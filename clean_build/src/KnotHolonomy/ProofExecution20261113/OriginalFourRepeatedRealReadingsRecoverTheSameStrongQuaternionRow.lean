import KnotHolonomy.ProofExecution20261113.OriginalCauchyThirdJetsHaveOneUniformlyCauchyPhysicalReading
import KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts

noncomputable section
open Set Filter Function MeasureTheory
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace BigOperators Classical
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 6800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (E4 Flat OrderedWeakJets)
open OriginalUnitBallSmoothFieldsHaveTheirActualMorreyControl (Ball)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (C Slots)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open OriginalCauchyThirdJetsHaveOneUniformlyCauchyPhysicalReading

namespace KnotHolonomy.ProofExecution20261113.OriginalFourRepeatedRealReadingsRecoverTheSameStrongQuaternionRow

/-- Only one of the three repeated copies is used for reconstruction. -/
private def component {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (q : F) : C →L[ℝ] F :=
  (EuclideanSpace.proj (0, i) : C →L[ℝ] ℝ).smulRight q

private theorem recover {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (i : Fin 4) (b : OrthonormalBasis (Fin 4) ℝ F)
    (v : Fin 4 → C) (q : F)
    (h : ∀ l, (v l).ofLp (0, i) = ⟪b l, q⟫_ℝ) :
    (∑ l, component i (b l) (v l)) = q := by
  refine Eq.trans ?_ (b.sum_repr q)
  apply Finset.sum_congr rfl
  intro l _
  change (v l).ofLp (0, i) • b l = b.repr q l • b l
  rw [h l, b.repr_apply_apply]

theorem four_repeated_real_readings_recover_the_same_strong_quaternion_row :
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [CompleteSpace F] [FiniteDimensional ℝ F] (x : E4) (R : ℝ), 0 < R → Metric.closedBall x R ⊆ Ball →
      let P := Metric.ball x R
      ∀ (b : OrthonormalBasis (Fin 4) ℝ F)
        (T : Fin 4 → ℕ → E4 → F),
        (∀ l, ∃ v' : ℕ → Slots P,
          (∀ n, OrderedWeakJets P 3 (v' n) ∧
            (∀ᵐ z ∂Flat P, ∀ p : Fin 3 × Fin 4,
              (v' n [] z).ofLp p = ⟪b l, T p.2 n z⟫_ℝ)) ∧
          ∀ u : List (Fin 4), u.length ≤ 3 → CauchySeq (fun n => v' n u)) →
        let U := Metric.ball x (R / 2)
        ∃ A : Fin 4 → ℕ → E4 → F,
          (∀ i n, Continuous (A i n) ∧ A i n =ᵐ[Flat U] T i n) ∧
          ∀ i, StrongReadAt 3 x (A i) := by
  intro F _ _ _ _ x R hr hball P b T ht U
  have hx : x ∈ Ball := hball (Metric.mem_closedBall_self hr.le)
  have hu : U ⊆ P := Metric.ball_subset_ball (half_lt_self hr).le
  have each (l : Fin 4) :
      ∃ G : ℕ → E4 → C,
        (∀ n, Continuous (G n) ∧
          (∀ᵐ z ∂Flat U, ∀ p : Fin 3 × Fin 4,
            (G n z).ofLp p = ⟪b l, T p.2 n z⟫_ℝ)) ∧ StrongReadAt 3 x G := by
    obtain ⟨v, hv, hc⟩ := ht l
    obtain ⟨G, hg, _, _, hs⟩ :=
      cauchy_third_jets_have_one_uniformly_cauchy_physical_reading
        C x R hr hball v (fun n => ⇑(v n []))
        (fun n => ⟨(hv n).1, EventuallyEq.rfl⟩) hc
    refine ⟨G, ?_, hs⟩
    intro n
    refine ⟨(hg n).1, ?_⟩
    filter_upwards [(hg n).2, ae_restrict_of_ae_restrict_of_subset hu (hv n).2]
      with z hz he
    have heq : G n z = v n [] z := hz
    rw [heq]
    exact he
  choose G hg hs using each
  let A (i : Fin 4) (n : ℕ) (z : E4) := ∑ l, component i (b l) (G l n z)
  refine ⟨A, ?_, ?_⟩
  · intro i n
    constructor
    · exact continuous_finsetSum Finset.univ fun l _ =>
        (component i (b l)).continuous.comp (hg l n).1
    · have hall : ∀ᵐ z ∂Flat U, ∀ l : Fin 4, ∀ p : Fin 3 × Fin 4,
          (G l n z).ofLp p = ⟪b l, T p.2 n z⟫_ℝ :=
        ae_all_iff.mpr fun l => (hg l n).2
      filter_upwards [hall] with z hz
      exact recover i b (fun l => G l n z) (T i n z) (fun l => hz l (0, i))
  · intro i
    obtain ⟨_, _, hlinear, hsum, _⟩ :=
      local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
        3 x hx
    exact hsum (fun l n z => component i (b l) (G l n z))
      (fun l => hlinear (component i (b l)) (G l) (hs l))

private theorem checkedExpected :
  ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [CompleteSpace F] [FiniteDimensional ℝ F] (x : E4) (R : ℝ), 0 < R → Metric.closedBall x R ⊆ Ball →
      let P := Metric.ball x R
      ∀ (b : OrthonormalBasis (Fin 4) ℝ F)
        (T : Fin 4 → ℕ → E4 → F),
        (∀ l, ∃ v' : ℕ → Slots P,
          (∀ n, OrderedWeakJets P 3 (v' n) ∧
            (∀ᵐ z ∂Flat P, ∀ p : Fin 3 × Fin 4,
              (v' n [] z).ofLp p = ⟪b l, T p.2 n z⟫_ℝ)) ∧
          ∀ u : List (Fin 4), u.length ≤ 3 → CauchySeq (fun n => v' n u)) →
        let U := Metric.ball x (R / 2)
        ∃ A : Fin 4 → ℕ → E4 → F,
          (∀ i n, Continuous (A i n) ∧ A i n =ᵐ[Flat U] T i n) ∧
          ∀ i, StrongReadAt 3 x (A i) := four_repeated_real_readings_recover_the_same_strong_quaternion_row

end KnotHolonomy.ProofExecution20261113.OriginalFourRepeatedRealReadingsRecoverTheSameStrongQuaternionRow
