import KnotHolonomy.ProofExecution20261113.OriginalAThirdOrderPhysicalReadingHasTheSameOpenScalarWords
import KnotHolonomy.ProofExecution20261113.OriginalOneStrongScalarWordFamilyKeepsBothFourthMomentRows
import KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 60000000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (E4 Ball)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open OriginalLocalStrongPhysicalWordsAreAnAlgebraAtEveryOrderOnNormalizedGaugeWindows (StrongColorAt)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (C)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
  (StrongReadAt)
open OriginalAThirdOrderPhysicalReadingHasTheSameOpenScalarWords
open OriginalOneStrongScalarWordFamilyKeepsBothFourthMomentRows

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryActualStrongScalarReadingSuppliesTwoUniformFourthPowerRows

/- The global functions are the actual zero extensions from K. Their
derivative identities will only be tested on open subsets of its interior. -/

private theorem extend_word (K : Set E4) (hK : MeasurableSet K)
    (v : E4 → ℝ) (D : ℝ) (hv : MemLp v 4 (volume.restrict K))
    (hb : (eLpNorm v 4 (volume.restrict K)).toReal ≤ D) :
    MemLp (K.indicator v) 4 volume ∧
      (eLpNorm (K.indicator v) 4 volume).toReal ≤ D := by
  refine ⟨(memLp_indicator_iff_restrict hK).mpr hv, ?_⟩
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hK]
  exact hb

private theorem agree_inside (K U : Set E4) (hU : IsOpen U) (hUK : U ⊆ K)
    (v : E4 → ℝ) :
    v =ᵐ[volume.restrict U] K.indicator v := by
  apply ae_restrict_of_forall_mem hU.measurableSet
  intro z hz
  exact (Set.indicator_of_mem (hUK hz) v).symm

/-- An arbitrary fixed real linear observation needs no Hilbert structure on
the input. Both global fourth-power estimates use the same closed ball and
the same bound for every member of the family. -/
theorem every_actual_strong_scalar_reading_supplies_two_uniform_fourth_power_rows :
∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E4) (f : ℕ → E4 → E), StrongReadAt 3 x f →
  ∀ L : E →L[ℝ] ℝ,
    let u := fun n z => L (f n z)
    ∃ R : ℝ, 0 < R ∧ Metric.closedBall x R ⊆ Ball ∧
    ∃ D : ℝ, 0 ≤ D ∧
    ∀ U : Set E4, IsOpen U → U ⊆ Metric.ball x R →
      (∀ n, ContinuousOn (u n) U) ∧
      (∀ n z, z ∈ U → |u n z| ≤ D) ∧
      ∀ n, ∃ (G : Fin 4 → E4 → ℝ) (T : Fin 4 → Fin 4 → E4 → ℝ),
        (∀ j, MemLp (G j) 4 volume) ∧
        (∀ j k, MemLp (T j k) 4 volume) ∧
        (∀ j, weakSixLocalDirection U (u n) (G j) j) ∧
        (∀ j k, weakSixLocalDirection U (G j) (T j k) k) ∧
        (∀ j, (eLpNorm (G j) 4 volume).toReal ≤ D) ∧
        (∀ j k, (eLpNorm (T j k) 4 volume).toReal ≤ D) := by
  intro E _ _ x f hf L u
  let e : C := EuclideanSpace.single (0, 0) 1
  have hcolor : StrongColorAt 3 x (fun n z => u n z • e) :=
    hf (L.smulRight e)
  obtain ⟨R, hR, hBall, B, hB, hwords⟩ :=
    a_third_order_physical_reading_has_the_same_open_scalar_words x u hcolor
  let O := Metric.ball x R
  let K := Metric.closedBall x (R / 2)
  have hO : IsOpen O := Metric.isOpen_ball
  have hOB : O ⊆ Ball := Metric.ball_subset_closedBall.trans hBall
  have hK : IsCompact K := isCompact_closedBall x (R / 2)
  have hKO : K ⊆ O := Metric.closedBall_subset_ball (half_lt_self hR)
  obtain ⟨hc, hb, _, a, ha, hca, hdir⟩ := hwords O hO (Set.Subset.refl O)
  obtain ⟨D, _, hfour, _⟩ :=
    one_strong_scalar_word_family_keeps_both_fourth_moment_rows
      O K hO hOB hK hKO a (fun n => (ha n).1) hca
  refine ⟨R / 2, half_pos hR, hKO.trans hOB, max B D,
    le_max_of_le_left hB, ?_⟩
  intro U hU hsub
  have hUK : U ⊆ K := hsub.trans Metric.ball_subset_closedBall
  have hUO : U ⊆ O := hUK.trans hKO
  refine ⟨fun n => (hc n).mono hUO, ?_, ?_⟩
  · intro n z hz
    exact (hb n z (hUO hz)).trans (le_max_left B D)
  intro n
  let w := fun l : List (Fin 4) => K.indicator (⇑(a n l))
  have hw (l : List (Fin 4)) (hl : l.length ≤ 2) :
      MemLp (w l) 4 volume ∧ (eLpNorm (w l) 4 volume).toReal ≤ max B D := by
    obtain ⟨hm, hn, _⟩ := hfour n l hl
    exact extend_word K hK.measurableSet (⇑(a n l)) (max B D)
      hm (hn.trans (le_max_right B D))
  have he (l : List (Fin 4)) : ⇑(a n l) =ᵐ[volume.restrict U] w l :=
    agree_inside K U hU hUK (⇑(a n l))
  have hz : ⇑(a n []) =ᵐ[volume.restrict U] u n :=
    ae_mono (Measure.restrict_mono hUO le_rfl) (ha n).2
  let G := fun j : Fin 4 => w [j]
  let T := fun j k : Fin 4 => w [k, j]
  refine ⟨G, T, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact (hw [j] (by simp)).1
  · intro j k
    exact (hw [k, j] (by simp)).1
  · intro j
    exact (hdir n [] j (by simp)).2 U hU hUO (u n) (G j) hz (he [j])
  · intro j k
    exact (hdir n [j] k (by simp)).2 U hU hUO (G j) (T j k) (he [j]) (he [k, j])
  · intro j
    exact (hw [j] (by simp)).2
  · intro j k
    exact (hw [k, j] (by simp)).2

private theorem checkedExpected :
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E4) (f : ℕ → E4 → E), StrongReadAt 3 x f →
  ∀ L : E →L[ℝ] ℝ,
    let u := fun n z => L (f n z)
    ∃ R : ℝ, 0 < R ∧ Metric.closedBall x R ⊆ Ball ∧
    ∃ D : ℝ, 0 ≤ D ∧
    ∀ U : Set E4, IsOpen U → U ⊆ Metric.ball x R →
      (∀ n, ContinuousOn (u n) U) ∧
      (∀ n z, z ∈ U → |u n z| ≤ D) ∧
      ∀ n, ∃ (G : Fin 4 → E4 → ℝ) (T : Fin 4 → Fin 4 → E4 → ℝ),
        (∀ j, MemLp (G j) 4 volume) ∧
        (∀ j k, MemLp (T j k) 4 volume) ∧
        (∀ j, weakSixLocalDirection U (u n) (G j) j) ∧
        (∀ j k, weakSixLocalDirection U (G j) (T j k) k) ∧
        (∀ j, (eLpNorm (G j) 4 volume).toReal ≤ D) ∧
        (∀ j k, (eLpNorm (T j k) 4 volume).toReal ≤ D) := every_actual_strong_scalar_reading_supplies_two_uniform_fourth_power_rows

end KnotHolonomy.ProofExecution20261113.OriginalEveryActualStrongScalarReadingSuppliesTwoUniformFourthPowerRows
