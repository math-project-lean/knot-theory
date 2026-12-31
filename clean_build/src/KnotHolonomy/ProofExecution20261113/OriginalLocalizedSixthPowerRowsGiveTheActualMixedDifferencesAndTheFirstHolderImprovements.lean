import KnotHolonomy.ProofExecution20261113.OriginalUniformSecondDifferencesRecoverTheLocalHolderFieldOnEverySmallerPhysicalWindow
import KnotHolonomy.ProofExecution20261113.OriginalGoodBallCoulombHasItsSameHolderFields
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoulombHasItsSameLocalW16

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function
open scoped Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 12500000
open MeasureTheory KnotHolonomy.ProofExecution20261113
open scoped ENNReal ContDiff BigOperators
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalPhysicalCoulombHasItsSameLocalW16 (lebesgueWeakJet)
open OriginalGoodBallCoulombHasItsSameHolderFields
open OriginalUniformSecondDifferencesRecoverTheLocalHolderFieldOnEverySmallerPhysicalWindow
set_option maxHeartbeats 54000000
set_option maxRecDepth 28000

namespace KnotHolonomy.ProofExecution20261113.OriginalLocalizedSixthPowerRowsGiveTheActualMixedDifferencesAndTheFirstHolderImprovements

/-- Restrict the representative to the open set before identifying its
values. No assertion on the boundary is needed. -/
private theorem recoverOpenValues
    (K O : Set E4) (hO : IsOpen O) (hsub : O ⊆ K)
    (g v : E4 → ℝ) (hg : ContinuousOn g O)
    (hv : v =ᵐ[(volume : Measure E4).restrict O] g)
    (w : BoundedContinuousFunction K ℝ)
    (hw : ∀ᵐ x ∂(volume : Measure E4).restrict K,
      ∀ hx : x ∈ K, w ⟨x,hx⟩ = v x) :
    ∀ x : E4, ∀ hx : x ∈ O, w ⟨x, hsub hx⟩ = g x := by
  classical
  let b : E4 → ℝ := fun x => if hx : x ∈ K then w ⟨x,hx⟩ else 0
  have hb (x : E4) (hx : x ∈ K) : b x = w ⟨x,hx⟩ := by
    dsimp only [b]
    rw [dite_eq_left hx]
  have hcont : ContinuousOn b K := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have he : K.domRestrict b = (fun x : K => w x) := by
      funext x
      exact hb x x.property
    rw [he]
    exact w.continuous
  have hae : b =ᵐ[(volume : Measure E4).restrict O] v := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hw,
      ae_restrict_mem hO.measurableSet] with x hx hxo
    exact (hb x (hsub hxo)).trans (hx (hsub hxo))
  have hpoint : EqOn b g O :=
    Measure.eqOn_open_of_ae_eq (hae.trans hv) hO (hcont.mono hsub) hg
  intro x hx
  exact (hb x (hsub hx)).symm.trans (hpoint hx)

/-- A single cutoff fixes the Morrey constant for every translated row.
The finite collection has one component. Only its initial member is read. -/
private theorem uniformMorreyRead
    (a : E4) (d : ℝ) (hd : 0 < d) :
    let μ : Measure E4 := volume
    let O := Metric.ball a (3 * d)
    ∃ H : ℝ, 0 < H ∧
      ∀ (g v : E4 → ℝ) (J : Fin 4 → E4 → ℝ) (B : ℝ),
        0 ≤ B → ContinuousOn g O → v =ᵐ[μ.restrict O] g →
        MemLp v 6 μ →
        (∀ j, MemLp (J j) 6 μ ∧ lebesgueWeakJet Set.univ v (J j) j) →
        (eLpNorm v 6 μ).toReal + (∑ j, (eLpNorm (J j) 6 μ).toReal) ≤ B →
        ∀ x ∈ O, ∀ y ∈ O,
          ‖g x - g y‖ ≤ H * B * dist x y ^ (1/3 : ℝ) := by
  let K := Metric.closedBall a (3 * d)
  let O := Metric.ball a (3 * d)
  let χ : ContDiffBump a := ⟨3 * d, 4 * d, by linarith, by linarith⟩
  have hK : IsCompact K := isCompact_closedBall _ _
  have hone : ∀ x ∈ K, χ x = 1 := by
    intro x hx
    exact χ.one_of_mem_closedBall hx
  obtain ⟨H, hH, hextract⟩ :=
    FourCoordinateLocalWeakL6FiniteHolderExtraction.original_local_w16_finite_collection_common_holder_subsequence
      Set.univ isOpen_univ χ χ.contDiff χ.hasCompactSupport (Set.subset_univ _)
  refine ⟨H, hH, ?_⟩
  intro g v J B hB hg hv hmem hJ hbudget
  let u : ℕ → Fin 1 → E4 → ℝ := fun _ _ => v
  let G : ℕ → Fin 1 → Fin 4 → E4 → ℝ := fun _ _ => J
  let ν := (volume : Measure E4).restrict Set.univ
  have heq : ν = (volume : Measure E4) := Measure.restrict_univ
  have hu : ∀ n i, MemLp (u n i) 6 ν := by
    intro n i
    rw [heq]
    exact hmem
  have hG : ∀ n i j, MemLp (G n i j) 6 ν ∧
      WholeWeakRow Set.univ j (u n i) (G n i j) := by
    intro n i j
    rw [heq]
    refine ⟨(hJ j).1, ?_⟩
    exact (the_actual_local_tests_are_the_same_whole_supported_tests
      Set.univ isOpen_univ j v (J j)).mp (hJ j).2
  have hbound : ∀ n i, (eLpNorm (u n i) 6 ν).toReal +
      (∑ j, (eLpNorm (G n i j) 6 ν).toReal) ≤ B := by
    intro n i
    rw [heq]
    exact hbudget
  obtain ⟨w, s, l, hs, hw, hwNorm, hwHolder, hrest⟩ :=
    hextract K hK hone 1 u G B hB hu hG hbound
  have hsub : O ⊆ K := Metric.ball_subset_closedBall
  have hpoint := recoverOpenValues K O Metric.isOpen_ball hsub
    g v hg hv (w 0 0) (hw 0 0)
  intro x hx y hy
  have hread :
      ‖w 0 0 ⟨x, hsub hx⟩ - w 0 0 ⟨y, hsub hy⟩‖ ≤
        H * B * dist x y ^ (1/3 : ℝ) :=
    hwHolder 0 0 ⟨x, hsub hx⟩ ⟨y, hsub hy⟩
  rw [hpoint x hx, hpoint y hy] at hread
  exact hread

/-- The center is fixed throughout the translations. -/
private theorem shiftedBall
    {a x h : E4} {r t R : ℝ}
    (hx : x ∈ Metric.ball a r) (hh : ‖h‖ ≤ t) (hr : r + t ≤ R) :
    x + h ∈ Metric.ball a R := by
  have hdist : dist (x + h) x = ‖h‖ := by
    rw [dist_eq_norm, add_sub_cancel_left]
  apply Metric.mem_ball.mpr
  calc
    dist (x + h) a ≤ dist (x + h) x + dist x a := dist_triangle _ _ _
    _ = ‖h‖ + dist x a := by rw [hdist]
    _ < t + r := add_lt_add_of_le_of_lt hh (Metric.mem_ball.mp hx)
    _ ≤ R := by rw [add_comm]; exact hr

/-- Both terms of an increment are read inside the continuity window. -/
private theorem continuousIncrement
    (a : E4) (d : ℝ) (hd : 0 < d)
    (f : E4 → ℝ) (hf : ContinuousOn f (Metric.ball a (4 * d)))
    (h : E4) (hh : ‖h‖ ≤ d) :
    ContinuousOn (fun x => f (x + h) - f x) (Metric.ball a (3 * d)) := by
  have hmap : MapsTo (fun x => x + h)
      (Metric.ball a (3 * d)) (Metric.ball a (4 * d)) := by
    intro x hx
    exact shiftedBall hx hh (by linarith)
  have htrans : Continuous (fun x : E4 => x + h) :=
    continuous_id.add continuous_const
  have hsub : Metric.ball a (3 * d) ⊆ Metric.ball a (4 * d) :=
    Metric.ball_subset_ball (by linarith)
  exact (hf.comp htrans.continuousOn hmap).sub (hf.mono hsub)

/-- The mixed estimate remains available at and above order one.
Below order one, enlarge its coefficient to accommodate the first
difference estimate on the diagonal. -/
private theorem includeFirstDifferences
    (a : E4) (d p M D : ℝ)
    (hd : 0 < d) (hp : 0 < p) (hM : 0 ≤ M) (hD : 0 ≤ D) :
    let U := Metric.ball a d
    let W := Metric.ball a (4 * d)
    ∃ C : ℝ, 0 < C ∧ D ≤ C ∧
      ∀ f : E4 → ℝ, (∀ x ∈ W, ‖f x‖ ≤ M) →
      (∀ x ∈ U, ∀ h : E4, ‖h‖ ≤ d →
        ‖(f ((x + h) + h) - f (x + h)) - (f (x + h) - f x)‖ ≤
          D * ‖h‖ ^ p * ‖h‖ ^ (1/3 : ℝ)) →
      (p + 1/3 < 1 → ∀ x ∈ U, ∀ y ∈ U,
        ‖f x - f y‖ ≤ C * dist x y ^ (p + 1/3)) := by
  by_cases horder : p + 1/3 < 1
  · have hpos : 0 < p + 1/3 := by linarith
    obtain ⟨B, hB, hfirst⟩ :=
      uniform_second_differences_below_order_one_control_the_same_first_differences_on_all_inner_points
        (E := E4) (F := ℝ) (p + 1/3) d M D hpos horder hd hM hD
    refine ⟨max B D, hB.trans_le (le_max_left _ _), le_max_right _ _, ?_⟩
    intro f hf hdiag _ x hx y hy
    have hsize : ∀ z ∈ Metric.ball a d, ∀ h : E4, ‖h‖ ≤ 2 * d →
        ‖f (z + h)‖ ≤ M := by
      intro z hz h hh
      exact hf _ (shiftedBall hz hh (by linarith))
    have hsecond : ∀ z ∈ Metric.ball a d, ∀ h : E4, ‖h‖ ≤ d →
        ‖(f ((z + h) + h) - f (z + h)) - (f (z + h) - f z)‖ ≤
          D * ‖h‖ ^ (p + 1/3) := by
      intro z hz h hh
      rw [Real.rpow_add_of_nonneg (norm_nonneg h) hp.le (by norm_num : (0 : ℝ) ≤ 1/3),
        ← mul_assoc]
      exact hdiag z hz h hh
    have hpair :=
      (hfirst (Metric.ball a d) f hsize hsecond).2 x hx y hy
    exact hpair.trans (mul_le_mul_of_nonneg_right (le_max_left B D)
      (Real.rpow_nonneg dist_nonneg _))
  · refine ⟨D + 1, by linarith, by linarith, ?_⟩
    intro f hf hdiag hlt
    exact (horder hlt).elim

theorem translated_weak_sixth_power_rows_give_pointwise_mixed_increments_and_the_sublinear_holder_gain :
  ∀ (a : E4) (d p M A : ℝ), 0 < d → 0 < p → 0 ≤ M → 0 ≤ A →
    let μ : Measure E4 := volume
    let Δ := fun (f : E4 → ℝ) (h x : E4) => f (x + h) - f x
    let U := Metric.ball a d
    let O := Metric.ball a (3 * d)
    let W := Metric.ball a (4 * d)
    ∃ C : ℝ, 0 < C ∧
      ∀ f : E4 → ℝ, ContinuousOn f W → (∀ x ∈ W, ‖f x‖ ≤ M) →
      (∀ h : E4, ‖h‖ ≤ d →
        ∃ (v : E4 → ℝ) (J : Fin 4 → E4 → ℝ),
          v =ᵐ[μ.restrict O] Δ f h ∧ MemLp v 6 μ ∧
          (∀ j, MemLp (J j) 6 μ ∧ lebesgueWeakJet Set.univ v (J j) j) ∧
          (eLpNorm v 6 μ).toReal + (∑ j, (eLpNorm (J j) 6 μ).toReal) ≤ A * ‖h‖ ^ p) →
      (∀ x ∈ U, ∀ h k : E4, ‖h‖ ≤ d → ‖k‖ ≤ d →
        ‖Δ f h (x + k) - Δ f h x‖ ≤ C * ‖h‖ ^ p * ‖k‖ ^ (1/3 : ℝ)) ∧
      (p + 1/3 < 1 → ∀ x ∈ U, ∀ y ∈ U, ‖f x - f y‖ ≤ C * dist x y ^ (p + 1/3)) := by
  intro a d p M A hd hp hM hA
  let U := Metric.ball a d
  let O := Metric.ball a (3 * d)
  let Δ := fun (f : E4 → ℝ) (h x : E4) => f (x + h) - f x
  obtain ⟨H, hH, hread⟩ := uniformMorreyRead a d hd
  have hD : 0 ≤ H * A := mul_nonneg hH.le hA
  obtain ⟨C, hC, hDC, hfirst⟩ := includeFirstDifferences a d p M (H * A) hd hp hM hD
  refine ⟨C, hC, ?_⟩
  intro f hcont hsize hrows
  have hinner : U ⊆ O := Metric.ball_subset_ball (by linarith)
  have hmixed :
      ∀ x ∈ U, ∀ h k : E4, ‖h‖ ≤ d → ‖k‖ ≤ d →
        ‖Δ f h (x + k) - Δ f h x‖ ≤
          H * A * ‖h‖ ^ p * ‖k‖ ^ (1/3 : ℝ) := by
    intro x hx h k hh hk
    obtain ⟨v, J, hv, hmem, hJ, hbudget⟩ := hrows h hh
    have hB : 0 ≤ A * ‖h‖ ^ p :=
      mul_nonneg hA (Real.rpow_nonneg (norm_nonneg h) p)
    have hg : ContinuousOn (Δ f h) O :=
      continuousIncrement a d hd f hcont h hh
    have hxk : x + k ∈ O := shiftedBall hx hk (by linarith)
    have hdist : dist (x + k) x = ‖k‖ := by
      rw [dist_eq_norm, add_sub_cancel_left]
    have hpoint := hread (Δ f h) v J (A * ‖h‖ ^ p) hB hg hv hmem hJ hbudget
      (x + k) hxk x (hinner hx)
    rw [hdist, ← mul_assoc H A] at hpoint
    exact hpoint
  constructor
  · intro x hx h k hh hk
    have hhpow : 0 ≤ ‖h‖ ^ p := Real.rpow_nonneg (norm_nonneg h) _
    have hkpow : 0 ≤ ‖k‖ ^ (1/3 : ℝ) := Real.rpow_nonneg (norm_nonneg k) _
    have hscale := mul_le_mul_of_nonneg_right hDC hhpow
    exact (hmixed x hx h k hh hk).trans
      (mul_le_mul_of_nonneg_right hscale hkpow)
  · apply hfirst f hsize
    intro x hx h hh
    exact hmixed x hx h h hh hh

end KnotHolonomy.ProofExecution20261113.OriginalLocalizedSixthPowerRowsGiveTheActualMixedDifferencesAndTheFirstHolderImprovements
