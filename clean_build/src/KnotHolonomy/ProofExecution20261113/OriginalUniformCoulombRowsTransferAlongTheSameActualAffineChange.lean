import KnotHolonomy.ProofExecution20261113.OriginalSmoothFourDimensionalOverlapTransfersAllActualCompactTests
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactOverlapTransfersSameMixedOrderedGaugeJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff NNReal ENNReal BigOperators Matrix Matrix.Norms.Elementwise Pointwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 Ball V)
open OriginalCoulombOverlapHasItsActualRelativeGauge
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 15000000
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (μ)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
open scoped BoundedContinuousFunction
open OriginalSmoothFourDimensionalOverlapTransfersAllActualCompactTests

namespace KnotHolonomy.ProofExecution20261113.OriginalUniformCoulombRowsTransferAlongTheSameActualAffineChange

private theorem affine_representatives_on_compact
    {J D : Set E4} (hc : IsCompact J)
    (G : J → D) (hG : Continuous G)
    (τ : E4 → V ≃ₗᵢ[ℝ] V) (r : Fin 4 → E4 → V)
    (P : Fin 4 → Fin 4 → E4 → ℝ)
    (hτ : ContinuousOn (fun x =>
      (τ x).toContinuousLinearEquiv.toContinuousLinearMap) J)
    (hr : ∀ i, ContinuousOn (r i) J)
    (hP : ∀ i j, ContinuousOn (P i j) J) :
    ∃ T : (Fin 4 → D →ᵇ V) → Fin 4 → J →ᵇ V,
      ∀ u i (x : J), T u i x =
        τ x (∑ j : Fin 4, P i j x • u j (G x)) + r i x := by
  let : CompactSpace J := isCompact_iff_compactSpace.mp hc
  let A : J → V →L[ℝ] V := fun x =>
    (τ x).toContinuousLinearEquiv.toContinuousLinearMap
  have hA : Continuous A :=
    continuousOn_iff_continuous_domRestrict.mp hτ
  have hp (i j : Fin 4) : Continuous (fun x : J => P i j x) :=
    continuousOn_iff_continuous_domRestrict.mp (hP i j)
  have hs (i : Fin 4) : Continuous (fun x : J => r i x) :=
    continuousOn_iff_continuous_domRestrict.mp (hr i)
  let row (u : Fin 4 → D →ᵇ V) (i : Fin 4) (x : J) :=
    ∑ j : Fin 4, P i j x • u j (G x)
  have hrow (u : Fin 4 → D →ᵇ V) (i : Fin 4) :
      Continuous (row u i) := by
    unfold row
    apply continuous_finsetSum
    intro j _
    have hv : Continuous (fun x => u j (G x)) :=
      (u j).continuous.comp hG
    exact (hp i j).smul hv
  let affine (u : Fin 4 → D →ᵇ V) (i : Fin 4) (x : J) :=
    A x (row u i x) + r i x
  have ha (u : Fin 4 → D →ᵇ V) (i : Fin 4) :
      Continuous (affine u i) :=
    (hA.clm_apply (hrow u i)).add (hs i)
  refine ⟨fun u i => BoundedContinuousFunction.mkOfCompact
    ⟨affine u i, ha u i⟩, ?_⟩
  intro u i x
  rfl

-- Subtract the two affine formulas before estimating. The real shift cancels
-- identically and the isometry preserves the norm of the whole difference.
private theorem estimate_one_affine_difference
    {J D : Set E4} (G : J → D)
    (τ : E4 → V ≃ₗᵢ[ℝ] V) (s : E4 → V)
    (a : Fin 4 → E4 → ℝ) (R : Fin 4 → ℝ)
    (hR : ∀ j, 0 ≤ R j)
    (ha : ∀ j (x : J), ‖a j x‖ ≤ R j)
    (u v : Fin 4 → D →ᵇ V) (w p : J →ᵇ V)
    (hw : ∀ x : J, w x = τ x (∑ j, a j x • u j (G x)) + s x)
    (hp : ∀ x : J, p x = τ x (∑ j, a j x • v j (G x)) + s x) :
    ‖w - p‖ ≤ ∑ j, R j * ‖u j - v j‖ := by
  have hpos : 0 ≤ ∑ j, R j * ‖u j - v j‖ :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hR j) (norm_nonneg _)
  refine (BoundedContinuousFunction.norm_le hpos).mpr ?_
  intro x
  have hterm (j : Fin 4) :
      ‖a j x • (u j (G x) - v j (G x))‖ ≤ R j * ‖u j - v j‖ := by
    have hdiff : ‖u j (G x) - v j (G x)‖ ≤ ‖u j - v j‖ :=
      (u j - v j).norm_coe_le_norm (G x)
    exact (norm_smul_le _ _).trans
      (mul_le_mul (ha j x) hdiff (norm_nonneg _) (hR j))
  change ‖w x - p x‖ ≤ _
  rw [hw x, hp x, add_sub_add_right_eq_sub, ← map_sub, (τ x).norm_map,
    ← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hterm j)

private theorem uniform_limit_of_affine_rows
    {J D : Set E4} (hc : IsCompact J)
    (G : J → D) (τ : E4 → V ≃ₗᵢ[ℝ] V) (s : E4 → V)
    (a : Fin 4 → E4 → ℝ) (ha : ∀ j, ContinuousOn (a j) J)
    (v : ℕ → Fin 4 → D →ᵇ V) (q : Fin 4 → D →ᵇ V)
    (hv : ∀ j, Tendsto (fun n => v n j) atTop (𝓝 (q j)))
    (w : ℕ → J →ᵇ V) (p : J →ᵇ V)
    (hw : ∀ n (x : J), w n x = τ x (∑ j, a j x • v n j (G x)) + s x)
    (hp : ∀ x : J, p x = τ x (∑ j, a j x • q j (G x)) + s x) :
    Tendsto w atTop (𝓝 p) := by
  have bounds (j : Fin 4) :
      ∃ c : ℝ, 0 ≤ c ∧ ∀ x : J, ‖a j x‖ ≤ c := by
    obtain ⟨c, h⟩ := hc.exists_bound_of_continuousOn (ha j)
    exact ⟨max 0 c, le_max_left _ _, fun x =>
      (h x x.property).trans (le_max_right _ _)⟩
  choose R hR hbound using bounds
  let err (j : Fin 4) (n : ℕ) := R j * ‖v n j - q j‖
  have he (j : Fin 4) : Tendsto (err j) atTop (𝓝 0) := by
    have hd : Tendsto (fun n => ‖v n j - q j‖) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero] using
        ((hv j).sub (tendsto_const_nhds (x := q j))).norm
    simpa only [err, mul_zero] using
      (tendsto_const_nhds (x := R j)).mul hd
  have hsum : Tendsto (fun n => ∑ j, err j n) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum (f := err) (a := fun _ => (0 : ℝ))
        Finset.univ (fun j _ => he j))
  have hle (n : ℕ) : ‖w n - p‖ ≤ ∑ j, err j n :=
    estimate_one_affine_difference G τ s a R hR hbound
      (v n) q (w n) p (hw n) hp
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [dist_eq_norm]
  exact squeeze_zero (fun _ => norm_nonneg _) hle hsum

-- A single exceptional set suffices for the four entries of a fixed row.
private theorem pull_affine_formula_ae
    (F : OpenPartialHomeomorph E4 E4) (J : Set E4)
    (ν : Measure E4)
    (hnull : ∀ p : E4 → Prop,
      (∀ᵐ z ∂(volume : Measure E4).restrict (F '' J), p z) →
      ∀ᵐ x ∂ν, p (F x))
    (τ : E4 → V ≃ₗᵢ[ℝ] V) (s : E4 → V)
    (a : Fin 4 → E4 → ℝ)
    (u : Fin 4 → (F '' J) →ᵇ V) (b : Fin 4 → E4 → V)
    (hu : ∀ j, ∀ᵐ z ∂(volume : Measure E4).restrict (F '' J),
      ∀ hz : z ∈ F '' J, u j ⟨z,hz⟩ = b j z)
    (w : J →ᵇ V)
    (hw : ∀ x : J, w x =
      τ x (∑ j, a j x • u j ⟨F x, Set.mem_image_of_mem F x.property⟩) + s x) :
    ∀ᵐ x ∂ν, ∀ hx : x ∈ J, w ⟨x,hx⟩ =
      τ x (∑ j, a j x • b j (F x)) + s x := by
  let good (z : E4) := ∀ j, ∀ hz : z ∈ F '' J, u j ⟨z,hz⟩ = b j z
  have hgood : ∀ᵐ z ∂(volume : Measure E4).restrict (F '' J), good z :=
    ae_all_iff.mpr hu
  filter_upwards [hnull good hgood] with x h
  intro hx
  have hz : F x ∈ F '' J := Set.mem_image_of_mem F hx
  have heq : (∑ j, a j x • u j ⟨F x,hz⟩) =
      ∑ j, a j x • b j (F x) := by
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [h j hz]
  exact (hw ⟨x,hx⟩).trans (congrArg (fun t => τ x t + s x) heq)

-- The norm bound follows from convergence in the function space. For
-- measurability use the restriction of each representative to O.
private theorem common_essential_bound_on_open_set
    {O : Set E4} (ho : IsOpen O) (hc : IsCompact (closure O))
    (w : ℕ → Fin 4 → (closure O) →ᵇ V)
    (p : Fin 4 → (closure O) →ᵇ V)
    (y : ℕ → Fin 4 → E4 → V)
    (hw : ∀ i, Tendsto (fun n => w n i) atTop (𝓝 (p i)))
    (heq : ∀ n i, ∀ᵐ x ∂(volume : Measure E4).restrict O,
      ∀ hx : x ∈ closure O, w n i ⟨x,hx⟩ = y n i x) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n i,
      MemLp (y n i) ⊤ ((volume : Measure E4).restrict O) ∧
      ∀ᵐ x ∂(volume : Measure E4).restrict O, ‖y n i x‖ ≤ M := by
  classical
  let ν := (volume : Measure E4).restrict O
  have hvol : (volume : Measure E4) O < ⊤ :=
    (measure_mono subset_closure).trans_lt hc.measure_lt_top
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hvol.ne
  have each (i : Fin 4) : ∃ c : ℝ, ∀ n, ‖w n i‖ ≤ c := by
    obtain ⟨c, h⟩ := (hw i).norm.bddAbove_range
    exact ⟨c, fun n => h ⟨n,rfl⟩⟩
  choose C hC using each
  obtain ⟨M, hM⟩ := Finite.bddAbove_range C
  have hb (n : ℕ) (i : Fin 4) : ‖w n i‖ ≤ M :=
    (hC i n).trans (hM ⟨i,rfl⟩)
  refine ⟨M, (norm_nonneg _).trans (hb 0 0), ?_⟩
  intro n i
  let g (x : E4) : V :=
    if hx : x ∈ closure O then w n i ⟨x,hx⟩ else 0
  have hg : ContinuousOn g (closure O) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have he : (closure O).domRestrict g = ⇑(w n i) := by
      funext x
      change g x = _
      unfold g
      rw [dite_eq_left x.property]
    change Continuous ((closure O).domRestrict g)
    rw [he]
    exact (w n i).continuous
  have hm : AEStronglyMeasurable g ν :=
    (hg.mono subset_closure).aestronglyMeasurable ho.measurableSet
  have he : g =ᵐ[ν] y n i := by
    filter_upwards [ae_restrict_mem ho.measurableSet, heq n i] with x hx h
    have hj : x ∈ closure O := subset_closure hx
    unfold g
    rw [dite_eq_left hj]
    exact h hj
  have hy : ∀ᵐ x ∂ν, ‖y n i x‖ ≤ M := by
    filter_upwards [ae_restrict_mem ho.measurableSet, heq n i] with x hx h
    have hj : x ∈ closure O := subset_closure hx
    rw [← h hj]
    exact ((w n i).norm_coe_le_norm ⟨x,hj⟩).trans (hb n i)
  exact ⟨MemLp.of_bound (hm.congr he) M hy, hy⟩


theorem a_uniform_coulomb_field_limit_transfers_with_its_real_shift_and_the_full_coordinate_jacobian :
  ∀ (F : OpenPartialHomeomorph E4 E4) (O : Set E4)
    (τ : E4 → V ≃ₗᵢ[ℝ] V) (r : Fin 4 → E4 → V) (b : ℕ → Fin 4 → E4 → V),
    let J := closure O
    let D := F '' J
    let ν := (volume : Measure E4).restrict O
    let P := fun (i j : Fin 4) (x : E4) =>
      (fderiv ℝ (fun z => F z) x (S4StereographicMetric.basis i)).ofLp j
    let y := fun (n : ℕ) (i : Fin 4) (x : E4) =>
      τ x (∑ j : Fin 4, P i j x • b n j (F x)) + r i x
    ContDiffOn ℝ ∞ F F.source → ContDiffOn ℝ ∞ F.symm F.target →
    IsOpen O → O ⊆ Ball → J ⊆ F.source →
    ContinuousOn (fun x => (τ x).toContinuousLinearEquiv.toContinuousLinearMap) J →
    (∀ i, ContinuousOn (r i) J) →
    ∀ (v : ℕ → Fin 4 → (D →ᵇ V)) (q : Fin 4 → (D →ᵇ V)),
      (∀ n j, ∀ᵐ x ∂(volume : Measure E4).restrict D,
        ∀ hx : x ∈ D, v n j ⟨x,hx⟩ = b n j x) →
      (∀ j, Tendsto (fun n => v n j) atTop (𝓝 (q j))) →
      ∃ (w : ℕ → Fin 4 → (J →ᵇ V)) (p : Fin 4 → (J →ᵇ V)),
        (∀ n i (x : J), w n i x =
          τ x (∑ j : Fin 4, P i j x • v n j ⟨F x, Set.mem_image_of_mem F x.property⟩) + r i x) ∧
        (∀ i (x : J), p i x =
          τ x (∑ j : Fin 4, P i j x • q j ⟨F x, Set.mem_image_of_mem F x.property⟩) + r i x) ∧
        (∀ n i, ∀ᵐ x ∂ν, ∀ hx : x ∈ J, w n i ⟨x,hx⟩ = y n i x) ∧
        (∀ i, Tendsto (fun n => w n i) atTop (𝓝 (p i))) ∧
        ∃ M : ℝ, 0 ≤ M ∧ ∀ n i, MemLp (y n i) ⊤ ν ∧ ∀ᵐ x ∂ν, ‖y n i x‖ ≤ M := by
  intro F O τ r b J D ν P y hF hInv ho hBall hs hτ hr v q hv hlim
  have hb : Bornology.IsBounded O :=
    (show Bornology.IsBounded Ball from Metric.isBounded_ball).subset hBall
  have hc : IsCompact J := hb.isCompact_closure
  -- Pull back the actual exceptional sets on the full image F ' J.
  -- Both compact representatives use these same derivative columns.
  obtain ⟨_, _, _, hnull, hcolumns, _⟩ :=
    one_smooth_four_dimensional_overlap_pulls_back_the_actual_null_sets_lp_rows_and_weighted_test_limits
      F O hF hInv ho hBall hs
  have hP (i j : Fin 4) : ContinuousOn (P i j) J :=
    (hcolumns i j).1
  let G : J → D := fun x => ⟨F x, Set.mem_image_of_mem F x.property⟩
  have hG : Continuous G := by
    have hbase : Continuous (fun x : J => F x) :=
      continuousOn_iff_continuous_domRestrict.mp (hF.continuousOn.mono hs)
    exact hbase.subtype_mk (fun x => Set.mem_image_of_mem F x.property)
  obtain ⟨T, hT⟩ :=
    affine_representatives_on_compact hc G hG τ r P hτ hr hP
  let w (n : ℕ) := T (v n)
  let p := T q
  have hw (n : ℕ) (i : Fin 4) (x : J) :
      w n i x = τ x (∑ j, P i j x • v n j (G x)) + r i x :=
    hT (v n) i x
  have hp (i : Fin 4) (x : J) :
      p i x = τ x (∑ j, P i j x • q j (G x)) + r i x :=
    hT q i x
  have heq (n : ℕ) (i : Fin 4) :
      ∀ᵐ x ∂ν, ∀ hx : x ∈ J, w n i ⟨x,hx⟩ = y n i x :=
    pull_affine_formula_ae F J ν hnull τ (r i) (P i)
      (v n) (b n) (hv n) (w n i) (hw n i)
  have hconv (i : Fin 4) : Tendsto (fun n => w n i) atTop (𝓝 (p i)) :=
    uniform_limit_of_affine_rows hc G τ (r i) (P i) (hP i)
      v q hlim (fun n => w n i) (p i) (fun n => hw n i) (hp i)
  exact ⟨w, p, hw, hp, heq, hconv,
    common_essential_bound_on_open_set ho hc w p y hconv heq⟩

end KnotHolonomy.ProofExecution20261113.OriginalUniformCoulombRowsTransferAlongTheSameActualAffineChange
