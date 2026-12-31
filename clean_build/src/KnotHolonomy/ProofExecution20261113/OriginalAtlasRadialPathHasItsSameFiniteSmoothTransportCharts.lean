import KnotHolonomy.Dots.Development.FlatCorrespondence.RadialVolterraSolution

noncomputable section
open Set Metric _root_.Topology unitInterval
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalAtlasRadialPathHasItsSameFiniteSmoothTransportCharts

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

universe u v

def ExpectedActualAtlasRadialPathHasItsSameFiniteSmallSegments : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ι : Type v) (U : ι → Set E) (A : ι → E → E →L[ℝ] Matrix2) (x₀ : E),
    (∀ i, IsOpen (U i)) → (∀ x : E, ∃ i, x ∈ U i) →
    (∀ i, ContDiffOn ℝ ∞ (A i) (U i)) →
    (∀ i x, x ∈ U i → ∀ v : E, A i x v ∈ su2) →
    ∃ (N : ℕ) (i : Fin N → ι) (ε : ℝ) (W : Fin N → Set (E × ℝ)),
      let step := (N : ℝ)⁻¹
      let start := fun (j : Fin N) => (j.val : ℝ) * step
      let segment := fun (j : Fin N) (x : E) (t : ℝ) => (start j + step * t) • x
      let coef := fun (j : Fin N) (p : E × ℝ) =>
        matrixLeftMultiplication (A (i j) (segment j p.1 p.2) (step • p.1))
      0 < N ∧ 0 < ε ∧
      (∀ j, IsOpen (W j) ∧ ball x₀ ε ×ˢ Icc (0 : ℝ) 1 ⊆ W j) ∧
      (∀ j (p : E × ℝ), p ∈ W j → segment j p.1 p.2 ∈ U (i j)) ∧
      (∀ j, ContDiffOn ℝ ∞ (coef j) (W j)) ∧
      (∀ j x, x ∈ ball x₀ ε → ∀ t ∈ Icc (0 : ℝ) 1, ‖coef j (x,t)‖ ≤ 1 / 2 ∧
        A (i j) (segment j x t) (step • x) ∈ su2) ∧
      (∀ j k, j.val + 1 = k.val → ∀ x, segment j x 1 = segment k x 0) ∧
      (∀ (j : Fin N) x, j.val = 0 → segment j x 0 = 0) ∧
      (∀ (j : Fin N) x, j.val + 1 = N → segment j x 1 = x)

open scoped BigOperators

set_option maxHeartbeats 3000000 in
theorem the_actual_atlas_radial_path_has_its_same_finite_small_segments :
    ExpectedActualAtlasRadialPathHasItsSameFiniteSmallSegments.{u, v} := by
  classical
  intro E _ _ ι U A x₀ hU hCover hA hSU
  choose chart hChart using fun t : ℝ => hCover (t • x₀)
  let bound (t : ℝ) := ‖A (chart t) (t • x₀)‖ + 1
  let patch (t : ℝ) : Set E := U (chart t) ∩ {x | ‖A (chart t) x‖ < bound t}
  have hBoundPos (t : ℝ) : 0 < bound t := by dsimp only [bound]; positivity
  have hPatch (t : ℝ) : IsOpen (patch t) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hxU : x ∈ U (chart t) := hx.1
    have hNear := (hU (chart t)).mem_nhds hxU
    have hCont := ((hA (chart t)).continuousOn.continuousAt hNear).norm
    exact Filter.inter_mem hNear
      (hCont.eventually_lt (continuousAt_const (y := bound t)) hx.2)
  let timePatch (t : ℝ) : Set ℝ := (fun s : ℝ => s • x₀) ⁻¹' patch t
  have hTimeOpen (t : ℝ) : IsOpen (timePatch t) :=
    (hPatch t).preimage (continuous_id.smul continuous_const)
  have hTimeCover : Icc (0 : ℝ) 1 ⊆ ⋃ t, timePatch t := by
    intro t _
    apply mem_iUnion.mpr
    refine ⟨t, hChart t, ?_⟩
    change ‖A (chart t) (t • x₀)‖ < bound t
    exact lt_add_one _
  obtain ⟨centres, hCentres⟩ := isCompact_Icc.elim_finite_subcover timePatch hTimeOpen hTimeCover
  let c (t : {t // t ∈ centres}) := timePatch t.val
  have hCovers : Icc (0 : ℝ) 1 ⊆ ⋃ t, c t := by
    intro t ht
    obtain ⟨w, hw, htW⟩ := mem_iUnion₂.mp (hCentres ht)
    exact mem_iUnion.mpr ⟨⟨w, hw⟩, htW⟩
  obtain ⟨δ, hδ, hLebesgue⟩ :=
    lebesgue_number_lemma_of_metric (c := c) isCompact_Icc (fun t => hTimeOpen t.val) hCovers
  let M := (∑ t ∈ centres, bound t) + 1
  let C : ℝ := ‖matrixLeftMultiplication‖
  let B := ‖x₀‖ + 1
  have hM : 0 < M := by
    have hsum : 0 ≤ ∑ t ∈ centres, bound t :=
      Finset.sum_nonneg (fun t _ => (hBoundPos t).le)
    dsimp only [M]
    linarith
  have hMbound (t : {t // t ∈ centres}) : bound t.val ≤ M := by
    have hsum : bound t.val ≤ ∑ w ∈ centres, bound w :=
      Finset.single_le_sum (fun w _ => (hBoundPos w).le) t.property
    dsimp only [M]
    linarith
  have hC : 0 ≤ C := norm_nonneg matrixLeftMultiplication
  obtain ⟨N, hN⟩ := exists_nat_gt (max δ⁻¹ (2 * (C * M * B)))
  have hNpos : 0 < (N : ℝ) := (inv_pos.mpr hδ).trans ((le_max_left _ _).trans_lt hN)
  have hNat : 0 < N := by exact_mod_cast hNpos
  let step := (N : ℝ)⁻¹
  let start (j : Fin N) := (j.val : ℝ) * step
  let segment (j : Fin N) (x : E) (t : ℝ) := (start j + step * t) • x
  have hStep : 0 < step := inv_pos.mpr hNpos
  have hStepδ : step < δ := (inv_lt_comm₀ hNpos hδ).2 ((le_max_left _ _).trans_lt hN)
  have hTotal : (N : ℝ) * step = 1 := mul_inv_cancel₀ hNpos.ne'
  have hStepSmall : C * (M * (step * B)) ≤ (1 / 2 : ℝ) := by
    have hBudget : 2 * (C * M * B) < (N : ℝ) := (le_max_right _ _).trans_lt hN
    calc
      _ = (C * M * B) / (N : ℝ) := by dsimp only [step]; rw [div_eq_mul_inv]; ring
      _ ≤ _ := (div_le_iff₀ hNpos).2 (by linarith)
  have hStart (j : Fin N) : start j ∈ Icc (0 : ℝ) 1 := by
    have hj : (j.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast j.isLt.le
    refine ⟨mul_nonneg (Nat.cast_nonneg _) hStep.le, ?_⟩
    exact (mul_le_mul_of_nonneg_right hj hStep.le).trans_eq hTotal
  choose cell hCell using fun j : Fin N => hLebesgue (start j) (hStart j)
  let i (j : Fin N) := chart (cell j).val
  have hAtBase (j : Fin N) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      segment j x₀ t ∈ patch (cell j).val := by
    apply hCell j
    have hClose : dist (start j + step * t) (start j) ≤ step := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (mul_nonneg hStep.le ht.1)]
      exact mul_le_of_le_one_right hStep.le ht.2
    exact hClose.trans_lt hStepδ
  have hSegment (j : Fin N) : ContDiff ℝ ∞ (fun z : E × ℝ => segment j z.1 z.2) := by
    dsimp only [segment]
    fun_prop
  let V (j : Fin N) : Set (E × ℝ) := (fun z => segment j z.1 z.2) ⁻¹' patch (cell j).val
  have hVOpen (j : Fin N) : IsOpen (V j) := (hPatch _).preimage (hSegment j).continuous
  have hTube (j : Fin N) :
      ∃ Q : Set E, IsOpen Q ∧ x₀ ∈ Q ∧ Q ×ˢ Icc (0 : ℝ) 1 ⊆ V j := by
    have hSingle : ({x₀} : Set E) ×ˢ Icc (0 : ℝ) 1 ⊆ V j := by
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      have hx' : x = x₀ := mem_singleton_iff.mp hx
      subst x
      exact hAtBase j t ht
    obtain ⟨Q, G, hQ, _, hxQ, hG, hQG⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_Icc (hVOpen j) hSingle
    exact ⟨Q, hQ, hxQ (mem_singleton _), fun z hz => hQG ⟨hz.1, hG hz.2⟩⟩
  choose Q hQ hxQ hQV using hTube
  have hQOpen : IsOpen (⋂ j, Q j) := isOpen_iInter_of_finite hQ
  have hxCommon : x₀ ∈ ⋂ j, Q j := mem_iInter.mpr hxQ
  obtain ⟨ε₀, hε₀, hεQ⟩ := Metric.isOpen_iff.mp hQOpen x₀ hxCommon
  let ε := min ε₀ 1
  have hε : 0 < ε := lt_min hε₀ zero_lt_one
  have hInV (j : Fin N) : ball x₀ ε ×ˢ Icc (0 : ℝ) 1 ⊆ V j := by
    intro z hz
    exact hQV j ⟨mem_iInter.mp (hεQ (ball_subset_ball (min_le_left _ _) hz.1)) j, hz.2⟩
  let W (j : Fin N) : Set (E × ℝ) := (fun z => segment j z.1 z.2) ⁻¹' U (i j)
  let coef (j : Fin N) (z : E × ℝ) :=
    matrixLeftMultiplication (A (i j) (segment j z.1 z.2) (step • z.1))
  have hWOpen (j : Fin N) : IsOpen (W j) := (hU _).preimage (hSegment j).continuous
  have hWTube (j : Fin N) : ball x₀ ε ×ˢ Icc (0 : ℝ) 1 ⊆ W j := fun _ hz => (hInV j hz).1
  have hCoeffSmooth (j : Fin N) : ContDiffOn ℝ ∞ (coef j) (W j) := by
    have hVelocity : ContDiff ℝ ∞ (fun z : E × ℝ => step • z.1) := by fun_prop
    have hAlong : ContDiffOn ℝ ∞ (fun z : E × ℝ => A (i j) (segment j z.1 z.2)) (W j) :=
      (hA (i j)).comp (hSegment j).contDiffOn (fun _ hz => hz)
    exact matrixLeftMultiplication.contDiff.comp_contDiffOn (hAlong.clm_apply hVelocity.contDiffOn)
  refine ⟨N, i, ε, W, hNat, hε, fun j => ⟨hWOpen j, hWTube j⟩,
    fun _ _ hz => hz, hCoeffSmooth, ?_, ?_, ?_, ?_⟩
  · intro j x hx t ht
    have hV : (x, t) ∈ V j := hInV j ⟨hx, ht⟩
    have hxDist : ‖x - x₀‖ ≤ 1 := by
      have had : dist x x₀ < 1 := (show dist x x₀ < ε from hx).trans_le (min_le_right _ _)
      simpa only [dist_eq_norm] using had.le
    have hxNorm : ‖x‖ ≤ B := by
      calc
        _ = ‖(x - x₀) + x₀‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
        _ ≤ _ := by dsimp only [B]; linarith
    have hAop : ‖A (i j) (segment j x t)‖ ≤ M :=
      (show ‖A (i j) (segment j x t)‖ < bound (cell j).val from hV.2).le.trans (hMbound (cell j))
    have hVop : ‖step • x‖ ≤ step * B := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hStep]
      exact mul_le_mul_of_nonneg_left hxNorm hStep.le
    refine ⟨?_, hSU (i j) (segment j x t) hV.1 (step • x)⟩
    change ‖coef j (x, t)‖ ≤ (1 / 2 : ℝ)
    calc
      _ ≤ C * ‖A (i j) (segment j x t) (step • x)‖ := matrixLeftMultiplication.le_opNorm _
      _ ≤ C * (M * (step * B)) := mul_le_mul_of_nonneg_left
        (((A (i j) (segment j x t)).le_opNorm _).trans
          (mul_le_mul hAop hVop (norm_nonneg _) hM.le)) hC
      _ ≤ _ := hStepSmall
  · intro j k hjk x
    have hCast : (j.val : ℝ) + 1 = (k.val : ℝ) := by exact_mod_cast hjk
    have hAtSeam : start j + step * 1 = start k + step * 0 := by
      dsimp only [start]
      rw [← hCast]
      ring
    exact congrArg (fun s : ℝ => s • x) hAtSeam
  · intro j x hj
    change segment j x 0 = 0
    simp [segment, start, hj]
  · intro j x hj
    have hCast : (j.val : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hj
    have hAtEnd : start j + step * 1 = 1 := by
      calc
        _ = ((j.val : ℝ) + 1) * step := by dsimp only [start]; ring
        _ = _ := by rw [hCast, hTotal]
    change (start j + step * (1 : ℝ)) • x = x
    rw [hAtEnd, one_smul]


end KnotHolonomy.ProofExecution20261113.OriginalAtlasRadialPathHasItsSameFiniteSmoothTransportCharts
