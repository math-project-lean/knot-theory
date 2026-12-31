import KnotHolonomy.ProofExecution20261113.OriginalTheActualTwelveStrongSlotsRecoverEveryPhysicalColorInEverySelectedOverlapWindow
import KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalGaugeTransitionHasEveryStrongLocalRowInBothActualCoulombFrames
import KnotHolonomy.ProofExecution20261113.OriginalContinuousFirstComparisonRowsRecoverTheirActualClassicalDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalSmoothFourDimensionalOverlapTransfersAllActualCompactTests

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
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts OriginalTheActualMatrixTransitionEquationGivesAllFourStrongOrdersWithoutAnyNewSubsequence OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open scoped Matrix Matrix.Norms.Elementwise
set_option maxHeartbeats 950000000
set_option maxRecDepth 166000
open OriginalEverySmoothOverlapTransfersAllStrongLocalWordsOnExactlyTheSameSequence OriginalLocalStrongPhysicalWordsAreAnAlgebraAtEveryOrderOnNormalizedGaugeWindows
set_option maxHeartbeats 1060000000
set_option maxRecDepth 176000
open OriginalTheActualTwelveStrongSlotsRecoverEveryPhysicalColorInEverySelectedOverlapWindow OriginalTheSamePhysicalGaugeTransitionHasEveryStrongLocalRowInBothActualCoulombFrames OriginalContinuousFirstComparisonRowsRecoverTheirActualClassicalDerivatives OriginalSmoothFourDimensionalOverlapTransfersAllActualCompactTests
open scoped BoundedContinuousFunction
open OriginalCoulombOverlapHasItsActualRelativeGauge (overlapWeakDerivative)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit (onAmbient MatrixRep)
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence (OverlapWindowLimit OverlapWindowLimitOf)
set_option maxHeartbeats 1180000000
set_option maxRecDepth 179000

namespace KnotHolonomy.ProofExecution20261113.OriginalActualWeakFrameComparisonsHaveFourStrongOrdersAtEveryCommonPhysicalLift

private theorem contOnSubset {E : Type} [NormedAddCommGroup E] {B : Set V}
    (f : B →ᵇ E) (g : V → E) (hg : ∀ z, ∀ hz : z ∈ B, g z = f ⟨z,hz⟩) :
    ContinuousOn g B := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have he : B.domRestrict g = ⇑f := funext fun z => hg z z.property
  rw [he]
  exact f.continuous

private theorem matrixCont {K : Set V} (f : K →ᵇ Matrix2) :
    ContinuousOn (onAmbient f) (interior K) :=
  (contOnSubset f (onAmbient f) (fun _ hz => dite_eq_left hz)).mono interior_subset

private theorem matrixAgree {K : Set V} {g : V → Matrix2} {f : K →ᵇ Matrix2}
    (h : MatrixRep K g f) :
    onAmbient f =ᵐ[(volume : Measure V).restrict (interior K)] g := by
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet,
    ae_restrict_of_ae_restrict_of_subset interior_subset h] with z hz he
  exact (show onAmbient f z = f ⟨z,interior_subset hz⟩ from
    dite_eq_left (interior_subset hz)).trans (he (interior_subset hz))

theorem the_true_weak_transition_and_the_two_actual_color_slot_families_already_supply_every_strong_row :
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (b : OrthonormalBasis (Fin 3) ℝ E) (k : ℕ) (B : Set V), B ⊆ Metric.ball (0 : V) 1 →
    let enc := fun f : Fin 4 → E => (WithLp.toLp 2
      (fun q : Fin 3 × Fin 4 => b.repr (f q.2) q.1) : C)
    let actual := fun (x : V) (a : ℕ → Fin 4 → V → E) (W : ℕ → Fin 4 → (↥B →ᵇ E)) =>
      (∀ n j, ∀ᵐ z ∂(volume : Measure V).restrict B,
        ∀ hz : z ∈ B, W n j ⟨z,hz⟩ = a n j z) ∧
      (∃ p : Fin 4 → (↥B →ᵇ E), ∀ j, Tendsto (fun n => W n j) atTop (𝓝 (p j))) ∧
      ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ B ∧
        let D := Metric.ball x r
        ∃ v : ℕ → Slots D, (∀ n, OrderedWeakJets D k (v n) ∧
          ((fun z => v n [] z) =ᵐ[(volume : Measure V).restrict D] fun z => enc (fun j => a n j z))) ∧
        ∀ l : List (Fin 4), l.length ≤ k → CauchySeq (fun n => v n l)
    let w := fun (W : ℕ → Fin 4 → (↥B →ᵇ E)) (j : Fin 4) n z =>
      if hz : z ∈ B then W n j ⟨z,hz⟩ else 0
    ∀ (R : E →L[ℝ] Matrix2) (F : OpenPartialHomeomorph V V)
      (O K : Set V) (τ : V → E →L[ℝ] E) (c : Fin 4 → V → E)
      (a a' : ℕ → Fin 4 → V → E) (W W' : ℕ → Fin 4 → (↥B →ᵇ E))
      (h : ℕ → V → Matrix2) (d : ℕ → Fin 4 → V → Matrix2) (L : OverlapWindowLimit K)
      (x : V),
      ContDiffOn ℝ ∞ F F.source → ContDiffOn ℝ ∞ F.symm F.target →
      IsOpen O → closure O ⊆ B → closure O ⊆ F.source → F '' closure O ⊆ B →
      K ⊆ O → x ∈ interior K →
      ContDiffOn ℝ ∞ τ F.source → (∀ j, ContDiffOn ℝ ∞ (c j) F.source) →
      actual x a W → actual (F x) a' W' →
      OverlapWindowLimitOf h d L →
      let μ := (volume : Measure V).restrict O
      let P := fun (i j : Fin 4) z =>
        (fderiv ℝ (fun u => F u) z (EuclideanSpace.single i (1 : ℝ))).ofLp j
      (∀ n, MemLp (h n) ⊤ μ ∧
        ∀ i, MemLp (d n i) ⊤ μ ∧ overlapWeakDerivative O (h n) (d n i) i) →
      (∀ n i, ∀ᵐ z ∂μ, d n i z =
        h n z * R (τ z (∑ j : Fin 4, P i j z • a' n j (F z)) + c i z) -
          R (a n i z) * h n z) →
      StrongWithRowsAt k x (fun n => onAmbient (L.rep n)) ∧
        ∀ j, StrongReadAt k x (fun n z => R (w W j n z)) := by
  intro E _ _ _ b k B hB enc actual w R F O K τ c a a' W W' h d L x
    hF hi hO hOB hOS hFB hK hx ht hc ha ha' hL μ P hm he
  have hIO : interior K ⊆ O := interior_subset.trans hK
  have hIC : interior K ⊆ closure O := hIO.trans subset_closure
  have hIB := hIC.trans hOB
  have hIS := hIC.trans hOS
  have hIF : MapsTo F (interior K) B := fun z hz => hFB ⟨z,hIC hz,rfl⟩
  have hUnit : O ⊆ Metric.ball (0 : V) 1 := subset_closure.trans (hOB.trans hB)
  have hread (y : V) (a₀ : ℕ → Fin 4 → V → E) (U : ℕ → Fin 4 → (↥B →ᵇ E))
      (hu : actual y a₀ U) :
      (∀ j, StrongReadAt k y (w U j)) ∧
      ∀ j, StrongReadAt k y (fun n z => R (w U j n z)) := by
    obtain ⟨hrep, ⟨p, hp⟩, r, hr, hb, v, hv, hw⟩ := hu
    have hs := the_actual_bounded_continuous_coulomb_fields_and_every_continuous_read_keep_all_original_words
      b k y B a₀ U p hrep hp r hr hb hB v hv hw
    exact ⟨hs.1, hs.2 R⟩
  have hA := hread x a W ha
  have hA' := hread (F x) a' W' ha'
  refine ⟨?_, hA.2⟩
  let H := fun n => onAmbient (L.rep n)
  let D := fun n i => onAmbient (L.firstRep n i)
  have hH (n) : ContinuousOn (H n) (interior K) := matrixCont _
  have hD (n i) : ContinuousOn (D n i) (interior K) := matrixCont _
  have eH (n) : H n =ᵐ[(volume : Measure V).restrict (interior K)] h n :=
    matrixAgree (hL.1 n)
  have eD (n i) : D n i =ᵐ[(volume : Measure V).restrict (interior K)] d n i :=
    matrixAgree (hL.2.1 n i)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    ((measure_mono (hUnit.trans Metric.ball_subset_closedBall)).trans_lt
      (isCompact_closedBall (0 : V) 1).measure_lt_top).ne
  have hder (n) :=
    a_continuous_pair_and_its_continuous_first_weak_rows_already_recover_the_actual_matrix_derivative
      O (interior K) (h n) (d n) (H n) (D n) isOpen_interior hIO (hm n).1
      (fun i => ⟨((hm n).2 i).1.mono_exponent le_top, ((hm n).2 i).2⟩)
      (hH n) (hD n) (eH n) (eD n)
  have hlim : Tendsto L.rep atTop (𝓝 L.value) := hL.2.2.1
  obtain ⟨M, hM, hb⟩ := (Metric.isBounded_range_of_tendsto L.rep hlim).exists_pos_norm_le
  have hval (n z) (hz : z ∈ interior K) : H n z = L.rep n ⟨z,interior_subset hz⟩ :=
    dite_eq_left (interior_subset hz)
  have hbound : ∀ n, ∀ z ∈ interior K, ‖H n z‖ ≤ M := by
    intro n z hz
    rw [hval n z hz]
    exact ((L.rep n).norm_coe_le_norm _).trans (hb _ (mem_range_self n))
  have hseq : ∀ z ∈ interior K, CauchySeq (fun n => H n z) := by
    intro z hz
    let y : K := ⟨z, interior_subset hz⟩
    have heq : (fun n => H n z) = (fun n => L.rep n y) := funext fun n => hval n z hz
    rw [heq]
    exact (((continuous_eval_const y).tendsto L.value).comp hlim).cauchySeq
  refine (the_physical_change_of_chart_and_both_coulomb_rows_give_the_full_strong_matrix_transition
    k x (hUnit (hIO hx))).2 R F (interior K) τ c (w W) (w W') H hF hi isOpen_interior hx
      hIS ht hc hA.1 hA'.1 (fun n => (hder n).1) ⟨M, hM.le, hbound⟩ hseq ?_
  obtain ⟨_, _, _, hpull, hP, _⟩ :=
    one_smooth_four_dimensional_overlap_pulls_back_the_actual_null_sets_lp_rows_and_weighted_test_limits
      F O hF hi hO hUnit hOS
  have hw (U : ℕ → Fin 4 → (↥B →ᵇ E)) (j n z) (hz : z ∈ B) :
      w U j n z = U n j ⟨z,hz⟩ := dite_eq_left hz
  have hcw (U : ℕ → Fin 4 → (↥B →ᵇ E)) (j n) : ContinuousOn (w U j n) B :=
    contOnSubset (U n j) _ (hw U j n)
  have htarget (n j) : ∀ᵐ z ∂μ, ∀ hz : F z ∈ B, W' n j ⟨F z,hz⟩ = a' n j (F z) :=
    hpull (fun y => ∀ hy : y ∈ B, W' n j ⟨y,hy⟩ = a' n j y)
      (ae_restrict_of_ae_restrict_of_subset hFB (ha'.1 n j))
  let rhs := fun (n : ℕ) (i : Fin 4) z =>
    H n z * R (τ z (∑ j : Fin 4, P i j z • w W' j n (F z)) + c i z) -
      R (w W i n z) * H n z
  have hrhs (n i) : ContinuousOn (rhs n i) (interior K) := by
    have hs : ContinuousOn (fun z => ∑ j : Fin 4, P i j z • w W' j n (F z)) (interior K) := by
      refine continuousOn_finsetSum _ fun j _ => ?_
      have hpc : ContinuousOn (P i j) (interior K) := (hP i j).1.mono hIC
      exact hpc.smul ((hcw W' j n).comp (hF.continuousOn.mono hIS) hIF)
    exact ((hH n).mul (R.continuous.comp_continuousOn
      (((ht.continuousOn.mono hIS).clm_apply hs).add ((hc i).continuousOn.mono hIS)))).sub
      ((R.continuous.comp_continuousOn ((hcw W i n).mono hIB)).mul (hH n))
  have hrow (n i) : D n i =ᵐ[(volume : Measure V).restrict (interior K)] rhs n i := by
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet, eD n i, eH n,
      ae_restrict_of_ae_restrict_of_subset hIO (he n i),
      ae_restrict_of_ae_restrict_of_subset hIB (ha.1 n i),
      ae_restrict_of_ae_restrict_of_subset hIO (ae_all_iff.mpr (htarget n))]
      with z hz hd hh heq haeq hbeq
    have hw' (j) : w W' j n (F z) = a' n j (F z) :=
      (hw W' j n (F z) (hIF hz)).trans (hbeq j (hIF hz))
    have hs : (∑ j : Fin 4, P i j z • w W' j n (F z)) =
        ∑ j : Fin 4, P i j z • a' n j (F z) :=
      Finset.sum_congr rfl fun j _ => congrArg (fun u : E => P i j z • u) (hw' j)
    dsimp only [rhs]
    rw [hd, hh, hs, hw W i n z (hIB hz), haeq (hIB hz)]
    exact heq
  filter_upwards [isOpen_interior.mem_nhds hx] with z hz
  intro n i
  exact ((hder n).2.2 i z hz).trans
    (Measure.eqOn_of_ae_eq (hrow n i) (hD n i) (hrhs n i)
      (by rw [isOpen_interior.interior_eq]; exact subset_closure) hz)

end KnotHolonomy.ProofExecution20261113.OriginalActualWeakFrameComparisonsHaveFourStrongOrdersAtEveryCommonPhysicalLift
