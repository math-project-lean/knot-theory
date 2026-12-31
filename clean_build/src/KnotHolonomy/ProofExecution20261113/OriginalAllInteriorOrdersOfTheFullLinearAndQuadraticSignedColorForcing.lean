import KnotHolonomy.ProofExecution20261113.OriginalStrongOrderedWeakJetsOfTheActualVariableBilinearProductOnEverySmallerBall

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
open OriginalStrongOrderedWeakJetsOfTheActualVariableBilinearProductOnEverySmallerBall
set_option maxHeartbeats 215000000
set_option maxRecDepth 57000

namespace KnotHolonomy.ProofExecution20261113.OriginalAllInteriorOrdersOfTheFullLinearAndQuadraticSignedColorForcing

private theorem constant_test_integral
    (O : Set V) (e : C) (d : V) (φ : V → C)
    (hp : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ O) :
    (∫ x in O, inner ℝ e (fderiv ℝ φ x d)) = 0 := by
  let H : V → C := fun _ => e
  have hh : ContDiff ℝ ∞ H := contDiff_const
  have hφ' : Continuous (fun x => fderiv ℝ φ x d) :=
    (hp.continuous_fderiv (by simp)).clm_apply continuous_const
  have hH' : Continuous (fun x => fderiv ℝ H x d) :=
    (hh.continuous_fderiv (by simp)).clm_apply continuous_const
  have hc' : HasCompactSupport (fun x => fderiv ℝ φ x d) :=
    hc.of_isClosed_subset isClosed_closure
      ((tsupport_comp_subset (g := fun L : V →L[ℝ] C => L d) rfl _).trans
        (tsupport_fderiv_subset ℝ))
  have hint {r s : V → C} (hr : Continuous r) (hs : Continuous s)
      (hcs : HasCompactSupport s) :
      Integrable (fun x => inner ℝ (r x) (s x)) (volume : Measure V) :=
    (hr.inner hs).integrable_of_hasCompactSupport <| hcs.mono fun x hx => by
      by_contra h
      exact hx (by simp [Function.notMem_support.mp h])
  have hparts := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := innerSL ℝ) (v := d) (f := H) (g := φ)
    (hint hH' hp.continuous hc) (hint hh.continuous hφ' hc')
    (hint hh.continuous hp.continuous hc)
    (fun z _ => hh.differentiable (by simp) z)
    (fun z _ => hp.differentiable (by simp) z)
  change (∫ x, inner ℝ (H x) (fderiv ℝ φ x d)) =
    -(∫ x, inner ℝ (fderiv ℝ H x d) (φ x)) at hparts
  have hr : (∫ x in O, inner ℝ (H x) (fderiv ℝ φ x d)) =
      ∫ x, inner ℝ (H x) (fderiv ℝ φ x d) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [fderiv_of_notMem_tsupport ℝ (show x ∉ tsupport φ from fun h => hx (hsub h))]
      simp
  change (∫ x in O, inner ℝ (H x) (fderiv ℝ φ x d)) = 0
  rw [hr, hparts]
  simp [H]

private theorem constant_color_jet
    (O : Set V) (hO : volume O < ⊤) (k : ℕ) (e : C) :
    ∃ c : Slots O, OrderedWeakJets O k c ∧
      ((fun x => c [] x) =ᵐ[(volume : Measure V).restrict O] fun _ => e) := by
  let μ := (volume : Measure V).restrict O
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hO.ne
  let value : List (Fin 4) → C := fun l => if l = [] then e else 0
  have hm (l : List (Fin 4)) : MemLp (fun _ : V => value l) 2 μ :=
    memLp_const (value l)
  let c : Slots O := fun l => (hm l).toLp (fun _ => value l)
  have hread (l : List (Fin 4)) :
      (fun x => c l x) =ᵐ[μ] fun _ => value l :=
    (hm l).coeFn_toLp
  refine ⟨c, ?_, hread []⟩
  intro l i _ φ hp hc hs
  let d : V := EuclideanSpace.single i (1 : ℝ)
  have hl : (∫ x, inner ℝ (c (i :: l) x) (φ x) ∂μ) = 0 := by
    calc
      _ = ∫ _ : V, (0 : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hread (i :: l)] with x hx
        change c (i :: l) x = value (i :: l) at hx
        simp [hx, value]
      _ = 0 := by simp
  have hr : (∫ x, inner ℝ (c l x) (fderiv ℝ φ x d) ∂μ) = 0 := by
    refine Eq.trans ?_ (constant_test_integral O (value l) d φ hp hc hs)
    apply integral_congr_ae
    filter_upwards [hread l] with x hx
    change c l x = value l at hx
    simp only [hx]
  change (∫ x, inner ℝ (c (i :: l) x) (φ x) ∂μ) =
    -(∫ x, inner ℝ (c l x) (fderiv ℝ φ x d) ∂μ)
  rw [hl, hr, neg_zero]

private theorem smooth_postcomposition
    (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y) (U : Set V) (A : V → X) (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (fun x => L (A x)) U :=
  L.contDiff.comp_contDiffOn hA
private theorem lift_linear_coefficient
    (U : Set V) (A : V → C →L[ℝ] C) (hA : ContDiffOn ℝ ∞ A U) :
    ∃ (e : C) (B : V → C →L[ℝ] C →L[ℝ] C),
      ContDiffOn ℝ ∞ B U ∧ ∀ (x : V) (y : C), B x e y = A x y := by
  let j : Fin 3 × Fin 4 := (0, 0)
  let e : C := EuclideanSpace.single j (1 : ℝ)
  let ℓ : C →L[ℝ] ℝ := EuclideanSpace.proj j
  let L : (C →L[ℝ] C) →L[ℝ] C →L[ℝ] C →L[ℝ] C :=
    ContinuousLinearMap.smulRightL ℝ C (C →L[ℝ] C) ℓ
  have he : ℓ e = 1 := by
    change (EuclideanSpace.single j (1 : ℝ)) j = 1
    simp
  have hB : ContDiffOn ℝ ∞ (fun x => L (A x)) U :=
    smooth_postcomposition (C →L[ℝ] C) (C →L[ℝ] C →L[ℝ] C) L U A hA
  refine ⟨e, fun x => L (A x), hB, ?_⟩
  intro x y
  change (ℓ e) • A x y = A x y
  rw [he, one_smul]

private theorem sum_three_rows
    (D : Set V) (hD : IsCompact (closure D)) (k : ℕ)
    (p a b : ℕ → Slots D)
    (hp : ∀ n, OrderedWeakJets D k (p n))
    (ha : ∀ n, OrderedWeakJets D k (a n))
    (hb : ∀ n, OrderedWeakJets D k (b n))
    (hpc : ∀ l : List (Fin 4), l.length ≤ k → CauchySeq (fun n => p n l))
    (hac : ∀ l : List (Fin 4), l.length ≤ k → CauchySeq (fun n => a n l))
    (hbc : ∀ l : List (Fin 4), l.length ≤ k → CauchySeq (fun n => b n l)) :
    ∃ v : ℕ → Slots D, (∀ n, OrderedWeakJets D k (v n) ∧
      ((fun x => v n [] x) =ᵐ[(volume : Measure V).restrict D]
        fun x => p n [] x + a n [] x + b n [] x)) ∧
      ∀ l : List (Fin 4), l.length ≤ k → CauchySeq (fun n => v n l) := by
  let v : ℕ → Slots D := fun n l => p n l + a n l + b n l
  refine ⟨v, ?_, ?_⟩
  · intro n
    let z : Fin 3 → Slots D := ![p n, a n, b n]
    have hz : ∀ i, OrderedWeakJets D k (z i) := by
      intro i
      fin_cases i
      · exact hp n
      · exact ha n
      · exact hb n
    have hsum := same_finite_sum_of_original_twelve_coordinate_weak_jets D hD k z hz
    have heq : (fun l => ∑ i : Fin 3, z i l) = v n := by
      funext l
      rw [Fin.sum_univ_three]
      rfl
    rw [heq] at hsum
    refine ⟨hsum, ?_⟩
    filter_upwards [Lp.coeFn_add (p n [] + a n []) (b n []),
      Lp.coeFn_add (p n []) (a n [])] with x hx hy
    change (p n [] + a n [] + b n []) x = _
    simp only [hx, Pi.add_apply, hy]
  · intro l hl
    exact ((hpc l hl).add (hac l hl)).add (hbc l hl)

theorem the_same_linear_and_quadratic_corrections_preserve_every_actual_strong_order_of_the_projected_color_row :
  ∀ (x₀ : V) (R : ℝ), 0 < R →
    Metric.closedBall x₀ R ⊆ {x : V | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi} →
    Metric.closedBall x₀ R ⊆ Metric.ball (0 : V) 1 →
    let O := Metric.ball x₀ R
    let muO := (volume : Measure V).restrict O
    ∀ (r : ℝ), 0 < r → r < R →
    let D := Metric.ball x₀ r
    let muD := (volume : Measure V).restrict D
    ∀ (k : ℕ) (u p : ℕ → Slots O),
    (∀ n, OrderedWeakJets O k (u n) ∧ OrderedWeakJets O k (p n)) →
    (∀ l : List (Fin 4), l.length ≤ k →
      CauchySeq (fun n => u n l) ∧ CauchySeq (fun n => p n l)) →
    (∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂muO,
       (∀ n, ‖u n [] x‖ ≤ M) ∧ CauchySeq (fun n => u n [] x)) →
    ∀ (U : Set V), IsOpen U → closure O ⊆ U →
    ∀ (A : V → C →L[ℝ] C) (T : V → C →L[ℝ] C →L[ℝ] C),
    ContDiffOn ℝ ∞ A U → ContDiffOn ℝ ∞ T U →
    ∃ v : ℕ → Slots D, (∀ n, OrderedWeakJets D k (v n) ∧
      ((fun x => v n [] x) =ᵐ[muD] fun x => p n [] x + A x (u n [] x) + T x (u n [] x) (u n [] x))) ∧
      ∀ l : List (Fin 4), l.length ≤ k → CauchySeq (fun n => v n l) := by
  intro x₀ R hR hchart hunit O μO r hr hrR D μD k u p hw hc hb U hU hOU A T hA hT
  have hDO : D ⊆ O := Metric.ball_subset_ball hrR.le
  have hD : IsCompact (closure D) := by
    change IsCompact (closure (Metric.ball x₀ r))
    rw [closure_ball x₀ hr.ne']
    exact isCompact_closedBall x₀ r
  have hO : (volume : Measure V) O < ⊤ := by
    change volume (Metric.ball x₀ R) < ⊤
    exact measure_ball_lt_top
  obtain ⟨e, B, hB, hBe⟩ := lift_linear_coefficient U A hA
  obtain ⟨c, hcw, hce⟩ := constant_color_jet O hO k e
  obtain ⟨M, hM, hbound⟩ := hb
  have hlin : ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ x ∂μO,
      (∀ n, ‖c [] x‖ ≤ K ∧ ‖u n [] x‖ ≤ K) ∧
      CauchySeq (fun _ : ℕ => c [] x) ∧ CauchySeq (fun n => u n [] x) := by
    refine ⟨max M ‖e‖, hM.trans (le_max_left _ _), ?_⟩
    filter_upwards [hce, hbound] with x he hx
    change c [] x = e at he
    refine ⟨?_, cauchySeq_const _, hx.2⟩
    intro n
    refine ⟨?_, (hx.1 n).trans (le_max_left _ _)⟩
    rw [he]
    exact le_max_right _ _
  obtain ⟨a, ha, hac⟩ :=
    smooth_variable_bilinear_products_preserve_the_full_actual_order_of_bounded_strong_color_jets_in_the_interior
      x₀ R hR hchart hunit r hr hrR k (fun _ => c) u
      (fun n => ⟨hcw, (hw n).1⟩)
      (fun l hl => ⟨cauchySeq_const (c l), (hc l hl).1⟩)
      hlin U hU hOU B hB
  have heD : (fun x => c [] x) =ᵐ[μD] fun _ => e :=
    ae_mono (Measure.restrict_mono hDO le_rfl) hce
  have hAread (n : ℕ) :
      (fun x => a n [] x) =ᵐ[μD] fun x => A x (u n [] x) := by
    filter_upwards [(ha n).2, heD] with x hx he
    change a n [] x = B x (c [] x) (u n [] x) at hx
    change c [] x = e at he
    exact hx.trans (by rw [he, hBe])
  have hquad : ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ x ∂μO,
      (∀ n, ‖u n [] x‖ ≤ K ∧ ‖u n [] x‖ ≤ K) ∧
      CauchySeq (fun n => u n [] x) ∧ CauchySeq (fun n => u n [] x) := by
    refine ⟨M, hM, ?_⟩
    filter_upwards [hbound] with x hx
    exact ⟨fun n => ⟨hx.1 n, hx.1 n⟩, hx.2, hx.2⟩
  obtain ⟨b, hb', hbc⟩ :=
    smooth_variable_bilinear_products_preserve_the_full_actual_order_of_bounded_strong_color_jets_in_the_interior
      x₀ R hR hchart hunit r hr hrR k u u
      (fun n => ⟨(hw n).1, (hw n).1⟩)
      (fun l hl => ⟨(hc l hl).1, (hc l hl).1⟩)
      hquad U hU hOU T hT
  let q : ℕ → Slots D := fun n l => physicalRestriction O D hDO (p n l)
  have hq (n : ℕ) : OrderedWeakJets D k (q n) :=
    same_actual_ordered_weak_jets_restrict_to_the_smaller_patch O D hDO k (p n) (hw n).2
  have hqc (l : List (Fin 4)) (hl : l.length ≤ k) :
      CauchySeq (fun n => q n l) :=
    (physicalRestriction O D hDO).uniformContinuous.comp_cauchySeq (hc l hl).2
  have hqread (n : ℕ) :
      (fun x => q n [] x) =ᵐ[μD] fun x => p n [] x :=
    same_physical_restriction_has_the_literal_read O D hDO (p n [])
  obtain ⟨v, hv, hvc⟩ := sum_three_rows D hD k q a b
    hq (fun n => (ha n).1) (fun n => (hb' n).1) hqc hac hbc
  refine ⟨v, ?_, hvc⟩
  intro n
  refine ⟨(hv n).1, ?_⟩
  filter_upwards [(hv n).2, hqread n, hAread n, (hb' n).2] with x hx hp hax hbx
  change v n [] x = q n [] x + a n [] x + b n [] x at hx
  change q n [] x = p n [] x at hp
  change a n [] x = A x (u n [] x) at hax
  change b n [] x = T x (u n [] x) (u n [] x) at hbx
  exact hx.trans (by rw [hp, hax, hbx])

end KnotHolonomy.ProofExecution20261113.OriginalAllInteriorOrdersOfTheFullLinearAndQuadraticSignedColorForcing
