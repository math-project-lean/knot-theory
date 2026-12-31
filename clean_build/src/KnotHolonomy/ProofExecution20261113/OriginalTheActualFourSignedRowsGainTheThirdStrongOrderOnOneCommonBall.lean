import KnotHolonomy.ProofExecution20261113.OriginalTheSameSignedResidualGainsItsThirdStrongOrderFromTheActualLowerProducts
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 96000000
set_option maxRecDepth 50000
set_option synthInstance.maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff BigOperators Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (E4 Flat OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (G4 I signedPrincipal)
open OriginalTheSameSignedResidualGainsItsThirdStrongOrderFromTheActualLowerProducts
local notation "C₀" => EuclideanSpace ℝ (Fin 3 × Fin 4)

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualFourSignedRowsGainTheThirdStrongOrderOnOneCommonBall

/-- Choose the inverse tolerance window before fixing a row. Only continuity
at the normalized centre is needed for the inverse. -/
private theorem common_inverse_window
    (x₀ : E4) (O : Set E4) (hO : O ∈ 𝓝 x₀)
    (G : E4 → G4) (hG : ContinuousOn G O) (hcenter : G x₀ = 1)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ Metric.ball x₀ R ⊆ O ∧
      ∀ x ∈ Metric.ball x₀ R, ∀ i j : Fin 4, |(1 : G4) i j - (G x)⁻¹ i j| ≤ δ := by
  have hscalar : ContinuousAt (Ring.inverse : ℝ → ℝ) (1 : ℝ) := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ one_ne_zero
  have hmatrix : ContinuousAt (Inv.inv : G4 → G4) (G x₀) := by
    rw [hcenter]
    exact continuousAt_matrix_inv (1 : G4) (by simpa only [Matrix.det_one] using hscalar)
  have hinv : ContinuousAt (fun z => (G z)⁻¹) x₀ :=
    hmatrix.comp (hG.continuousAt hO)
  have hentry (i j : Fin 4) :
      ∀ᶠ z in 𝓝 x₀, |(1 : G4) i j - (G z)⁻¹ i j| ≤ δ := by
    have heval : ContinuousAt (fun z => (G z)⁻¹ i j) x₀ :=
      (continuous_id.matrix_elem i j).continuousAt.comp hinv
    have hc : ContinuousAt (fun z => |(1 : G4) i j - (G z)⁻¹ i j|) x₀ :=
      (continuousAt_const.sub heval).abs
    have hlt : |(1 : G4) i j - (G x₀)⁻¹ i j| < δ := by
      simpa only [hcenter, inv_one, sub_self, abs_zero] using hδ
    have hnear : ∀ᶠ z in 𝓝 x₀, |(1 : G4) i j - (G z)⁻¹ i j| < δ :=
      hc.eventually (Iio_mem_nhds hlt)
    exact hnear.mono fun _ hz => hz.le
  have hall : ∀ᶠ z in 𝓝 x₀, ∀ i j : Fin 4, |(1 : G4) i j - (G z)⁻¹ i j| ≤ δ :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (hentry i))
  have hboth : O ∩ {z | ∀ i j : Fin 4, |(1 : G4) i j - (G z)⁻¹ i j| ≤ δ} ∈ 𝓝 x₀ :=
    inter_mem hO hall
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp hboth
  exact ⟨R, hR, fun _ hz => (hsub hz).1, fun _ hz => (hsub hz).2⟩

/-- The same representative is used for the zeroth-order pointwise bounds,
pointwise convergence, and all four real coordinate reads on the product ball. -/
private theorem restrict_product_input
    (O W : Set E4) (hWO : W ⊆ O)
    (v : ℕ → Slots O) (X : Fin 4 → ℕ → E4 → ℝ)
    (A : ℝ) (hA : 0 ≤ A)
    (hjet : ∀ n, OrderedWeakJets O 3 (v n))
    (hread : ∀ n, ∀ᵐ z ∂Flat O, ∀ p : Fin 3 × Fin 4,
      (v n [] z).ofLp p = X p.2 n z)
    (hseq : ∀ u : List (Fin 4), u.length ≤ 2 → CauchySeq (fun n => v n u))
    (hpoint : ∀ᵐ z ∂Flat O, (∀ n, ‖v n [] z‖ ≤ A) ∧ CauchySeq (fun n => v n [] z)) :
    let w : ℕ → Slots W := fun n u => physicalRestriction O W hWO (v n u)
    (∀ n, OrderedWeakJets W 2 (w n)) ∧
    (∀ u : List (Fin 4), u.length ≤ 2 → CauchySeq (fun n => w n u)) ∧
    (∃ L : ℝ, 0 ≤ L ∧ ∀ᵐ z ∂Flat W,
      (∀ n, ‖w n [] z‖ ≤ L) ∧ CauchySeq (fun n => w n [] z)) ∧
    (∀ n, ∀ᵐ z ∂Flat W, ∀ p : Fin 3 × Fin 4, (w n [] z).ofLp p = X p.2 n z) := by
  intro w
  have hle : Flat W ≤ Flat O := Measure.restrict_mono hWO le_rfl
  have hsame (n : ℕ) : (fun z => w n [] z) =ᵐ[Flat W] fun z => v n [] z :=
    same_physical_restriction_has_the_literal_read O W hWO (v n [])
  refine ⟨?_, ?_, ⟨A, hA, ?_⟩, ?_⟩
  · intro n
    exact same_actual_ordered_weak_jets_restrict_to_the_smaller_patch O W hWO 2 (v n)
      (same_original_ordered_weak_jets_restrict_in_order O 2 3 (by decide) (v n) (hjet n))
  · intro u hu
    exact (physicalRestriction O W hWO).uniformContinuous.comp_cauchySeq (hseq u hu)
  · have hall : ∀ᵐ z ∂Flat W, ∀ n, w n [] z = v n [] z :=
      ae_all_iff.mpr hsame
    filter_upwards [hall, ae_mono hle hpoint] with z hz hp
    have he : (fun n => w n [] z) = fun n => v n [] z := funext hz
    refine ⟨fun n => ?_, by rw [he]; exact hp.2⟩
    rw [hz n]
    exact hp.1 n
  · intro n
    filter_upwards [hsame n, ae_mono hle (hread n)] with z hz hr
    intro p
    rw [hz]
    exact hr p

/-- Transfer the signed equation through restriction and identify every
product in its finite sum with the actual lower rows on the larger ball. -/
private theorem identify_restricted_row
    (O W D : Set E4) (hDO : D ⊆ O) (hDW : D ⊆ W)
    (G : E4 → G4) (ε : ℝ) (weight : Fin 4 → E4 → ℝ)
    (h : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ)
    (X : Fin 4 → Fin 4 → E4 → ℝ)
    (H : Fin 4 → Fin 4 → Slots W) (Y : Fin 4 → Slots W)
    (hH : ∀ s a, ∀ᵐ z ∂Flat W, ∀ p : Fin 3 × Fin 4,
      (H s a [] z).ofLp p = h s a p.2 z)
    (hY : ∀ s, ∀ᵐ z ∂Flat W, ∀ p : Fin 3 × Fin 4, (Y s [] z).ofLp p = X s p.2 z)
    (v : Slots O)
    (hrow : (fun z => ∑ j : Fin 4, signedPrincipal (G z) ε j (v [j] z)) =ᵐ[Flat O]
      (fun z => WithLp.toLp 2 (fun p : I => weight p.2 z *
        ∑ s, ∑ i, h s p.2 i z * X s i z) : E4 → C₀)) :
    (fun z => ∑ j : Fin 4, signedPrincipal (G z) ε j
      (physicalRestriction O D hDO (v [j]) z)) =ᵐ[Flat D]
      (fun z => WithLp.toLp 2 (fun p : I => weight p.2 z *
        ∑ s, ∑ i : Fin 4, (H s p.2 [] z).ofLp (0, i) * (Y s [] z).ofLp (0, i)) :
        E4 → C₀) := by
  have hle : Flat D ≤ Flat W := Measure.restrict_mono hDW le_rfl
  have hbase : Flat D ≤ Flat O := Measure.restrict_mono hDO le_rfl
  have hj : ∀ᵐ z ∂Flat D, ∀ j : Fin 4, physicalRestriction O D hDO (v [j]) z = v [j] z :=
    ae_all_iff.mpr fun j => same_physical_restriction_has_the_literal_read O D hDO (v [j])
  have hh : ∀ᵐ z ∂Flat W, ∀ s a, ∀ p : Fin 3 × Fin 4,
      (H s a [] z).ofLp p = h s a p.2 z :=
    ae_all_iff.mpr fun s => ae_all_iff.mpr (hH s)
  have hy : ∀ᵐ z ∂Flat W, ∀ s, ∀ p : Fin 3 × Fin 4, (Y s [] z).ofLp p = X s p.2 z :=
    ae_all_iff.mpr hY
  filter_upwards [hj, ae_mono hbase hrow, ae_mono hle hh, ae_mono hle hy]
    with z hjz hrz hhz hyz
  have heq :
      (∑ j : Fin 4, signedPrincipal (G z) ε j (physicalRestriction O D hDO (v [j]) z)) =
      ∑ j : Fin 4, signedPrincipal (G z) ε j (v [j] z) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hjz j]
  refine heq.trans (hrz.trans ?_)
  apply congrArg (WithLp.toLp 2 : (I → ℝ) → C₀)
  funext p
  apply congrArg (fun t : ℝ => weight p.2 z * t)
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg₂ (· * ·) (hhz s p.2 (0, i)).symm (hyz s (0, i)).symm

theorem the_actual_four_signed_rows_gain_the_third_strong_order_on_one_common_ball :
  ∀ (x₀ : E4) (r : ℝ), 0 < r →
    let O := Metric.ball x₀ r
    Metric.closedBall x₀ r ⊆ Metric.ball (0 : E4) 1 →
    O ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi} →
    ∀ G : E4 → G4, G x₀ = 1 → ContDiffOn ℝ ∞ G O → (∀ x ∈ O, (G x).PosDef) →
    ∀ ε : ℝ, |ε| = 1 →
    ∀ weight : Fin 4 → E4 → ℝ, (∀ a, ContDiffOn ℝ ∞ (weight a) O) →
    ∀ (X : Fin 4 → Fin 4 → ℕ → E4 → ℝ)
      (h : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → E4 → ℝ),
    let f := fun (l a : Fin 4) (n : ℕ) (z : E4) => ∑ s, ∑ i, h l s a i n z * X s i n z
    ∀ (A : ℝ) (v : Fin 4 → ℕ → Slots O), 0 ≤ A →
    (∀ l,
      (∀ n, OrderedWeakJets O 3 (v l n) ∧
        (∀ᵐ z ∂Flat O, ∀ p : Fin 3 × Fin 4, (v l n [] z).ofLp p = X l p.2 n z) ∧
        (fun z => ∑ j : Fin 4, signedPrincipal (G z) ε j (v l n [j] z)) =ᵐ[Flat O]
          (fun z => WithLp.toLp 2 (fun p : I => weight p.2 z * f l p.2 n z) : E4 → C₀)) ∧
      (∀ u : List (Fin 4), u.length ≤ 2 → CauchySeq (fun n => v l n u)) ∧
      ∀ᵐ z ∂Flat O, (∀ n, ‖v l n [] z‖ ≤ A) ∧ CauchySeq (fun n => v l n [] z)) →
    (∃ t : ℝ, 0 < t ∧ t < r ∧ ∀ s' : ℝ, 0 < s' → s' < t →
      let W := Metric.ball x₀ s'
      ∀ l s a : Fin 4, ∃ jets : ℕ → Slots W,
        (∀ n, OrderedWeakJets W 2 (jets n) ∧
          ∀ᵐ z ∂Flat W, ∀ p : Fin 3 × Fin 4,
            (jets n [] z).ofLp p = h l s a p.2 n z) ∧
        (∀ u : List (Fin 4), u.length ≤ 2 → CauchySeq (fun n => jets n u)) ∧
        (∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ z ∂Flat W,
          (∀ n, ‖jets n [] z‖ ≤ K) ∧ CauchySeq (fun n => jets n [] z))) →
    ∃ d : ℝ, 0 < d ∧ d < r ∧
      let P := Metric.ball x₀ d
      ∀ l, ∃ v' : ℕ → Slots P,
        (∀ n, OrderedWeakJets P 3 (v' n) ∧
          ∀ u : List (Fin 4), u.length ≤ 1 →
            (fun z => v' n u z) =ᵐ[Flat P] (fun z => v l n u z)) ∧
        ∀ u : List (Fin 4), u.length ≤ 3 → CauchySeq (fun n => v' n u) := by
  intro x₀ r hr O hunit hbox G hcenter hG hpos ε hε weight hw X h f A v hA hv hlower
  obtain ⟨δ, hδ, _, hgain⟩ :=
    the_same_signed_residual_gains_its_third_strong_order_from_the_actual_lower_products
  obtain ⟨R, hR, hRO, hclose⟩ :=
    common_inverse_window x₀ O (Metric.ball_mem_nhds x₀ hr) G hG.continuousOn hcenter δ hδ
  let U := Metric.ball x₀ R
  have hmetric : ∀ x ∈ U, (G x).PosDef ∧ ∀ i j : Fin 4, |(1 : G4) i j - (G x)⁻¹ i j| ≤ δ :=
    fun x hx => ⟨hpos x (hRO hx), hclose x hx⟩
  have hsign : ε = 1 ∨ ε = -1 := by
    rcases le_total 0 ε with hp | hn
    · exact Or.inl ((abs_of_nonneg hp).symm.trans hε)
    · exact Or.inr (neg_eq_iff_eq_neg.mp ((abs_of_nonpos hn).symm.trans hε))
  obtain ⟨t, ht, htr, hl⟩ := hlower
  obtain ⟨s', hs, hsmin⟩ := exists_between (lt_min ht hR)
  have hst : s' < t := hsmin.trans_le (min_le_left _ _)
  have hsR : s' < R := hsmin.trans_le (min_le_right _ _)
  obtain ⟨b, hb, hbs⟩ := exists_between hs
  obtain ⟨d, hd, hdb⟩ := exists_between hb
  let W := Metric.ball x₀ s'
  let D := Metric.ball x₀ b
  let P := Metric.ball x₀ d
  have hclosed : Metric.closedBall x₀ s' ⊆ U := Metric.closedBall_subset_ball hsR
  have hWU : closure W ⊆ U := Metric.closure_ball_subset_closedBall.trans hclosed
  have hWO : W ⊆ O := Metric.ball_subset_closedBall.trans (hclosed.trans hRO)
  have hDW : D ⊆ W := Metric.ball_subset_ball hbs.le
  have hDO : D ⊆ O := hDW.trans hWO
  have hPD : closure P ⊆ D :=
    Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball hdb)
  have hle : Flat P ≤ Flat D := Measure.restrict_mono (subset_closure.trans hPD) le_rfl
  have hchart : Metric.closedBall x₀ s' ⊆
      {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi} :=
    hclosed.trans (hRO.trans hbox)
  have hball : Metric.closedBall x₀ s' ⊆ Metric.ball (0 : E4) 1 :=
    hclosed.trans (hRO.trans (Metric.ball_subset_closedBall.trans hunit))
  let Y : Fin 4 → ℕ → Slots W :=
    fun s n u => physicalRestriction O W hWO (v s n u)
  have hY (s : Fin 4) :=
    restrict_product_input O W hWO (v s) (X s) A hA
      (fun n => ((hv s).1 n).1) (fun n => ((hv s).1 n).2.1)
      (hv s).2.1 (hv s).2.2
  have hYread (n : ℕ) (s : Fin 4) : ∀ᵐ z ∂Flat W, ∀ p : Fin 3 × Fin 4,
      (Y s n [] z).ofLp p = X s p.2 n z :=
    (hY s).2.2.2 n
  let good := fun w : ℕ → Slots W =>
    (∀ n, OrderedWeakJets W 2 (w n)) ∧
    (∀ u : List (Fin 4), u.length ≤ 2 → CauchySeq (fun n => w n u)) ∧
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᵐ z ∂Flat W,
      (∀ n, ‖w n [] z‖ ≤ L) ∧ CauchySeq (fun n => w n [] z)
  have hYgood (s : Fin 4) : good (Y s) :=
    ⟨(hY s).1, (hY s).2.1, (hY s).2.2.1⟩
  refine ⟨d, hd, hdb.trans (hbs.trans (hst.trans htr)), fun l => ?_⟩
  choose H hH using hl s' hs hst l
  have hHgood (s a : Fin 4) : good (H s a) :=
    ⟨fun n => ((hH s a).1 n).1, (hH s a).2⟩
  have hHread (n : ℕ) (s a : Fin 4) : ∀ᵐ z ∂Flat W, ∀ p : Fin 3 × Fin 4,
      (H s a n [] z).ofLp p = h l s a p.2 n z :=
    ((hH s a).1 n).2
  let u : ℕ → Slots D := fun n w => physicalRestriction O D hDO (v l n w)
  have hu (n : ℕ) : OrderedWeakJets D 1 (u n) :=
    same_actual_ordered_weak_jets_restrict_to_the_smaller_patch O D hDO 1 (v l n)
      (same_original_ordered_weak_jets_restrict_in_order O 1 3 (by decide)
        (v l n) ((hv l).1 n).1)
  have hzero : CauchySeq (fun n => u n []) :=
    (physicalRestriction O D hDO).uniformContinuous.comp_cauchySeq
      ((hv l).2.1 [] (by decide))
  have hrow (n : ℕ) :
      (fun z => ∑ j : Fin 4, signedPrincipal (G z) ε j (u n [j] z)) =ᵐ[Flat D]
        (fun z => WithLp.toLp 2 (fun p : I => weight p.2 z *
          ∑ s, ∑ i : Fin 4, (H s p.2 n [] z).ofLp (0, i) * (Y s n [] z).ofLp (0, i)) :
          E4 → C₀) :=
    identify_restricted_row O W D hDO hDW G ε weight
      (fun s a i => h l s a i n) (fun s i => X s i n)
      (fun s a => H s a n) (fun s => Y s n) (hHread n) (hYread n)
      (v l n) ((hv l).1 n).2.2
  obtain ⟨v', hv', hsame, _, hseq⟩ :=
    hgain x₀ s' hs hchart hball b hb hbs H Y hHgood hYgood U Metric.isOpen_ball hWU
      weight (fun a => (hw a).mono hRO) (hRO.trans hbox) G ε hsign (hG.mono hRO)
      hmetric P Metric.isOpen_ball hPD u hu hrow hzero
  refine ⟨v', ?_, fun w hw' => (hseq w hw').1⟩
  intro n
  refine ⟨hv' n, ?_⟩
  intro w hw'
  exact (hsame n w hw').trans
    (ae_mono hle (same_physical_restriction_has_the_literal_read O D hDO (v l n w)))

private theorem checkedExpected :
  ∀ (x₀ : E4) (r : ℝ), 0 < r →
    let O := Metric.ball x₀ r
    Metric.closedBall x₀ r ⊆ Metric.ball (0 : E4) 1 →
    O ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi} →
    ∀ G : E4 → G4, G x₀ = 1 → ContDiffOn ℝ ∞ G O → (∀ x ∈ O, (G x).PosDef) →
    ∀ ε : ℝ, |ε| = 1 →
    ∀ weight : Fin 4 → E4 → ℝ, (∀ a, ContDiffOn ℝ ∞ (weight a) O) →
    ∀ (X : Fin 4 → Fin 4 → ℕ → E4 → ℝ)
      (h : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → E4 → ℝ),
    let f := fun (l a : Fin 4) (n : ℕ) (z : E4) => ∑ s, ∑ i, h l s a i n z * X s i n z
    ∀ (A : ℝ) (v : Fin 4 → ℕ → Slots O), 0 ≤ A →
    (∀ l,
      (∀ n, OrderedWeakJets O 3 (v l n) ∧
        (∀ᵐ z ∂Flat O, ∀ p : Fin 3 × Fin 4, (v l n [] z).ofLp p = X l p.2 n z) ∧
        (fun z => ∑ j : Fin 4, signedPrincipal (G z) ε j (v l n [j] z)) =ᵐ[Flat O]
          (fun z => WithLp.toLp 2 (fun p : I => weight p.2 z * f l p.2 n z) : E4 → C₀)) ∧
      (∀ u : List (Fin 4), u.length ≤ 2 → CauchySeq (fun n => v l n u)) ∧
      ∀ᵐ z ∂Flat O, (∀ n, ‖v l n [] z‖ ≤ A) ∧ CauchySeq (fun n => v l n [] z)) →
    (∃ t : ℝ, 0 < t ∧ t < r ∧ ∀ s' : ℝ, 0 < s' → s' < t →
      let W := Metric.ball x₀ s'
      ∀ l s a : Fin 4, ∃ jets : ℕ → Slots W,
        (∀ n, OrderedWeakJets W 2 (jets n) ∧
          ∀ᵐ z ∂Flat W, ∀ p : Fin 3 × Fin 4,
            (jets n [] z).ofLp p = h l s a p.2 n z) ∧
        (∀ u : List (Fin 4), u.length ≤ 2 → CauchySeq (fun n => jets n u)) ∧
        (∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ z ∂Flat W,
          (∀ n, ‖jets n [] z‖ ≤ K) ∧ CauchySeq (fun n => jets n [] z))) →
    ∃ d : ℝ, 0 < d ∧ d < r ∧
      let P := Metric.ball x₀ d
      ∀ l, ∃ v' : ℕ → Slots P,
        (∀ n, OrderedWeakJets P 3 (v' n) ∧
          ∀ u : List (Fin 4), u.length ≤ 1 →
            (fun z => v' n u z) =ᵐ[Flat P] (fun z => v l n u z)) ∧
        ∀ u : List (Fin 4), u.length ≤ 3 → CauchySeq (fun n => v' n u) := the_actual_four_signed_rows_gain_the_third_strong_order_on_one_common_ball

end KnotHolonomy.ProofExecution20261113.OriginalTheActualFourSignedRowsGainTheThirdStrongOrderOnOneCommonBall
