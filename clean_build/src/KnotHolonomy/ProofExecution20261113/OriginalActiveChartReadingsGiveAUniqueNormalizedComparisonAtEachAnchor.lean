import KnotHolonomy.ProofExecution20261113.OriginalAnchoredWeightsProduceOneNormalizedComparisonInTheTwoTrueFrames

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
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence
open OriginalGoodBallCoulombHasItsSameHolderFields (WholeWeakRow)
set_option maxHeartbeats 34000000
set_option maxRecDepth 18000
open OriginalAnchoredWeightsProduceOneNormalizedComparisonInTheTwoTrueFrames

namespace KnotHolonomy.ProofExecution20261113.OriginalActiveChartReadingsGiveAUniqueNormalizedComparisonAtEachAnchor

universe u

private theorem absentComparison
    (W : Set E4) (hW : IsOpen W)
    (a : E4 → ℝ) (ha : ∀ x ∈ W, a x = 0)
    (P : E4 → SU2 → Prop) (L R : E4 → SU2)
    (δ : ℝ) (hδ : 0 < δ) :
    let G := fun _ : E4 => (1 : SU2)
    let h := fun _ : E4 => (1 : Matrix2)
    let e := S4StereographicMetric.basis
    let ν := (volume : Measure E4).restrict W
    ContDiffOn ℝ 1 h W ∧
    (∀ x ∈ W, ‖h x - 1‖ < δ ∧
      ∀ k, ‖fderiv ℝ h x (e k)‖ < δ) ∧
    ∀ᵐ x ∂ν, a x ≠ 0 →
      (∀ g, P x g ↔ g = G x) ∧
      h x = (L x : Matrix2) * (G x : Matrix2) * (R x : Matrix2) := by
  intro G h e ν
  have hreg : ContDiffOn ℝ 1 h W := contDiffOn_const
  -- The comparison is globally constant even if the weight only vanishes on W.
  -- No identity involving L or R is needed outside the active set.
  have hzero : ∀ x : E4, fderiv ℝ h x = 0 := by
    intro x
    change fderiv ℝ (fun _ : E4 => (1 : Matrix2)) x = 0
    rw [fderiv_const_apply]
  refine ⟨hreg, ?_, ?_⟩
  · intro x _
    constructor
    · change ‖(1 : Matrix2) - 1‖ < δ
      rw [sub_self, norm_zero]
      exact hδ
    · intro k
      rw [hzero x, _root_.zero_apply, norm_zero]
      exact hδ
  · have hmem : ∀ᵐ x ∂ν, x ∈ W :=
      ae_restrict_mem hW.measurableSet
    filter_upwards [hmem] with x hx
    intro hne
    exact (hne (ha x hx)).elim

private theorem comparisonForOneLabel
    (W : Set E4) (hW : IsOpen W)
    (a : E4 → ℝ) (P : E4 → SU2 → Prop) (L R : E4 → SU2)
    (δ : ℝ) (hδ : 0 < δ) :
    let ν := (volume : Measure E4).restrict W
    let e := S4StereographicMetric.basis
    ((∀ x ∈ W, a x = 0) ∨
      ∃ (G : E4 → SU2) (h : E4 → Matrix2),
        (∀ x ∈ W, ContDiffAt ℝ 1 h x ∧ ‖h x - 1‖ < δ ∧
          ∀ k, ‖fderiv ℝ h x (e k)‖ < δ) ∧
        ∀ᵐ x ∂ν, (∀ g, P x g ↔ g = G x) ∧
          h x = (L x : Matrix2) * (G x : Matrix2) * (R x : Matrix2)) →
    ∃ (G : E4 → SU2) (h : E4 → Matrix2),
      ContDiffOn ℝ 1 h W ∧
      (∀ x ∈ W, ‖h x - 1‖ < δ ∧
        ∀ k, ‖fderiv ℝ h x (e k)‖ < δ) ∧
      ∀ᵐ x ∂ν, a x ≠ 0 →
        (∀ g, P x g ↔ g = G x) ∧
        h x = (L x : Matrix2) * (G x : Matrix2) * (R x : Matrix2) := by
  intro ν e hsupply
  rcases hsupply with ha | ⟨G, h, hsmall, hread⟩
  · refine ⟨fun _ => 1, fun _ => 1, ?_⟩
    exact absentComparison W hW a ha P L R δ hδ
  · have hreg : ContDiffOn ℝ 1 h W := by
      intro x hx
      have hat : ContDiffAt ℝ 1 h x := (hsmall x hx).1
      exact hat.contDiffWithinAt
    refine ⟨G, h, hreg, ?_, ?_⟩
    · intro x hx
      exact (hsmall x hx).2
    · filter_upwards [hread] with x hx
      intro _
      exact hx

private theorem selectComparisonFamily
    {ι : Type u}
    (W : Set E4) (hW : IsOpen W)
    (w : ι → E4 → ℝ) (P : ι → E4 → SU2 → Prop)
    (L R : E4 → SU2) (δ : ℝ) (hδ : 0 < δ) :
    let ν := (volume : Measure E4).restrict W
    let e := S4StereographicMetric.basis
    (∀ i, (∀ x ∈ W, w i x = 0) ∨
      ∃ (G : E4 → SU2) (h : E4 → Matrix2),
        (∀ x ∈ W, ContDiffAt ℝ 1 h x ∧ ‖h x - 1‖ < δ ∧
          ∀ k, ‖fderiv ℝ h x (e k)‖ < δ) ∧
        ∀ᵐ x ∂ν, (∀ g, P i x g ↔ g = G x) ∧
          h x = (L x : Matrix2) * (G x : Matrix2) * (R x : Matrix2)) →
    ∃ (G : ι → E4 → SU2) (h : ι → E4 → Matrix2),
      (∀ i, ContDiffOn ℝ 1 (h i) W ∧
        ∀ x ∈ W, ‖h i x - 1‖ < δ ∧
          ∀ k, ‖fderiv ℝ (h i) x (e k)‖ < δ) ∧
      (∀ i, ∀ᵐ x ∂ν, w i x ≠ 0 →
        h i x = (L x : Matrix2) * (G i x : Matrix2) * (R x : Matrix2)) ∧
      (∀ i, ∀ᵐ x ∂ν, w i x ≠ 0 →
        ∀ g, P i x g ↔ g = G i x) := by
  intro ν e hsupply
  -- Keep both consequences of a reading under the same existential witnesses.
  -- Independent choices for the two consequences would lose their common G.
  have hchoice : ∀ i, ∃ (G : E4 → SU2) (h : E4 → Matrix2),
      ContDiffOn ℝ 1 h W ∧
      (∀ x ∈ W, ‖h x - 1‖ < δ ∧
        ∀ k, ‖fderiv ℝ h x (e k)‖ < δ) ∧
      ∀ᵐ x ∂ν, w i x ≠ 0 →
        (∀ g, P i x g ↔ g = G x) ∧
        h x = (L x : Matrix2) * (G x : Matrix2) * (R x : Matrix2) := by
    intro i
    exact comparisonForOneLabel W hW (w i) (P i) L R δ hδ (hsupply i)
  obtain ⟨G, hG⟩ := Classical.axiomOfChoice hchoice
  obtain ⟨h, hh⟩ := Classical.axiomOfChoice hG
  refine ⟨G, h, ?_, ?_, ?_⟩
  · intro i
    have hreg : ContDiffOn ℝ 1 (h i) W := (hh i).1
    refine ⟨hreg, ?_⟩
    intro x hx
    exact (hh i).2.1 x hx
  · intro i
    have hboth := (hh i).2.2
    filter_upwards [hboth] with x hx
    intro hw
    exact (hx hw).2
  · intro i
    have hboth := (hh i).2.2
    filter_upwards [hboth] with x hx
    intro hw
    exact (hx hw).1

private theorem readingsAtOnePoint
    {ι : Type u} [Fintype ι]
    (a : ι → ℝ) (P : ι → SU2 → Prop) (G : ι → SU2)
    (hgraph : ∀ i, a i ≠ 0 → ∀ g, P i g ↔ g = G i) :
    (∀ i, a i ≠ 0 → ∃! g, P i g) ∧
    (∀ U : ι → SU2, (∀ i, a i ≠ 0 → P i (U i)) →
      (∑ i, a i • (G i : Matrix2)) = ∑ i, a i • (U i : Matrix2)) := by
  have hunique : ∀ i, a i ≠ 0 → ∃! g, P i g := by
    intro i hi
    have hiff := hgraph i hi
    have hself : P i (G i) := (hiff (G i)).mpr rfl
    refine ⟨G i, hself, ?_⟩
    intro g hg
    exact (hiff g).mp hg
  refine ⟨hunique, ?_⟩
  intro U hU
  have hagree : ∀ i, a i ≠ 0 → U i = G i := by
    intro i hi
    have hp : P i (U i) := hU i hi
    exact (hgraph i hi (U i)).mp hp
  have hterm : ∀ i, a i • (G i : Matrix2) = a i • (U i : Matrix2) := by
    intro i
    by_cases hi : a i = 0
    · rw [hi, zero_smul, zero_smul]
    · rw [hagree i hi]
  apply Finset.sum_congr rfl
  intro i _
  exact hterm i

private theorem simultaneousReadings
    {ι : Type u} [Fintype ι]
    (ν : Measure E4)
    (w : ι → E4 → ℝ) (P : ι → E4 → SU2 → Prop)
    (G : ι → E4 → SU2)
    (hgraph : ∀ i, ∀ᵐ x ∂ν, w i x ≠ 0 →
      ∀ g, P i x g ↔ g = G i x) :
    ∀ᵐ x ∂ν,
      (∀ i, w i x ≠ 0 → ∃! g, P i x g) ∧
      (∀ U : ι → SU2, (∀ i, w i x ≠ 0 → P i x (U i)) →
        (∑ i, w i x • (G i x : Matrix2)) =
          ∑ i, w i x • (U i : Matrix2)) := by
  -- Only the label index participates in the intersection of full-measure sets.
  -- The assignment is quantified after fixing the point in that intersection.
  have hall : ∀ᵐ x ∂ν, ∀ i, w i x ≠ 0 →
      ∀ g, P i x g ↔ g = G i x :=
    ae_all_iff.mpr hgraph
  filter_upwards [hall] with x hx
  exact readingsAtOnePoint
    (fun i => w i x)
    (fun i => P i x)
    (fun i => G i x)
    hx

theorem exactly_the_active_quotient_readings_determine_the_same_weighted_gauge_and_its_small_classical_comparison :
  ∀ {ι : Type u} [Fintype ι] (C : ℝ), 0 ≤ C →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (W : Set E4) (w : ι → E4 → ℝ) (P : ι → E4 → SU2 → Prop) (L R : E4 → SU2),
      let μ₀ := (volume : Measure E4).restrict W
      let e := S4StereographicMetric.basis
      let N := fun M : Matrix2 => (Real.sqrt M.det.re)⁻¹ • M
      IsOpen W →
      (∀ i, ContDiffOn ℝ ∞ (w i) W ∧ ∀ x ∈ W, 0 ≤ w i x ∧ w i x ≤ 1 ∧
        ‖fderiv ℝ (w i) x‖ ≤ C) →
      (∀ x ∈ W, (∑ i, w i x) = 1 ∧ (∑ i, fderiv ℝ (w i) x) = 0) →
      (∀ i, (∀ x ∈ W, w i x = 0) ∨
        ∃ (G : E4 → SU2) (h : E4 → Matrix2),
          (∀ x ∈ W, ContDiffAt ℝ 1 h x ∧ ‖h x - 1‖ < δ ∧
            ∀ k, ‖fderiv ℝ h x (e k)‖ < δ) ∧
          ∀ᵐ x ∂μ₀, (∀ g, P i x g ↔ g = G x) ∧
            h x = (L x : Matrix2) * (G x : Matrix2) * (R x : Matrix2)) →
      ∃ (Q H : E4 → Matrix2),
        ContDiffOn ℝ 1 (N ∘ H) W ∧
        (∀ x ∈ W, 0 < (H x).det.re ∧ N (H x) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
          ‖N (H x) - 1‖ < ε ∧ ∀ k, ‖fderiv ℝ (N ∘ H) x (e k)‖ < ε) ∧
        ∀ᵐ x ∂μ₀,
          (∀ i, w i x ≠ 0 → ∃! g, P i x g) ∧
          (∀ U : ι → SU2, (∀ i, w i x ≠ 0 → P i x (U i)) →
            Q x = ∑ i, w i x • (U i : Matrix2)) ∧
          H x = (L x : Matrix2) * Q x * (R x : Matrix2) ∧
          0 < (Q x).det.re ∧ N (Q x) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
          N (H x) = (L x : Matrix2) * N (Q x) * (R x : Matrix2) ∧
          N (Q x) = star (L x : Matrix2) * N (H x) * star (R x : Matrix2) := by
  intro ι inst C hC ε hε
  obtain ⟨δ, hδ, hnormalize⟩ :=
    the_two_actual_source_frames_and_every_active_comparison_give_one_small_normalized_weighted_gauge
      (ι := ι) C hC ε hε
  refine ⟨δ, hδ, ?_⟩
  intro W w P L R μ₀ e N hW hw hpartition hsupply
  obtain ⟨G, h, hsmall, hframe, hgraph⟩ :=
    selectComparisonFamily W hW w P L R δ hδ hsupply
  let Q : E4 → Matrix2 := fun x => ∑ i, w i x • (G i x : Matrix2)
  let H : E4 → Matrix2 := fun x => ∑ i, w i x • h i x
  obtain ⟨hraw, hreg, hpoint, hnormalized⟩ :=
    hnormalize W w h G L R hW hw hpartition hsmall hframe
  have hbounds : ∀ x ∈ W, 0 < (H x).det.re ∧
      N (H x) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      ‖N (H x) - 1‖ < ε ∧
      ∀ k, ‖fderiv ℝ (N ∘ H) x (e k)‖ < ε := by
    intro x hx
    obtain ⟨hdet, hunit, hnear, hrows⟩ := hpoint x hx
    refine ⟨hdet, hunit, hnear, ?_⟩
    intro k
    obtain ⟨_, hbound⟩ := hrows k
    exact hbound
  have hread : ∀ᵐ x ∂μ₀,
      (∀ i, w i x ≠ 0 → ∃! g, P i x g) ∧
      (∀ U : ι → SU2, (∀ i, w i x ≠ 0 → P i x (U i)) →
        Q x = ∑ i, w i x • (U i : Matrix2)) :=
    simultaneousReadings μ₀ w P G hgraph
  have htransport : ∀ᵐ x ∂μ₀,
      H x = (L x : Matrix2) * Q x * (R x : Matrix2) ∧
      0 < (Q x).det.re ∧
      N (Q x) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      N (H x) = (L x : Matrix2) * N (Q x) * (R x : Matrix2) ∧
      N (Q x) = star (L x : Matrix2) * N (H x) * star (R x : Matrix2) := by
    filter_upwards [hraw, hnormalized] with x hact hnorm
    obtain ⟨hdet, hunit, hforward, hinverse⟩ := hnorm
    refine ⟨hact, hdet, hunit, ?_, ?_⟩
    · exact hforward
    · exact hinverse
  refine ⟨Q, H, hreg, hbounds, ?_⟩
  filter_upwards [hread, htransport] with x hx htr
  obtain ⟨hunique, hsum⟩ := hx
  refine ⟨hunique, ?_, htr⟩
  intro U hU
  exact hsum U hU

end KnotHolonomy.ProofExecution20261113.OriginalActiveChartReadingsGiveAUniqueNormalizedComparisonAtEachAnchor
