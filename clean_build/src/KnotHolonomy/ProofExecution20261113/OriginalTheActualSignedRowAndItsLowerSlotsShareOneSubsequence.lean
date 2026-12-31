import KnotHolonomy.ProofExecution20261113.OriginalAllFourActualSignedRowsForTheSingleRellichSubsequence
import KnotHolonomy.ProofExecution20261113.OriginalOneSubsequenceReadsTheSameLowerRowsOnEverySmallerBall

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond)
open FourCoordinatePhysicalHodgeCoefficients (physicalHodgeCoefficient)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (firstPairs)
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (E4 C4 firstWeakJet)
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (G4 I signedPrincipal)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (Flat OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (Slots)
open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff InnerProductSpace BigOperators Matrix Matrix.Norms.Elementwise Classical
local notation "C₀" => EuclideanSpace ℝ (Fin 3 × Fin 4)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts (StrongReadAt)
open OriginalAllFourActualSignedRowsForTheSingleRellichSubsequence
open OriginalOneSubsequenceReadsTheSameLowerRowsOnEverySmallerBall

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualSignedRowAndItsLowerSlotsShareOneSubsequence

theorem the_actual_signed_row_and_its_lower_slots_share_one_subsequence :
  ∀ (_split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ))
    (K : Set E4) (A₀ : ℝ), IsCompact K → 0 ≤ A₀ →
  ∀ (w : ℕ → Fin 4 → E4 → C4)
    (U₁ : ℕ → Fin 4 → Fin 4 → E4 → C4)
    (D₂ : ℕ → Fin 4 → Fin 4 → Fin 4 → E4 → C4)
    (Q : ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 → C4),
  let good := fun v : E4 → C4 =>
    Function.support v ⊆ K ∧ MemLp v 2 volume ∧ (eLpNorm v 2 volume).toReal ≤ A₀
  (∀ n l, good (w n l)) →
  (∀ n l j, good (U₁ n l j) ∧ firstWeakJet (w n l) (U₁ n l j) j) →
  (∀ n l j k, good (D₂ n l j k) ∧ firstWeakJet (U₁ n l j) (D₂ n l j k) k) →
  (∀ n l j k i, good (Q n l j k i) ∧ firstWeakJet (D₂ n l j k) (Q n l j k i) i) →
  ∀ coord : (Fin 2 × Fin 2) ≃ Fin 4,
  ∃ L : C4 →L[ℝ] C₀,
    (∀ (v : C4) (p : Fin 3 × Fin 4),
      (L v).ofLp p = (v.ofLp (coord.symm p.2)).re) ∧
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
    ∀ (x₀ : E4) (R r : ℝ), 0 < r → r < R →
      Metric.closedBall x₀ R ⊆ Metric.ball (0 : E4) 1 →
      let O := Metric.ball x₀ r
      ∀ U : Set E4, IsOpen U → U ⊆ O → volume.restrict U = volume.restrict O →
      ∀ (T : Fin 4 → ℕ → E4 → Quaternion ℝ) (B : Fin 4 → E4 → Quaternion ℝ)
        (C : Fin 4 → ℕ → E4 → Quaternion ℝ),
      let ν := volume.restrict U
      (∀ n i, MemLp (T i n) 2 ν) → (∀ i, ContinuousOn (B i) U) →
      (∀ n i, ContinuousOn (C i n) U) →
      (∀ i, ContDiff ℝ ∞ (B i)) → (∀ i, StrongReadAt 3 x₀ (C i)) →
      ∀ (G : E4 → G4) (ρ : E4 → ℝ) (ε : ℝ), |ε| = 1 → (∀ x ∈ U, 0 < ρ x) →
      let e := fun (p : Fin 6) (i j : Fin 4) =>
        if i = pairFirst p ∧ j = pairSecond p then (1 : ℝ) else 0
      let c := fun (k : Fin 3) (i j : Fin 4) (x : E4) =>
        -(ε * e (firstPairs k) i j +
          ∑ q : Fin 6, physicalHodgeCoefficient (G x) (firstPairs k) q * e q i j)
      let g := fun (i j : Fin 4) (x : E4) => ρ x * (G x)⁻¹ j i
      (∀ i j, ContDiff ℝ ∞ (g i j)) → (∀ k i j, ContDiff ℝ ∞ (c k i j)) →
      let d := fun (j : Fin 4) (v : E4 → ℝ) (x : E4) =>
        fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ))
      let L' := fun (j : Fin 4) (n : ℕ) (x : E4) (q : (Quaternion ℝ)) => B j x * q - q * C j n x
      let D := fun (j : Fin 4) (n : ℕ) (v : E4 → (Quaternion ℝ)) (x : E4) =>
        fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ)) + B j x * v x - v x * C j n x
      (∀ (n : ℕ) (φ : E4 → (Quaternion ℝ)), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
        ((∫ x, ∑ i, ∑ j, g i j x * ⟪T i n x, D j n φ x⟫_ℝ ∂ν) = 0) ∧
        ∀ k : Fin 3, (∑ i, ∑ j, ((∫ x, ⟪T i n x, D j n (fun z => c k i j z • φ z) x⟫_ℝ ∂ν) -
          ∫ x, ⟪T j n x, D i n (fun z => c k i j z • φ z) x⟫_ℝ ∂ν) = 0)) →
      let P := fun (a j i : Fin 4) (x : E4) =>
        Fin.cases (-g i j x) (fun k => c k i j x - c k j i x) a
      ∀ b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ),
      let h := fun (l s a i : Fin 4) (n : ℕ) (x : E4) =>
        (∑ j, P a j i x * ⟪b s, L' j n x (b l)⟫_ℝ) -
        (if a = 0 ∧ s = l then ∑ j, d j (P a j i) x else 0)
      let X := fun (l i : Fin 4) (n : ℕ) (x : E4) => ⟪b l, T i n x⟫_ℝ
      let f := fun (l a : Fin 4) (n : ℕ) (x : E4) => ∑ s, ∑ i, h l s a i n x * X s i n x
      let rate := fun (a : Fin 4) (x : E4) => if a = 0 then -ρ x else ε
      (∀ n l, ∀ᵐ z ∂volume.restrict O, ∀ i : Fin 4,
        ((w n l z).ofLp (coord.symm i)).re = X l i n z) →
      ∃ A : ℝ, 0 ≤ A ∧ ∃ jets : Fin 4 → ℕ → Slots O,
      (∀ l,
        (∀ n, OrderedWeakJets O 3 (jets l n) ∧
          (∀ᵐ z ∂Flat O, ∀ p : Fin 3 × Fin 4, (jets l n [] z).ofLp p = X l p.2 (σ n) z) ∧
          (∀ j, ⇑(jets l n [j]) =ᵐ[Flat O] fun z => L (U₁ (σ n) l j z)) ∧
          (fun z => ∑ j : Fin 4, signedPrincipal (G z) ε j (jets l n [j] z)) =ᵐ[Flat O]
            (fun z => WithLp.toLp 2 (fun p : I => (rate p.2 z)⁻¹ * f l p.2 (σ n) z) : E4 → C₀)) ∧
        (∀ u : List (Fin 4), u.length ≤ 2 → CauchySeq (fun n => jets l n u)) ∧
        ∀ᵐ z ∂Flat O, (∀ n, ‖jets l n [] z‖ ≤ A) ∧ CauchySeq (fun n => jets l n [] z)) ∧
      ∃ t : ℝ, 0 < t ∧ t < r ∧ ∀ s' : ℝ, 0 < s' → s' < t →
        let W := Metric.ball x₀ s'
        ∀ l s a : Fin 4, ∃ jets : ℕ → Slots W,
          (∀ n, OrderedWeakJets W 2 (jets n) ∧
            ∀ᵐ z ∂Flat W, ∀ p : Fin 3 × Fin 4,
              (jets n [] z).ofLp p = h l s a p.2 (σ n) z) ∧
          (∀ u : List (Fin 4), u.length ≤ 2 → CauchySeq (fun n => jets n u)) ∧
          (∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ z ∂Flat W,
            (∀ n, ‖jets n [] z‖ ≤ K) ∧ CauchySeq (fun n => jets n [] z)) := by
  intro split K A₀ hK hA₀ w U₁ D₂ Q good hw hU₁ hD₂ hQ coord
  obtain ⟨L, hL, σ, hσ, rows⟩ :=
    all_four_actual_signed_rows_for_the_single_rellich_subsequence
      split K A₀ hK hA₀ w U₁ D₂ Q hw hU₁ hD₂ hQ coord
  refine ⟨L, hL, σ, hσ, ?_⟩
  intro x₀ R r hr hrR hR O U hU hUO hμ T B C ν hT hB hC hBs hCs G ρ ε hε hρ e c g hg hc d L' D
    htest P b h X f rate hread
  obtain ⟨A, hA, jets, hj⟩ :=
    rows x₀ R r hr hrR hR U hU hUO hμ T B C hT hB hC G ρ ε hε hρ hg hc htest b hread
  refine ⟨A, hA, jets, hj, ?_⟩
  have hx : x₀ ∈ Metric.ball (0 : E4) 1 :=
    hR (Metric.mem_closedBall_self (hr.trans hrR).le)
  have hP : ∀ a j i, ContDiff ℝ ∞ (P a j i) := by
    intro a j i
    cases a using Fin.cases with
    | zero =>
      change ContDiff ℝ ∞ (fun x => -g i j x)
      exact (hg i j).neg
    | succ k =>
      change ContDiff ℝ ∞ (fun x => c k i j x - c k j i x)
      exact (hc k i j).sub (hc k j i)
  obtain ⟨R', hR', _, lower⟩ :=
    one_subsequence_reads_the_same_lower_rows_on_every_smaller_ball
      x₀ hx P B C b hP hBs hCs coord
  obtain ⟨t, ht, hmin⟩ := exists_between (lt_min hr hR')
  refine ⟨t, ht, hmin.trans_le (min_le_left _ _), ?_⟩
  intro s' hs' hst W l s a
  exact lower σ hσ s' hs' (hst.trans (hmin.trans_le (min_le_right _ _))) l s a

private theorem checkedExpected :
  ∀ (_split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ))
    (K : Set E4) (A₀ : ℝ), IsCompact K → 0 ≤ A₀ →
  ∀ (w : ℕ → Fin 4 → E4 → C4)
    (U₁ : ℕ → Fin 4 → Fin 4 → E4 → C4)
    (D₂ : ℕ → Fin 4 → Fin 4 → Fin 4 → E4 → C4)
    (Q : ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 → C4),
  let good := fun v : E4 → C4 =>
    Function.support v ⊆ K ∧ MemLp v 2 volume ∧ (eLpNorm v 2 volume).toReal ≤ A₀
  (∀ n l, good (w n l)) →
  (∀ n l j, good (U₁ n l j) ∧ firstWeakJet (w n l) (U₁ n l j) j) →
  (∀ n l j k, good (D₂ n l j k) ∧ firstWeakJet (U₁ n l j) (D₂ n l j k) k) →
  (∀ n l j k i, good (Q n l j k i) ∧ firstWeakJet (D₂ n l j k) (Q n l j k i) i) →
  ∀ coord : (Fin 2 × Fin 2) ≃ Fin 4,
  ∃ L : C4 →L[ℝ] C₀,
    (∀ (v : C4) (p : Fin 3 × Fin 4),
      (L v).ofLp p = (v.ofLp (coord.symm p.2)).re) ∧
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
    ∀ (x₀ : E4) (R r : ℝ), 0 < r → r < R →
      Metric.closedBall x₀ R ⊆ Metric.ball (0 : E4) 1 →
      let O := Metric.ball x₀ r
      ∀ U : Set E4, IsOpen U → U ⊆ O → volume.restrict U = volume.restrict O →
      ∀ (T : Fin 4 → ℕ → E4 → Quaternion ℝ) (B : Fin 4 → E4 → Quaternion ℝ)
        (C : Fin 4 → ℕ → E4 → Quaternion ℝ),
      let ν := volume.restrict U
      (∀ n i, MemLp (T i n) 2 ν) → (∀ i, ContinuousOn (B i) U) →
      (∀ n i, ContinuousOn (C i n) U) →
      (∀ i, ContDiff ℝ ∞ (B i)) → (∀ i, StrongReadAt 3 x₀ (C i)) →
      ∀ (G : E4 → G4) (ρ : E4 → ℝ) (ε : ℝ), |ε| = 1 → (∀ x ∈ U, 0 < ρ x) →
      let e := fun (p : Fin 6) (i j : Fin 4) =>
        if i = pairFirst p ∧ j = pairSecond p then (1 : ℝ) else 0
      let c := fun (k : Fin 3) (i j : Fin 4) (x : E4) =>
        -(ε * e (firstPairs k) i j +
          ∑ q : Fin 6, physicalHodgeCoefficient (G x) (firstPairs k) q * e q i j)
      let g := fun (i j : Fin 4) (x : E4) => ρ x * (G x)⁻¹ j i
      (∀ i j, ContDiff ℝ ∞ (g i j)) → (∀ k i j, ContDiff ℝ ∞ (c k i j)) →
      let d := fun (j : Fin 4) (v : E4 → ℝ) (x : E4) =>
        fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ))
      let L' := fun (j : Fin 4) (n : ℕ) (x : E4) (q : (Quaternion ℝ)) => B j x * q - q * C j n x
      let D := fun (j : Fin 4) (n : ℕ) (v : E4 → (Quaternion ℝ)) (x : E4) =>
        fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ)) + B j x * v x - v x * C j n x
      (∀ (n : ℕ) (φ : E4 → (Quaternion ℝ)), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
        ((∫ x, ∑ i, ∑ j, g i j x * ⟪T i n x, D j n φ x⟫_ℝ ∂ν) = 0) ∧
        ∀ k : Fin 3, (∑ i, ∑ j, ((∫ x, ⟪T i n x, D j n (fun z => c k i j z • φ z) x⟫_ℝ ∂ν) -
          ∫ x, ⟪T j n x, D i n (fun z => c k i j z • φ z) x⟫_ℝ ∂ν) = 0)) →
      let P := fun (a j i : Fin 4) (x : E4) =>
        Fin.cases (-g i j x) (fun k => c k i j x - c k j i x) a
      ∀ b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ),
      let h := fun (l s a i : Fin 4) (n : ℕ) (x : E4) =>
        (∑ j, P a j i x * ⟪b s, L' j n x (b l)⟫_ℝ) -
        (if a = 0 ∧ s = l then ∑ j, d j (P a j i) x else 0)
      let X := fun (l i : Fin 4) (n : ℕ) (x : E4) => ⟪b l, T i n x⟫_ℝ
      let f := fun (l a : Fin 4) (n : ℕ) (x : E4) => ∑ s, ∑ i, h l s a i n x * X s i n x
      let rate := fun (a : Fin 4) (x : E4) => if a = 0 then -ρ x else ε
      (∀ n l, ∀ᵐ z ∂volume.restrict O, ∀ i : Fin 4,
        ((w n l z).ofLp (coord.symm i)).re = X l i n z) →
      ∃ A : ℝ, 0 ≤ A ∧ ∃ jets : Fin 4 → ℕ → Slots O,
      (∀ l,
        (∀ n, OrderedWeakJets O 3 (jets l n) ∧
          (∀ᵐ z ∂Flat O, ∀ p : Fin 3 × Fin 4, (jets l n [] z).ofLp p = X l p.2 (σ n) z) ∧
          (∀ j, ⇑(jets l n [j]) =ᵐ[Flat O] fun z => L (U₁ (σ n) l j z)) ∧
          (fun z => ∑ j : Fin 4, signedPrincipal (G z) ε j (jets l n [j] z)) =ᵐ[Flat O]
            (fun z => WithLp.toLp 2 (fun p : I => (rate p.2 z)⁻¹ * f l p.2 (σ n) z) : E4 → C₀)) ∧
        (∀ u : List (Fin 4), u.length ≤ 2 → CauchySeq (fun n => jets l n u)) ∧
        ∀ᵐ z ∂Flat O, (∀ n, ‖jets l n [] z‖ ≤ A) ∧ CauchySeq (fun n => jets l n [] z)) ∧
      ∃ t : ℝ, 0 < t ∧ t < r ∧ ∀ s' : ℝ, 0 < s' → s' < t →
        let W := Metric.ball x₀ s'
        ∀ l s a : Fin 4, ∃ jets : ℕ → Slots W,
          (∀ n, OrderedWeakJets W 2 (jets n) ∧
            ∀ᵐ z ∂Flat W, ∀ p : Fin 3 × Fin 4,
              (jets n [] z).ofLp p = h l s a p.2 (σ n) z) ∧
          (∀ u : List (Fin 4), u.length ≤ 2 → CauchySeq (fun n => jets n u)) ∧
          (∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ z ∂Flat W,
            (∀ n, ‖jets n [] z‖ ≤ K) ∧ CauchySeq (fun n => jets n [] z)) := the_actual_signed_row_and_its_lower_slots_share_one_subsequence

end KnotHolonomy.ProofExecution20261113.OriginalTheActualSignedRowAndItsLowerSlotsShareOneSubsequence
