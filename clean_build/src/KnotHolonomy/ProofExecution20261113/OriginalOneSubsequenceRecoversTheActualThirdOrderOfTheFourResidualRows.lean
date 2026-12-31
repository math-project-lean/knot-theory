import KnotHolonomy.ProofExecution20261113.OriginalTheActualFourSignedRowsGainTheThirdStrongOrderOnOneCommonBall
import KnotHolonomy.ProofExecution20261113.OriginalTheActualSignedRowAndItsLowerSlotsShareOneSubsequence

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 96000000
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
open OriginalTheActualFourSignedRowsGainTheThirdStrongOrderOnOneCommonBall
open OriginalTheActualSignedRowAndItsLowerSlotsShareOneSubsequence

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSubsequenceRecoversTheActualThirdOrderOfTheFourResidualRows

theorem one_subsequence_recovers_the_actual_third_order_of_the_four_residual_rows :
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
      ∀ (G : E4 → G4) (ρ : E4 → ℝ) (ε : ℝ), |ε| = 1 →
      G x₀ = 1 → ContDiffOn ℝ ∞ G O → (∀ x ∈ O, (G x).PosDef) →
      (∀ x ∈ O, 0 < ρ x) → ContDiffOn ℝ ∞ ρ O →
      O ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi} →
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
      let _f := fun (l a : Fin 4) (n : ℕ) (x : E4) => ∑ s, ∑ i, h l s a i n x * X s i n x
      let _rate := fun (a : Fin 4) (x : E4) => if a = 0 then -ρ x else ε
      (∀ n l, ∀ᵐ z ∂volume.restrict O, ∀ i : Fin 4,
        ((w n l z).ofLp (coord.symm i)).re = X l i n z) →
      ∃ d : ℝ, 0 < d ∧ d < r ∧
        let P := Metric.ball x₀ d
        ∀ l, ∃ v' : ℕ → Slots P,
          (∀ n, OrderedWeakJets P 3 (v' n) ∧
            (∀ᵐ z ∂Flat P, ∀ p : Fin 3 × Fin 4, (v' n [] z).ofLp p = X l p.2 (σ n) z) ∧
            (∀ j, ⇑(v' n [j]) =ᵐ[Flat P] fun z => L (U₁ (σ n) l j z))) ∧
          ∀ u : List (Fin 4), u.length ≤ 3 → CauchySeq (fun n => v' n u) := by
  intro split K A₀ hK hA₀ w U₁ D₂ Q good hw hU₁ hD₂ hQ coord
  obtain ⟨L, hL, σ, hσ, rows⟩ :=
    the_actual_signed_row_and_its_lower_slots_share_one_subsequence
      split K A₀ hK hA₀ w U₁ D₂ Q hw hU₁ hD₂ hQ coord
  refine ⟨L, hL, σ, hσ, ?_⟩
  intro x₀ R r hr hrR hR O U hU hUO hμ T B C ν hT hB hC hBs hCs G ρ ε hε
    hcenter hG hpos hρ hρs hbox e c g hg hc d L' D htest P b h X _f rate hread
  obtain ⟨A, hA, jets, hj, hlower⟩ :=
    rows x₀ R r hr hrR hR U hU hUO hμ T B C hT hB hC hBs hCs G ρ ε hε
      (fun x hx => hρ x (hUO hx)) hg hc htest b hread
  let weight := fun (a : Fin 4) (x : E4) => (rate a x)⁻¹
  have hweight (a : Fin 4) : ContDiffOn ℝ ∞ (weight a) O := by
    by_cases ha : a = 0
    · have hi : ContDiffOn ℝ ∞ (fun z => (-ρ z)⁻¹) O :=
        hρs.neg.inv (fun z hz => neg_ne_zero.mpr (hρ z hz).ne')
      simpa [weight, rate, ha] using hi
    · have hi : ContDiffOn ℝ ∞ (fun _ : E4 => ε⁻¹) O := contDiffOn_const
      simpa [weight, rate, ha] using hi
  have hunit : Metric.closedBall x₀ r ⊆ Metric.ball (0 : E4) 1 :=
    (Metric.closedBall_subset_closedBall hrR.le).trans hR
  have hgain :=
    the_actual_four_signed_rows_gain_the_third_strong_order_on_one_common_ball
      x₀ r hr hunit hbox G hcenter hG hpos ε hε weight hweight
      (fun l i n => X l i (σ n)) (fun l s a i n => h l s a i (σ n)) A jets hA
      (fun l => ⟨fun n => ⟨((hj l).1 n).1, ((hj l).1 n).2.1, ((hj l).1 n).2.2.2⟩,
        (hj l).2⟩) hlower
  obtain ⟨d', hd', hd'r, upgraded⟩ := hgain
  let V := Metric.ball x₀ d'
  have hVO : V ⊆ O := Metric.ball_subset_ball hd'r.le
  have hle : Flat V ≤ Flat O := Measure.restrict_mono hVO le_rfl
  refine ⟨d', hd', hd'r, fun l => ?_⟩
  obtain ⟨v', hv', hseq⟩ := upgraded l
  refine ⟨v', ?_, hseq⟩
  intro n
  refine ⟨(hv' n).1, ?_, ?_⟩
  · have hzero : (fun z => v' n [] z) =ᵐ[Flat V] fun z => jets l n [] z :=
      (hv' n).2 [] (by decide)
    filter_upwards [hzero, ae_mono hle ((hj l).1 n).2.1] with z hz hcoord
    intro p
    rw [hz]
    exact hcoord p
  · intro j
    exact ((hv' n).2 [j] (show 1 ≤ 1 from le_rfl)).trans (ae_mono hle (((hj l).1 n).2.2.1 j))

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
      ∀ (G : E4 → G4) (ρ : E4 → ℝ) (ε : ℝ), |ε| = 1 →
      G x₀ = 1 → ContDiffOn ℝ ∞ G O → (∀ x ∈ O, (G x).PosDef) →
      (∀ x ∈ O, 0 < ρ x) → ContDiffOn ℝ ∞ ρ O →
      O ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi} →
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
      let _f := fun (l a : Fin 4) (n : ℕ) (x : E4) => ∑ s, ∑ i, h l s a i n x * X s i n x
      let _rate := fun (a : Fin 4) (x : E4) => if a = 0 then -ρ x else ε
      (∀ n l, ∀ᵐ z ∂volume.restrict O, ∀ i : Fin 4,
        ((w n l z).ofLp (coord.symm i)).re = X l i n z) →
      ∃ d : ℝ, 0 < d ∧ d < r ∧
        let P := Metric.ball x₀ d
        ∀ l, ∃ v' : ℕ → Slots P,
          (∀ n, OrderedWeakJets P 3 (v' n) ∧
            (∀ᵐ z ∂Flat P, ∀ p : Fin 3 × Fin 4, (v' n [] z).ofLp p = X l p.2 (σ n) z) ∧
            (∀ j, ⇑(v' n [j]) =ᵐ[Flat P] fun z => L (U₁ (σ n) l j z))) ∧
          ∀ u : List (Fin 4), u.length ≤ 3 → CauchySeq (fun n => v' n u) := one_subsequence_recovers_the_actual_third_order_of_the_four_residual_rows

end KnotHolonomy.ProofExecution20261113.OriginalOneSubsequenceRecoversTheActualThirdOrderOfTheFourResidualRows
