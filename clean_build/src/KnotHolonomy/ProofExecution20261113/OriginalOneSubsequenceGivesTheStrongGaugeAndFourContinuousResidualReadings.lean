import KnotHolonomy.ProofExecution20261113.OriginalOneActualOffAxisFirstTestRecoversTheGaugeWithoutUnitComparison
import KnotHolonomy.ProofExecution20261113.OriginalOneSubsequenceRecoversTheActualThirdOrderOfTheFourResidualRows
import KnotHolonomy.ProofExecution20261113.OriginalFourRepeatedRealReadingsRecoverTheSameStrongQuaternionRow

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
open OriginalOneActualOffAxisFirstTestRecoversTheGaugeWithoutUnitComparison
open OriginalOneSubsequenceRecoversTheActualThirdOrderOfTheFourResidualRows
open OriginalFourRepeatedRealReadingsRecoverTheSameStrongQuaternionRow

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSubsequenceGivesTheStrongGaugeAndFourContinuousResidualReadings

open private restrictTest from
  KnotHolonomy.ProofExecution20261113.OriginalAllThreeStrongRowsSupplyOneWindowForTheOffAxisTest

theorem one_subsequence_gives_the_strong_gauge_and_four_continuous_residual_readings :
  ∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ))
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
      let Z := {z : E4 | (WithLp.ofLp (split z)).2 = 0}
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
      U = O \ Z →
      (∀ i, StrongReadAt 3 x₀ (fun _ : ℕ => B i)) →
      (∀ n i z, z ∈ O → (B i z).re = 0 ∧ (C i n z).re = 0) →
      ∀ W : ℕ → E4 → Quaternion ℝ, (∀ n, MemLp (W n) 2 ν) →
      (∀ n (φ : E4 → Quaternion ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
        ∀ i, (∫ z, ⟪T i n z, φ z⟫_ℝ ∂ν) + (∫ z, ⟪W n z, D i n φ z⟫_ℝ ∂ν) = 0) →
      ∃ d : ℝ, 0 < d ∧ d < r ∧
        ∃ T' : Fin 4 → ℕ → E4 → Quaternion ℝ,
          (∀ i n, Continuous (T' i n) ∧
            T' i n =ᵐ[volume.restrict (Metric.ball x₀ d)] T i (σ n)) ∧
          (∀ i, StrongReadAt 3 x₀ (T' i)) ∧
          ∃ δ : ℝ, 0 < δ ∧ Metric.ball x₀ δ ⊆ Metric.ball x₀ d ∧
            ∃ F : ℕ → E4 → Quaternion ℝ, ∀ n,
              F n =ᵐ[volume.restrict (Metric.ball x₀ δ)] (W ∘ σ) n ∧
              ContDiffOn ℝ 1 (F n) (Metric.ball x₀ δ) ∧
              ∀ i z, z ∈ Metric.ball x₀ δ →
                fderiv ℝ (F n) z (EuclideanSpace.single i (1 : ℝ)) =
                  T' i n z - B i z * F n z + F n z * C i (σ n) z := by
  intro split K A₀ hK hA₀ w U₁ D₂ Q good hw hU₁ hD₂ hQ coord
  obtain ⟨L, hL, σ, hσ, hrows⟩ :=
    one_subsequence_recovers_the_actual_third_order_of_the_four_residual_rows
      split K A₀ hK hA₀ w U₁ D₂ Q hw hU₁ hD₂ hQ coord
  refine ⟨L, hL, σ, hσ, ?_⟩
  intro x₀ R r hr hrR hR O Z U hU hUO hμ T B C ν hT hB hC hBs hCs G ρ ε hε
    hcenter hG hpos hρ hρs hbox e c g hg hc d L' D htest P b h X _f _rate hread
    haxis hstrong hre W hm hfirst
  obtain ⟨d₀, hd₀, hd₀r, hjets⟩ :=
    hrows x₀ R r hr hrR hR U hU hUO hμ T B C hT hB hC hBs hCs
      G ρ ε hε hcenter hG hpos hρ hρs hbox hg hc htest b hread
  have hunit : Metric.closedBall x₀ d₀ ⊆ Metric.ball (0 : E4) 1 :=
    (Metric.closedBall_subset_closedBall (hd₀r.trans hrR).le).trans hR
  have hreadings (l : Fin 4) :
      ∃ v : ℕ → Slots (Metric.ball x₀ d₀),
        (∀ n, OrderedWeakJets (Metric.ball x₀ d₀) 3 (v n) ∧
          (∀ᵐ z ∂Flat (Metric.ball x₀ d₀), ∀ p : Fin 3 × Fin 4,
            (v n [] z).ofLp p = ⟪b l, T p.2 (σ n) z⟫_ℝ)) ∧
        ∀ u : List (Fin 4), u.length ≤ 3 → CauchySeq (fun n => v n u) := by
    obtain ⟨v, hv, hword⟩ := hjets l
    exact ⟨v, fun n => ⟨(hv n).1, (hv n).2.1⟩, hword⟩
  obtain ⟨T', hT', hstrong'⟩ :=
    four_repeated_real_readings_recover_the_same_strong_quaternion_row
      (Quaternion ℝ) x₀ d₀ hd₀ hunit b (fun i n => T i (σ n)) hreadings
  let V := Metric.ball x₀ (d₀ / 2)
  have hd : 0 < d₀ / 2 := half_pos hd₀
  have hdr : d₀ / 2 < r := (half_lt_self hd₀).trans hd₀r
  have hVO : V ⊆ O := Metric.ball_subset_ball hdr.le
  have hVB : V ⊆ Metric.ball (0 : E4) 1 :=
    (Metric.ball_subset_ball (half_lt_self hd₀).le).trans
      (Metric.ball_subset_closedBall.trans hunit)
  have hsub : V \ Z ⊆ U := by
    rw [haxis]
    exact fun _ hz => ⟨hVO hz.1, hz.2⟩
  have hle : (volume : Measure E4).restrict (V \ Z) ≤ ν :=
    Measure.restrict_mono hsub le_rfl
  have heq (i : Fin 4) (n : ℕ) :
      T' i n =ᵐ[volume.restrict (V \ Z)] T i (σ n) :=
    ae_restrict_of_ae_restrict_of_subset (show V \ Z ⊆ V from fun _ hz => hz.1)
      (hT' i n).2
  have hlocal := restrictTest hsub (fun i _ => B i) C T W hfirst
  refine ⟨d₀ / 2, hd, hdr, T', hT', hstrong', ?_⟩
  exact one_actual_off_axis_first_test_recovers_the_gauge_without_unit_comparison
    split V Metric.isOpen_ball hVB x₀ (Metric.mem_ball_self hd)
    (fun i _ => B i) C (fun i n => T i (σ n)) T' σ (W ∘ σ)
    hσ hstrong hCs hstrong' heq (fun n i z hz => hre n i z (hVO hz))
    (fun n => (hm (σ n)).mono_measure hle) (fun n => hlocal (σ n))

private theorem checkedExpected :
  ∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ))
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
      let Z := {z : E4 | (WithLp.ofLp (split z)).2 = 0}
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
      U = O \ Z →
      (∀ i, StrongReadAt 3 x₀ (fun _ : ℕ => B i)) →
      (∀ n i z, z ∈ O → (B i z).re = 0 ∧ (C i n z).re = 0) →
      ∀ W : ℕ → E4 → Quaternion ℝ, (∀ n, MemLp (W n) 2 ν) →
      (∀ n (φ : E4 → Quaternion ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
        ∀ i, (∫ z, ⟪T i n z, φ z⟫_ℝ ∂ν) + (∫ z, ⟪W n z, D i n φ z⟫_ℝ ∂ν) = 0) →
      ∃ d : ℝ, 0 < d ∧ d < r ∧
        ∃ T' : Fin 4 → ℕ → E4 → Quaternion ℝ,
          (∀ i n, Continuous (T' i n) ∧
            T' i n =ᵐ[volume.restrict (Metric.ball x₀ d)] T i (σ n)) ∧
          (∀ i, StrongReadAt 3 x₀ (T' i)) ∧
          ∃ δ : ℝ, 0 < δ ∧ Metric.ball x₀ δ ⊆ Metric.ball x₀ d ∧
            ∃ F : ℕ → E4 → Quaternion ℝ, ∀ n,
              F n =ᵐ[volume.restrict (Metric.ball x₀ δ)] (W ∘ σ) n ∧
              ContDiffOn ℝ 1 (F n) (Metric.ball x₀ δ) ∧
              ∀ i z, z ∈ Metric.ball x₀ δ →
                fderiv ℝ (F n) z (EuclideanSpace.single i (1 : ℝ)) =
                  T' i n z - B i z * F n z + F n z * C i (σ n) z := one_subsequence_gives_the_strong_gauge_and_four_continuous_residual_readings

end KnotHolonomy.ProofExecution20261113.OriginalOneSubsequenceGivesTheStrongGaugeAndFourContinuousResidualReadings
