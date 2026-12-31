import KnotHolonomy.ProofExecution20261113.OriginalTheActualRepeatedRealColorSuppliesTheSameBoundedPointwiseCauchyRows
import KnotHolonomy.ProofExecution20261113.OriginalTheSignedRowsOfTheVerySamePhysicalTestFillTheNullAxis
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra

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
open OriginalTheActualRepeatedRealColorSuppliesTheSameBoundedPointwiseCauchyRows
open OriginalTheSignedRowsOfTheVerySamePhysicalTestFillTheNullAxis

namespace KnotHolonomy.ProofExecution20261113.OriginalAllFourActualSignedRowsForTheSingleRellichSubsequence

/-- The scalar read ignores the first coordinate of the physical color index.
The two identifications are needed only on the ball, for each fixed sample. -/
private theorem readZero
    (O : Set E4) (coord : (Fin 2 × Fin 2) ≃ Fin 4)
    (L : C4 →L[ℝ] C₀)
    (hL : ∀ (v : C4) (p : Fin 3 × Fin 4),
      (L v).ofLp p = (v.ofLp (coord.symm p.2)).re)
    (v : E4 → C4) (X : Fin 4 → E4 → ℝ)
    (a : Lp C₀ 2 (Flat O))
    (ha : ⇑a =ᵐ[Flat O] fun z => L (v z))
    (hv : ∀ᵐ z ∂Flat O, ∀ i : Fin 4,
      ((v z).ofLp (coord.symm i)).re = X i z) :
    ∀ᵐ z ∂Flat O, ∀ p : Fin 3 × Fin 4, (a z).ofLp p = X p.2 z := by
  filter_upwards [ha, hv] with z hz hx
  intro p
  change a z = L (v z) at hz
  rw [hz, hL]
  exact hx p.2

/-- Choose one family for each row before applying the coupled test.
The representative and all first slots refer to this same family. -/
private theorem selectRows
    (O : Set E4) (coord : (Fin 2 × Fin 2) ≃ Fin 4)
    (L : C4 →L[ℝ] C₀)
    (hL : ∀ (v : C4) (p : Fin 3 × Fin 4),
      (L v).ofLp p = (v.ofLp (coord.symm p.2)).re)
    (σ : ℕ → ℕ)
    (w : ℕ → Fin 4 → E4 → C4)
    (U₁ : ℕ → Fin 4 → Fin 4 → E4 → C4)
    (X : Fin 4 → Fin 4 → ℕ → E4 → ℝ)
    (A A₀ : ℝ)
    (rows : ∀ l : Fin 4, ∃ jets : ℕ → Slots O,
      (∀ n, OrderedWeakJets O 3 (jets n) ∧
        (∀ u : List (Fin 4), u.length ≤ 3 → ‖jets n u‖ ≤ ‖L‖ * A₀) ∧
        (⇑(jets n []) =ᵐ[Flat O] fun z => L (w (σ n) l z)) ∧
        (∀ j, ⇑(jets n [j]) =ᵐ[Flat O] fun z => L (U₁ (σ n) l j z))) ∧
      (∀ u : List (Fin 4), u.length ≤ 2 → CauchySeq (fun n => jets n u)) ∧
      ∀ᵐ z ∂Flat O, (∀ n, ‖jets n [] z‖ ≤ A) ∧
        CauchySeq (fun n => jets n [] z))
    (hread : ∀ n l, ∀ᵐ z ∂Flat O, ∀ i : Fin 4,
      ((w n l z).ofLp (coord.symm i)).re = X l i n z) :
    ∃ jets : Fin 4 → ℕ → Slots O,
      (∀ n l, OrderedWeakJets O 3 (jets l n)) ∧
      (∀ n l, ∀ᵐ z ∂Flat O, ∀ p : Fin 3 × Fin 4,
        (jets l n [] z).ofLp p = X l p.2 (σ n) z) ∧
      (∀ n l j, ⇑(jets l n [j]) =ᵐ[Flat O] fun z => L (U₁ (σ n) l j z)) ∧
      (∀ (l : Fin 4) (u : List (Fin 4)), u.length ≤ 2 → CauchySeq (fun n => jets l n u)) ∧
      ∀ l, ∀ᵐ z ∂Flat O, (∀ n, ‖jets l n [] z‖ ≤ A) ∧
        CauchySeq (fun n => jets l n [] z) := by
  let jets := fun l => Classical.choose (rows l)
  have hj := fun l => Classical.choose_spec (rows l)
  refine ⟨jets, fun n l => ((hj l).1 n).1, ?_, fun n l => ((hj l).1 n).2.2.2,
    fun l => (hj l).2.1, fun l => (hj l).2.2⟩
  intro n l
  exact readZero O coord L hL (w (σ n) l) (fun i => X l i (σ n))
    (jets l n []) ((hj l).1 n).2.2.1 (hread (σ n) l)

/-- A fixed sample of the whole family supplies the two separate indices
in the test equation, without choosing new representatives. -/
private theorem pairedRead
    (O : Set E4) (jets : Fin 4 → ℕ → Slots O)
    (X : Fin 4 → Fin 4 → ℕ → E4 → ℝ) (σ : ℕ → ℕ)
    (hz : ∀ n l, ∀ᵐ z ∂Flat O, ∀ p : Fin 3 × Fin 4,
      (jets l n [] z).ofLp p = X l p.2 (σ n) z)
    (n : ℕ) (l : Fin 4) :
    ∀ᵐ z ∂volume.restrict O, ∀ (q : Fin 3) (i : Fin 4),
      (jets l n [] z).ofLp (q, i) = X l i (σ n) z := by
  filter_upwards [hz n l] with z h
  exact fun q i => h (q, i)

theorem all_four_actual_signed_rows_for_the_single_rellich_subsequence :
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
      ∀ l,
        (∀ n, OrderedWeakJets O 3 (jets l n) ∧
          (∀ᵐ z ∂Flat O, ∀ p : Fin 3 × Fin 4, (jets l n [] z).ofLp p = X l p.2 (σ n) z) ∧
          (∀ j, ⇑(jets l n [j]) =ᵐ[Flat O] fun z => L (U₁ (σ n) l j z)) ∧
          (fun z => ∑ j : Fin 4, signedPrincipal (G z) ε j (jets l n [j] z)) =ᵐ[Flat O]
            (fun z => WithLp.toLp 2 (fun p : I => (rate p.2 z)⁻¹ * f l p.2 (σ n) z) : E4 → C₀)) ∧
        (∀ u : List (Fin 4), u.length ≤ 2 → CauchySeq (fun n => jets l n u)) ∧
        ∀ᵐ z ∂Flat O, (∀ n, ‖jets l n [] z‖ ≤ A) ∧ CauchySeq (fun n => jets l n [] z) := by
  intro split K A₀ hK hA₀ w U₁ D₂ Q good hw hU₁ hD₂ hQ coord
  obtain ⟨L, hL, σ, hσ, rows⟩ :=
    the_actual_repeated_real_color_supplies_the_same_bounded_pointwise_cauchy_rows
      split K A₀ hK hA₀ w U₁ D₂ Q hw hU₁ hD₂ hQ coord
  refine ⟨L, hL, σ, hσ, ?_⟩
  intro x₀ R r hr hrR hR O U hU hUO hμ T B C ν hT hB hC G ρ ε hε hρ e c g hg hc d L' D
    htest P b h X f rate hread
  obtain ⟨A, hA, hrows⟩ := rows x₀ R r hr hrR hR
  obtain ⟨jets, hweak, hzero, hfirst, hcauchy, hpoint⟩ :=
    selectRows O coord L hL σ w U₁ X A A₀ hrows hread
  have hO : IsOpen O := Metric.isOpen_ball
  have hsigned : ∀ n l,
      (fun z => ∑ j : Fin 4, signedPrincipal (G z) ε j (jets l n [j] z)) =ᵐ[Flat O]
        (fun z => WithLp.toLp 2 (fun p : I =>
          (rate p.2 z)⁻¹ * f l p.2 (σ n) z) : E4 → C₀) := by
    intro n l
    exact the_signed_rows_of_the_very_same_physical_test_fill_the_null_axis
      U hU (fun i => T i (σ n)) B (fun i => C i (σ n))
      (hT (σ n)) hB (hC (σ n)) G ρ ε hε hρ hg hc (htest (σ n)) b
      O hO hUO hμ (fun k => jets k n) (hweak n)
      (pairedRead O jets X σ hzero n) l
  refine ⟨A, hA, jets, ?_⟩
  intro l
  refine ⟨?_, hcauchy l, hpoint l⟩
  intro n
  exact ⟨hweak n l, hzero n l, hfirst n l, hsigned n l⟩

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
      ∀ l,
        (∀ n, OrderedWeakJets O 3 (jets l n) ∧
          (∀ᵐ z ∂Flat O, ∀ p : Fin 3 × Fin 4, (jets l n [] z).ofLp p = X l p.2 (σ n) z) ∧
          (∀ j, ⇑(jets l n [j]) =ᵐ[Flat O] fun z => L (U₁ (σ n) l j z)) ∧
          (fun z => ∑ j : Fin 4, signedPrincipal (G z) ε j (jets l n [j] z)) =ᵐ[Flat O]
            (fun z => WithLp.toLp 2 (fun p : I => (rate p.2 z)⁻¹ * f l p.2 (σ n) z) : E4 → C₀)) ∧
        (∀ u : List (Fin 4), u.length ≤ 2 → CauchySeq (fun n => jets l n u)) ∧
        ∀ᵐ z ∂Flat O, (∀ n, ‖jets l n [] z‖ ≤ A) ∧ CauchySeq (fun n => jets l n [] z) := all_four_actual_signed_rows_for_the_single_rellich_subsequence

end KnotHolonomy.ProofExecution20261113.OriginalAllFourActualSignedRowsForTheSingleRellichSubsequence
