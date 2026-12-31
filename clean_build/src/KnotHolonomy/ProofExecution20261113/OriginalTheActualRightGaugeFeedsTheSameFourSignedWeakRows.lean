import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalQuaternionRowsHaveTheirExactSignedPrincipalMultipliers
import KnotHolonomy.ProofExecution20261113.OriginalAllFourQuaternionComponentsReadOneRealWeakSystem

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 10000000

open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond)
open FourCoordinatePhysicalHodgeCoefficients (physicalHodgeCoefficient)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (firstPairs)
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
  (G4 I signedPrincipal)
open scoped BigOperators Matrix Matrix.Norms.Elementwise Classical

open MeasureTheory
open scoped ContDiff InnerProductSpace
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalAllFourQuaternionComponentsReadOneRealWeakSystem (read_real_system)
open OriginalThePhysicalQuaternionRowsHaveTheirExactSignedPrincipalMultipliers
  (the_physical_quaternion_rows_have_their_exact_signed_principal_multipliers)
local notation "C₀" => EuclideanSpace ℝ (Fin 3 × Fin 4)

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualRightGaugeFeedsTheSameFourSignedWeakRows

theorem the_actual_right_gauge_feeds_the_same_four_signed_weak_rows :
    ∀ (U : Set E4), IsOpen U → ∀ (R B C : Fin 4 → E4 → (Quaternion ℝ)),
    let ν := volume.restrict U
    (∀ i, MemLp (R i) 2 ν) → (∀ i, ContinuousOn (B i) U) → (∀ i, ContinuousOn (C i) U) →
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
    let L := fun (j : Fin 4) (x : E4) (q : (Quaternion ℝ)) => B j x * q - q * C j x
    let D := fun (j : Fin 4) (v : E4 → (Quaternion ℝ)) (x : E4) =>
      fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ)) + B j x * v x - v x * C j x
    (∀ φ : E4 → (Quaternion ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ((∫ x, ∑ i, ∑ j, g i j x * ⟪R i x, D j φ x⟫_ℝ ∂ν) = 0) ∧
      ∀ k : Fin 3, (∑ i, ∑ j, ((∫ x, ⟪R i x, D j (fun z => c k i j z • φ z) x⟫_ℝ ∂ν) -
        ∫ x, ⟪R j x, D i (fun z => c k i j z • φ z) x⟫_ℝ ∂ν) = 0)) →
    let P := fun (a j i : Fin 4) (x : E4) =>
      Fin.cases (-g i j x) (fun k => c k i j x - c k j i x) a
    ∀ b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ),
    let h := fun (l s a i : Fin 4) (x : E4) =>
      (∑ j, P a j i x * ⟪b s, L j x (b l)⟫_ℝ) -
      (if a = 0 ∧ s = l then ∑ j, d j (P a j i) x else 0)
    let X := fun (l i : Fin 4) (x : E4) => ⟪b l, R i x⟫_ℝ
    let f := fun (l a : Fin 4) (x : E4) => ∑ s, ∑ i, h l s a i x * X s i x
    (∀ (l a : Fin 4) (t : E4 → ℝ), ContDiff ℝ ∞ t → HasCompactSupport t →
    tsupport t ⊆ U → Integrable (fun x => t x * f l a x) volume ∧
    (∀ j i : Fin 4, Integrable (fun x => d j (fun z => P a j i z * t z) x * X l i x) volume) ∧
    (∫ x, t x * f l a x) =
      -(∑ j, ∑ i, ∫ x, d j (fun z => P a j i z * t z) x * X l i x)) ∧
    (let rate := fun (a : Fin 4) (x : E4) => if a = 0 then -ρ x else ε
     (∀ a j i, ContDiff ℝ ∞ (P a j i)) ∧
     ∀ x ∈ U, ∀ (l : Fin 4) (z : Fin 4 → C₀),
       ((∀ (b : Fin 3) (a : Fin 4),
           (∑ j : Fin 4, ∑ i : Fin 4, P a j i x * (z j).ofLp (b,i)) = f l a x) ↔
         (∑ j : Fin 4, signedPrincipal (G x) ε j (z j)) =
           (WithLp.toLp 2 (fun p : I => (rate p.2 x)⁻¹ * f l p.2 x) : C₀))) := by
  intro U hU R B C ν hR hB hC G ρ ε hε hρ e c g hg hc d L D heq P b h X f
  constructor
  · exact read_real_system U hU R B C hR hB hC g c hg hc heq b
  intro rate
  constructor
  · intro a j i
    cases a using Fin.cases with
    | zero =>
      change ContDiff ℝ ∞ (fun x => -g i j x)
      exact (hg i j).neg
    | succ k =>
      change ContDiff ℝ ∞ (fun x => c k i j x - c k j i x)
      exact (hc k i j).sub (hc k j i)
  · intro x hx l z
    have rows := the_physical_quaternion_rows_have_their_exact_signed_principal_multipliers
      (G x) (ρ x) ε (hρ x hx) hε
    exact (rows.2.2 z).2 (fun a => f l a x)

private theorem checkedExpected :
  ∀ (U : Set E4), IsOpen U → ∀ (R B C : Fin 4 → E4 → (Quaternion ℝ)),
    let ν := volume.restrict U
    (∀ i, MemLp (R i) 2 ν) → (∀ i, ContinuousOn (B i) U) → (∀ i, ContinuousOn (C i) U) →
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
    let L := fun (j : Fin 4) (x : E4) (q : (Quaternion ℝ)) => B j x * q - q * C j x
    let D := fun (j : Fin 4) (v : E4 → (Quaternion ℝ)) (x : E4) =>
      fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ)) + B j x * v x - v x * C j x
    (∀ φ : E4 → (Quaternion ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ((∫ x, ∑ i, ∑ j, g i j x * ⟪R i x, D j φ x⟫_ℝ ∂ν) = 0) ∧
      ∀ k : Fin 3, (∑ i, ∑ j, ((∫ x, ⟪R i x, D j (fun z => c k i j z • φ z) x⟫_ℝ ∂ν) -
        ∫ x, ⟪R j x, D i (fun z => c k i j z • φ z) x⟫_ℝ ∂ν) = 0)) →
    let P := fun (a j i : Fin 4) (x : E4) =>
      Fin.cases (-g i j x) (fun k => c k i j x - c k j i x) a
    ∀ b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ),
    let h := fun (l s a i : Fin 4) (x : E4) =>
      (∑ j, P a j i x * ⟪b s, L j x (b l)⟫_ℝ) -
      (if a = 0 ∧ s = l then ∑ j, d j (P a j i) x else 0)
    let X := fun (l i : Fin 4) (x : E4) => ⟪b l, R i x⟫_ℝ
    let f := fun (l a : Fin 4) (x : E4) => ∑ s, ∑ i, h l s a i x * X s i x
    (∀ (l a : Fin 4) (t : E4 → ℝ), ContDiff ℝ ∞ t → HasCompactSupport t →
    tsupport t ⊆ U → Integrable (fun x => t x * f l a x) volume ∧
    (∀ j i : Fin 4, Integrable (fun x => d j (fun z => P a j i z * t z) x * X l i x) volume) ∧
    (∫ x, t x * f l a x) =
      -(∑ j, ∑ i, ∫ x, d j (fun z => P a j i z * t z) x * X l i x)) ∧
    (let rate := fun (a : Fin 4) (x : E4) => if a = 0 then -ρ x else ε
     (∀ a j i, ContDiff ℝ ∞ (P a j i)) ∧
     ∀ x ∈ U, ∀ (l : Fin 4) (z : Fin 4 → C₀),
       ((∀ (b : Fin 3) (a : Fin 4),
           (∑ j : Fin 4, ∑ i : Fin 4, P a j i x * (z j).ofLp (b,i)) = f l a x) ↔
         (∑ j : Fin 4, signedPrincipal (G x) ε j (z j)) =
           (WithLp.toLp 2 (fun p : I => (rate p.2 x)⁻¹ * f l p.2 x) : C₀))) := the_actual_right_gauge_feeds_the_same_four_signed_weak_rows

end KnotHolonomy.ProofExecution20261113.OriginalTheActualRightGaugeFeedsTheSameFourSignedWeakRows
