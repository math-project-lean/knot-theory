import NormalProduct
import RotatedSector
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section

open Filter MeasureTheory Real Set
open scoped Kronecker Matrix BigOperators Topology
open KnotHolonomy.ContractRevision20261109.SourceHeatFourierBridge

namespace Knot036.Gaussian

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1500000

variable {I : Type*} [Fintype I] [DecidableEq I]

def rotatedDeck (θ : ℝ) (L : Matrix I I ℝ) :
    Bool → Matrix (Fin 4 × I) (Fin 4 × I) ℝ
  | true => rot (cos θ) (sin θ) ⊗ₖ L
  | false => rot (cos θ) (sin θ) ⊗ₖ (1 : Matrix I I ℝ)

def rotatedSpinDelta (R : CurvatureArray) (F : Fin 6 → Matrix I I ℝ) :
    Bool → Matrix (Fin 4 × I) (Fin 4 × I) ℝ
  | true =>
    ((baseTarget R ⊗ₖ (1 : Matrix I I ℝ)) + ∑ p, V p ⊗ₖ F p) -
      ((baseSource R ⊗ₖ (1 : Matrix I I ℝ)) - ∑ p, U p ⊗ₖ F p)
  | false =>
    (baseTarget R ⊗ₖ (1 : Matrix I I ℝ)) - (baseSource R ⊗ₖ (1 : Matrix I I ℝ))

def rotatedTriangleDelta (R : CurvatureArray) (Z : Matrix I I ℝ) (e : Bool) :
    Matrix (Fin 4 × I) (Fin 4 × I) ℝ :=
  let C₁ := ∑ q, R 3 q • P q
  let C₂ := ∑ q, R 3 q • T q
  match e with
  | true =>
    ((C₁ ⊗ₖ (1 : Matrix I I ℝ)) + ((1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ Z)) -
      ((C₂ ⊗ₖ (1 : Matrix I I ℝ)) + ((1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ Z))
  | false =>
    (C₁ ⊗ₖ (1 : Matrix I I ℝ)) - (C₂ ⊗ₖ (1 : Matrix I I ℝ))

def rotatedNormalWeight (θ : ℝ) (z : Fin 2 → ℝ) : ℝ :=
  ((4 * π) ^ 2)⁻¹ * planeGaussian ((1 - cos θ) / 2) z

/-- The first Bool selects the twist and the second selects the source term. -/
def rotatedNormalIntegrand
    (K H : Bool → Bool → ℝ → (Fin 2 → ℝ) → Matrix (Fin 4 × I) (Fin 4 × I) ℝ)
    (w : ℝ → (Fin 2 → ℝ) → ℝ) (h : ℝ) (z : Fin 2 → ℝ) : ℝ :=
  w h z * Matrix.trace
    ((H true true h z * K true true h z - H true false h z * K true false h z) -
      (H false true h z * K false true h z - H false false h z * K false false h z)) / h ^ 2

private theorem rotated_trace_limit_value (θ : ℝ) (R : CurvatureArray) (L Z : Matrix I I ℝ)
    (F : Fin 6 → Matrix I I ℝ) (z : Fin 2 → ℝ) :
    rotatedNormalWeight θ z *
      (Matrix.trace (rotatedDeck θ L true * rotatedSpinDelta R F true +
        (sin θ / 2 * planeQuadratic z) • (rotatedDeck θ L true * rotatedTriangleDelta R Z true)) -
      Matrix.trace (rotatedDeck θ L false * rotatedSpinDelta R F false +
        (sin θ / 2 * planeQuadratic z) • (rotatedDeck θ L false * rotatedTriangleDelta R Z false))) =
      normalTerm θ (spinTerm R (cos θ) (sin θ) L F) (triangleTerm R (cos θ) (sin θ) L Z) z := by
  simp only [rotatedNormalWeight, normalTerm, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    spinTerm, triangleTerm, rotatedDeck, rotatedSpinDelta, rotatedTriangleDelta]
  ring

theorem rotated_limit (q : ℕ) (θ x y c : ℝ) (hs : sin (θ / 2) ≠ 0)
    (R : CurvatureArray) (L Z : Matrix I I ℝ) (F : Fin 6 → Matrix I I ℝ)
    (hsym : ∀ p r, R p r = R r p) (hB : R 0 3 + R 1 4 + R 2 5 = 0)
    (hx : R 0 0 = -2 * π * x) (hy : R 0 3 = -2 * π * y)
    (hL : L.trace - (Fintype.card I : ℝ) = 2 * cos (q * θ) - 2)
    (hF : Matrix.trace (L * F 0) = 8 * π * sin (q * θ) * c)
    (K H : Bool → Bool → ℝ → (Fin 2 → ℝ) → Matrix (Fin 4 × I) (Fin 4 × I) ℝ)
    (C E : Bool → Bool → (Fin 2 → ℝ) → Matrix (Fin 4 × I) (Fin 4 × I) ℝ)
    (w : ℝ → (Fin 2 → ℝ) → ℝ) (bound : (Fin 2 → ℝ) → ℝ)
    (hK : ∀ᵐ z ∂volume, ∀ e d,
      Tendsto (fun h => (h ^ 2)⁻¹ • (K e d h z - 1)) (𝓝[>] (0 : ℝ)) (𝓝 (C e d z)))
    (hH : ∀ᵐ z ∂volume, ∀ e d,
      Tendsto (fun h => (h ^ 2)⁻¹ • (H e d h z - rotatedDeck θ L e))
        (𝓝[>] (0 : ℝ)) (𝓝 (E e d z)))
    (hC : ∀ᵐ z ∂volume, ∀ e, C e true z - C e false z = rotatedSpinDelta R F e)
    (hE : ∀ᵐ z ∂volume, ∀ e, E e true z - E e false z =
      (sin θ / 2 * planeQuadratic z) • (rotatedDeck θ L e * rotatedTriangleDelta R Z e))
    (hw : ∀ᵐ z ∂volume, Tendsto (fun h => w h z) (𝓝[>] (0 : ℝ)) (𝓝 (rotatedNormalWeight θ z)))
    (hMeas : ∀ᶠ h in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (rotatedNormalIntegrand K H w h) volume)
    (hBound : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᵐ z ∂volume, ‖rotatedNormalIntegrand K H w h z‖ ≤ bound z)
    (hIntegrable : Integrable bound volume) :
    Tendsto (fun h => ∫ z, rotatedNormalIntegrand K H w h z ∂volume) (𝓝[>] (0 : ℝ))
      (𝓝 (sectorDensity q θ x y c)) := by
  have hPointwise : ∀ᵐ z ∂volume,
      Tendsto (fun h => rotatedNormalIntegrand K H w h z) (𝓝[>] (0 : ℝ))
        (𝓝 (normalTerm θ (spinTerm R (cos θ) (sin θ) L F)
          (triangleTerm R (cos θ) (sin θ) L Z) z)) := by
    filter_upwards [hK, hH, hC, hE, hw] with z hzK hzH hzC hzE hzw
    have hProduct (e : Bool) :
        Tendsto (fun h => Matrix.trace
          (H e true h z * K e true h z - H e false h z * K e false h z) / h ^ 2)
          (𝓝[>] (0 : ℝ))
          (𝓝 (Matrix.trace (rotatedDeck θ L e * rotatedSpinDelta R F e +
            (sin θ / 2 * planeQuadratic z) • (rotatedDeck θ L e * rotatedTriangleDelta R Z e)))) := by
      have hTrace := tendsto_normal_trace_product_sub
        (fun h => K e true h z) (fun h => K e false h z)
        (fun h => H e true h z) (fun h => H e false h z)
        (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) (rotatedDeck θ L e)
        (C e true z) (C e false z) (E e true z) (E e false z)
        (hzK e true) (hzK e false) (hzH e true) (hzH e false)
      simpa only [hzC e, hzE e, mul_one] using hTrace
    have hWeighted := hzw.mul ((hProduct true).sub (hProduct false))
    rw [rotated_trace_limit_value θ R L Z F z] at hWeighted
    simpa only [rotatedNormalIntegrand, Matrix.trace_sub, sub_div, mul_div_assoc] using hWeighted
  have hIntegral := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure (Fin 2 → ℝ))) bound hMeas hBound hIntegrable hPointwise
  rwa [rotated_sector q θ x y c hs R L Z F hsym hB hx hy hL hF] at hIntegral

#print axioms rotatedDeck
#print axioms rotatedSpinDelta
#print axioms rotatedTriangleDelta
#print axioms rotatedNormalWeight
#print axioms rotatedNormalIntegrand
#print axioms rotated_limit

end Knot036.Gaussian

end
