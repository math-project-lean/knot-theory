import SectorMoments
import RotatedSpin
import DeckTrace
noncomputable section
namespace Knot036.Gaussian
open MeasureTheory Real
open scoped Kronecker Matrix BigOperators
open KnotHolonomy.ContractRevision20261109.SourceHeatFourierBridge
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1250000

abbrev CurvatureArray := Fin 6 → Fin 6 → ℝ
variable {I : Type*} [Fintype I] [DecidableEq I]

def spinTerm (R : CurvatureArray) (c s : ℝ) (L : Matrix I I ℝ)
    (F : Fin 6 → Matrix I I ℝ) : ℝ :=
  Matrix.trace ((rot c s ⊗ₖ L) *
    (((baseTarget R ⊗ₖ (1 : Matrix I I ℝ)) + ∑ p, V p ⊗ₖ F p) -
     ((baseSource R ⊗ₖ (1 : Matrix I I ℝ)) - ∑ p, U p ⊗ₖ F p))) -
  Matrix.trace ((rot c s ⊗ₖ (1 : Matrix I I ℝ)) *
    ((baseTarget R ⊗ₖ (1 : Matrix I I ℝ)) - (baseSource R ⊗ₖ (1 : Matrix I I ℝ))))

def triangleTerm (R : CurvatureArray) (c s : ℝ) (L Z : Matrix I I ℝ) : ℝ :=
  let C₁ := ∑ q, R 3 q • P q
  let C₂ := ∑ q, R 3 q • T q
  Matrix.trace ((rot c s ⊗ₖ L) *
    (((C₁ ⊗ₖ (1 : Matrix I I ℝ)) + ((1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ Z)) -
     ((C₂ ⊗ₖ (1 : Matrix I I ℝ)) + ((1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ Z)))) -
  Matrix.trace ((rot c s ⊗ₖ (1 : Matrix I I ℝ)) *
    ((C₁ ⊗ₖ (1 : Matrix I I ℝ)) - (C₂ ⊗ₖ (1 : Matrix I I ℝ))))

theorem spinTerm_eq (R : CurvatureArray) (c s : ℝ) (L : Matrix I I ℝ)
    (F : Fin 6 → Matrix I I ℝ)
    (hsym : ∀ p q, R p q = R q p) (hB : R 0 3 + R 1 4 + R 2 5 = 0) :
    spinTerm R c s L F = 2 * (1 - c) * (R 0 0 + R 0 3) *
      (L.trace - (Fintype.card I : ℝ)) + (-4 * s) * Matrix.trace (L * F 0) := by
  rw [spinTerm, deck_curvature_trace, trace_rot_base_difference R c s hsym hB]
  simp [trace_rot_symbol_sum]

theorem triangleTerm_eq (R : CurvatureArray) (c s : ℝ) (L Z : Matrix I I ℝ) :
    triangleTerm R c s L Z = 2 * s * R 3 0 * (L.trace - (Fintype.card I : ℝ)) := by
  unfold triangleTerm
  dsimp only
  rw [deck_potential_trace,trace_rot_normal_difference]

theorem rotated_sector (q : ℕ) (θ x y c : ℝ) (hs : sin (θ/2) ≠ 0)
    (R : CurvatureArray) (L Z : Matrix I I ℝ) (F : Fin 6 → Matrix I I ℝ)
    (hsym : ∀ p r, R p r = R r p) (hB : R 0 3 + R 1 4 + R 2 5 = 0)
    (hx : R 0 0 = -2 * π * x) (hy : R 0 3 = -2 * π * y)
    (hL : L.trace - (Fintype.card I : ℝ) = 2 * cos (q*θ) - 2)
    (hF : Matrix.trace (L * F 0) = 8 * π * sin (q*θ) * c) :
    (∫ z, normalTerm θ (spinTerm R (cos θ) (sin θ) L F)
      (triangleTerm R (cos θ) (sin θ) L Z) z) = sectorDensity q θ x y c := by
  apply sector_moments _ _ _ _ _ _ _ hs
  · rw [spinTerm_eq R _ _ L F hsym hB,hL,hF,hx,hy]
  · rw [triangleTerm_eq,hsym 3 0,hy,hL]

#print axioms spinTerm_eq
#print axioms triangleTerm_eq
#print axioms rotated_sector
end Knot036.Gaussian
end
