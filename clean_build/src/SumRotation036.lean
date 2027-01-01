import OrbitFourier036
import VirtualMoment036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


open Real
open KnotHolonomy.ContractRevision20261109 SourceHeatFourierBridge

def tangentValue (M : CurvatureArray) := M 0 0 / (-2 * π)
def normalValue (M : CurvatureArray) := M 0 3 / (-2 * π)

def clearAverage (n : ℕ) [NeZero n] (M : CurvatureArray) :=
  (n:ℝ)⁻¹ * ∑ k ∈ Finset.univ.erase (0:ZMod n), spinAverage (turnAngle n k) M 0 1

theorem averaged_rotation {n ell : ℕ} [NeZero n] {om : ℝ}
    (hn : 0 < n) (ho : 0 < om) (ho' : om < 1 / 2) (he : (n:ℝ)*om = ell)
    (M : CurvatureArray) (F : Fin 6 → Hue) (L : ZMod n → Hue)
    (c : ℝ) (hm : M 3 0 = M 0 3)
    (hL : ∀ k, k ≠ 0 → (L k).trace - 3 = 2*cos ((2*ell:ℕ) * turnAngle n k)-2)
    (hF : ∀ k, k ≠ 0 → Matrix.trace (L k * F 0) = -8 * π * sin ((2*ell:ℕ)*turnAngle n k)*c) :
    (n:ℝ)⁻¹ * (∑ k ∈ Finset.univ.erase (0:ZMod n), spinAverage (-turnAngle n k) M F (L k)) =
      clearAverage n M + (tangentValue M +
        4 * om * (1-2*om) * ((n:ℝ) * normalValue M) + 4 * (4*om-1) * c) := by
  have hθ (k : ZMod n) (hk : k ≠ 0) :
      spinAverage (-turnAngle n k) M F (L k) =
        spinAverage (turnAngle n k) M 0 1 +
        sectorDensity (2*ell) (turnAngle n k) (tangentValue M) (normalValue M) c := by
    have ht := turn_small k hk
    have hs := sin_pos_of_pos_of_lt_pi ht.1 ht.2
    have hx : M 0 0 = -2 * π * tangentValue M := by
      unfold tangentValue
      field_simp [pi_ne_zero]
    have hy : M 0 3 = -2 * π * normalValue M := by
      unfold normalValue
      field_simp [pi_ne_zero]
    exact virtual_moment _ _ _ _ _ _ _ _ hs.ne' hm hx hy (hL k hk) (hF k hk)
  rw [Finset.sum_congr rfl (fun k hk => hθ k (Finset.mem_erase.mp hk).1), Finset.sum_add_distrib,
    mul_add, orbit_fourier hn ho ho' he]
  rfl

theorem averaged_weighted {n ell : ℕ} [NeZero n] {om : ℝ}
    (hn : 0 < n) (ho : 0 < om) (ho' : om < 1 / 2) (he : (n:ℝ)*om = ell)
    (M : CurvatureArray) (F : Fin 6 → Hue) (L : ZMod n → Hue)
    (c b J : ℝ) (hJ : 0 < J) (hm : M 3 0 = M 0 3)
    (hL : ∀ k, k ≠ 0 → (L k).trace - 3 = 2*cos ((2*ell:ℕ) * turnAngle n k)-2)
    (hF : ∀ k, k ≠ 0 → Matrix.trace (L k * F 0) =
      -8 * π * sin ((2*ell:ℕ)*turnAngle n k)*(J*c)) :
    (n:ℝ)⁻¹ * (∑ k ∈ Finset.univ.erase (0:ZMod n), b ^ 2 / J *
        spinAverage (-turnAngle n k) M F (L k)) =
      b^2 / J * clearAverage n M +
      b^2 / J * tangentValue M +
      4 * om * (1-2*om) * (b^2 / J * ((n:ℝ) * normalValue M)) +
      4 * (4*om-1) * (b^2 * c) := by
  rw [← Finset.mul_sum, mul_left_comm,
      averaged_rotation hn ho ho' he M F L _ hm hL hF]
  field_simp
  <;> ring

#print axioms tangentValue
#print axioms normalValue
#print axioms clearAverage
#print axioms averaged_rotation
#print axioms averaged_weighted
end Knot036.Chart
end
