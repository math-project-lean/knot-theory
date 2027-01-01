import SectorMoments
import Meridian036

noncomputable section

open scoped BigOperators

namespace Knot036.Chart

open Gaussian
open KnotHolonomy.ContractRevision20261109 SourceHeatFourierBridge SourceFiniteFourier

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem val_nonidentity {n : ℕ} [NeZero n] (k : ZMod n) (hk : k ≠ 0) :
    k.val ∈ nonIdentity n := by
  change k.val ∈ (Finset.range n).erase 0
  exact Finset.mem_erase.mpr
    ⟨(ZMod.val_pos.mpr hk).ne', Finset.mem_range.mpr (ZMod.val_lt k)⟩

theorem val_angle (n : ℕ) (k : ZMod n) : turnAngle n k = deckAngle n k.val := rfl

private theorem val_sector_sum (n : ℕ) [NeZero n] (q : ℕ) (x y c : ℝ) :
    (∑ k ∈ Finset.univ.erase (0 : ZMod n), sectorDensity q (turnAngle n k) x y c) =
      ∑ k ∈ nonIdentity n, sectorDensity q (deckAngle n k) x y c := by
  classical
  refine Finset.sum_bij (fun (k : ZMod n) _ => k.val) ?_ ?_ ?_ ?_
  · intro k hk
    exact val_nonidentity k (Finset.mem_erase.mp hk).1
  · intro i _ j _ hij
    exact ZMod.val_injective n hij
  · intro k hk
    change k ∈ (Finset.range n).erase 0 at hk
    have hk₀ : k ≠ 0 := (Finset.mem_erase.mp hk).1
    have hk₁ : k < n := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
    have hv : (k : ZMod n).val = k := ZMod.val_natCast_of_lt hk₁
    have hne : (k : ZMod n) ≠ 0 := by
      intro h
      apply hk₀
      rw [← hv, h, ZMod.val_zero]
    exact ⟨(k : ZMod n), Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, hv⟩
  · intro k _
    rw [val_angle]

theorem orbit_fourier {n ell : ℕ} [NeZero n] {ω : ℝ} (hn : 0 < n) (ho : 0 < ω)
    (ho' : ω < 1 / 2) (he : (n : ℝ) * ω = (ell : ℝ)) (x y c : ℝ) :
    ((n : ℝ)⁻¹) * (∑ k ∈ Finset.univ.erase (0 : ZMod n),
      sectorDensity (2 * ell) (turnAngle n k) x y c) =
      x + 4 * ω * (1 - 2 * ω) * ((n : ℝ) * y) + 4 * (4 * ω - 1) * c := by
  have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hQ : ((n : ℝ) * y) / (n : ℝ) = y := by
    field_simp [hn₀] <;> ring
  have hFourier := actual_source_normalized_density_sum hn ho ho' he x ((n : ℝ) * y) c
  rw [hQ] at hFourier
  calc
    _ = (∑ k ∈ nonIdentity n, sectorDensity (2 * ell) (deckAngle n k) x y c) / (n : ℝ) := by
      rw [val_sector_sum n (2 * ell) x y c, div_eq_mul_inv, mul_comm ((n : ℝ)⁻¹)]
    _ = _ := hFourier

#print axioms val_nonidentity
#print axioms val_angle
#print axioms orbit_fourier

end Knot036.Chart

end

