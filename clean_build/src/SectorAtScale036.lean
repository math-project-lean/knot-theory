import PhysicalBoth
import TurnedRow036

noncomputable section

open scoped BigOperators

namespace Knot036.Chart

open Gaussian

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private theorem wave_scaled_columns (p : WavePoly) (h : ℝ) (hh : 0 < h) (u : Plane) :
    wave p (h ^ 2) (h • u) = (Real.exp (-‖u‖ ^ 2 / 4) / h ^ 4) •
      (∑ j ∈ Finset.range 6, h ^ j •
        (WithLp.toLp 2 (fun i => MvPolynomial.eval u.ofLp (p j i)) : Fibre)) := by
  have hArg : (fun i : Fin 4 => (h • u).ofLp i / h) = u.ofLp := by
    funext i
    change (h • u) i / h = u i
    rw [PiLp.smul_apply, smul_eq_mul, mul_comm h (u i), mul_div_cancel_right₀ _ hh.ne']
  have hNorm : (∑ i : Fin 4, u.ofLp i ^ 2) = ‖u‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq u).symm
  apply (WithLp.ext_iff 2).mpr
  funext i
  let Q : Fibre →L[ℝ] ℝ := EuclideanSpace.proj i
  have hEval (j : ℕ) :
      Q (WithLp.toLp 2 (fun l => MvPolynomial.eval u.ofLp (p j l))) =
        MvPolynomial.eval u.ofLp (p j i) := rfl
  change wave p (h ^ 2) (h • u) i = Q ((Real.exp (-‖u‖ ^ 2 / 4) / h ^ 4) •
    (∑ j ∈ Finset.range 6, h ^ j •
      (WithLp.toLp 2 (fun l => MvPolynomial.eval u.ofLp (p j l)) : Fibre)))
  rw [wave_at, Real.sqrt_sq hh.le]
  simp only [bundle, scaled, hArg, packet]
  simp only [Gaussian.bell, hNorm, map_smul, map_sum, smul_eq_mul,
    hEval, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem sector_entry_scaled (R : Plane → Frame4) (b η : Plane → ℝ)
    (p : Fin 12 → Plane → WavePoly) (δ : Plane → Plane) (H : ZeroMatrix) (h : ℝ)
    (hh : 0 < h) (y s : Plane) (hd : δ y - y = h • s) :
    let u := (R y).symm s
    h ^ 2 * sectorEntry b δ H (fun k => pulse R b η (p k)) (h ^ 2) y =
      (b y ^ 2 * volumeFactor (R y) * η (h • u)) *
        (Real.exp (-‖u‖ ^ 2 / 4) * rowFull R H (packedRows p) s h y / h ^ 2) := by
  dsimp only
  let u := (R y).symm s
  let a := b y ^ 2 * volumeFactor (R y) * η (h • u)
  let e := Real.exp (-‖u‖ ^ 2 / 4)
  let c (k : Fin 12) (j : ℕ) : Fibre :=
    WithLp.toLp 2 (fun i => MvPolynomial.eval u.ofLp (p k y j i))
  change h ^ 2 * sectorEntry b δ H (fun k => pulse R b η (p k)) (h ^ 2) y =
    a * (e * rowFull R H (packedRows p) s h y / h ^ 2)
  have hx : (R y).symm (δ y - y) = h • u := by
    rw [hd, map_smul]
  have hPulse (k : Fin 12) :
      b y * (H y (pulse R b η (p k) (h ^ 2) y (δ y))) k =
        (a * (e / h ^ 4)) * ∑ j ∈ Finset.range 6, h ^ j * (H y (c k j)) k := by
    rw [pulse_at R b η (p k) (h ^ 2) (pow_pos hh 2) y (δ y), hx,
      wave_scaled_columns (p k y) h hh u]
    let Q : Fibre →L[ℝ] ℝ := (EuclideanSpace.proj k).comp (H y)
    change b y * Q ((b y * volumeFactor (R y)) • (η (h • u) •
      ((e / h ^ 4) • ∑ j ∈ Finset.range 6, h ^ j • c k j))) =
        (a * (e / h ^ 4)) * ∑ j ∈ Finset.range 6, h ^ j * Q (c k j)
    simp only [map_smul, map_sum, smul_eq_mul, a, pow_two]
    ring
  have hRead (j : ℕ) : (∑ k, (H y (c k j)) k) = rowEval R H (packedRows p) s j y :=
    (traceRow_columns (H y) p y j (planeArg (R y) s)).symm
  have hSum : (∑ k : Fin 12, ∑ j ∈ Finset.range 6, h ^ j * (H y (c k j)) k) =
      rowFull R H (packedRows p) s h y := by
    rw [Finset.sum_comm]
    unfold rowFull
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum, hRead]
  unfold sectorEntry
  simp_rw [hPulse]
  rw [← Finset.mul_sum, hSum]
  field_simp [hh.ne'] <;> ring

#print axioms Knot036.Chart.sector_entry_scaled

end Knot036.Chart
