import TravelRay036
import CapSelectedZero
import GaugeShift
import ScaledFirst036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2150000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


variable {α : ℝ} {C D : FibreConn} {R : Plane → Frame4}
  {P Q : Plane → ℕ → KernelMatrix Row} {σ τ : Fin 4 → FlatOp}
  {H Z : ZeroMatrix} {y n m : Plane}

def rowEval (R : Plane → Frame4) (H : ZeroMatrix) (P : Plane → ℕ → KernelMatrix Row)
    (s : Plane) (j : ℕ) (y : Plane) :=
  traceRow (H y) (P y) j (planeArg (R y) s)

def rowStart (R : Plane → Frame4) (H : ZeroMatrix) (P : Plane → ℕ → KernelMatrix Row)
    (s : Plane) (h : ℝ) (z : Plane) : ℝ :=
  rowEval R H P s 0 z + h * rowEval R H P s 1 z + h ^ 2 * rowEval R H P s 2 z

def rowFull (R : Plane → Frame4) (H : ZeroMatrix) (P : Plane → ℕ → KernelMatrix Row)
    (s : Plane) (h : ℝ) (z : Plane) : ℝ :=
  ∑ j ∈ Finset.range 6, h ^ j * rowEval R H P s j z

def rayValue (C : FibreConn) (H : ZeroMatrix) (R : Plane → Frame4)
    (σ τ : Fin 4 → FlatOp) (y n s : Plane) : ℝ :=
  flatTr (H y * connectionField C y s n) / 2 -
    flatTr (H y * centreValue σ τ (pullForm C (R y) y))

theorem rowStart_eq {p q : Poly} {z : Plane}
    (ht : localTravel α (pullForm C (R z) z) σ τ p q (P z))
    (H : ZeroMatrix) (s : Plane) (h : ℝ) :
    rowStart R H P s h z = α * deckTrace H z +
      h * (firstScalar α C R P s z * deckTrace H z - α * lineTrace H C s z) +
      h ^ 2 * rowEval R H P s 2 z := by
  unfold rowStart rowEval
  rw [traceRow_zero ht, traceRow_one_scaled ht]
  rfl

theorem rowTail_tends (s : Plane)
    (he : ∀ j, ContinuousAt (rowEval R H P s j) y) (n : Plane) :
    Tendsto (fun h : ℝ => (rowFull R H P s h (ray036 y n h) -
      rowStart R H P s h (ray036 y n h)) / h^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ha (j : ℕ) (hj : 0 < j) :
      Tendsto (fun h : ℝ => h ^ j * rowEval R H P s (j+2) (ray036 y n h))
        (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hx : Tendsto (ray036 y n) (𝓝[>] (0:ℝ)) (𝓝 y) := by
      simpa only [ray036,zero_smul,add_zero] using!
        ((ray036_deriv y n 0).continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
    have hid : Tendsto (fun h => h) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_pow hj.ne', zero_mul] using!
      (hid.pow j).mul (((he (j+2)).tendsto).comp hx)
  have lim := ((ha 1 (by decide)).add (ha 2 (by decide))).add (ha 3 (by decide))
  simp only [add_zero] at lim
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have h0 : h ≠ 0 := (show 0 < h from hh).ne'
  simp only [rowFull,rowStart,Finset.sum_range_succ, Finset.sum_range_zero]
  field_simp
  ring

theorem turned_limit {p q : Poly}
    (hc : ContDiffAt ℝ ∞ C y) (hh : ContDiffAt ℝ ∞ H y)
    (hp : ContinuousAt (firstScalar α C R P (m - n)) y)
    (he : ∀ j, ContinuousAt (rowEval R H P (m - n) j) y)
    (hl : triangleLaw H C y n m)
    (ht : localTravel α (pullForm C (R y) y) σ τ p q (P y))
    (hloc : ∀ᶠ z in 𝓝 y, ∃ p q, localTravel α (pullForm C (R z) z) σ τ p q (P z)) :
    let s := m - n
    Tendsto (fun h : ℝ => let z := ray036 y n h
      (rowFull R H P s h z - (α + h * firstScalar α C R P s z) * deckTrace H y) / h^2)
      (𝓝[>] (0:ℝ))
      (𝓝 (MvPolynomial.eval (planeArg (R y) s) q * deckTrace H y +
        α * rayValue C H R σ τ y n s)) := by
  let s := m-n
  let l := firstScalar α C R P s
  let k := rowEval R H P s 2
  have hlim := ray_travel_limit C H y n m α l k hc hh hp (he 2) hl
  dsimp only at hlim
  have hs : α / 2 * (flatTr (H y * connectionField C y s n) - endTrace H C s y) +
      l y * lineTrace H C s y + k y =
      MvPolynomial.eval (planeArg (R y) s) q * deckTrace H y + α * rayValue C H R σ τ y n s := by
    unfold k rowEval
    rw [traceRow_two_scaled ht (hc.differentiableAt (by simp))]
    simp only [l,lineTrace,endTrace,deckTrace,rayValue]
    ring
  have hx : Tendsto (ray036 y n) (𝓝[>] (0:ℝ)) (𝓝 y) := by
    simpa only [ray036,zero_smul,add_zero] using!
      ((ray036_deriv y n 0).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
  have lim := hlim.add (rowTail_tends s he n)
  rw [add_zero, hs] at lim
  refine lim.congr' ?_
  filter_upwards [hx.eventually hloc] with h ht'
  obtain ⟨p', q', hp'⟩ := ht'
  dsimp only
  rw [rowStart_eq hp']
  unfold k l s
  ring

#print axioms rowEval
#print axioms rowStart
#print axioms rowFull
#print axioms rayValue
#print axioms rowStart_eq
#print axioms rowTail_tends
#print axioms turned_limit
end Knot036.Chart
end
