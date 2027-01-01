import TurnBounds036
import TravelBounds036
import LocalDensity
import TurnedEstimate036
import TurnedPair036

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

def rawTurn (C : FibreConn) (H : ZeroMatrix) (R : Plane → Frame4)
    (P : Plane → ℕ → KernelMatrix Row) (α : ℝ) (y n m : Plane) (h : ℝ) : ℝ :=
  let z := ray036 y n h
  let s := m - n
  let u := (R z).symm s
  gauss4 u * (rowFull R H P s h z -
    (α+h*firstScalar α C R P s z)*deckTrace H y) / h^2

theorem near_envelope (B M : ℝ) (hB : 0 < B) (hM : 0 < M)
    (h : ℝ) (hh : h ∈ Ioc (0:ℝ) 1)
    (ht : ∃ p q, localTravel α (pullForm C (R (ray036 y n h)) (ray036 y n h))
      σ τ p q (P (ray036 y n h)))
    (hTaylor :
      let z := ray036 y n h
      let s := m - n
      let g := lineTrace H C s
      |deckTrace H z - deckTrace H y - h * g y| ≤ B * (1 + ‖n‖) ^ 2 * h ^ 2 ∧
      |g z - g y| ≤ B * (1 + ‖n‖) ^ 2 * h ∧ |g y| ≤ B * (1 + ‖n‖) ^ 2)
    (hRows :
      let z := ray036 y n h
      let s := m - n
      let u := (R z).symm s
      |gauss4 u * firstScalar α C R P s z| ≤ M * (1+‖n‖) * attenuate u ∧
      ∀ j < 6, |gauss4 u * rowEval R H P s j z| ≤ M * attenuate u) :
    |rawTurn C H R P α y n m h| ≤
      coneBound α B M * (1+‖n‖)^3 * attenuate ((R (ray036 y n h)).symm (m-n)) := by
  let z := ray036 y n h
  let s := m - n
  let u := (R z).symm s
  let N := B * (1+‖n‖) ^ 2
  exact (turned_estimate R C H P σ τ s z α h (gauss4 u) (deckTrace H y)
    (lineTrace H C s y) N N (M * (1+‖n‖) * attenuate u) (M * attenuate u)
    hh ht hTaylor.1 hTaylor.2.1 hTaylor.2.2 hRows.1 hRows.2).trans (cone_bound α B M hB hM n u)

theorem far_envelope (M δ : ℝ) (hM : 0 < M) (hδ : 0 < δ) (h : ℝ)
    (hh : h ∈ Ioc (0:ℝ) 1) (hl : δ ≤ h * ‖n‖)
    (hRows :
      let z := ray036 y n h
      let s := m - n
      let u := (R z).symm s
      ∀ j < 6, |gauss4 u * rowEval R H P s j z| ≤ M * attenuate u) :
    let z := ray036 y n h
    let s := m-n
    let u := (R z).symm s
    |gauss4 u * rowFull R H P s h z / h ^ 2| ≤
      (6 * M / δ^2) * (1+‖n‖)^3 * attenuate u := by
  let z := ray036 y n h
  let s := m - n
  let u := (R z).symm s
  exact coarse_bound n hh.1 hδ hM (show 0 < attenuate u from Real.exp_pos _) hl
    (rowFull_bound R H P s z h (gauss4 u) (M*attenuate u) hh hRows).1

theorem subtract_near (h : ℝ)
    (ht : twinRows α R C D σ τ P Q (ray036 y n h)) (he : deckTrace H y = deckTrace Z y) :
    let z := ray036 y n h
    let s := m - n
    let u := (R z).symm s
    gauss4 u * pairedTurn R H Z P Q s h z =
      rawTurn C H R P α y n m h - rawTurn D Z R Q α y n m h := by
  simp only [rawTurn, pairedTurn, ht.first (m-n), he]
  ring

#print axioms rawTurn
#print axioms near_envelope
#print axioms far_envelope
#print axioms subtract_near
end Knot036.Chart
end
