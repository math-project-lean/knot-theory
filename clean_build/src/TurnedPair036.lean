import PhysicalBoth
import TurnedRow036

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

def twinRows (α : ℝ) (R : Plane → Frame4) (C D : FibreConn)
    (σ τ : Fin 4 → FlatOp) (P Q : Plane → ℕ → KernelMatrix Row) (z : Plane) : Prop :=
  ∃ p q, localTravel α (pullForm C (R z) z) σ τ p q (P z) ∧
    localTravel α (pullForm D (R z) z) τ σ p q (Q z)

def pairedTurn (R : Plane → Frame4) (H Z : ZeroMatrix)
    (P Q : Plane → ℕ → KernelMatrix Row) (s : Plane) (h : ℝ) (z : Plane) : ℝ :=
  (rowFull R H P s h z - rowFull R Z Q s h z) / h ^ 2

theorem twinRows.first {z : Plane} (ht : twinRows α R C D σ τ P Q z) (s : Plane) :
    firstScalar α C R P s z = firstScalar α D R Q s z := by
  obtain ⟨p,q,hp,hq⟩ := ht
  rw [firstScalar_eq hp, firstScalar_eq hq]

theorem paired_turn_limit
    (hc : ContDiffAt ℝ ∞ C y) (hd : ContDiffAt ℝ ∞ D y)
    (hh : ContDiffAt ℝ ∞ H y) (hz : ContDiffAt ℝ ∞ Z y)
    (hp : ContinuousAt (firstScalar α C R P (m - n)) y)
    (he : ∀ j, ContinuousAt (rowEval R H P (m - n) j) y)
    (hf : ∀ j, ContinuousAt (rowEval R Z Q (m - n) j) y)
    (hl : triangleLaw H C y n m) (hr : triangleLaw Z D y n m)
    (ht : deckTrace H y = deckTrace Z y) (htw : ∀ᶠ z in 𝓝 y, twinRows α R C D σ τ P Q z) :
    Tendsto (fun h : ℝ => pairedTurn R H Z P Q (m-n) h (ray036 y n h))
      (𝓝[>] (0:ℝ))
      (𝓝 (α * (rayValue C H R σ τ y n (m-n) - rayValue D Z R τ σ y n (m-n)))) := by
  obtain ⟨p,q,h₁,h₂⟩ := htw.self_of_nhds
  have hE : firstScalar α C R P (m-n) =ᶠ[𝓝 y] firstScalar α D R Q (m-n) :=
    htw.mono (fun _ t => t.first _)
  have hL := turned_limit hc hh hp he hl h₁ (htw.mono fun z hz => by
    obtain ⟨p,q,hp,_⟩ := hz
    exact ⟨p,q,hp⟩)
  have hR := turned_limit hd hz (hp.congr hE) hf hr h₂ (htw.mono fun z hz => by
    obtain ⟨p,q,_,hq⟩ := hz
    exact ⟨p,q,hq⟩)
  have hx : Tendsto (ray036 y n) (𝓝[>] (0:ℝ)) (𝓝 y) := by
    simpa only [ray036,zero_smul,add_zero] using!
      ((ray036_deriv y n 0).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
  dsimp only at hL hR
  rw [ht] at hL
  have Hlim := hL.sub hR
  rw [add_sub_add_left_eq_sub,← mul_sub] at Hlim
  refine Hlim.congr' ?_
  filter_upwards [hx.eventually hE] with h h'
  rw [h', ← sub_div, sub_sub_sub_cancel_right]
  rfl

#print axioms twinRows
#print axioms pairedTurn
#print axioms twinRows.first
#print axioms paired_turn_limit
end Knot036.Chart
end
