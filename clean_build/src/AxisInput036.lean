import AxisEnvelope036
import LocalDensity
import TurnedEstimate036
import SectorAtScale036
import TurnedPair036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


variable {U : Set Plane} {R : Plane → Frame4} {b : Plane → ℝ}
  {A : FirstMatrix} {B : ZeroMatrix} {α : ℝ} {δ : TangentMat}
  {C D : FibreConn} {H Z : ZeroMatrix} {σ τ : Fin 4 → FlatOp}

variable {r : GaussianAtlas U R b A B} {e : Plane → Plane}

structure AxisInput (r : GaussianAtlas U R b A B) (α : ℝ)
    (e : Plane → Plane) (δ : TangentMat)
    (C D : FibreConn) (H Z : ZeroMatrix) : Prop where
  direct : ∀ k, ContDiffOn ℝ ∞ (A k) U
  zeroth : ContDiffOn ℝ ∞ B U
  localEq : EqOn e δ U
  fixed : ∀ x, δ (axisBase x) = axisBase x
  gap : ∃ a : ℝ, 0 < a ∧ ∀ z, a * ‖z‖ ≤ ‖δ (axisNorm z) - axisNorm z‖
  source : ContDiffOn ℝ ∞ C U
  target : ContDiffOn ℝ ∞ D U
  rotate : ContDiffOn ℝ ∞ H U
  turn : ContDiffOn ℝ ∞ Z U
  sourceLaw : deckParallel U δ C H
  targetLaw : deckParallel U δ D Z
  equal : ∀ x, axisBase x ∈ U → deckTrace H (axisBase x) = deckTrace Z (axisBase x)
  travel : ∀ z ∈ U, twinRows α R C D primary secondary (packedRows r.p) (packedRows r.q) z

def offEntry (r : GaussianAtlas U R b A B) (e : Plane → Plane) (H Z : ZeroMatrix)
    (h : ℝ) (y : Plane) : ℝ :=
  sectorEntry b e H r.F (h^2) y - sectorEntry b e Z r.G (h^2) y

def offLimit (R : Plane → Frame4) (b : Plane → ℝ) (α : ℝ)
    (δ : TangentMat) (C D : FibreConn) (H Z : ZeroMatrix) (p : Axis2 × Axis2) : ℝ :=
  let y := axisBase p.1
  let n := axisNorm p.2
  let s := δ n - n
  let u := (R y).symm s
  b y ^ 2 * volumeFactor (R y) * (gauss4 u *
    (α * (rayValue C H R primary secondary y n s - rayValue D Z R secondary primary y n s)))

theorem offEntry_vanish (r : GaussianAtlas U R b A B) (e : Plane → Plane)
    (H Z : ZeroMatrix) (h : ℝ) (y : Plane) (hy : y ∉ tsupport b) :
    offEntry r e H Z h y = 0 := by
  simp [offEntry, sectorEntry, image_eq_zero_of_notMem_tsupport hy]

theorem AxisInput.read (d : AxisInput r α e δ C D H Z)
    (x z : Axis2) (h : ℝ) (hh : 0 < h) :
    let y := join2 x (h • z)
    let s := δ (axisNorm z) - axisNorm z
    let u := (R y).symm s
    h ^ 2 * offEntry r e H Z h y =
      (b y ^ 2 * volumeFactor (R y) * r.win.η (h • u)) *
        (gauss4 u * pairedTurn R H Z (packedRows r.p) (packedRows r.q) s h y) := by
  let y := join2 x (h • z)
  let s := δ (axisNorm z) - axisNorm z
  by_cases hy : y ∈ tsupport b
  · have he : e y - y = h • s := by
      rw [d.localEq (r.win.inU (r.win.inV hy))]
      simp only [y,s,join_decomp,ray036,map_add,map_smul,d.fixed,smul_sub]
      abel
    have hp := sector_entry_scaled R b r.win.η r.p e H h hh y s he
    have hq := sector_entry_scaled R b r.win.η r.q e Z h hh y s he
    dsimp only at hp hq ⊢
    unfold offEntry GaussianAtlas.F GaussianAtlas.G
    rw [mul_sub, hp, hq]
    unfold gauss4 pairedTurn
    ring
  · dsimp only
    rw [offEntry_vanish _ _ _ _ _ _ hy,image_eq_zero_of_notMem_tsupport hy]
    ring

#print axioms AxisInput
#print axioms offEntry
#print axioms offLimit
#print axioms offEntry_vanish
#print axioms AxisInput.read
end Knot036.Chart
end
