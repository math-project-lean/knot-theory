import LocalChange
import SpinProperties
import CoupledConjugate
import BlockJet
import GaugeShift
import RelativePoint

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


theorem regularSpin.opposite {U : Set Plane} {A : FirstMatrix} {B : ZeroMatrix}
    (ha : regularSpin A B U) (hu : IsOpen U) :
    regularSpin (oppA A) (oppB A B) U :=
  ⟨oppA_smooth A U hu ha.1, oppB_smooth A B U hu ha.1 ha.2.1,
   IsSpin.oppA A ha.2.2.1, IsSpin.oppB A B hu ha.1 ha.2.2.1 ha.2.2.2⟩

theorem regularSpin.changed {U : Set Plane} {A : FirstMatrix} {B : ZeroMatrix}
    (ha : regularSpin A B U) (R : Frame4) (y : Plane)
    (W : Set Plane) (hw : ∀ x ∈ W, y + R x ∈ U) :
    regularSpin (changeA A R y) (changeB B R y) W := by
  have hm : ContDiff ℝ ∞ (fun x => y + R x) :=
    contDiff_const.add R.toContinuousLinearMap.contDiff
  have ht : MapsTo (fun x => y + R x) W U := hw
  refine ⟨fun j => ?_,ha.2.1.comp hm.contDiffOn ht,
    fun j x hx => IsSpin.changeA A ha.2.2.1 R y x (hw x hx) j,
    fun x hx => IsSpin.changeB B ha.2.2.2 R y x (hw x hx)⟩
  apply ContDiffOn.sum
  intro i _
  have hc : ContDiffOn ℝ ∞ (fun _ : Plane => R.symm (unit i) j) W := contDiffOn_const
  exact hc.smul ((ha.1 i).comp hm.contDiffOn ht)

namespace GaussianAtlas
variable {U : Set Plane} {R : Plane → Frame4} {b : Plane → ℝ}
  {A : FirstMatrix} {B : ZeroMatrix}
local notation "a₀" => (((4 * Real.pi) ^ 2)⁻¹ : ℝ)
theorem uncoupled_blocks (r : GaussianAtlas U R b A B) (y : Plane) :
    ∃ P Q : ℕ → KernelMatrix Row,
      matrixSolved (blockJet (changeA (oppA A) (R y) y) (changeB (oppB A B) (R y) y)
        (changeA A (R y) y) (changeB B (R y) y)).correct a₀ P ∧
      matrixSolved (blockJet (changeA A (R y) y) (changeB B (R y) y)
        (changeA (oppA A) (R y) y) (changeB (oppB A B) (R y) y)).correct a₀ Q ∧
      ∀ m, diagonalCoeff P m - diagonalCoeff Q m = r.pointCoefficient y m := by
  obtain ⟨hp,hq⟩ := r.point_solved y
  refine ⟨_,_,hp.rename pack,hq.rename pack,fun m => ?_⟩
  rw [diagonal_rename,diagonal_rename]
  rfl

theorem coupled_blocks (C : Connection RGB)
    (r : GaussianAtlas U R b A (coupled A B (originalForm C)))
    (ha : regularSpin A B U) (hc : ContDiffOn ℝ ∞ C U)
    (hsk : ∀ z ∈ U, ∀ v, (C z v).adjoint = -C z v)
    (hn : ∀ z ∈ U, ∀ j v, changeA A (R z) z j 0 v =
      P046.SymbolMatrix.asdEuclidean (Pi.single j (1:ℝ)) v)
    (y : Plane) (hb : b y ≠ 0) :
    ∃ P Q : ℕ → KernelMatrix Row,
      matrixSolved (withColour (changeA (oppA A) (R y) y) (changeB (oppB A B) (R y) y)
        (changeA A (R y) y) (changeB B (R y) y) (localForm C y (R y))).correct a₀ P ∧
      matrixSolved (withColour (changeA A (R y) y) (changeB B (R y) y)
        (changeA (oppA A) (R y) y) (changeB (oppB A B) (R y) y)
        (localForm C y (R y))).correct a₀ Q ∧
      ∀ m ≤ 4, diagonalCoeff P m - diagonalCoeff Q m = r.pointCoefficient y m := by
  have hy := r.win.inU (r.win.inV (subset_tsupport b hb))
  have hu := r.win.domain
  have ha' := ha.opposite hu
  have hc' := original_regular C hc hsk
  obtain ⟨ht,ho,hr⟩ := turn_regular C hu hc hsk y hy
  have hi := coupled_conjugates U A B C _ ha.2.2.1 ha.2.2.2 ht (fun z => (ho z).2)
  have hOut := coupled_conjugates U (oppA A) (oppB A B) C _ ha'.2.2.1 ha'.2.2.2 ht
    (fun z => (ho z).2)
  have he : EqOn (coupled (oppA A) (oppB A B) (originalForm C))
      (oppB A (coupled A B (originalForm C))) U :=
    fun z hz => (oppB_coupled A B _ ha.2.2.1 hc'.2 z hz).symm
  have hs : ContDiffOn ℝ ∞ (fun x => spread (turn C y x)) U :=
    (spread.contDiff.comp ht).contDiffOn
  have hty : spread (turn C y y) = 1 := by rw [turn_self, spread_one]
  obtain ⟨P,Q,hp,hq,hval⟩ := r.transformed_pair ha.1
    (coupled_smooth A B _ U ha.1 ha.2.1 hc'.1) hn _ _
    (coupled_smooth A B _ U ha.1 ha.2.1 hr.1)
    (coupled_smooth _ _ _ U ha'.1 ha'.2.1 hr.1)
    _ hs (hOut.replace_zero he (fun _ _ => rfl)) hi y hb hty
  have hp' := hp.rename pack
  have hq' := hq.rename pack
  rw [blockJet_affine, change_coupled, change_coupled] at hp' hq'
  refine ⟨_,_,hp',hq',fun m hm => ?_⟩
  rw [diagonal_rename,diagonal_rename,hval m hm]

end GaussianAtlas
#print axioms regularSpin.opposite
#print axioms regularSpin.changed
#print axioms GaussianAtlas.uncoupled_blocks
#print axioms GaussianAtlas.coupled_blocks
end Knot036.Chart
end
