import K036PhysicalDiagonals
import PhysicalTargetBack
import PairRepresentative036
import NativeDifferential036
import NativeStokes036
import ExceptionalSquare036
import MarkRelative036
import RegularRead036
import EvaluationCycle036
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial ContDiff
namespace Knot036.Pairing
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual AD01Reentry1013 AD01Reentry1014 AD02Reentry1015 AD03Reentry1023 P009Relative
open Knot036.Chains OX07 SC24 SC22R1 SC25
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261110.SourceOriginalRationalAWCap001
open DifferentialGeometry.Topology
open scoped Manifold
open P040DG11 P040OriginalX DG01.RationalCap
local instance (X : SSet.{0}) (i : ℕ) : AddCommGroup (SC20Actual.Cochain X i) :=
  inferInstanceAs (AddCommGroup (((X.chainComplex rationalCoeff).X i) ⟶ complexCoeff))

open Knot036.Forms
variable {M : Type} [TopologicalSpace M] {N : NativeAtlasData M}

theorem stokes_zero (I : OX04Input N) (a : InvariantForm N 3)
    (b : InvariantForm N 4) (h : ∀ i z, z ∈ N.domain i →
        extDerivWithin (a.coefficient i) (N.domain i) z = b.coefficient i z)
    (z : Knot036.Pairing.Cycle (nativeSSet N) 4) :
    (integration N I 4 b).hom (((Cx (nativeSSet N)).iCycles 4).hom z) = 0 := by
  let S := nativeSSet N
  have ht : (Cx S).d 4 3 ≫ integration N I 3 a = integration N I 4 b := native_stokes I a b h
  rw [← ht]
  change (integration N I 3 a).hom (((Cx S).d 4 3).hom (((Cx S).iCycles 4).hom z)) = 0
  rw [Knot036.Box.cycle_is_closed (N:=N) z,map_zero]

theorem square_exact (I : OX04Input N) (a : InvariantForm N 1)
    (z : Knot036.Pairing.Cycle (nativeSSet N) 4) :
    (integration N I 4 (topWedgeForm N 2 (derivForm a) (derivForm a))).hom
      (((Cx (nativeSSet N)).iCycles 4).hom z) = 0 := by
  let b := derivForm a
  have h : ClosedC (integration N I 2 b) := integration_closed N I 2 b (deriv_closed a)
  have he : (Cx (nativeSSet N)).d 2 1 ≫ integration N I 1 a = integration N I 2 b :=
    native_stokes I a b (deriv_read a)
  have hs := finiteCupLeibniz12 (nativeSSet N) (integration N I 1 a) (integration N I 2 b)
  have hh : (Cx (nativeSSet N)).d 3 2 ≫ integration N I 2 b = 0 := h
  rw [he,hh,awCup_zero_right,sub_zero] at hs
  let t := ((Cx (nativeSSet N)).iCycles 4).hom z
  have hd := Knot036.Box.cycle_is_closed (N:=N) z
  have hw := invariant_wedge_cup_on_cycle N I 2 b b (deriv_closed a) (deriv_closed a) t hd
  refine hw.trans ?_
  let a₁ := integration N I 1 a
  let b₂ := integration N I 2 b
  have hEq : topAbsoluteCup (nativeSSet N) 2 b₂ b₂ =
      (Cx (nativeSSet N)).d 4 3 ≫ awCup (nativeSSet N) 1 2 a₁ b₂ :=
    (aw_top b₂ b₂).trans hs.symm
  refine (congrArg (fun f : Cs (nativeSSet N) 4 => f.hom t) hEq).trans ?_
  exact (congrArg (awCup (nativeSSet N) 1 2 a₁ b₂).hom hd).trans (map_zero _)

#print axioms stokes_zero
#print axioms square_exact
end Knot036.Pairing
end
