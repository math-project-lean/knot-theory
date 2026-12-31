import KnotHolonomy.ProofExecution20261020.Task0303TorusFirstConcat
import KnotHolonomy.ProofExecution20261020.Task0303TorusFirstHomotopy
import KnotHolonomy.Handoff20261011.IntegralHurewiczEquiv
import Mathlib.GroupTheory.Abelianization.Defs

/-! A fixed-base first-H1 lift of the literal integral torus class.
Based homotopy and concatenation give a private fundamental-group map;
abelianization and the actual degree-one Hurewicz inverse descend it to H1. -/
noncomputable section
open CategoryTheory AlgebraicTopology
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261020.Task0303TorusFirstH1
open KnotHolonomy.Handoff20261011
open IntegralSingularLoopClass IntegralTorusGaussCycle IntegralHurewiczEquiv
open Task0303TorusFirstConcat Task0303TorusFirstHomotopy

private theorem loopPair_refl_zero
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (a : X) {b : Y} (beta : Path b b) :
    mappedTorus2ClassZ (loopPairMap (Path.refl a) beta) = 0 := by
  have h := torus2ClassZ_loopPair_first_trans (Path.refl a) (Path.refl a) beta
  rw [Path.refl_trans_refl] at h
  have hz : mappedTorus2ClassZ (loopPairMap (Path.refl a) beta) + 0 =
      mappedTorus2ClassZ (loopPairMap (Path.refl a) beta) +
        mappedTorus2ClassZ (loopPairMap (Path.refl a) beta) := by
    simpa only [add_zero] using h
  exact (add_left_cancel hz).symm

private def loopPairHomotopyClass
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (a : X) {b : Y} (beta : Path b b) :
    Path.Homotopic.Quotient a a → HnZ 2 (X × Y) :=
  Quotient.lift (fun alpha : Path a a => mappedTorus2ClassZ (loopPairMap alpha beta))
    (fun _ _ h => torus2ClassZ_loopPair_first_homotopy h.some beta)

private def fundamentalGroupTorusClass
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (a : X) {b : Y} (beta : Path b b) :
    FundamentalGroup X a →* Multiplicative (HnZ 2 (X × Y)) where
  toFun p := Multiplicative.ofAdd (loopPairHomotopyClass a beta p.toPath)
  map_one' := by
    change mappedTorus2ClassZ (loopPairMap (Path.refl a) beta) = 0
    exact loopPair_refl_zero a beta
  map_mul' p q := by
    refine Quotient.inductionOn₂ p q ?_
    intro gamma delta
    change mappedTorus2ClassZ (loopPairMap (delta.trans gamma) beta) =
      mappedTorus2ClassZ (loopPairMap gamma beta) +
        mappedTorus2ClassZ (loopPairMap delta beta)
    rw [torus2ClassZ_loopPair_first_trans, add_comm]

private def abelianTorusClass
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (a : X) {b : Y} (beta : Path b b) :
    Additive (Abelianization (FundamentalGroup X a)) →+ HnZ 2 (X × Y) where
  toFun q := Multiplicative.toAdd
    (Abelianization.lift (fundamentalGroupTorusClass a beta) (Additive.toMul q))
  map_zero' := by
    exact congrArg Multiplicative.toAdd
      (Abelianization.lift (fundamentalGroupTorusClass a beta)).map_one
  map_add' q r := by
    exact congrArg Multiplicative.toAdd
      ((Abelianization.lift (fundamentalGroupTorusClass a beta)).map_mul
        (Additive.toMul q) (Additive.toMul r))

/-- Additive first-H1 torus class at the fixed basepoint and fixed second loop. -/
def firstH1TorusClass
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace X]
    (a : X) {b : Y} (beta : Path b b) : H1Z X →+ HnZ 2 (X × Y) where
  toFun h := abelianTorusClass a beta ((degreeOneHurewiczZ a).symm h)
  map_zero' := by
    rw [map_zero, map_zero]
  map_add' h k := by
    rw [map_add, map_add]

/-- The fixed-base H1 lift evaluates positively on every original based loop. -/
theorem firstH1TorusClass_loop
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace X]
    (a : X) {b : Y} (beta : Path b b) (alpha : Path a a) :
    firstH1TorusClass a beta (loopClassZ alpha) =
      mappedTorus2ClassZ (loopPairMap alpha beta) := by
  let p : FundamentalGroup X a := FundamentalGroup.fromPath ⟦alpha⟧
  let q : Additive (Abelianization (FundamentalGroup X a)) :=
    Additive.ofMul (Abelianization.of p)
  have hnorm : degreeOneHurewiczZ a q = loopClassZ alpha :=
    degreeOneHurewiczZ_loop a alpha
  change abelianTorusClass a beta ((degreeOneHurewiczZ a).symm (loopClassZ alpha)) = _
  calc
    abelianTorusClass a beta ((degreeOneHurewiczZ a).symm (loopClassZ alpha)) =
        abelianTorusClass a beta
          ((degreeOneHurewiczZ a).symm (degreeOneHurewiczZ a q)) :=
      congrArg (fun h : H1Z X => abelianTorusClass a beta ((degreeOneHurewiczZ a).symm h))
        hnorm.symm
    _ = abelianTorusClass a beta q :=
      congrArg (abelianTorusClass a beta) ((degreeOneHurewiczZ a).symm_apply_apply q)
    _ = mappedTorus2ClassZ (loopPairMap alpha beta) :=
      congrArg Multiplicative.toAdd
        (Abelianization.lift_apply_of (fundamentalGroupTorusClass a beta) p)

end KnotHolonomy.ProofExecution20261020.Task0303TorusFirstH1