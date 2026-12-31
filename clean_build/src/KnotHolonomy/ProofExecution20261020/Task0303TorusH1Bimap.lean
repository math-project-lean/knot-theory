import KnotHolonomy.ProofExecution20261020.Task0303TorusFirstH1
import KnotHolonomy.ProofExecution20261020.Task0303TorusSecondH1
import KnotHolonomy.Handoff20261011.IntegralHurewiczEquiv
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.Abelianization.Defs

/-! A fixed-base H1 bimap with its actual positive loop evaluation.
Every H1 class has a loop representative at the fixed basepoint. The two
proved H1 lifts make the nested additive map independent of that choice. -/
noncomputable section
open CategoryTheory AlgebraicTopology
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261020.Task0303TorusH1Bimap
open KnotHolonomy.Handoff20261011
open IntegralSingularLoopClass IntegralTorusGaussCycle IntegralHurewiczEquiv
open Task0303TorusFirstConcat Task0303TorusFirstH1 Task0303TorusSecondH1

private theorem exists_loopClass
    {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (a : X) (h : H1Z X) : ∃ alpha : Path a a, loopClassZ alpha = h := by
  let q : Abelianization (FundamentalGroup X a) :=
    Additive.toMul ((degreeOneHurewiczZ a).symm h)
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective
    (s := commutator (FundamentalGroup X a)) q
  obtain ⟨alpha, ha⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  have hp : FundamentalGroup.fromPath ⟦alpha⟧ = g :=
    congrArg (fun z : Path.Homotopic.Quotient a a => FundamentalGroup.fromPath z) ha
  have hq : Additive.ofMul
      (Abelianization.of (FundamentalGroup.fromPath ⟦alpha⟧)) =
        (degreeOneHurewiczZ a).symm h := by
    change Additive.ofMul
      (Abelianization.of (FundamentalGroup.fromPath ⟦alpha⟧)) = Additive.ofMul q
    exact congrArg Additive.ofMul ((congrArg Abelianization.of hp).trans hg)
  refine ⟨alpha, ?_⟩
  calc
    loopClassZ alpha = degreeOneHurewiczZ a
        (Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath ⟦alpha⟧))) :=
      (degreeOneHurewiczZ_loop a alpha).symm
    _ = degreeOneHurewiczZ a ((degreeOneHurewiczZ a).symm h) :=
      congrArg (degreeOneHurewiczZ a) hq
    _ = h := (degreeOneHurewiczZ a).apply_symm_apply h

private def representative
    {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (a : X) (h : H1Z X) : Path a a :=
  Classical.choose (exists_loopClass a h)

private theorem representative_spec
    {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (a : X) (h : H1Z X) : loopClassZ (representative a h) = h :=
  Classical.choose_spec (exists_loopClass a h)

private def bimapValue
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [PathConnectedSpace Y]
    (a : X) (b : Y) (x : H1Z X) : H1Z Y →+ HnZ 2 (X × Y) :=
  secondH1TorusClass b (representative a x)

private theorem bimapValue_loop
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [PathConnectedSpace Y]
    (a : X) (b : Y) (x : H1Z X) (beta : Path b b) :
    bimapValue a b x (loopClassZ beta) = firstH1TorusClass a beta x := by
  change secondH1TorusClass b (representative a x) (loopClassZ beta) = _
  rw [secondH1TorusClass_loop,
    ← firstH1TorusClass_loop a beta (representative a x), representative_spec]

/-- The actual integral torus class is additive in both H1 inputs at fixed bases. -/
def h1TorusBimap
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [PathConnectedSpace Y]
    (a : X) (b : Y) : H1Z X →+ (H1Z Y →+ HnZ 2 (X × Y)) where
  toFun x := bimapValue a b x
  map_zero' := by
    ext y
    obtain ⟨beta, rfl⟩ := exists_loopClass b y
    exact (bimapValue_loop a b 0 beta).trans (firstH1TorusClass a beta).map_zero
  map_add' x x' := by
    ext y
    obtain ⟨beta, rfl⟩ := exists_loopClass b y
    change bimapValue a b (x + x') (loopClassZ beta) =
      bimapValue a b x (loopClassZ beta) + bimapValue a b x' (loopClassZ beta)
    rw [bimapValue_loop, bimapValue_loop, bimapValue_loop, map_add]

/-- Every pair of original based loops has the positive literal B-minus-A value. -/
theorem h1TorusBimap_loop
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [PathConnectedSpace Y]
    (a : X) (b : Y) (alpha : Path a a) (beta : Path b b) :
    h1TorusBimap a b (loopClassZ alpha) (loopClassZ beta) =
      mappedTorus2ClassZ (loopPairMap alpha beta) := by
  change bimapValue a b (loopClassZ alpha) (loopClassZ beta) = _
  exact (bimapValue_loop a b (loopClassZ alpha) beta).trans
    (firstH1TorusClass_loop a beta alpha)

end KnotHolonomy.ProofExecution20261020.Task0303TorusH1Bimap