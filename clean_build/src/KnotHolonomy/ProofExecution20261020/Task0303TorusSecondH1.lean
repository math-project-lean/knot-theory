import KnotHolonomy.ProofExecution20261020.Task0303TorusSecondConcat
import KnotHolonomy.Handoff20261011.IntegralHurewiczEquiv
import Mathlib.Topology.CompactOpen
import Mathlib.GroupTheory.Abelianization.Defs

/-! A fixed-base second-H1 lift of the literal integral torus class.
A private whole-clock homotopy varies the second product coordinate. Based
homotopy, concatenation, abelianization and Hurewicz then descend it to H1. -/
noncomputable section
open CategoryTheory AlgebraicTopology
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261020.Task0303TorusSecondH1
open KnotHolonomy.Handoff20261011
open IntegralSingularLoopClass IntegralTorusGaussCycle IntegralHurewiczEquiv
open Task0303TorusFirstConcat Task0303TorusSecondConcat
open TargetLinkingGaussMap (LoopCircle Torus closedLoopMap closedLoopMap_apply
  unitInterval_coe_surjective)

private def coordinateSwap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] :
    C(X × Y, Y × X) :=
  ⟨fun p => (p.2, p.1), continuous_snd.prodMk continuous_fst⟩

private def transposedHomotopy
    {Y : Type} [TopologicalSpace Y] {b : Y} {beta0 beta1 : Path b b}
    (H : Path.Homotopy beta0 beta1) :
    Path (ContinuousMap.const unitInterval b) (ContinuousMap.const unitInterval b) where
  toContinuousMap := (H.toHomotopy.toContinuousMap.comp coordinateSwap).curry
  source' := by
    apply ContinuousMap.ext
    intro t
    change H (t, 0) = b
    exact H.source t
  target' := by
    apply ContinuousMap.ext
    intro t
    change H (t, 1) = b
    exact H.target t

private def closedHomotopyFamily
    {Y : Type} [TopologicalSpace Y] {b : Y} {beta0 beta1 : Path b b}
    (H : Path.Homotopy beta0 beta1) : C(unitInterval × LoopCircle, Y) :=
  ((closedLoopMap (transposedHomotopy H)).uncurry).comp coordinateSwap

private theorem closedHomotopyFamily_apply
    {Y : Type} [TopologicalSpace Y] {b : Y} {beta0 beta1 : Path b b}
    (H : Path.Homotopy beta0 beta1) (t s : unitInterval) :
    closedHomotopyFamily H (t, ((s : ℝ) : LoopCircle)) = H (t, s) := by
  exact congrArg (fun f : C(unitInterval, Y) => f t)
    (closedLoopMap_apply (transposedHomotopy H) s)

private theorem closedHomotopyFamily_zero
    {Y : Type} [TopologicalSpace Y] {b : Y} {beta0 beta1 : Path b b}
    (H : Path.Homotopy beta0 beta1) (q : LoopCircle) :
    closedHomotopyFamily H (0, q) = closedLoopMap beta0 q := by
  rcases unitInterval_coe_surjective q with ⟨s, rfl⟩
  rw [closedHomotopyFamily_apply, closedLoopMap_apply]
  exact H.toHomotopy.apply_zero s

private theorem closedHomotopyFamily_one
    {Y : Type} [TopologicalSpace Y] {b : Y} {beta0 beta1 : Path b b}
    (H : Path.Homotopy beta0 beta1) (q : LoopCircle) :
    closedHomotopyFamily H (1, q) = closedLoopMap beta1 q := by
  rcases unitInterval_coe_surjective q with ⟨s, rfl⟩
  rw [closedHomotopyFamily_apply, closedLoopMap_apply]
  exact H.toHomotopy.apply_one s

private def loopPairSecondHomotopy
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {a : X} {b : Y} {beta0 beta1 : Path b b}
    (alpha : Path a a) (H : Path.Homotopy beta0 beta1) :
    (loopPairMap alpha beta0).Homotopy (loopPairMap alpha beta1) where
  toContinuousMap :=
    ⟨fun z => (closedLoopMap alpha z.2.1, closedHomotopyFamily H (z.1, z.2.2)),
      ((closedLoopMap alpha).continuous.comp
        (continuous_fst.comp continuous_snd)).prodMk
        ((closedHomotopyFamily H).continuous.comp
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))⟩
  map_zero_left q := by
    apply Prod.ext
    · rfl
    · exact closedHomotopyFamily_zero H q.2
  map_one_left q := by
    apply Prod.ext
    · rfl
    · exact closedHomotopyFamily_one H q.2

private theorem loopPair_second_homotopy
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {a : X} {b : Y} {beta0 beta1 : Path b b}
    (alpha : Path a a) (H : Path.Homotopy beta0 beta1) :
    mappedTorus2ClassZ (loopPairMap alpha beta0) =
      mappedTorus2ClassZ (loopPairMap alpha beta1) := by
  rw [← torus2ClassZ_naturality (loopPairMap alpha beta0),
    ← torus2ClassZ_naturality (loopPairMap alpha beta1),
    Hn_map_eq_of_homotopy 2 (loopPairSecondHomotopy alpha H)]

private theorem loopPair_refl_zero
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (b : Y) {a : X} (alpha : Path a a) :
    mappedTorus2ClassZ (loopPairMap alpha (Path.refl b)) = 0 := by
  have h := torus2ClassZ_loopPair_second_trans alpha (Path.refl b) (Path.refl b)
  rw [Path.refl_trans_refl] at h
  have hz : mappedTorus2ClassZ (loopPairMap alpha (Path.refl b)) + 0 =
      mappedTorus2ClassZ (loopPairMap alpha (Path.refl b)) +
        mappedTorus2ClassZ (loopPairMap alpha (Path.refl b)) := by
    simpa only [add_zero] using h
  exact (add_left_cancel hz).symm

private def loopPairHomotopyClass
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (b : Y) {a : X} (alpha : Path a a) :
    Path.Homotopic.Quotient b b → HnZ 2 (X × Y) :=
  Quotient.lift (fun beta : Path b b => mappedTorus2ClassZ (loopPairMap alpha beta))
    (fun _ _ h => loopPair_second_homotopy alpha h.some)

private def fundamentalGroupTorusClass
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (b : Y) {a : X} (alpha : Path a a) :
    FundamentalGroup Y b →* Multiplicative (HnZ 2 (X × Y)) where
  toFun p := Multiplicative.ofAdd (loopPairHomotopyClass b alpha p.toPath)
  map_one' := by
    change mappedTorus2ClassZ (loopPairMap alpha (Path.refl b)) = 0
    exact loopPair_refl_zero b alpha
  map_mul' p q := by
    refine Quotient.inductionOn₂ p q ?_
    intro gamma delta
    change mappedTorus2ClassZ (loopPairMap alpha (delta.trans gamma)) =
      mappedTorus2ClassZ (loopPairMap alpha gamma) +
        mappedTorus2ClassZ (loopPairMap alpha delta)
    rw [torus2ClassZ_loopPair_second_trans, add_comm]

private def abelianTorusClass
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (b : Y) {a : X} (alpha : Path a a) :
    Additive (Abelianization (FundamentalGroup Y b)) →+ HnZ 2 (X × Y) where
  toFun q := Multiplicative.toAdd
    (Abelianization.lift (fundamentalGroupTorusClass b alpha) (Additive.toMul q))
  map_zero' := by
    exact congrArg Multiplicative.toAdd
      (Abelianization.lift (fundamentalGroupTorusClass b alpha)).map_one
  map_add' q r := by
    exact congrArg Multiplicative.toAdd
      ((Abelianization.lift (fundamentalGroupTorusClass b alpha)).map_mul
        (Additive.toMul q) (Additive.toMul r))

/-- Additive second-H1 torus class at the fixed basepoint and fixed first loop. -/
def secondH1TorusClass
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace Y]
    (b : Y) {a : X} (alpha : Path a a) : H1Z Y →+ HnZ 2 (X × Y) where
  toFun h := abelianTorusClass b alpha ((degreeOneHurewiczZ b).symm h)
  map_zero' := by
    rw [map_zero, map_zero]
  map_add' h k := by
    rw [map_add, map_add]

/-- The fixed-base second-H1 lift evaluates positively on every original loop. -/
theorem secondH1TorusClass_loop
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace Y]
    (b : Y) {a : X} (alpha : Path a a) (beta : Path b b) :
    secondH1TorusClass b alpha (loopClassZ beta) =
      mappedTorus2ClassZ (loopPairMap alpha beta) := by
  let p : FundamentalGroup Y b := FundamentalGroup.fromPath ⟦beta⟧
  let q : Additive (Abelianization (FundamentalGroup Y b)) :=
    Additive.ofMul (Abelianization.of p)
  have hnorm : degreeOneHurewiczZ b q = loopClassZ beta :=
    degreeOneHurewiczZ_loop b beta
  change abelianTorusClass b alpha ((degreeOneHurewiczZ b).symm (loopClassZ beta)) = _
  calc
    abelianTorusClass b alpha ((degreeOneHurewiczZ b).symm (loopClassZ beta)) =
        abelianTorusClass b alpha
          ((degreeOneHurewiczZ b).symm (degreeOneHurewiczZ b q)) :=
      congrArg (fun h : H1Z Y => abelianTorusClass b alpha ((degreeOneHurewiczZ b).symm h))
        hnorm.symm
    _ = abelianTorusClass b alpha q :=
      congrArg (abelianTorusClass b alpha) ((degreeOneHurewiczZ b).symm_apply_apply q)
    _ = mappedTorus2ClassZ (loopPairMap alpha beta) :=
      congrArg Multiplicative.toAdd
        (Abelianization.lift_apply_of (fundamentalGroupTorusClass b alpha) p)

end KnotHolonomy.ProofExecution20261020.Task0303TorusSecondH1