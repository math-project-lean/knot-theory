import KnotHolonomy.ProofExecution20261020.Task0303LoopBasepointHomotopy
import KnotHolonomy.ProofExecution20261020.Task0303TorusFirstConcat
import KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
import Mathlib.Topology.Instances.AddCircle.Defs

/-! Basepoint transport for the actual integral loop and ordered torus classes.
The H1 bridge uses the literal quotient clock and an explicit endpoint cast.
The H2 bridges use actual product homotopies, preserving both original clocks. -/
noncomputable section
open CategoryTheory AlgebraicTopology
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261020.Task0303BasepointTransport
open KnotHolonomy.Handoff20261011
open IntegralSingularLoopClass IntegralTorusGaussCycle
open Task0303LoopBasepointHomotopy Task0303TorusFirstConcat
open TargetLinkingGaussMap (LoopCircle closedLoopMap closedLoopMap_apply)

private def clockLoop : Path (0 : LoopCircle) 0 where
  toFun s := ((s : ℝ) : LoopCircle)
  continuous_toFun := (AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val
  source' := AddCircle.coe_zero (1 : ℝ)
  target' := AddCircle.coe_period (1 : ℝ)

private theorem loopClassZ_cast
    {X : Type} [TopologicalSpace X] {x x' : X} (rho : Path x x) (h : x' = x) :
    loopClassZ (rho.cast h h) = loopClassZ rho := by
  cases h
  rfl

private theorem closedLoopMap_clockClass
    {X : Type} [TopologicalSpace X] {a : X} (gamma : Path a a) :
    ((HnFunctorZ 1).map (TopCat.ofHom (closedLoopMap gamma))).hom (loopClassZ clockLoop) =
      loopClassZ gamma := by
  let f := closedLoopMap gamma
  have h : a = f 0 := by
    calc
      a = gamma 0 := gamma.source.symm
      _ = f (((0 : unitInterval) : ℝ) : LoopCircle) :=
        (closedLoopMap_apply gamma (0 : unitInterval)).symm
      _ = f 0 := congrArg f (AddCircle.coe_zero (1 : ℝ))
  have hp : (clockLoop.map f.continuous).cast h h = gamma := by
    apply DFunLike.ext
    intro s
    change f (clockLoop s) = gamma s
    exact closedLoopMap_apply gamma s
  calc
    ((HnFunctorZ 1).map (TopCat.ofHom (closedLoopMap gamma))).hom (loopClassZ clockLoop) =
        loopClassZ (clockLoop.map f.continuous) := loopClassZ_map f clockLoop
    _ = loopClassZ ((clockLoop.map f.continuous).cast h h) :=
      (loopClassZ_cast (clockLoop.map f.continuous) h).symm
    _ = loopClassZ gamma := congrArg (fun rho : Path a a => loopClassZ rho) hp

private def firstProductHomotopy
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {a0 a1 : X} {b : Y} (p : Path a0 a1) (alpha : Path a1 a1) (beta : Path b b) :
    (loopPairMap (p.trans (alpha.trans p.symm)) beta).Homotopy
      (loopPairMap alpha beta) where
  toContinuousMap :=
    ⟨fun z => ((closedLoopConjugationHomotopy p alpha) (z.1, z.2.1),
      closedLoopMap beta z.2.2),
      ((closedLoopConjugationHomotopy p alpha).toContinuousMap.continuous.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        ((closedLoopMap beta).continuous.comp (continuous_snd.comp continuous_snd))⟩
  map_zero_left q := by
    apply Prod.ext
    · exact (closedLoopConjugationHomotopy p alpha).map_zero_left q.1
    · rfl
  map_one_left q := by
    apply Prod.ext
    · exact (closedLoopConjugationHomotopy p alpha).map_one_left q.1
    · rfl

private def secondProductHomotopy
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {a : X} {b0 b1 : Y} (q : Path b0 b1) (alpha : Path a a) (beta : Path b1 b1) :
    (loopPairMap alpha (q.trans (beta.trans q.symm))).Homotopy
      (loopPairMap alpha beta) where
  toContinuousMap :=
    ⟨fun z => (closedLoopMap alpha z.2.1,
      (closedLoopConjugationHomotopy q beta) (z.1, z.2.2)),
      ((closedLoopMap alpha).continuous.comp (continuous_fst.comp continuous_snd)).prodMk
        ((closedLoopConjugationHomotopy q beta).toContinuousMap.continuous.comp
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))⟩
  map_zero_left z := by
    apply Prod.ext
    · rfl
    · exact (closedLoopConjugationHomotopy q beta).map_zero_left z.2
  map_one_left z := by
    apply Prod.ext
    · rfl
    · exact (closedLoopConjugationHomotopy q beta).map_one_left z.2

/-- Conjugating by an ordinary path preserves the actual integral loop class. -/
theorem loopClassZ_conjugate
    {X : Type} [TopologicalSpace X] {a b : X} (p : Path a b) (alpha : Path b b) :
    loopClassZ (p.trans (alpha.trans p.symm)) = loopClassZ alpha := by
  have h := Hn_map_eq_of_homotopy 1 (closedLoopConjugationHomotopy p alpha)
  have hc := congrArg (fun k : HnObjectZ 1 LoopCircle ⟶ HnObjectZ 1 X =>
    k.hom (loopClassZ clockLoop)) h
  rw [closedLoopMap_clockClass, closedLoopMap_clockClass] at hc
  exact hc

/-- Transport in the first loop preserves the ordered literal B-minus-A class. -/
theorem torus2ClassZ_loopPair_first_conjugate
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {a0 a1 : X} {b : Y} (p : Path a0 a1) (alpha : Path a1 a1) (beta : Path b b) :
    mappedTorus2ClassZ (loopPairMap (p.trans (alpha.trans p.symm)) beta) =
      mappedTorus2ClassZ (loopPairMap alpha beta) := by
  rw [← torus2ClassZ_naturality (loopPairMap (p.trans (alpha.trans p.symm)) beta),
    ← torus2ClassZ_naturality (loopPairMap alpha beta),
    Hn_map_eq_of_homotopy 2 (firstProductHomotopy p alpha beta)]

/-- Transport in the second loop preserves the same ordered torus class. -/
theorem torus2ClassZ_loopPair_second_conjugate
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {a : X} {b0 b1 : Y} (q : Path b0 b1) (alpha : Path a a) (beta : Path b1 b1) :
    mappedTorus2ClassZ (loopPairMap alpha (q.trans (beta.trans q.symm))) =
      mappedTorus2ClassZ (loopPairMap alpha beta) := by
  rw [← torus2ClassZ_naturality (loopPairMap alpha (q.trans (beta.trans q.symm))),
    ← torus2ClassZ_naturality (loopPairMap alpha beta),
    Hn_map_eq_of_homotopy 2 (secondProductHomotopy q alpha beta)]

end KnotHolonomy.ProofExecution20261020.Task0303BasepointTransport