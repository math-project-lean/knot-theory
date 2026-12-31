import KnotHolonomy.ProofExecution20261020.Task0303TorusFirstConcat
import Mathlib.Topology.CompactOpen

/-! Based homotopy invariance in the first loop of the literal torus class.
The given path homotopy is transposed into a loop in C(I,X), then closed
using the original quotient clock before forming the actual torus homotopy. -/
noncomputable section
open CategoryTheory AlgebraicTopology
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261020.Task0303TorusFirstHomotopy
open KnotHolonomy.Handoff20261011
open IntegralSingularLoopClass IntegralTorusGaussCycle
open Task0303TorusFirstConcat
open TargetLinkingGaussMap (LoopCircle Torus closedLoopMap closedLoopMap_apply
  unitInterval_coe_surjective)

private def coordinateSwap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] :
    C(X × Y, Y × X) :=
  ⟨fun p => (p.2, p.1), continuous_snd.prodMk continuous_fst⟩

private def transposedHomotopy
    {X : Type} [TopologicalSpace X] {a : X} {alpha0 alpha1 : Path a a}
    (H : Path.Homotopy alpha0 alpha1) :
    Path (ContinuousMap.const unitInterval a) (ContinuousMap.const unitInterval a) where
  toContinuousMap := (H.toHomotopy.toContinuousMap.comp coordinateSwap).curry
  source' := by
    apply ContinuousMap.ext
    intro t
    change H (t, 0) = a
    exact H.source t
  target' := by
    apply ContinuousMap.ext
    intro t
    change H (t, 1) = a
    exact H.target t

private def closedHomotopyFamily
    {X : Type} [TopologicalSpace X] {a : X} {alpha0 alpha1 : Path a a}
    (H : Path.Homotopy alpha0 alpha1) : C(unitInterval × LoopCircle, X) :=
  ((closedLoopMap (transposedHomotopy H)).uncurry).comp coordinateSwap

private theorem closedHomotopyFamily_apply
    {X : Type} [TopologicalSpace X] {a : X} {alpha0 alpha1 : Path a a}
    (H : Path.Homotopy alpha0 alpha1) (t s : unitInterval) :
    closedHomotopyFamily H (t, ((s : ℝ) : LoopCircle)) = H (t, s) := by
  exact congrArg (fun f : C(unitInterval, X) => f t)
    (closedLoopMap_apply (transposedHomotopy H) s)

private theorem closedHomotopyFamily_zero
    {X : Type} [TopologicalSpace X] {a : X} {alpha0 alpha1 : Path a a}
    (H : Path.Homotopy alpha0 alpha1) (q : LoopCircle) :
    closedHomotopyFamily H (0, q) = closedLoopMap alpha0 q := by
  rcases unitInterval_coe_surjective q with ⟨s, rfl⟩
  rw [closedHomotopyFamily_apply, closedLoopMap_apply]
  exact H.toHomotopy.apply_zero s

private theorem closedHomotopyFamily_one
    {X : Type} [TopologicalSpace X] {a : X} {alpha0 alpha1 : Path a a}
    (H : Path.Homotopy alpha0 alpha1) (q : LoopCircle) :
    closedHomotopyFamily H (1, q) = closedLoopMap alpha1 q := by
  rcases unitInterval_coe_surjective q with ⟨s, rfl⟩
  rw [closedHomotopyFamily_apply, closedLoopMap_apply]
  exact H.toHomotopy.apply_one s

private def loopPairFirstHomotopy
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {a : X} {b : Y} {alpha0 alpha1 : Path a a}
    (H : Path.Homotopy alpha0 alpha1) (beta : Path b b) :
    (loopPairMap alpha0 beta).Homotopy (loopPairMap alpha1 beta) where
  toContinuousMap :=
    ⟨fun z => (closedHomotopyFamily H (z.1, z.2.1), closedLoopMap beta z.2.2),
      ((closedHomotopyFamily H).continuous.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        ((closedLoopMap beta).continuous.comp (continuous_snd.comp continuous_snd))⟩
  map_zero_left q := by
    apply Prod.ext
    · exact closedHomotopyFamily_zero H q.1
    · rfl
  map_one_left q := by
    apply Prod.ext
    · exact closedHomotopyFamily_one H q.1
    · rfl

/-- Based homotopy of the first loop preserves its actual integral torus class. -/
theorem torus2ClassZ_loopPair_first_homotopy
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {a : X} {b : Y} {alpha0 alpha1 : Path a a}
    (H : Path.Homotopy alpha0 alpha1) (beta : Path b b) :
    mappedTorus2ClassZ (loopPairMap alpha0 beta) =
      mappedTorus2ClassZ (loopPairMap alpha1 beta) := by
  rw [← torus2ClassZ_naturality (loopPairMap alpha0 beta),
    ← torus2ClassZ_naturality (loopPairMap alpha1 beta),
    Hn_map_eq_of_homotopy 2 (loopPairFirstHomotopy H beta)]

end KnotHolonomy.ProofExecution20261020.Task0303TorusFirstHomotopy