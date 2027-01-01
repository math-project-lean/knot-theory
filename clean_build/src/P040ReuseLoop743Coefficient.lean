import P040ReuseCoefficient730Cycle
import P040ReuseRelative740IntegralCoefficient
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Loop743
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Topology.CircleFundamentalGroup
open Gauss730Coefficient

/-- Same actual singular 1-simplex, changed only by the literal Z→Q coefficients. -/
theorem pathChain_coefficient {X : Type} [TopologicalSpace X] {x y : X} (γ : Path x y) :
    pathChainZ γ ≫ (integerRationalChainMap (singularSet X)).f 1 =
      coefficientInclusion ≫ rationalRestriction.map (pathChain γ) :=
  ι_integerRationalDegree (singularSet X) (pathSimplex γ)

theorem loopClassMap_coefficient {X : Type} [TopologicalSpace X] {x : X} (γ : Path x x) :
    loopClassMapZ γ ≫ integerRationalHomologyMap (singularSet X) 1 =
      coefficientInclusion ≫ rationalRestriction.map (loopClassMap γ) := by
  change loopCycleZ γ ≫ (chainComplexZ X).homologyπ 1 ≫
    integerRationalHomologyMap (singularSet X) 1 =
      coefficientInclusion ≫ rationalRestriction.map (loopCycle γ ≫ (chainComplexQ X).homologyπ 1)
  apply integerRationalHomologyMap_cycle
  rw [←Category.assoc,loopCycleZ_iCycles,loopCycle_iCycles]
  exact pathChain_coefficient γ

theorem loopClass_coefficient {X : Type} [TopologicalSpace X] {x : X} (γ : Path x x) :
    integerRationalHomologyMap (singularSet X) 1 (loopClassZ γ) = loopClass γ :=
  congrArg (fun f : integerCoefficient ⟶ rationalRestriction.obj (H1Object X) =>
    f (ULift.up (1:ℤ))) (loopClassMap_coefficient γ)

/-- Actual original positively oriented circle loop, not a chosen generator. -/
theorem positiveLoop_coefficient :
    integerRationalHomologyMap (singularSet Circle) 1 (loopClassZ positiveLoop) =
      loopClass positiveLoop := loopClass_coefficient positiveLoop
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Loop743
