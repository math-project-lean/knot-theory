import KnotHolonomy.Handoff20261011.IntegralHurewiczLeftInverse
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Transport the vanishing of one literal integral loop across space universes.
Only the source is path connected.  The target remains an arbitrary Type0
space, and the resulting two-chain fills the same mapped literal loop. -/

noncomputable section
open CategoryTheory
open scoped Topology
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
set_option maxRecDepth 4096
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304CrossUniverseIntegralLoopFilling
open KnotHolonomy.Handoff20261011
open IntegralSingularLoopClass IntegralHurewiczBackward IntegralHurewiczLeftInverse

/-- The vanishing of a given actual integral loop class is preserved by a
continuous map from any universe to an arbitrary Type0 target. -/
theorem cross_universe_integral_loop_zero
    (X : Type u) [TopologicalSpace X] [PathConnectedSpace X]
    (Y : Type) [TopologicalSpace Y]
    (f : C(X,Y)) (x : X) (gamma : Path x x)
    (hgamma : loopClassZ gamma = 0) :
    loopClassZ (gamma.map f.continuous) = 0 := by
  have hAb : Abelianization.of (FundamentalGroup.fromPath ⟦gamma⟧) = 1 := by
    have h := congrArg (backwardAbelianZ x) hgamma
    rw [backwardAbelianZ_loop,map_zero] at h
    exact congrArg Additive.toMul h
  have hMap := congrArg (Abelianization.map (FundamentalGroup.map f x)) hAb
  rw [Abelianization.map_of,map_one] at hMap
  change Abelianization.of
    (FundamentalGroup.fromPath ⟦gamma.map f.continuous⟧) = 1 at hMap
  have hAdd :
      (Additive.ofMul (Abelianization.of
        (FundamentalGroup.fromPath ⟦gamma.map f.continuous⟧)) :
          AbelianLoopModuleZ (f x)) = 0 :=
    congrArg Additive.ofMul hMap
  rw [← forwardAbelianZ_loop (f x) (gamma.map f.continuous),hAdd,map_zero]

private theorem type0_loop_zero_has_actual_integer_two_chain
    (Y : Type) [TopologicalSpace Y] {y : Y} (gamma : Path y y)
    (hgamma : loopClassZ gamma = 0) :
    ∃ c : (chainComplexZ Y).X 2,
      ((chainComplexZ Y).d 2 1).hom c =
        (pathChainZ gamma).hom (ULift.up (1 : ℤ)) := by
  let C := chainComplexZ Y
  let A := C.sc 1
  letI : Module ℤ ↥((A.g.hom).ker) := (A.g.hom).ker.module
  let z : A.cycles := (loopCycleZ gamma).hom (ULift.up (1 : ℤ))
  let t := A.moduleCatCyclesIso.hom.hom z
  have hz : A.homologyπ.hom z = 0 := by
    change loopClassZ gamma = 0
    exact hgamma
  have hpi := congrArg
    (fun k : A.cycles ⟶ A.moduleCatLeftHomologyData.H => k.hom z)
    A.π_moduleCatCyclesIso_hom
  change A.moduleCatHomologyIso.hom.hom (A.homologyπ.hom z) =
    A.moduleCatLeftHomologyData.π.hom t at hpi
  rw [hz,map_zero] at hpi
  have hquot : A.moduleCatToCycles.range.mkQ t = 0 := hpi.symm
  have ht : t ∈ A.moduleCatToCycles.range :=
    (Submodule.Quotient.mk_eq_zero _).mp hquot
  have hprev : (ComplexShape.down ℕ).prev 1 = 2 :=
    (ComplexShape.down ℕ).prev_eq' (by rfl)
  have hfill : ∃ c : C.X ((ComplexShape.down ℕ).prev 1),
      (C.d ((ComplexShape.down ℕ).prev 1) 1).hom c =
        (pathChainZ gamma).hom (ULift.up (1 : ℤ)) := by
    obtain ⟨c,hc⟩ := ht
    refine ⟨c,?_⟩
    have hv := congrArg Subtype.val hc
    have hi := congrArg (fun k : A.cycles ⟶ A.X₂ => k.hom z)
      A.moduleCatCyclesIso_hom_i
    change Subtype.val t = A.iCycles.hom z at hi
    have hl := congrArg
      (fun k : integerCoefficient.{0} ⟶ C.X 1 => k.hom (ULift.up (1 : ℤ)))
      (loopCycleZ_iCycles gamma)
    change A.iCycles.hom z = (pathChainZ gamma).hom (ULift.up (1 : ℤ)) at hl
    exact hv.trans (hi.trans hl)
  rw [hprev] at hfill
  exact hfill

/-- The same mapped loop has an actual integer two-chain filling in the Type0
target.  No target path-connectedness or universe comparison of H2 is used. -/
theorem cross_universe_integral_loop_has_actual_two_chain
    (X : Type u) [TopologicalSpace X] [PathConnectedSpace X]
    (Y : Type) [TopologicalSpace Y]
    (f : C(X,Y)) (x : X) (gamma : Path x x)
    (hgamma : loopClassZ gamma = 0) :
    ∃ c : (chainComplexZ Y).X 2,
      ((chainComplexZ Y).d 2 1).hom c =
        (pathChainZ (gamma.map f.continuous)).hom (ULift.up (1 : ℤ)) := by
  exact type0_loop_zero_has_actual_integer_two_chain Y (gamma.map f.continuous)
    (cross_universe_integral_loop_zero X Y f x gamma hgamma)

end KnotHolonomy.ProofExecution20261021.Task0304CrossUniverseIntegralLoopFilling
