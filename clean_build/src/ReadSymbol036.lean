import PhysicalSymbol
import TwinAlgebra

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2200000
set_option maxRecDepth 13000
set_option linter.unusedSectionVars false

open scoped BigOperators Matrix

namespace Knot036.Tail

open Knot036.Chart
open Knot036.Gaussian
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]

theorem read_symbol (C : W ≃ₗᵢ[ℝ] RGB) (e : Fin 4 → Plane) (ξ : Plane →L[ℝ] ℝ)
    (a : NativeOrdered 4 1 W) (u : W) (t : NativeAlternating 4 2 W)
    (hu : u = -∑ j, ξ (e j) • a ![e j])
    (ht : ∀ k : Fin 6, t ![e (pairFirst k), e (pairSecond k)] =
      Real.sqrt 2 • ((1 / 2 : ℝ) •
        (physicalW (fun j => ξ (e j)) (fun j => a ![e j]) (pairFirst k) (pairSecond k) +
          physicalW (fun j => ξ (e j)) (fun j => a ![e j])
            (pairFirst (complementaryPair k)) (pairSecond (complementaryPair k))))) :
    P038Geometry.normalizedTargetComponents C (u, fun j : Fin 3 => t ![e 0, e j.succ]) =
      ∑ j : Fin 4, ξ (e j) • primary j (stack (fun i => C (a ![e i]))) := by
  let z : Fin 4 → ℝ := fun j => ξ (e j)
  let v : Fin 4 → W := fun j => a ![e j]
  let b : Fin 4 → RGB := fun j => C (v j)
  have hTwo : Real.sqrt (2 : ℝ) * Real.sqrt 2 = 2 := by
    rw [← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hScale (w : W) :
      Real.sqrt 2 • (Real.sqrt 2 • ((1 / 2 : ℝ) • w)) = w := by
    calc
      _ = ((Real.sqrt 2 * Real.sqrt 2) * (1 / 2 : ℝ)) • w := by
        rw [mul_smul, mul_smul]
      _ = _ := by
        rw [hTwo]
        norm_num
  have hProjected (k : Fin 6) :
      Real.sqrt 2 • t ![e (pairFirst k), e (pairSecond k)] =
        physicalW z v (pairFirst k) (pairSecond k) +
          physicalW z v (pairFirst (complementaryPair k)) (pairSecond (complementaryPair k)) := by
    rw [ht k, hScale]
  have hBlocks :
      P038Geometry.normalizedTargetBlocks (u, fun j : Fin 3 => t ![e 0, e j.succ]) =
        P046.SymbolMatrix.asdModule z v := by
    funext i
    change Fin.cons (α := fun _ : Fin 4 => W) u (fun j : Fin 3 => Real.sqrt 2 • t ![e 0, e j.succ]) i = _
    refine Fin.cases ?_ (fun j => ?_) i
    · change u = P046.SymbolMatrix.asdModule z v 0
      rw [hu]
      change -(∑ j, z j • v j) = P046.SymbolMatrix.asdModule z v 0
      norm_num [P046.SymbolMatrix.asdModule, Fin.sum_univ_succ] <;> abel
    · change Real.sqrt 2 • t ![e 0, e j.succ] = P046.SymbolMatrix.asdModule z v j.succ
      fin_cases j
      · refine (hProjected 0).trans ?_
        norm_num [pairFirst, pairSecond, complementaryPair, physicalW,
          P046.SymbolMatrix.asdModule, neg_smul] <;> abel
      · refine (hProjected 1).trans ?_
        norm_num [pairFirst, pairSecond, complementaryPair, physicalW,
          P046.SymbolMatrix.asdModule, neg_smul] <;> abel
      · refine (hProjected 2).trans ?_
        norm_num [pairFirst, pairSecond, complementaryPair, physicalW,
          P046.SymbolMatrix.asdModule, neg_smul] <;> abel
  have hPrimary (j : Fin 4) :
      primary j (stack b) = stack (P046.SymbolMatrix.asdModule (Pi.single j (1 : ℝ)) b) := by
    rw [primary, spinLift_asdSpin, P046.SymbolMatrix.asdEuclidean_flatten]
  change stack (fun i => C (P038Geometry.normalizedTargetBlocks
    (u, fun j : Fin 3 => t ![e 0, e j.succ]) i)) = ∑ j, z j • primary j (stack b)
  rw [hBlocks]
  calc
    _ = stack (∑ j : Fin 4, z j • P046.SymbolMatrix.asdModule (Pi.single j (1 : ℝ)) b) := by
      apply congrArg stack
      funext i
      fin_cases i <;>
        norm_num [P046.SymbolMatrix.asdModule, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
          Fin.sum_univ_succ, b, map_smul, map_add, map_sub, map_neg, neg_smul, smul_neg] <;> abel
    _ = _ := by
      simp only [map_sum, map_smul, hPrimary]

end Knot036.Tail

end

#print axioms Knot036.Tail.read_symbol
