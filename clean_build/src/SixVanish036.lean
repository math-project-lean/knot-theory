import TwistedMatrix
import MetricSymbol

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 11000

open Function
open Set
open scoped RealInnerProductSpace

namespace Knot036.Coh

open Knot036.Chart
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry

private theorem alternating_basis_zero {n : ℕ} {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (b : Module.Basis (Fin 4) ℝ Plane)
    (T : Plane [⋀^Fin n]→L[ℝ] W)
    (h : ∀ a : Fin n → Fin 4, Injective a → T (fun j => b (a j)) = 0) : T = 0 := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply b.ext_alternating
  intro a ha
  exact h a ha

private theorem six_pair_cover :
    ∀ i j : Fin 4, i ≠ j → ∃ k : Fin 6,
      (i = pairFirst k ∧ j = pairSecond k) ∨ (i = pairSecond k ∧ j = pairFirst k) := by
  decide

private theorem six_swap {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (T : NativeAlternating 4 2 W) (x y : Plane) :
    T ![x, y] = -T ![y, x] := by
  have h := T.toAlternatingMap.map_swap ![y, x] (by decide : (0 : Fin 2) ≠ 1)
  convert h using 1
  apply congrArg T
  funext j
  fin_cases j <;> rfl

theorem six_vanish {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (T : NativeAlternating 4 2 W) (R : Frame4)
    (h : ∀ k : Fin 6, T ![R (unit (pairFirst k)), R (unit (pairSecond k))] = 0) :
    T = 0 := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map R.toLinearEquiv
  have hFrame (j : Fin 4) : b j = R (unit j) := by
    simp only [b, Module.Basis.map_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, unit, ContinuousLinearEquiv.coe_toLinearEquiv]
  apply alternating_basis_zero b T
  intro a ha
  have hRead : (fun j : Fin 2 => b (a j)) = ![R (unit (a 0)), R (unit (a 1))] := by
    funext j
    fin_cases j <;> exact hFrame _
  rw [hRead]
  obtain ⟨k, hk | hk⟩ := six_pair_cover (a 0) (a 1) (ha.ne (by decide : (0 : Fin 2) ≠ 1))
  · rw [hk.1, hk.2]
    exact h k
  · rw [hk.1, hk.2, six_swap, h k, neg_zero]

theorem three_vanish (T : Plane [⋀^Fin 3]→L[ℝ] ℂ)
    (h : ∀ k : Fin 4, T (Fin.removeNth k unit) = 0) : T = 0 := by
  classical
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  apply alternating_basis_zero b T
  intro a ha
  have hMissing : ¬ ∀ k : Fin 4, ∃ j : Fin 3, a j = k := by
    intro hSurj
    have hCard := Fintype.card_le_of_surjective a hSurj
    norm_num at hCard
  obtain ⟨k, hk⟩ := not_forall.mp hMissing
  have hFactor (j : Fin 3) : ∃ l : Fin 3, k.succAbove l = a j :=
    Fin.exists_succAbove_eq_iff.mpr (fun he => hk ⟨j, he⟩)
  choose p hp using hFactor
  have hpInj : Injective p := by
    intro i j hEq
    apply ha
    exact (hp i).symm.trans ((congrArg k.succAbove hEq).trans (hp j))
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective p ⟨hpInj, Finite.surjective_of_injective hpInj⟩
  have hRead : (fun j => b (a j)) = (Fin.removeNth k unit) ∘ σ := by
    funext j
    change b (a j) = unit (k.succAbove (p j))
    rw [hp j]
    simp only [b, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, unit]
  rw [hRead]
  have hPerm := T.toAlternatingMap.map_perm (Fin.removeNth k unit) σ
  change T ((Fin.removeNth k unit) ∘ σ) = Equiv.Perm.sign σ • T (Fin.removeNth k unit)
    at hPerm
  rw [hPerm, h k, smul_zero]

#print axioms six_vanish
#print axioms three_vanish

end Knot036.Coh

end
