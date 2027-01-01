import SixPointEnergy
import PhysicalBlocks
import GeometrySelfDualAlgebra

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 13000
set_option linter.unusedSectionVars false

open scoped BigOperators ContDiff

namespace Knot036.Tail

open Knot036.Chart
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open P038Geometry

universe u
variable {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

local notation "Alt" => NativeAlternating 4 2 W
local notation "Input" => W × Alt
local notation "Coordinates" => W × (Fin 3 → W)
local notation "basisVector" j:arg => EuclideanSpace.single j (1 : ℝ)

private def plusSlot (x y : Plane) : Input →L[ℝ] W :=
  (ContinuousAlternatingMap.apply ℝ Plane W ![x,y]).comp (ContinuousLinearMap.snd ℝ W Alt)

def plusRead (C : W ≃ₗᵢ[ℝ] RGB) (e : Fin 4 → Plane) : Input →L[ℝ] Fibre :=
  (normalizedTargetComponents C).toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ℝ W Alt).prod
      (ContinuousLinearMap.pi (fun j : Fin 3 => plusSlot (e 0) (e j.succ))))

theorem plusRead_apply (C : W ≃ₗᵢ[ℝ] RGB) (e : Fin 4 → Plane) (t : Input) :
    plusRead C e t = normalizedTargetComponents C (t.1, fun j : Fin 3 => t.2 ![e 0, e j.succ]) :=
  rfl

theorem plusRead_norm (C : W ≃ₗᵢ[ℝ] RGB) (e : Fin 4 → Plane) (t : Input)
    (h : ∀ k : Fin 6, t.2 ![e (pairFirst k), e (pairSecond k)] =
      t.2 ![e (pairFirst (complementaryPair k)), e (pairSecond (complementaryPair k))]) :
    ‖plusRead C e t‖ ^ 2 = ‖t.1‖ ^ 2 +
      (1/2 : ℝ) * ∑ k : Fin 2 → Fin 4, ‖t.2 (fun j => e (k j))‖ ^ 2 := by
  let s (i j : Fin 4) := t.2 ![e i,e j]
  have hSwap (i j : Fin 4) : s i j = -s j i := by
    have h' := t.2.toAlternatingMap.map_swap ![e j,e i] (by decide : (0 : Fin 2) ≠ 1)
    convert h' using 1
    apply congrArg t.2
    funext k
    fin_cases k <;> rfl
  have hDiag (i : Fin 4) : s i i = 0 :=
    t.2.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  have hVector (k : Fin 2 → Fin 4) : (fun j => e (k j)) = ![e (k 0),e (k 1)] := by
    funext j
    fin_cases j <;> rfl
  have hSix : (1/2 : ℝ) * (∑ k : Fin 2 → Fin 4, ‖t.2 (fun j => e (k j))‖ ^ 2) =
      ∑ k : Fin 6, ‖s (pairFirst k) (pairSecond k)‖ ^ 2 := by
    simp only [hVector]
    exact Knot036.Cutoff.six_square s hSwap hDiag
  rw [plusRead_apply, normalizedTargetComponents_norm_sq, hSix]
  change ‖t.1‖ ^ 2 + 2 * (∑ j : Fin 3, ‖s 0 j.succ‖ ^ 2) =
    ‖t.1‖ ^ 2 + ∑ k : Fin 6, ‖s (pairFirst k) (pairSecond k)‖ ^ 2
  have h0 : s 2 3 = s 0 1 := (h 0).symm
  have h1 : s 3 1 = s 0 2 := (h 1).symm
  have h2 : s 1 2 = s 0 3 := (h 2).symm
  norm_num [Fin.sum_univ_succ, pairFirst, pairSecond]
  rw [h0, h1, h2]
  ring

private theorem plusSlot_expansion (x y : Plane) :
    plusSlot (W := W) x y =
      ∑ i : Fin 4, ∑ j : Fin 4, (x i * y j) • plusSlot (basisVector i) (basisVector j) := by
  apply ContinuousLinearMap.ext
  intro t
  let T := t.2.toContinuousMultilinearMap
  let first : Plane →L[ℝ] W :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Plane) W ![y]).comp T.curryLeft
  let second (i : Fin 4) : Plane →L[ℝ] W :=
    (continuousMultilinearCurryFin1 ℝ Plane W) (T.curryLeft (basisVector i))
  have hFirst (u : Plane) : first u = t.2 ![u,y] := by
    change T.curryLeft u ![y] = t.2 ![u,y]
    rw [ContinuousMultilinearMap.curryLeft_apply]
    all_goals
      apply congrArg t.2
      funext k
      fin_cases k <;> rfl
  have hSecond (i : Fin 4) (u : Plane) : second i u = t.2 ![basisVector i,u] := by
    change (continuousMultilinearCurryFin1 ℝ Plane W) (T.curryLeft (basisVector i)) u = _
    rw [continuousMultilinearCurryFin1_apply, ContinuousMultilinearMap.curryLeft_apply]
    all_goals
      apply congrArg t.2
      funext k
      fin_cases k <;> rfl
  have hBasis (u : Plane) : (∑ i : Fin 4, u i • basisVector i) = u := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr u
  have hLinear (L : Plane →L[ℝ] W) (u : Plane) :
      L u = ∑ i : Fin 4, u i • L (basisVector i) := by
    calc
      L u = L (∑ i : Fin 4, u i • basisVector i) := congrArg L (hBasis u).symm
      _ = _ := by simp only [map_sum, map_smul]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  change t.2 ![x,y] = ∑ i : Fin 4, ∑ j : Fin 4, (x i * y j) • t.2 ![basisVector i,basisVector j]
  calc
    _ = first x := (hFirst x).symm
    _ = ∑ i : Fin 4, x i • first (basisVector i) := hLinear first x
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hFirst, ← hSecond i y, hLinear (second i) y, Finset.smul_sum]
      simp only [hSecond, smul_smul]

private def liftPlusScalar (C : W ≃ₗᵢ[ℝ] RGB) : Input →L[ℝ] Fibre :=
  (normalizedTargetComponents C).toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ℝ W Alt).prod (0 : Input →L[ℝ] (Fin 3 → W)))

private def liftPlusRow (C : W ≃ₗᵢ[ℝ] RGB) (j : Fin 3) : W →L[ℝ] Fibre :=
  (normalizedTargetComponents C).toContinuousLinearMap.comp
    ((0 : W →L[ℝ] W).prod (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => W) j))

private theorem plusRead_sum (C : W ≃ₗᵢ[ℝ] RGB) (e : Fin 4 → Plane) :
    plusRead C e = liftPlusScalar C +
      ∑ j : Fin 3, (liftPlusRow C j).comp (plusSlot (e 0) (e j.succ)) := by
  apply ContinuousLinearMap.ext
  intro t
  rw [plusRead_apply]
  let w (j : Fin 3) := t.2 ![e 0,e j.succ]
  let v (j : Fin 3) : Coordinates := (0, Pi.single j (w j))
  have hv : (t.1,w) = (t.1,0) + ∑ j : Fin 3, v j := by
    apply Prod.ext
    · let P := ContinuousLinearMap.fst ℝ W (Fin 3 → W)
      change t.1 = P ((t.1,0) + ∑ j : Fin 3, v j)
      rw [map_add, map_sum]
      change t.1 = t.1 + ∑ _j : Fin 3, (0 : W)
      simp
    · let P := ContinuousLinearMap.snd ℝ W (Fin 3 → W)
      change w = P ((t.1,0) + ∑ j : Fin 3, v j)
      rw [map_add, map_sum]
      change w = (0 : Fin 3 → W) + ∑ j : Fin 3, Pi.single j (w j)
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
  let N := (normalizedTargetComponents C).toContinuousLinearMap
  change N (t.1,w) = _
  rw [hv, map_add, map_sum]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
    liftPlusScalar, liftPlusRow, plusSlot, ContinuousLinearMap.comp_apply] <;> rfl

theorem plusRead_smooth (C : W ≃ₗᵢ[ℝ] RGB) (U : Set Plane) (r : Plane → Fin 4 → Plane)
    (h : ∀ j, ContDiffOn ℝ ∞ (fun z => r z j) U) :
    ContDiffOn ℝ ∞ (fun z => plusRead C (r z)) U := by
  have hCoord (i j : Fin 4) : ContDiffOn ℝ ∞ (fun z => (r z i) j) U :=
    (EuclideanSpace.proj j : Plane →L[ℝ] ℝ).contDiff.comp_contDiffOn (h i)
  have hSlot (j : Fin 3) :
      ContDiffOn ℝ ∞ (fun z => plusSlot (W := W) (r z 0) (r z j.succ)) U := by
    have hSum : ContDiffOn ℝ ∞ (fun z =>
        ∑ i : Fin 4, ∑ k : Fin 4,
          ((r z 0) i * (r z j.succ) k) • plusSlot (W := W) (basisVector i) (basisVector k)) U := by
      apply ContDiffOn.sum
      intro i _
      apply ContDiffOn.sum
      intro k _
      have aux {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
          (f g : Plane → ℝ) (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
          (T : E) : ContDiffOn ℝ ∞ (fun z => (f z * g z) • T) U :=
        (hf.mul hg).smul contDiffOn_const
      exact aux _ _ (hCoord 0 i) (hCoord j.succ k) (plusSlot (W := W) (basisVector i) (basisVector k))
    exact hSum.congr (fun z _ => plusSlot_expansion (W := W) (r z 0) (r z j.succ))
  have hRows : ContDiffOn ℝ ∞ (fun z =>
      ∑ j : Fin 3, (liftPlusRow C j).comp (plusSlot (r z 0) (r z j.succ))) U := by
    apply ContDiffOn.sum
    intro j _
    exact (contDiffOn_const (c := liftPlusRow C j)).clm_comp (hSlot j)
  exact ((contDiffOn_const (c := liftPlusScalar C)).add hRows).congr
    (fun z _ => plusRead_sum C (r z))

#print axioms plusRead
#print axioms plusRead_apply
#print axioms plusRead_norm
#print axioms plusRead_smooth

end Knot036.Tail
end
