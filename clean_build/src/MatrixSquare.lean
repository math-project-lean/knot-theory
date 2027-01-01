import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import OperatorSquare
import ChartPulse

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

open Set
open scoped ContDiff BigOperators

namespace Knot036.Chart

local notation "e" j:arg => EuclideanSpace.single j (1 : ℝ)
local notation "d" l:arg => EuclideanSpace.single l (1 : ℝ)

def sqTwo (A a : FirstMatrix) (i l : Fin 12) (j k : Fin 4) (x : Plane) : ℝ :=
  -((A j x (a k x (d l))) i + (A k x (a j x (d l))) i) / 2 -
    (if i = l ∧ j = k then 1 else 0)

def sqOne (A : FirstMatrix) (B : ZeroMatrix) (a : FirstMatrix) (b : ZeroMatrix)
    (i l : Fin 12) (k : Fin 4) (x : Plane) : ℝ :=
  (B x (a k x (d l)) + A k x (b x (d l)) +
    ∑ j, A j x (fderiv ℝ (a k) x (e j) (d l))) i

def sqZero (A : FirstMatrix) (B b : ZeroMatrix) (i l : Fin 12) (x : Plane) : ℝ :=
  (B x (b x (d l)) + ∑ j, A j x (fderiv ℝ b x (e j) (d l))) i

private def entry (i : Fin 12) : Fibre →ₗ[ℝ] ℝ :=
  (EuclideanSpace.proj i : Fibre →L[ℝ] ℝ).toLinearMap

private theorem entry_apply (i : Fin 12) (v : Fibre) : entry i v = v i := rfl

private theorem colour_sum {ι : Type*} [Fintype ι] (i : Fin 12) (g : ι → Fibre) :
    (∑ a, g a) i = ∑ a, g a i := by
  simpa only [entry_apply] using map_sum (entry i) g Finset.univ

private theorem colour_add (i : Fin 12) (u v : Fibre) : (u + v) i = u i + v i := rfl

private theorem colour_row (C : Fibre →L[ℝ] Fibre) (v : Fibre) (i : Fin 12) :
    C v i = ∑ l, C (d l) i * v l := by
  let L := (entry i).comp C.toLinearMap
  have hBasis : (∑ l, v l • d l) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 12) ℝ).sum_repr v
  change L v = _
  calc
    _ = L (∑ l, v l • d l) := congrArg L hBasis.symm
    _ = ∑ l, v l * L (d l) := by simp only [map_sum, map_smul, smul_eq_mul]
    _ = _ := Finset.sum_congr rfl (fun l _ => mul_comm _ _)

private theorem slot_symmetry (f : Plane → Fibre) (hf : ContDiff ℝ ∞ f) (x : Plane) (j k : Fin 4) :
    slotD j (slotD k f) x = slotD k (slotD j f) x := by
  have hSmooth : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hd := hSmooth.differentiable (by simp) x
  have hRead (a b : Fin 4) :
      slotD a (slotD b f) x = fderiv ℝ (fderiv ℝ f) x (e a) (e b) := by
    unfold slotD
    rw [fderiv_clm_apply hd (differentiableAt_const (e b))]
    simp
  rw [hRead, hRead]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) (e j) (e k)

theorem matrix_square (A : FirstMatrix) (B : ZeroMatrix) (a : FirstMatrix) (b : ZeroMatrix)
    (U : Set Plane) (hu : IsOpen U) (ha : ∀ j, ContDiffOn ℝ ∞ (a j) U)
    (hb : ContDiffOn ℝ ∞ b U) (f : Plane → Fibre) (hf : ContDiff ℝ ∞ f)
    (x : Plane) (hx : x ∈ U) (i : Fin 12) :
    operate A B (operate a b f) x i =
      -(∑ j, slotD j (slotD j f) x i) -
        (∑ l, ∑ j, ∑ k, sqTwo A a i l j k x * slotD j (slotD k f) x l) +
        (∑ l, ∑ k, sqOne A B a b i l k x * slotD k f x l) +
        ∑ l, sqZero A B b i l x * f x l := by
  classical
  let W (j k : Fin 4) := slotD j (slotD k f) x
  let c (j k : Fin 4) (l : Fin 12) := A j x (a k x (d l)) i
  have hW (j k : Fin 4) : W j k = W k j := slot_symmetry f hf x j k
  have hZero :
      (B x (b x (f x)) + ∑ j, A j x (fderiv ℝ b x (e j) (f x))) i =
        ∑ l, sqZero A B b i l x * f x l := by
    let C := (B x).comp (b x) + ∑ j, (A j x).comp (fderiv ℝ b x (e j))
    simpa only [C, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sum_apply, sqZero] using colour_row C (f x) i
  have hOne :
      (∑ k, (B x (a k x (slotD k f x)) + A k x (b x (slotD k f x)) +
        ∑ j, A j x (fderiv ℝ (a k) x (e j) (slotD k f x)))) i =
        ∑ l, ∑ k, sqOne A B a b i l k x * slotD k f x l := by
    rw [colour_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    let C := (B x).comp (a k x) + (A k x).comp (b x) +
      ∑ j, (A j x).comp (fderiv ℝ (a k) x (e j))
    simpa only [C, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sum_apply, sqOne] using colour_row C (slotD k f x) i
  have hTop :
      (∑ j, ∑ k, A j x (a k x (W j k))) i = ∑ l, ∑ j, ∑ k, c j k l * W j k l := by
    simp only [colour_sum]
    calc
      _ = ∑ j, ∑ k, ∑ l, c j k l * W j k l :=
        Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by
          simpa only [c, ContinuousLinearMap.comp_apply] using
            colour_row ((A j x).comp (a k x)) (W j k) i))
      _ = ∑ j, ∑ l, ∑ k, c j k l * W j k l := Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  have hSwap (l : Fin 12) :
      (∑ j, ∑ k, c k j l * W j k l) = ∑ j, ∑ k, c j k l * W j k l := by
    calc
      _ = ∑ j, ∑ k, c j k l * W k j l := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ =>
        congrArg (fun w : Fibre => c j k l * w l) (hW k j)))
  have hSym (l : Fin 12) :
      (∑ j, ∑ k, ((c j k l + c k j l) / 2) * W j k l) =
        ∑ j, ∑ k, c j k l * W j k l := by
    have hScale (j k : Fin 4) :
        ((c j k l + c k j l) / 2) * W j k l =
          (c j k l * W j k l + c k j l * W j k l) / 2 := by ring
    simp only [hScale, ← Finset.sum_div, Finset.sum_add_distrib, hSwap]
    ring
  have hDiag :
      (∑ l, ∑ j, ∑ k, (if i = l ∧ j = k then (1 : ℝ) else 0) * W j k l) =
        ∑ j, W j j i := by
    rw [Finset.sum_eq_single i]
    · apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        simp [Ne.symm hk]
      · simp
    · intro l _ hl
      simp [Ne.symm hl]
    · simp
  have hSign (l : Fin 12) (j k : Fin 4) :
      -(sqTwo A a i l j k x * W j k l) =
        ((c j k l + c k j l) / 2) * W j k l +
          (if i = l ∧ j = k then (1 : ℝ) else 0) * W j k l := by
    unfold sqTwo
    dsimp only [c]
    ring
  have hNeg :
      -(∑ l, ∑ j, ∑ k, sqTwo A a i l j k x * W j k l) =
        (∑ l, ∑ j, ∑ k, c j k l * W j k l) + ∑ j, W j j i := by
    calc
      _ = ∑ l, ∑ j, ∑ k, -(sqTwo A a i l j k x * W j k l) := by
        simp only [Finset.sum_neg_distrib]
      _ = _ := by simp only [hSign, Finset.sum_add_distrib, hSym, hDiag]
  have hTwo :
      (∑ j, ∑ k, A j x (a k x (W j k))) i =
        -(∑ j, W j j i) - (∑ l, ∑ j, ∑ k, sqTwo A a i l j k x * W j k l) := by
    rw [hTop]
    linarith only [hNeg]
  have hOp := congrArg (fun v : Fibre => v i) (operate_operate A B a b U hu ha hb f hf.contDiffOn x hx)
  rw [colour_add, colour_add, hZero, hOne, hTwo] at hOp
  rw [hOp]
  change _ = -(∑ j, W j j i) - (∑ l, ∑ j, ∑ k, sqTwo A a i l j k x * W j k l) +
    (∑ l, ∑ k, sqOne A B a b i l k x * slotD k f x l) + ∑ l, sqZero A B b i l x * f x l
  abel

#print axioms sqTwo
#print axioms sqOne
#print axioms sqZero
#print axioms matrix_square

end Knot036.Chart
