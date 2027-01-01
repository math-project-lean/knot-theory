import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Function
open scoped ContDiff BigOperators
namespace P053.AlternatingPullbackSmooth
universe u v w
variable {E : Type u} {V : Type v} {X : Type w}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

def alternation (q : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin q => E) V →ₗ[ℝ]
      E [⋀^Fin q]→L[ℝ] V where
  toFun := ContinuousMultilinearMap.alternatization
  map_add' := ContinuousMultilinearMap.alternatization.map_add
  map_smul' c T := by
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [ContinuousMultilinearMap.alternatization_apply_apply,
      ContinuousMultilinearMap.smul_apply,RingHom.id_apply,
      ContinuousAlternatingMap.smul_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro sigma hsigma
    exact smul_comm _ _ _

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
local instance (q : ℕ) : FiniteDimensional ℝ
    (ContinuousMultilinearMap ℝ (fun _ : Fin q => E) V) :=
  FiniteDimensional.of_injective ContinuousMultilinearMap.toMultilinearMapLinear
    ContinuousMultilinearMap.toMultilinearMap_injective

def projection (q : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin q => E) V →L[ℝ]
      E [⋀^Fin q]→L[ℝ] V :=
  (Nat.factorial q : ℝ)⁻¹ • (alternation q).toContinuousLinearMap

theorem projection_readback (q : ℕ) (T : E [⋀^Fin q]→L[ℝ] V) :
    projection q T.toContinuousMultilinearMap = T := by
  have h : ContinuousMultilinearMap.alternatization T.toContinuousMultilinearMap =
      (Nat.factorial q : ℝ) • T := by
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    rw [ContinuousMultilinearMap.alternatization_apply_toAlternatingMap]
    change MultilinearMap.alternatization T.toAlternatingMap.toMultilinearMap =
      (Nat.factorial q : ℝ) • T.toAlternatingMap
    rw [AlternatingMap.coe_alternatization]
    simp only [Fintype.card_fin,Nat.cast_smul_eq_nsmul]
  change (Nat.factorial q : ℝ)⁻¹ •
    ContinuousMultilinearMap.alternatization T.toContinuousMultilinearMap = T
  rw [h,smul_smul,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)),one_smul]

theorem smooth_of_multilinear (q : ℕ) (f : X → E [⋀^Fin q]→L[ℝ] V) (U : Set X)
    (hf : ContDiffOn ℝ ∞ (fun x => (f x).toContinuousMultilinearMap) U) :
    ContDiffOn ℝ ∞ f U := by
  have h := (projection (E:=E) (V:=V) q).contDiff.comp_contDiffOn hf
  simpa only [Function.comp_def,projection_readback] using h

theorem pullback_smooth (q : ℕ) (f : X → E [⋀^Fin q]→L[ℝ] V)
    (g : X → E →L[ℝ] E) (U : Set X)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun x => (f x).compContinuousLinearMap (g x)) U := by
  apply smooth_of_multilinear
  have hh := (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin q => E) (fun _ : Fin q => E) V).contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr (fun _ => hg))
  let L : (E [⋀^Fin q]→L[ℝ] V) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin q => E) V :=
    ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ
  have hm : ContDiffOn ℝ ∞ (fun x => (f x).toContinuousMultilinearMap) U :=
    L.contDiff.comp_contDiffOn hf
  exact hh.clm_apply hm

#print axioms projection_readback
#print axioms pullback_smooth
end P053.AlternatingPullbackSmooth
