import LocalPair

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1100000

open Set Topology
open scoped ContDiff

namespace Knot036.Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

local notation "Op" => (E →L[ℝ] E)

def gauged (C : Plane → Plane →L[ℝ] Op) (T : Plane → Op) (x v : Plane) : Op :=
  (T x).adjoint * (fderiv ℝ T x v + C x v * T x)

theorem gauged_smooth (U : Set Plane) (C : Plane → Plane →L[ℝ] Op) (T : Plane → Op)
    (hc : ContDiffOn ℝ ∞ C U) (ht : ContDiff ℝ ∞ T) (v : Plane) :
    ContDiffOn ℝ ∞ (fun x => gauged C T x v) U := by
  let J : Op ≃ₗᵢ[ℝ] Op := ContinuousLinearMap.adjoint
  have hAdj : ContDiff ℝ ∞ (fun x => (T x).adjoint) :=
    J.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp ht
  have hDiff : ContDiff ℝ ∞ (fun x => fderiv ℝ T x v) :=
    (ht.fderiv_right (by simp)).clm_apply contDiff_const
  have hC : ContDiffOn ℝ ∞ (fun x => C x v) U := hc.clm_apply contDiffOn_const
  exact hAdj.contDiffOn.mul (hDiff.contDiffOn.add (hC.mul ht.contDiffOn))

theorem gauged_skew (C : Plane → Plane →L[ℝ] Op) (T : Plane → Op)
    (ht : ContDiff ℝ ∞ T) (he : ∀ x, (T x).adjoint * T x = 1)
    (x v : Plane) (hs : (C x v).adjoint = -(C x v)) :
    (gauged C T x v).adjoint = -gauged C T x v := by
  let J : Op ≃ₗᵢ[ℝ] Op := ContinuousLinearMap.adjoint
  let Jc := J.toContinuousLinearEquiv.toContinuousLinearMap
  let D := fderiv ℝ T x v
  let γ : ℝ → Plane := fun s => x + s • v
  have hLine : HasDerivAt γ v 0 := by
    simpa only [γ, one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hOrigin : γ 0 = x := by simp [γ]
  have hT : DifferentiableAt ℝ T x := ht.differentiable (by simp) x
  have hDiff : HasDerivAt (fun s => T (γ s)) D 0 :=
    hT.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine hOrigin.symm
  have hAdj : HasDerivAt (fun s => (T (γ s)).adjoint) D.adjoint 0 :=
    Jc.hasFDerivAt.comp_hasDerivAt 0 hDiff
  have hProd : HasDerivAt (fun s => (T (γ s)).adjoint * T (γ s))
      (D.adjoint * T x + (T x).adjoint * D) 0 := by
    simpa only [hOrigin] using hAdj.fun_mul hDiff
  have hConst : (fun s : ℝ => (T (γ s)).adjoint * T (γ s)) = fun _ => (1 : Op) :=
    funext (fun s => he (γ s))
  have hSum : D.adjoint * T x + (T x).adjoint * D = 0 := by
    rw [hConst] at hProd
    simpa only [deriv_const] using hProd.deriv.symm
  have hD : star D * T x = -(star (T x) * D) := eq_neg_of_add_eq_zero_left hSum
  have hC : star (C x v) = -(C x v) := hs
  have hStarD : star (star (T x) * D) = -(star (T x) * D) := by
    rw [star_mul, star_star, hD]
  have hStarC : star (star (T x) * (C x v * T x)) = -(star (T x) * (C x v * T x)) := by
    rw [star_mul, star_star, star_mul, hC, mul_neg, neg_mul, mul_assoc]
  change star (star (T x) * (D + C x v * T x)) = -(star (T x) * (D + C x v * T x))
  rw [mul_add, star_add, hStarD, hStarC, neg_add]

theorem gauged_add (C : Plane → Plane →L[ℝ] Op) (T : Plane → Op) (x v w : Plane) :
    gauged C T x (v + w) = gauged C T x v + gauged C T x w := by
  simp only [gauged, map_add, add_mul]
  rw [add_add_add_comm, mul_add]

theorem gauged_smul (C : Plane → Plane →L[ℝ] Op) (T : Plane → Op) (x : Plane)
    (r : ℝ) (v : Plane) : gauged C T x (r • v) = r • gauged C T x v := by
  simp only [gauged, map_smul, smul_mul_assoc, ← smul_add, mul_smul_comm]

#print axioms gauged
#print axioms gauged_smooth
#print axioms gauged_skew
#print axioms gauged_add
#print axioms gauged_smul

end Knot036.Chart

end
