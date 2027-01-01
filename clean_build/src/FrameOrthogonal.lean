import FramePull

noncomputable section

set_option autoImplicit false
set_option Elab.async false

open Set
open Filter
open Topology
open scoped ContDiff RealInnerProductSpace

namespace Knot036.Chart

local notation "End" => (Plane →L[ℝ] Plane)

theorem frameConn_skew (g : Plane → Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (Γ : Connection Plane) (R : Plane → Frame4) (U : Set Plane)
    (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    (hR : ContDiffOn ℝ ∞ (frameMap R) U) (hRi : ContDiffOn ℝ ∞ (frameInv R) U)
    (hmetric : ∀ z ∈ U, ∀ u v w,
      fderiv ℝ g z u v w = g z (Γ z u v) w + g z v (Γ z u w))
    (ho : ∀ z ∈ U, ∀ v w, g z (R z v) (R z w) = inner ℝ v w) :
    ∀ z ∈ U, ∀ u, (frameConn Γ R z u).adjoint = -frameConn Γ R z u := by
  intro z hz u
  let T := frameMap R
  let B := frameConn Γ R z u
  have hNear := hU.mem_nhds hz
  have hTd : DifferentiableAt ℝ T z := (hR.contDiffAt hNear).differentiableAt (by simp)
  have hgd : DifferentiableAt ℝ g z := (hg.contDiffAt hNear).differentiableAt (by simp)
  have hVector (r : Plane) :
      HasFDerivAt (fun x => T x r)
        ((ContinuousLinearMap.apply ℝ Plane r).comp (fderiv ℝ T z)) z :=
    (ContinuousLinearMap.apply ℝ Plane r).hasFDerivAt.comp z hTd.hasFDerivAt
  have hFrame (r : Plane) :
      T z (B r) = fderiv ℝ T z u r + Γ z u (T z r) := by
    change T z (frameConn Γ R z u r) = _
    rw [frameConn_apply]
    change (R z) ((R z).symm ((fderiv ℝ T z u + Γ z u * T z) r)) = _
    rw [(R z).apply_symm_apply] <;> rfl
  have hInner (v w : Plane) : inner ℝ (B v) w + inner ℝ v (B w) = 0 := by
    have hSame : (fun x => g x (T x v) (T x w)) =ᶠ[𝓝 z] (fun _ : Plane => inner ℝ v w) :=
      (hU.eventually_mem hz).mono fun x hx => ho x hx v w
    have hConst : fderiv ℝ (fun x => g x (T x v) (T x w)) z = 0 :=
      (hSame.fderiv_eq (𝕜 := ℝ)).trans (fderiv_const_apply _)
    have hDerivative := (hgd.hasFDerivAt.clm_apply (hVector v)).clm_apply (hVector w)
    have hd := congrArg (fun D : Plane →L[ℝ] ℝ => D u) hDerivative.fderiv
    change fderiv ℝ (fun x => g x (T x v) (T x w)) z u =
      g z (T z v) (fderiv ℝ T z u w) +
        (g z (fderiv ℝ T z u v) (T z w) + fderiv ℝ g z u (T z v) (T z w)) at hd
    rw [hConst, ContinuousLinearMap.zero_apply, hmetric z hz u (T z v) (T z w)] at hd
    rw [← ho z hz (B v) w, ← ho z hz v (B w)]
    change g z (T z (B v)) (T z w) + g z (T z v) (T z (B w)) = 0
    rw [hFrame v, hFrame w]
    simp only [map_add, ContinuousLinearMap.add_apply]
    linarith only [hd]
  change B.adjoint = -B
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro v w
  change inner ℝ (-(B v)) w = inner ℝ v (B w)
  rw [inner_neg_left]
  linarith only [hInner v w]

private theorem derivative_skew {f : Plane → End} {z : Plane}
    (hf : DifferentiableAt ℝ f z) (hs : ∀ᶠ x in 𝓝 z, (f x).adjoint = -f x)
    (v : Plane) : (fderiv ℝ f z v).adjoint = -fderiv ℝ f z v := by
  let J : End ≃ₗᵢ[ℝ] End := ContinuousLinearMap.adjoint
  let Jc := J.toContinuousLinearEquiv.toContinuousLinearMap
  have hAdj : HasFDerivAt (fun x => (f x).adjoint) (Jc.comp (fderiv ℝ f z)) z :=
    Jc.hasFDerivAt.comp z hf.hasFDerivAt
  have he : (fun x => (f x).adjoint) =ᶠ[𝓝 z] (fun x => -f x) := hs
  have hd : Jc.comp (fderiv ℝ f z) = -(fderiv ℝ f z) :=
    hAdj.fderiv.symm.trans ((he.fderiv_eq (𝕜 := ℝ)).trans hf.hasFDerivAt.neg.fderiv)
  exact congrArg (fun D : Plane →L[ℝ] End => D v) hd

theorem connectionField_skew (Γ : Connection Plane) (U : Set Plane) (hU : IsOpen U)
    (hΓ : ContDiffOn ℝ ∞ Γ U) (hsk : ∀ z ∈ U, ∀ u, (Γ z u).adjoint = -Γ z u) :
    ∀ z ∈ U, ∀ v w, (connectionField Γ z v w).adjoint = -connectionField Γ z v w := by
  intro z hz v w
  have hd : DifferentiableAt ℝ Γ z := (hΓ.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hRead (r s : Plane) : fderiv ℝ (fun x => Γ x s) z r = fderiv ℝ Γ z r s := by
    rw [fderiv_clm_apply hd (differentiableAt_const s)]
    simp
  have hDiff (r s : Plane) : star (fderiv ℝ Γ z r s) = -(fderiv ℝ Γ z r s) := by
    rw [← hRead r s]
    exact derivative_skew (hd.clm_apply (differentiableAt_const s))
      ((hU.eventually_mem hz).mono (fun x hx => hsk x hx s)) r
  have hV : star (Γ z v) = -(Γ z v) := hsk z hz v
  have hW : star (Γ z w) = -(Γ z w) := hsk z hz w
  change star (connectionField Γ z v w) = -connectionField Γ z v w
  simp only [connectionField, star_add, star_sub, star_mul, hDiff v w, hDiff w v, hV, hW,
    neg_mul_neg]
  abel

#print axioms frameConn_skew
#print axioms connectionField_skew

end Knot036.Chart
