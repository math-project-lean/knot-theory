import KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallNative001
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
The genuine fixed incoming ball projection has the derivative of the same
native q_n in its fixed normal block and the identity in its actual
planar block. Its inverse differential and local smooth inverse are
derived off the actual planar divisor. No smooth derivative of the
branched map at its axis is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Topology Manifold Metric
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingCoverDerivative001

open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open SourceNativeComplexCover SourceActualIncomingBallNative001
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V2" => KnotHolonomy.Dots.SharedGeometry.E2

theorem incomingNativeComplexDerivative_bijective (n : ℕ) (hn : 0 < n)
    (z : ℂ) (hz : z ≠ 0) : Bijective (fderiv ℝ (nativeComplexCover n) z) := by
  let E : ℂ ≃L[ℝ] V2 := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  have hE : E z ≠ 0 := by
    intro h
    exact hz (E.injective (h.trans E.map_zero.symm))
  have hD : HasFDerivAt (nativeComplexCover n)
      (E.symm.toContinuousLinearMap.comp ((fderiv ℝ (coverMap n) (E z)).comp E.toContinuousLinearMap)) z :=
    E.symm.hasFDerivAt.comp z
      (((coverMap_contDiffAt n hE).differentiableAt (by simp)).hasFDerivAt.comp z E.hasFDerivAt)
  rw [hD.fderiv]
  have hq := coverMap_fderiv_injective hn.ne' hE
  have hi : Injective
      (E.symm.toContinuousLinearMap.comp ((fderiv ℝ (coverMap n) (E z)).comp E.toContinuousLinearMap)) :=
    E.symm.injective.comp (hq.comp E.injective)
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

def incomingNativeCoverDerivative (n : ℕ) (v : V4) : V4 →L[ℝ] V4 :=
  incomingPlaneProjection + incomingNormalEmbedding.toContinuousLinearMap.comp
    ((fderiv ℝ (nativeComplexCover n) (incomingNormalCoordinate v)).comp incomingNormalCoordinate)

theorem incomingNativeCover_hasFDerivAt (n : ℕ) (v : V4)
    (hv : incomingNormalCoordinate v ≠ 0) :
    HasFDerivAt (incomingNativeCover n) (incomingNativeCoverDerivative n v) v :=
  incomingPlaneProjection.hasFDerivAt.add
    (incomingNormalEmbedding.toContinuousLinearMap.hasFDerivAt.comp v
      (((nativeComplexCover_smoothAt n hv).differentiableAt (by simp)).hasFDerivAt.comp v
        incomingNormalCoordinate.hasFDerivAt))

theorem incomingNativeCoverDerivative_normal (n : ℕ) (v u : V4) :
    incomingNormalCoordinate (incomingNativeCoverDerivative n v u) =
      fderiv ℝ (nativeComplexCover n) (incomingNormalCoordinate v) (incomingNormalCoordinate u) := by
  simp [incomingNativeCoverDerivative]

theorem incomingNativeCoverDerivative_plane (n : ℕ) (v u : V4) :
    incomingPlaneProjection (incomingNativeCoverDerivative n v u) = incomingPlaneProjection u := by
  simp [incomingNativeCoverDerivative]

theorem incomingNativeCoverDerivative_bijective (n : ℕ) (hn : 0 < n)
    (v : V4) (hv : incomingNormalCoordinate v ≠ 0) :
    Bijective (incomingNativeCoverDerivative n v) := by
  have hq := incomingNativeComplexDerivative_bijective n hn (incomingNormalCoordinate v) hv
  have hker (u : V4) (hu : incomingNativeCoverDerivative n v u = 0) : u = 0 := by
    have hnormal := congrArg incomingNormalCoordinate hu
    rw [incomingNativeCoverDerivative_normal, map_zero] at hnormal
    have hr : incomingNormalCoordinate u = 0 :=
      hq.1 (hnormal.trans (map_zero _).symm)
    have hplane := congrArg incomingPlaneProjection hu
    rw [incomingNativeCoverDerivative_plane, map_zero] at hplane
    rw [← incomingPlane_normal_split u, hplane, hr, map_zero, add_zero]
  have hi : Injective (incomingNativeCoverDerivative n v) := by
    intro a b hab
    apply sub_eq_zero.mp
    exact hker (a-b) (by rw [map_sub, hab, sub_self])
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

theorem incomingNativeCover_fderiv_bijective (n : ℕ) (hn : 0 < n)
    (v : V4) (hv : incomingNormalCoordinate v ≠ 0) :
    Bijective (fderiv ℝ (incomingNativeCover n) v) := by
  rw [(incomingNativeCover_hasFDerivAt n v hv).fderiv]
  exact incomingNativeCoverDerivative_bijective n hn v hv

def incomingNativeCoverDerivativeEquiv (n : ℕ) (hn : 0 < n)
    (v : V4) (hv : incomingNormalCoordinate v ≠ 0) : V4 ≃L[ℝ] V4 :=
  (LinearEquiv.ofBijective (fderiv ℝ (incomingNativeCover n) v).toLinearMap
    (incomingNativeCover_fderiv_bijective n hn v hv)).toContinuousLinearEquiv

@[simp] theorem incomingNativeCoverDerivativeEquiv_apply (n : ℕ) (hn : 0 < n)
    (v : V4) (hv : incomingNormalCoordinate v ≠ 0) (u : V4) :
    incomingNativeCoverDerivativeEquiv n hn v hv u = fderiv ℝ (incomingNativeCover n) v u := rfl

theorem incomingNativeCoverDerivativeEquiv_inverse (n : ℕ) (hn : 0 < n)
    (v : V4) (hv : incomingNormalCoordinate v ≠ 0) (u : V4) :
    (incomingNativeCoverDerivativeEquiv n hn v hv).symm
      (fderiv ℝ (incomingNativeCover n) v u) = u :=
  (incomingNativeCoverDerivativeEquiv n hn v hv).symm_apply_apply u

theorem incomingNativeCoverDerivativeEquiv_inverse_right (n : ℕ) (hn : 0 < n)
    (v : V4) (hv : incomingNormalCoordinate v ≠ 0) (u : V4) :
    fderiv ℝ (incomingNativeCover n) v
      ((incomingNativeCoverDerivativeEquiv n hn v hv).symm u) = u :=
  (incomingNativeCoverDerivativeEquiv n hn v hv).apply_symm_apply u

theorem incomingNativeCover_exists_localInverse (n : ℕ) (hn : 0 < n)
    (v : V4) (hv : incomingNormalCoordinate v ≠ 0) :
    ∃ e : OpenPartialHomeomorph V4 V4,
      (∀ u, e u = incomingNativeCover n u) ∧ v ∈ e.source ∧
      (∀ u ∈ e.source, incomingNormalCoordinate u ≠ 0) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  let U : Set V4 := {u | incomingNormalCoordinate u ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun incomingNormalCoordinate.continuous continuous_const
  have hF : ContDiffAt ℝ ∞ (incomingNativeCover n) v := incomingNativeCover_smoothAt n hv
  let L := incomingNativeCoverDerivativeEquiv n hn v hv
  have hL : HasFDerivAt (incomingNativeCover n) (L : V4 →L[ℝ] V4) v :=
    (hF.differentiableAt (by simp)).hasFDerivAt
  let e₀ := hF.toOpenPartialHomeomorph (incomingNativeCover n) hL (by simp)
  let e := e₀.restrOpen U hU
  have he : ∀ u, e u = incomingNativeCover n u := fun _ => rfl
  have hsource : ∀ u ∈ e.source, incomingNormalCoordinate u ≠ 0 := fun _ hu => hu.2
  refine ⟨e, he, ⟨hF.mem_toOpenPartialHomeomorph_source hL (by simp), hv⟩, hsource, ?_, ?_⟩
  · exact fun u hu => (incomingNativeCover_smoothAt n (hsource u hu)).contDiffWithinAt
  · intro y hy
    have hx := hsource (e.symm y) (e.map_target hy)
    let T := incomingNativeCoverDerivativeEquiv n hn (e.symm y) hx
    have hFy : ContDiffAt ℝ ∞ (incomingNativeCover n) (e.symm y) :=
      incomingNativeCover_smoothAt n hx
    have hT : HasFDerivAt (incomingNativeCover n) (T : V4 →L[ℝ] V4) (e.symm y) :=
      (hFy.differentiableAt (by simp)).hasFDerivAt
    exact (e.contDiffAt_symm (f₀' := T) hy hT hFy).contDiffWithinAt

#print axioms incomingNativeCover_fderiv_bijective
#print axioms incomingNativeCover_exists_localInverse

end KnotHolonomy.ContractRevision20261110.SourceActualIncomingCoverDerivative001
end
