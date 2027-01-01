import KnotHolonomy.ContractRevision20261125.P003.BoundaryChristoffelCovariance

/-! Coordinate naturality of the complete positive Levi-Civita expression
DY(X)+Γ(X,Y). The derivative slot is first, matching the original
CovariantSobolev.covariantStep and the ordered local tensor jets. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryLeviCivitaCoordinate
open BoundaryChristoffelCovariance

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem pushed_vector_fderiv (Φ : E → F) (Y : E → E) (Z : F → F) (x : E)
    (hΦ : ContDiffAt ℝ 2 Φ x) (hY : DifferentiableAt ℝ Y x)
    (hZ : DifferentiableAt ℝ Z (Φ x))
    (hpush : (fun y => Z (Φ y)) =ᶠ[𝓝 x] (fun y => fderiv ℝ Φ y (Y y)))
    (v : E) :
    fderiv ℝ Z (Φ x) (fderiv ℝ Φ x v) =
      fderiv ℝ (fderiv ℝ Φ) x v (Y x) + fderiv ℝ Φ x (fderiv ℝ Y x v) := by
  have hdΦ : DifferentiableAt ℝ Φ x := hΦ.differentiableAt (by norm_num)
  have hdJ : DifferentiableAt ℝ (fderiv ℝ Φ) x :=
    (hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have heq : (Z ∘ Φ) =ᶠ[𝓝 x] (fun y => fderiv ℝ Φ y (Y y)) := hpush
  have he : fderiv ℝ (Z ∘ Φ) x = fderiv ℝ (fun y => fderiv ℝ Φ y (Y y)) x :=
    heq.fderiv_eq
  rw [fderiv_comp x hZ hdΦ,fderiv_clm_apply hdJ hY] at he
  have hv := congrArg (fun L : E →L[ℝ] F => L v) he
  simpa only [ContinuousLinearMap.comp_apply,add_apply,ContinuousLinearMap.flip_apply,
    add_comm] using hv

/-- Naturality once the exact Christoffel covariance has been computed.
No symmetry of the ordered vector slots is imposed. -/
theorem covariant_vector_transform (Φ : E → F) (Y : E → E) (Z : F → F) (x : E)
    (Γg : E →L[ℝ] E →L[ℝ] E) (Γh : F →L[ℝ] F →L[ℝ] F)
    (hΦ : ContDiffAt ℝ 2 Φ x) (hY : DifferentiableAt ℝ Y x)
    (hZ : DifferentiableAt ℝ Z (Φ x))
    (hpush : (fun y => Z (Φ y)) =ᶠ[𝓝 x] (fun y => fderiv ℝ Φ y (Y y)))
    (hΓ : ∀ v w, fderiv ℝ Φ x (Γg v w) =
      fderiv ℝ (fderiv ℝ Φ) x v w + Γh (fderiv ℝ Φ x v) (fderiv ℝ Φ x w))
    (v : E) :
    fderiv ℝ Φ x (fderiv ℝ Y x v + Γg v (Y x)) =
      fderiv ℝ Z (Φ x) (fderiv ℝ Φ x v) + Γh (fderiv ℝ Φ x v) (Z (Φ x)) := by
  rw [map_add,hΓ,pushed_vector_fderiv Φ Y Z x hΦ hY hZ hpush,
    hpush.eq_of_nhds]
  abel

/-- Complete local Levi-Civita covariance, using the same actual metric
pullback and the original formula's two proved Koszul identities. -/
theorem leviCivita_vector_covariance (g : E → Bilinear E) (h : F → Bilinear F)
    (Φ : E → F) (Y : E → E) (Z : F → F) (x : E)
    (Γg : E →L[ℝ] E →L[ℝ] E) (Γh : F →L[ℝ] F →L[ℝ] F)
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h (Φ x))
    (hΦ : ContDiffAt ℝ 2 Φ x) (hJ : Surjective (fderiv ℝ Φ x))
    (hsym : ∀ a b, h (Φ x) a b = h (Φ x) b a)
    (hpos : ∀ z : F, z ≠ 0 → 0 < h (Φ x) z z)
    (hpull : ∀ᶠ y in 𝓝 x, ∀ v w, g y v w =
      h (Φ y) (fderiv ℝ Φ y v) (fderiv ℝ Φ y w))
    (hΓg : IsChristoffelAt g x Γg) (hΓh : IsChristoffelAt h (Φ x) Γh)
    (hY : DifferentiableAt ℝ Y x) (hZ : DifferentiableAt ℝ Z (Φ x))
    (hpush : (fun y => Z (Φ y)) =ᶠ[𝓝 x] (fun y => fderiv ℝ Φ y (Y y)))
    (v : E) :
    fderiv ℝ Φ x (fderiv ℝ Y x v + Γg v (Y x)) =
      fderiv ℝ Z (Φ x) (fderiv ℝ Φ x v) + Γh (fderiv ℝ Φ x v) (Z (Φ x)) :=
  covariant_vector_transform Φ Y Z x Γg Γh hΦ hY hZ hpush
    (christoffel_covariance g h Φ x Γg Γh hg hh hΦ hJ hsym hpos hpull hΓg hΓh) v

#print axioms pushed_vector_fderiv
#print axioms covariant_vector_transform
#print axioms leviCivita_vector_covariance

end KnotHolonomy.ContractRevision20261125.P003.BoundaryLeviCivitaCoordinate
