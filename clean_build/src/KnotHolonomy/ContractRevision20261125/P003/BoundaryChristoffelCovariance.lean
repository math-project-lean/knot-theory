import KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeChristoffel
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Coordinate covariance of the genuine Levi-Civita expression. This is
internal calculus: actual metric tensors and their literal Christoffel formula
are instantiated in the boundary construction. The positive Christoffel
convention gives DΦ Γ_g = D²Φ + Γ_h(DΦ,DΦ). -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryChristoffelCovariance

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev Bilinear (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  V →L[ℝ] V →L[ℝ] ℝ

def koszul (g : E → Bilinear E) (x v w u : E) : ℝ :=
  (fderiv ℝ g x v) w u + (fderiv ℝ g x w) v u - (fderiv ℝ g x u) v w

def IsChristoffelAt (g : E → Bilinear E) (x : E) (Γ : E →L[ℝ] E →L[ℝ] E) : Prop :=
  ∀ v w u, 2 * g x (Γ v w) u = koszul g x v w u

theorem metric_evaluation_fderiv (g : E → Bilinear E) (x : E)
    (hg : DifferentiableAt ℝ g x) (u v w : E) :
    fderiv ℝ (fun y => g y v w) x u = (fderiv ℝ g x u) v w := by
  have hh := (hg.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).clm_apply
    (hasFDerivAt_const w x)
  have he := congrArg (fun L : E →L[ℝ] ℝ => L u) hh.fderiv
  simpa only [add_apply,ContinuousLinearMap.comp_apply,
    zero_apply,ContinuousLinearMap.flip_apply,map_zero,zero_add,add_zero] using he

/-- Differentiate the actual local pullback equality, retaining both Hessian
terms caused by differentiating its two vector arguments. -/
theorem pullback_metric_fderiv (g : E → Bilinear E) (h : F → Bilinear F)
    (Φ : E → F) (x : E) (hg : DifferentiableAt ℝ g x)
    (hh : DifferentiableAt ℝ h (Φ x)) (hΦ : ContDiffAt ℝ 2 Φ x)
    (hpull : ∀ᶠ y in 𝓝 x, ∀ v w, g y v w =
      h (Φ y) (fderiv ℝ Φ y v) (fderiv ℝ Φ y w))
    (u v w : E) :
    (fderiv ℝ g x u) v w =
      (fderiv ℝ h (Φ x) (fderiv ℝ Φ x u)) (fderiv ℝ Φ x v) (fderiv ℝ Φ x w) +
      h (Φ x) (fderiv ℝ (fderiv ℝ Φ) x u v) (fderiv ℝ Φ x w) +
      h (Φ x) (fderiv ℝ Φ x v) (fderiv ℝ (fderiv ℝ Φ) x u w) := by
  have hdΦ : DifferentiableAt ℝ Φ x := hΦ.differentiableAt (by norm_num)
  have hdJ : DifferentiableAt ℝ (fderiv ℝ Φ) x :=
    (hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hm : HasFDerivAt (fun y : E => h (Φ y))
      ((fderiv ℝ h (Φ x)).comp (fderiv ℝ Φ x)) x :=
    HasFDerivAt.comp (f := Φ) (g := h) x hh.hasFDerivAt hdΦ.hasFDerivAt
  have hv := hdJ.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have hw := hdJ.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
  have hd := (hm.clm_apply hv).clm_apply hw
  have he := congrArg (fun L : E →L[ℝ] ℝ => L u) hd.fderiv
  simp only [add_apply,ContinuousLinearMap.comp_apply,
    zero_apply,ContinuousLinearMap.flip_apply,map_zero,zero_add] at he
  have heq : (fun y => g y v w) =ᶠ[𝓝 x]
      (fun y => h (Φ y) (fderiv ℝ Φ y v) (fderiv ℝ Φ y w)) :=
    hpull.mono (fun _ hy => hy v w)
  have heq' := congrArg (fun L : E →L[ℝ] ℝ => L u) heq.fderiv_eq
  rw [metric_evaluation_fderiv g x hg u v w] at heq'
  rw [he] at heq'
  linarith

/-- Hessian symmetry cancels the four mixed pullback terms in the Koszul
combination, leaving the exact positive second-derivative correction. -/
theorem koszul_pullback (g : E → Bilinear E) (h : F → Bilinear F)
    (Φ : E → F) (x : E) (hg : DifferentiableAt ℝ g x)
    (hh : DifferentiableAt ℝ h (Φ x)) (hΦ : ContDiffAt ℝ 2 Φ x)
    (hsym : ∀ a b, h (Φ x) a b = h (Φ x) b a)
    (hpull : ∀ᶠ y in 𝓝 x, ∀ v w, g y v w =
      h (Φ y) (fderiv ℝ Φ y v) (fderiv ℝ Φ y w))
    (v w u : E) :
    koszul g x v w u =
      koszul h (Φ x) (fderiv ℝ Φ x v) (fderiv ℝ Φ x w) (fderiv ℝ Φ x u) +
      2 * h (Φ x) (fderiv ℝ (fderiv ℝ Φ) x v w) (fderiv ℝ Φ x u) := by
  have hB := hΦ.isSymmSndFDerivAt (by norm_num)
  simp only [koszul,pullback_metric_fderiv g h Φ x hg hh hΦ hpull]
  rw [hB w v,hB u v,hB u w,
    hsym (fderiv ℝ (fderiv ℝ Φ) x v u) (fderiv ℝ Φ x w)]
  ring

theorem eq_of_positive_bilinear (h : Bilinear F)
    (hpos : ∀ z : F, z ≠ 0 → 0 < h z z) {a b : F}
    (he : ∀ u, h a u = h b u) : a = b := by
  by_contra hab
  have hp := hpos (a-b) (sub_ne_zero.mpr hab)
  have hz : h (a-b) (a-b) = 0 := by
    rw [map_sub h a b]
    change h a (a-b) - h b (a-b) = 0
    rw [he]
    exact sub_self _
  rw [hz] at hp
  exact (lt_irrefl _ hp)

/-- Exact Christoffel coordinate covariance. The two Koszul premises are
internal identities of the literal original matrix formula, not extra fields
in the B01 input. -/
theorem christoffel_covariance (g : E → Bilinear E) (h : F → Bilinear F)
    (Φ : E → F) (x : E) (Γg : E →L[ℝ] E →L[ℝ] E)
    (Γh : F →L[ℝ] F →L[ℝ] F)
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h (Φ x))
    (hΦ : ContDiffAt ℝ 2 Φ x) (hJ : Surjective (fderiv ℝ Φ x))
    (hsym : ∀ a b, h (Φ x) a b = h (Φ x) b a)
    (hpos : ∀ z : F, z ≠ 0 → 0 < h (Φ x) z z)
    (hpull : ∀ᶠ y in 𝓝 x, ∀ v w, g y v w =
      h (Φ y) (fderiv ℝ Φ y v) (fderiv ℝ Φ y w))
    (hΓg : IsChristoffelAt g x Γg) (hΓh : IsChristoffelAt h (Φ x) Γh)
    (v w : E) :
    fderiv ℝ Φ x (Γg v w) = fderiv ℝ (fderiv ℝ Φ) x v w +
      Γh (fderiv ℝ Φ x v) (fderiv ℝ Φ x w) := by
  apply eq_of_positive_bilinear (h (Φ x)) hpos
  intro z
  obtain ⟨u,rfl⟩ := hJ z
  have hkg := hΓg v w u
  have hkh := hΓh (fderiv ℝ Φ x v) (fderiv ℝ Φ x w) (fderiv ℝ Φ x u)
  have hkp := koszul_pullback g h Φ x hg hh hΦ hsym hpull v w u
  have h0 : ∀ a b, g x a b = h (Φ x) (fderiv ℝ Φ x a) (fderiv ℝ Φ x b) :=
    mem_of_mem_nhds hpull
  rw [h0 (Γg v w) u] at hkg
  simp only [map_add,add_apply]
  linarith

#print axioms pullback_metric_fderiv
#print axioms koszul_pullback
#print axioms christoffel_covariance

end KnotHolonomy.ContractRevision20261125.P003.BoundaryChristoffelCovariance
