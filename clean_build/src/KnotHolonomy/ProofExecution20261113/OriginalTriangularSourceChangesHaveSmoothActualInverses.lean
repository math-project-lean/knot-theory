import KnotHolonomy.Geometry.ImmersedDiskReparametrization
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11200000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalTriangularSourceChangesHaveSmoothActualInverses

private theorem triangular_derivative (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (hd : ∀ r t : ℝ, deriv (fun s : ℝ => F (r,s)) t ≠ 0) (r t : ℝ) :
    ∃ L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ),
      HasFDerivAt (fun p : ℝ × ℝ => (p.1, F p)) (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (r,t) := by
  let D := fderiv ℝ F (r,t)
  have hD : HasFDerivAt F D (r,t) :=
    ((hF.differentiable (by simp)) (r,t)).hasFDerivAt
  have hs : HasDerivAt (fun s : ℝ => (r,s)) (0,1) t :=
    (hasDerivAt_const t r).prodMk (hasDerivAt_id t)
  have hcol : D (0,1) ≠ 0 := by
    have he : HasDerivAt (fun s : ℝ => F (r,s)) (D (0,1)) t :=
      hD.comp_hasDerivAt_of_eq t hs rfl
    exact he.deriv ▸ hd r t
  let M := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod D
  have hker (x : ℝ × ℝ) (hx : M x = 0) : x = 0 := by
    obtain ⟨u,v⟩ := x
    have hu : u = 0 := congrArg Prod.fst hx
    subst u
    have hv : D (0,v) = 0 := congrArg Prod.snd hx
    have he : (0,v) = v • ((0,1) : ℝ × ℝ) := by
      apply Prod.ext
      · exact (smul_zero v : v • (0 : ℝ) = 0).symm
      · exact (mul_one v).symm
    rw [he, map_smul, smul_eq_mul] at hv
    have hv0 := (mul_eq_zero.mp hv).resolve_right hcol
    exact Prod.ext rfl hv0
  have hinj : Injective M.toLinearMap := by
    intro p q hpq
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub]
    exact sub_eq_zero.mpr hpq
  let L := (LinearEquiv.ofBijective M.toLinearMap
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
  have hM : HasFDerivAt (fun p : ℝ × ℝ => (p.1, F p)) M (r,t) :=
    hasFDerivAt_fst.prodMk hD
  exact ⟨L, hM⟩

theorem a_bijective_smooth_angular_change_with_nonvanishing_angular_derivative_gives_a_genuine_diffeomorphism :
  ∀ (F : ℝ × ℝ → ℝ), ContDiff ℝ ∞ F →
    (∀ r : ℝ, Bijective (fun t : ℝ => F (r,t))) →
    (∀ r t : ℝ, deriv (fun s : ℝ => F (r,s)) t ≠ 0) →
    ∃ H : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ), ∀ r t : ℝ, H (r,t) = (r,F (r,t)) := by
  intro F hF hbij hd
  let f := fun p : ℝ × ℝ => (p.1, F p)
  have hf : ContDiff ℝ ∞ f := contDiff_fst.prodMk hF
  have hb : Bijective f := by
    constructor
    · rintro ⟨r,t⟩ ⟨s,u⟩ h
      have hrs : r = s := congrArg Prod.fst h
      subst s
      exact Prod.ext rfl ((hbij r).1 (congrArg Prod.snd h))
    · rintro ⟨r,t⟩
      obtain ⟨s,hs⟩ := (hbij r).2 t
      exact ⟨(r,s), Prod.ext rfl hs⟩
  let e := Equiv.ofBijective f hb
  have hinv : ContDiff ℝ ∞ e.symm := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    obtain ⟨⟨r,t⟩,rfl⟩ := hb.2 y
    obtain ⟨L,hL⟩ := triangular_derivative F hF hd r t
    have hfa : ContDiffAt ℝ ∞ f (r,t) := hf.contDiffAt
    have hne : (∞ : ℕ∞ω) ≠ 0 := by simp
    apply (hfa.to_localInverse hL hne).congr_of_eventuallyEq
    filter_upwards [(hfa.hasStrictFDerivAt' hL hne).eventually_right_inverse] with z hz
    exact hb.1 ((e.apply_symm_apply z).trans hz.symm)
  exact ⟨⟨e, contMDiff_iff_contDiff.mpr hf, contMDiff_iff_contDiff.mpr hinv⟩, fun _ _ => rfl⟩

end KnotHolonomy.ProofExecution20261113.OriginalTriangularSourceChangesHaveSmoothActualInverses
