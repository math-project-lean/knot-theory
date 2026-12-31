import KnotHolonomy.ProofExecution20261113.OriginalPolarDiskMapHasSmoothSectionsAtEveryNonzeroPoint
import KnotHolonomy.ProofExecution20261113.OriginalAngularInterpolationGivesARealDiffeomorphismWithTheSameDeckFibres

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function Topology Manifold
open scoped Manifold ContDiff
open KnotHolonomy.ProofExecution20261113
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11200000
set_option maxRecDepth 8192
open scoped EuclideanSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotBoundaryTorus
open OriginalPolarDiskMapHasSmoothSectionsAtEveryNonzeroPoint
open OriginalAngularInterpolationGivesARealDiffeomorphismWithTheSameDeckFibres
set_option maxHeartbeats 19000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSourceDiffeomorphismExtendsAcrossTheActualFullDisk

private def polar (a : ℝ × ℝ) : E2 := a.1 • circlePoint (Circle.exp a.2)

private theorem polar_norm (a : ℝ × ℝ) (ha : 0 ≤ a.1) : ‖polar a‖ = a.1 := by
  rw [polar,norm_smul,circlePoint_norm,mul_one,Real.norm_eq_abs,abs_of_nonneg ha]

private theorem polar_surj (p : E2) : ∃ t : ℝ, polar (‖p‖,t) = p := by
  let U : ℂ ≃ₗᵢ[ℝ] E2 := Complex.orthonormalBasisOneI.repr
  let z := U.symm p
  have hz : ‖z‖ = ‖p‖ := U.symm.norm_map p
  refine ⟨Complex.arg z,?_⟩
  change ‖p‖ • U (Circle.exp (Complex.arg z) : ℂ) = p
  rw [← hz,← map_smul,Complex.real_smul,Circle.coe_exp,Complex.norm_mul_exp_arg_mul_I]
  exact U.apply_symm_apply p

private theorem descend (H : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1)
    (hr : ∀ a : ℝ × ℝ, (H a).1 = a.1)
    (hf : ∀ r t s : ℝ, Circle.exp t = Circle.exp s →
      Circle.exp (H (r,t)).2 = Circle.exp (H (r,s)).2)
    (hz : ∀ r t : ℝ, r ≤ 1/4 → (H (r,t)).2 = σ * t) :
    ∃ F : E2 → E2, ContDiff ℝ ∞ F ∧
      ∀ a : ℝ × ℝ, 0 ≤ a.1 → F (polar a) = polar (H a) := by
  classical
  choose θ hθ using polar_surj
  let F := fun p : E2 => polar (H (‖p‖, θ p))
  have hF (a : ℝ × ℝ) (ha : 0 ≤ a.1) : F (polar a) = polar (H a) := by
    rcases a with ⟨r,t⟩
    change 0 ≤ r at ha
    unfold F
    rw [polar_norm (r,t) ha]
    change polar (H (r,θ (polar (r,t)))) = polar (H (r,t))
    by_cases h : r = 0
    · simp only [polar, hr, h, zero_smul]
    have he := hθ (polar (r,t))
    rw [polar_norm (r,t) ha] at he
    have he' : Circle.exp (θ (polar (r,t))) = Circle.exp t := by
      apply circleCoordinates_injective
      change r • circlePoint (Circle.exp (θ (polar (r,t)))) = r • circlePoint (Circle.exp t) at he
      have hq := congrArg (fun q : E2 => r⁻¹ • q) he
      simpa only [smul_smul, inv_mul_cancel₀ h, one_smul] using hq
    change (H (r,θ (polar (r,t)))).1 • circlePoint (Circle.exp (H (r,θ (polar (r,t)))).2) =
      (H (r,t)).1 • circlePoint (Circle.exp (H (r,t)).2)
    rw [hr,hr,hf r _ _ he']
  refine ⟨F,contDiff_iff_contDiffAt.mpr ?_,hF⟩
  intro p
  by_cases hp : p = 0
  · subst p
    have hnear : ∀ᶠ q : E2 in 𝓝 0, ‖q‖ ≤ 1/4 := by
      filter_upwards [continuous_norm.continuousAt.eventually
        (gt_mem_nhds (show ‖(0 : E2)‖ < 1/4 by norm_num))] with q hq
      exact le_of_lt hq
    have hloc (q : E2) (hq : ‖q‖ ≤ 1/4) :
        F q = ‖q‖ • circlePoint (Circle.exp (σ * θ q)) := by
      change (H (‖q‖,θ q)).1 • circlePoint (Circle.exp (H (‖q‖,θ q)).2) = _
      rw [hr,hz _ _ hq]
    rcases hσ with hσ | hσ
    · apply (contDiffAt_id : ContDiffAt ℝ ∞ (id : E2 → E2) 0).congr_of_eventuallyEq
      filter_upwards [hnear] with q hq
      rw [hloc q hq,hσ,one_mul]
      exact hθ q
    · let U : ℂ ≃L[ℝ] E2 := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
      let L := U.symm.trans (Complex.conjCLE.trans U)
      have hL (t : ℝ) : L (circlePoint (Circle.exp t)) = circlePoint (Circle.exp (-t)) := by
        change U (Complex.conjCLE (U.symm (U (Circle.exp t : ℂ)))) = U (Circle.exp (-t) : ℂ)
        rw [U.symm_apply_apply,Complex.conjCLE_apply,Circle.exp_neg,Circle.coe_inv_eq_conj]
      apply (L.contDiff.contDiffAt : ContDiffAt ℝ ∞ L 0).congr_of_eventuallyEq
      filter_upwards [hnear] with q hq
      have he := congrArg L (hθ q)
      change L (‖q‖ • circlePoint (Circle.exp (θ q))) = L q at he
      rw [map_smul,hL] at he
      rw [hloc q hq,hσ,neg_one_mul]
      exact he
  · obtain ⟨hP,g,hg,hsec⟩ :=
      the_actual_positive_polar_map_of_the_ordered_disk_has_local_smooth_right_inverses_away_from_zero
        p hp
    have hH : ContDiff ℝ ∞ H := contMDiff_iff_contDiff.mp H.contMDiff
    have hs : ContDiffAt ℝ ∞ (polar ∘ H ∘ g) p :=
      (hP.contDiffAt.comp _ (hH.contDiffAt.comp p hg))
    apply hs.congr_of_eventuallyEq
    filter_upwards [hsec] with q hq
    exact (congrArg F hq.2.symm).trans (hF (g q) hq.1.le)

theorem any_smooth_reparametrization_of_the_boundary_extends_radially_near_the_boundary_and_smoothly_over_the_disk :
  ∀ (e : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle),
    ∃ H : E2 ≃ₘ[ℝ] E2, (∀ p, ‖H p‖ = ‖p‖) ∧
      ∀ r : ℝ, 1/2 ≤ r → ∀ z : Circle, H (r • circlePoint z) = r • circlePoint (e z) := by
  intro e
  obtain ⟨H,σ,hσ,hr,hf,hz,he⟩ :=
    the_actual_cylinder_interpolation_has_a_smooth_inverse_and_preserves_circle_fibres_in_both_orientations e
  have hR (a : ℝ × ℝ) : (H a).1 = a.1 := hr a.1 a.2
  have hRi (a : ℝ × ℝ) : (H.symm a).1 = a.1 := by
    have h := hR (H.symm a)
    rw [H.apply_symm_apply] at h
    exact h.symm
  have hi (r t : ℝ) : H (r,(H.symm (r,t)).2) = (r,t) := by
    have h : (r,(H.symm (r,t)).2) = H.symm (r,t) := Prod.ext (hRi (r,t)).symm rfl
    rw [h,H.apply_symm_apply]
  have hfi (r t s : ℝ) (h : Circle.exp t = Circle.exp s) :
      Circle.exp (H.symm (r,t)).2 = Circle.exp (H.symm (r,s)).2 := by
    apply (hf r _ _).mp
    rw [hi,hi]
    exact h
  have hzi (r t : ℝ) (h : r ≤ 1/4) : (H.symm (r,t)).2 = σ * t := by
    have ht := hz r (H.symm (r,t)).2 h
    rw [hi] at ht
    change t = σ * (H.symm (r,t)).2 at ht
    rcases hσ with hσ | hσ
    · rw [hσ,one_mul] at ht ⊢
      exact ht.symm
    · rw [hσ,neg_one_mul] at ht ⊢
      simpa only [neg_neg] using (congrArg Neg.neg ht).symm
  obtain ⟨F,hF,hfwd⟩ := descend H σ hσ hR (fun r t s => (hf r t s).mpr) hz
  obtain ⟨G,hG,hback⟩ := descend H.symm σ hσ hRi hfi hzi
  have hleft : LeftInverse G F := by
    intro p
    obtain ⟨t,ht⟩ := polar_surj p
    have hpos : 0 ≤ (H (‖p‖,t)).1 := by rw [hR]; exact norm_nonneg p
    calc
      G (F p) = G (F (polar (‖p‖,t))) := congrArg (G ∘ F) ht.symm
      _ = p := by rw [hfwd (‖p‖,t) (norm_nonneg p),hback (H (‖p‖,t)) hpos,H.symm_apply_apply,ht]
  have hright : RightInverse G F := by
    intro p
    obtain ⟨t,ht⟩ := polar_surj p
    have hpos : 0 ≤ (H.symm (‖p‖,t)).1 := by rw [hRi]; exact norm_nonneg p
    calc
      F (G p) = F (G (polar (‖p‖,t))) := congrArg (F ∘ G) ht.symm
      _ = p := by rw [hback (‖p‖,t) (norm_nonneg p),hfwd (H.symm (‖p‖,t)) hpos,H.apply_symm_apply,ht]
  let d : E2 ≃ₘ[ℝ] E2 :=
    ⟨⟨F,G,hleft,hright⟩,contMDiff_iff_contDiff.mpr hF,contMDiff_iff_contDiff.mpr hG⟩
  refine ⟨d,?_,?_⟩
  · intro p
    obtain ⟨t,ht⟩ := polar_surj p
    have hpos : 0 ≤ (H (‖p‖,t)).1 := by rw [hR]; exact norm_nonneg p
    change ‖F p‖ = ‖p‖
    have h := hfwd (‖p‖,t) (norm_nonneg p)
    rw [ht] at h
    rw [h,polar_norm (H (‖p‖,t)) hpos,hr]
  · intro r hr' z
    obtain ⟨t,rfl⟩ := Circle.exp_surjective z
    change F (polar (r,t)) = _
    rw [hfwd (r,t) (show 0 ≤ r by linarith)]
    change (H (r,t)).1 • circlePoint (Circle.exp (H (r,t)).2) = _
    rw [hr,he _ _ hr']

end KnotHolonomy.ProofExecution20261113.OriginalSourceDiffeomorphismExtendsAcrossTheActualFullDisk
