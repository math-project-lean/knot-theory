import KnotHolonomy.Geometry.CircleMobius
import KnotHolonomy.Unknotting.CircleRegularity
import KnotHolonomy.Unknotting.EndpointEmbedding
import KnotHolonomy.Unknotting.DiagramEquivalence.CircleIntervalMotion

/-!
# A literal two-sheet circle movie

The movie interpolates its horizontal coordinates to a round circle and adds
its actual circle imaginary coordinate as height. Strict separation of the
two real-coordinate sheets and signed velocities at the two cuts prove all
intermediate slices are genuine smooth embeddings.
-/

noncomputable section
open Set Function Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Geometry.TwoSheetCircleIsotopy

attribute [local instance] finrank_real_complex_fact'
abbrev Space := Fin 3 → ℝ

variable (f : Circle → Space) (e : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle)

def movie (p : ℝ × Circle) : Space :=
  ![(1 - p.1) * f p.2 0,
    (1 - p.1) * f p.2 1 + p.1 * (3 + (e p.2 : ℂ).re),
    p.1 * (e p.2 : ℂ).im]

theorem contMDiff_movie (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ (movie f e) := by
  have hec : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      (fun p : ℝ × Circle => (e p.2 : ℂ)) := (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp (e.contMDiff.comp contMDiff_snd)
  have her : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × Circle => (e p.2 : ℂ).re) := Complex.reCLM.contMDiff.comp hec
  have hei : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × Circle => (e p.2 : ℂ).im) := Complex.imCLM.contMDiff.comp hec
  apply contMDiff_pi_space.mpr
  intro i
  fin_cases i
  · exact (contMDiff_const.sub contMDiff_fst).mul
      ((contMDiff_pi_space.mp hf 0).comp contMDiff_snd)
  · exact ((contMDiff_const.sub contMDiff_fst).mul
      ((contMDiff_pi_space.mp hf 1).comp contMDiff_snd)).add
      (contMDiff_fst.mul (contMDiff_const.add her))
  · exact contMDiff_fst.mul hei

theorem movie_zero (hz : ∀ z, f z 2 = 0) (z : Circle) : movie f e (0, z) = f z := by
  ext i
  fin_cases i <;> simp [movie, hz]

@[simp] theorem movie_one (z : Circle) :
    movie f e (1, z) = ![0, 3 + (e z : ℂ).re, (e z : ℂ).im] := by simp [movie]

private theorem convex_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 < (1 - t) * a + t * b := by
  by_cases h0 : t = 0
  · simpa [h0] using ha
  have hp : 0 < t * b := mul_pos (lt_of_le_of_ne ht.1 (Ne.symm h0)) hb
  have hn : 0 ≤ (1 - t) * a := mul_nonneg (sub_nonneg.mpr ht.2) ha.le
  linarith

private theorem convex_ne_zero {b r t : ℝ} (hbr : 0 < b * r)
    (ht : t ∈ Icc (0 : ℝ) 1) : (1 - t) * b + t * r ≠ 0 := by
  rcases (mul_pos_iff.mp hbr) with ⟨hb, hr⟩ | ⟨hb, hr⟩
  · exact (convex_pos hb hr ht).ne'
  · have h := convex_pos (neg_pos.mpr hb) (neg_pos.mpr hr) ht
    intro hz
    nlinarith

theorem movie_y_gt_three {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z : Circle}
    (hfy : 3 < f z 1) (her : 0 < (e z : ℂ).re) : 3 < movie f e (t, z) 1 := by
  have h := convex_pos (sub_pos.mpr hfy) her ht
  simp only [movie, Matrix.cons_val_one, Matrix.cons_val_zero] at *
  nlinarith

theorem movie_y_lt_three {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z : Circle}
    (hfy : f z 1 < 3) (her : (e z : ℂ).re < 0) : movie f e (t, z) 1 < 3 := by
  have h := convex_pos (sub_pos.mpr hfy) (neg_pos.mpr her) ht
  simp only [movie, Matrix.cons_val_one, Matrix.cons_val_zero] at *
  nlinarith

theorem movie_injective {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht0 : t ≠ 0)
    (hpos : ∀ z, 0 < (e z : ℂ).re → 3 < f z 1)
    (hneg : ∀ z, (e z : ℂ).re < 0 → f z 1 < 3) :
    Function.Injective (fun z => movie f e (t, z)) := by
  intro z w hzw
  have him : (e z : ℂ).im = (e w : ℂ).im := by
    have hh := congrFun hzw 2
    simp only [movie, Matrix.cons_val_two] at hh
    exact (mul_left_cancel₀ ht0 hh)
  have hre : (e z : ℂ).re = (e w : ℂ).re := by
    rcases CircleMobius.same_im_same_re_or_neg (e z) (e w) him with he | he
    · exact he
    rcases lt_trichotomy (e z : ℂ).re 0 with hz | hz | hz
    · have hw : 0 < (e w : ℂ).re := by linarith
      have hl := movie_y_lt_three f e ht (hneg z hz) hz
      have hg := movie_y_gt_three f e ht (hpos w hw) hw
      have hh := congrFun hzw 1
      linarith
    · linarith
    · have hw : (e w : ℂ).re < 0 := by linarith
      have hg := movie_y_gt_three f e ht (hpos z hz) hz
      have hl := movie_y_lt_three f e ht (hneg w hw) hw
      have hh := congrFun hzw 1
      linarith
  apply e.injective
  apply Subtype.ext
  exact Complex.ext hre him

theorem hasDerivAt_movie_curve {γ : ℝ → Circle} {u a b r q t : ℝ}
    (ha : HasDerivAt (fun v => f (γ v) 0) a u)
    (hb : HasDerivAt (fun v => f (γ v) 1) b u)
    (hr : HasDerivAt (fun v => (e (γ v) : ℂ).re) r u)
    (hq : HasDerivAt (fun v => (e (γ v) : ℂ).im) q u) :
    HasDerivAt (fun v => movie f e (t, γ v))
      ![(1 - t) * a, (1 - t) * b + t * r, t * q] u := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact ha.const_mul (1 - t)
  · convert (hb.const_mul (1 - t)).add ((hr.const_add 3).const_mul t) using 1 <;>
      simp [movie]
    funext v
    rfl
  · exact hq.const_mul t

/-- Actual test-curve derivatives at each zero real-coordinate source. -/
def CutVelocities : Prop := ∀ z : Circle, (e z : ℂ).re = 0 →
  ∃ (γ : ℝ → Circle) (u b r : ℝ),
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ ∧ γ u = z ∧
    HasDerivAt (fun v => f (γ v) 1) b u ∧
    HasDerivAt (fun v => (e (γ v) : ℂ).re) r u ∧
    HasDerivAt (fun v => (e (γ v) : ℂ).im) 0 u ∧ 0 < b * r

theorem movie_isDiffImmersionAt
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) (hcut : CutVelocities f e)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht0 : t ≠ 0) (z : Circle) :
    IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Space) (fun z => movie f e (t, z)) z := by
  have hslice : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ (fun z => movie f e (t, z)) :=
    (contMDiff_movie f e hf).comp (contMDiff_const.prodMk contMDiff_id)
  by_cases hz : (e z : ℂ).re = 0
  · obtain ⟨γ, u, b, r, hγ, hγu, hb, hr, hi, hbr⟩ := hcut z hz
    have h0 : ContDiff ℝ ∞ (fun v => f (γ v) 0) :=
      ((contMDiff_pi_space.mp hf 0).comp hγ).contDiff
    have hv := hasDerivAt_movie_curve f e ((h0.differentiable (by simp) u).hasDerivAt) hb hr hi (t := t)
    have hn : ![(1 - t) * deriv (fun v => f (γ v) 0) u,
        (1 - t) * b + t * r, t * 0] ≠ (0 : Space) := by
      intro hh
      have hc := congrFun hh 1
      exact convex_ne_zero hbr ht (by simpa using hc)
    have himm := KnotHolonomy.Unknotting.circle_isDiffImmersionAt_of_hasDerivAt_comp
      ((hslice.mdifferentiable (by simp)) (γ u))
      ((hγ.mdifferentiable (by simp)) u) hv hn
    simpa only [hγu] using himm
  · obtain ⟨θ, hθ⟩ := Circle.exp_surjective (e z)
    let γ : ℝ → Circle := fun v => e.symm (Circle.exp v)
    have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ := e.symm.contMDiff.comp contMDiff_circleExp
    have hγθ : γ θ = z := by
      change e.symm (Circle.exp θ) = z
      rw [hθ, e.symm_apply_apply]
    have h0 : ContDiff ℝ ∞ (fun v => f (γ v) 0) :=
      ((contMDiff_pi_space.mp hf 0).comp hγ).contDiff
    have h1 : ContDiff ℝ ∞ (fun v => f (γ v) 1) :=
      ((contMDiff_pi_space.mp hf 1).comp hγ).contDiff
    have hr : HasDerivAt (fun v => (e (γ v) : ℂ).re) (-Real.sin θ) θ := by
      simpa only [γ, e.apply_symm_apply, CircleMobius.exp_re] using Real.hasDerivAt_cos θ
    have hi : HasDerivAt (fun v => (e (γ v) : ℂ).im) (Real.cos θ) θ := by
      simpa only [γ, e.apply_symm_apply, CircleMobius.exp_im] using Real.hasDerivAt_sin θ
    have hv := hasDerivAt_movie_curve f e
      ((h0.differentiable (by simp) θ).hasDerivAt)
      ((h1.differentiable (by simp) θ).hasDerivAt) hr hi (t := t)
    have hn : ![(1 - t) * deriv (fun v => f (γ v) 0) θ,
        (1 - t) * deriv (fun v => f (γ v) 1) θ + t * (-Real.sin θ),
        t * Real.cos θ] ≠ (0 : Space) := by
      intro hh
      apply hz
      have hc := congrFun hh 2
      have hc' : Real.cos θ = 0 := (mul_eq_zero.mp (by simpa using hc)).resolve_left ht0
      rw [← hθ, CircleMobius.exp_re, hc']
    have himm := KnotHolonomy.Unknotting.circle_isDiffImmersionAt_of_hasDerivAt_comp
      ((hslice.mdifferentiable (by simp)) (γ θ))
      ((hγ.mdifferentiable (by simp)) θ) hv hn
    simpa only [hγθ] using himm

theorem movie_isSmoothEmbedding
    (hf : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ f)
    (hz : ∀ z, f z 2 = 0)
    (hpos : ∀ z, 0 < (e z : ℂ).re → 3 < f z 1)
    (hneg : ∀ z, (e z : ℂ).re < 0 → f z 1 < 3)
    (hcut : CutVelocities f e) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun z => movie f e (t, z)) := by
  by_cases ht0 : t = 0
  · have he : (fun z => movie f e (t, z)) = f := by funext z; rw [ht0, movie_zero f e hz]
    rw [he]
    exact hf
  · have hs : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ (fun z => movie f e (t, z)) :=
      (contMDiff_movie f e hf.1.contMDiff).comp (contMDiff_const.prodMk contMDiff_id)
    exact ⟨KnotHolonomy.Unknotting.DiagramEquivalence.circle_isImmersion_of_isDiffImmersionAt hs
      (movie_isDiffImmersionAt f e hf.1.contMDiff hcut ht ht0),
      (hs.continuous.isClosedEmbedding (movie_injective f e ht ht0 hpos hneg)).isEmbedding⟩



/-- Recenter the oval and rotate its literal yz-plane to the xy-plane. -/
def roundingMovie (p : ℝ × Circle) : Space :=
  ![Real.sin (Real.pi * p.1 / 2) * (e p.2 : ℂ).im,
    3 * (1 - p.1) + (e p.2 : ℂ).re,
    Real.cos (Real.pi * p.1 / 2) * (e p.2 : ℂ).im]

theorem contMDiff_roundingMovie :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ (roundingMovie e) := by
  have hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      (fun p : ℝ × Circle => (e p.2 : ℂ)) := (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp (e.contMDiff.comp contMDiff_snd)
  have hr : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × Circle => (e p.2 : ℂ).re) := Complex.reCLM.contMDiff.comp hc
  have hi : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × Circle => (e p.2 : ℂ).im) := Complex.imCLM.contMDiff.comp hc
  have ha : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × Circle => Real.pi * p.1 / 2) :=
    (contMDiff_const.mul contMDiff_fst).div_const 2
  apply contMDiff_pi_space.mpr
  intro i
  fin_cases i
  · exact (Real.contDiff_sin.contMDiff.comp ha).mul hi
  · exact (contMDiff_const.mul (contMDiff_const.sub contMDiff_fst)).add hr
  · exact (Real.contDiff_cos.contMDiff.comp ha).mul hi

@[simp] theorem roundingMovie_zero (z : Circle) :
    roundingMovie e (0, z) = ![0, 3 + (e z : ℂ).re, (e z : ℂ).im] := by
  simp [roundingMovie]

@[simp] theorem roundingMovie_one (z : Circle) :
    roundingMovie e (1, z) = ![(e z : ℂ).im, (e z : ℂ).re, 0] := by
  simp [roundingMovie]

theorem roundingMovie_injective (t : ℝ) :
    Function.Injective (fun z => roundingMovie e (t, z)) := by
  intro z w h
  have hr : (e z : ℂ).re = (e w : ℂ).re := by
    have hh := congrFun h 1
    simpa [roundingMovie] using hh
  have hi : (e z : ℂ).im = (e w : ℂ).im := by
    by_cases hs : Real.sin (Real.pi * t / 2) = 0
    · have hco : Real.cos (Real.pi * t / 2) ≠ 0 := by
        intro hc
        have hsq := Real.sin_sq_add_cos_sq (Real.pi * t / 2)
        simp [hs, hc] at hsq
      exact mul_left_cancel₀ hco (by simpa [roundingMovie] using congrFun h 2)
    · exact mul_left_cancel₀ hs (by simpa [roundingMovie] using congrFun h 0)
  apply e.injective
  apply Subtype.ext
  exact Complex.ext hr hi

theorem roundingMovie_isDiffImmersionAt (t : ℝ) (z : Circle) :
    IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Space) (fun z => roundingMovie e (t, z)) z := by
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (e z)
  let γ : ℝ → Circle := fun u => e.symm (Circle.exp u)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ := e.symm.contMDiff.comp contMDiff_circleExp
  have hγθ : γ θ = z := by
      change e.symm (Circle.exp θ) = z
      rw [hθ, e.symm_apply_apply]
  have hs : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ (fun z => roundingMovie e (t, z)) :=
    (contMDiff_roundingMovie e).comp (contMDiff_const.prodMk contMDiff_id)
  have hv : HasDerivAt (fun u => roundingMovie e (t, γ u))
      ![Real.sin (Real.pi * t / 2) * Real.cos θ, -Real.sin θ,
        Real.cos (Real.pi * t / 2) * Real.cos θ] θ := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · have hd : HasDerivAt (fun u : ℝ => Real.sin (Real.pi * t / 2) * Real.sin u)
          (Real.sin (Real.pi * t / 2) * Real.cos θ) θ :=
        (Real.hasDerivAt_sin θ).const_mul (Real.sin (Real.pi * t / 2))
      simpa [roundingMovie, γ, CircleMobius.exp_im] using hd
    · have hd : HasDerivAt (fun u : ℝ => 3 * (1 - t) + Real.cos u) (-Real.sin θ) θ :=
        (Real.hasDerivAt_cos θ).const_add (3 * (1 - t))
      simpa [roundingMovie, γ, CircleMobius.exp_re] using hd
    · have hd : HasDerivAt (fun u : ℝ => Real.cos (Real.pi * t / 2) * Real.sin u)
          (Real.cos (Real.pi * t / 2) * Real.cos θ) θ :=
        (Real.hasDerivAt_sin θ).const_mul (Real.cos (Real.pi * t / 2))
      simpa [roundingMovie, γ, CircleMobius.exp_im] using hd
  have hn : ![Real.sin (Real.pi * t / 2) * Real.cos θ, -Real.sin θ,
      Real.cos (Real.pi * t / 2) * Real.cos θ] ≠ (0 : Space) := by
    intro h
    have hy : Real.sin θ = 0 := by simpa using congrFun h 1
    have hco : Real.cos θ ≠ 0 := by
      intro hc
      have hsq := Real.sin_sq_add_cos_sq θ
      simp [hy, hc] at hsq
    have h0 : Real.sin (Real.pi * t / 2) = 0 :=
      mul_right_cancel₀ hco (by simpa using congrFun h 0)
    have h2 : Real.cos (Real.pi * t / 2) = 0 :=
      mul_right_cancel₀ hco (by simpa using congrFun h 2)
    have hsq := Real.sin_sq_add_cos_sq (Real.pi * t / 2)
    simp [h0, h2] at hsq
  have himm := KnotHolonomy.Unknotting.circle_isDiffImmersionAt_of_hasDerivAt_comp
    ((hs.mdifferentiable (by simp)) (γ θ)) ((hγ.mdifferentiable (by simp)) θ) hv hn
  simpa only [hγθ] using himm

theorem roundingMovie_isSmoothEmbedding (t : ℝ) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun z => roundingMovie e (t, z)) := by
  have hs : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ (fun z => roundingMovie e (t, z)) :=
    (contMDiff_roundingMovie e).comp (contMDiff_const.prodMk contMDiff_id)
  exact ⟨KnotHolonomy.Unknotting.DiagramEquivalence.circle_isImmersion_of_isDiffImmersionAt hs
    (roundingMovie_isDiffImmersionAt e t),
    (hs.continuous.isClosedEmbedding (roundingMovie_injective e t)).isEmbedding⟩

/-- The literal coordinate swap is a genuine smooth source diffeomorphism. -/
def swappedSource : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle :=
  (e.trans TauCeti.circleReflection).trans (TauCeti.circleRotationHom (Circle.exp (Real.pi / 2)))

theorem roundingMovie_one_standardCircle (z : Circle) :
    roundingMovie e (1, z) = KnotHolonomy.Unknotting.EndpointEmbedding.standardCircle (swappedSource e z) := by
  rw [roundingMovie_one]
  change ![(e z : ℂ).im, (e z : ℂ).re, 0] =
    KnotHolonomy.Unknotting.EndpointEmbedding.standardCircle
      (Circle.exp (Real.pi / 2) * (e z)⁻¹)
  ext i
  fin_cases i <;>
    simp [KnotHolonomy.Unknotting.EndpointEmbedding.standardCircle,
      Circle.coe_mul, Complex.mul_re, Complex.mul_im]

end KnotHolonomy.Geometry.TwoSheetCircleIsotopy




