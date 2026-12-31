import KnotHolonomy.Unknotting.DiagramEquivalence.GenericPlanarMovie
import KnotHolonomy.Unknotting.DiagramEquivalence.Diagram
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Local geometry of ordinary planar cusps

All jets below are actual derivatives of the map. In particular the local
no-triple conclusion is derived from a nonzero second source derivative.
-/

noncomputable section
open Set Function Filter
open scoped ContDiff Topology

namespace KnotHolonomy.Unknotting.DiagramEquivalence.CuspGeometry

/-- Actual differentiation in the source direction, with movie time held fixed. -/
def sourceDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ × ℝ → E) (p : ℝ × ℝ) : E := fderiv ℝ γ p (0, 1)

section SourceDerivative
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Actual source differentiation preserves joint smoothness. -/
theorem sourceDeriv_smooth {γ : ℝ × ℝ → E} (hγ : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ (sourceDeriv γ) :=
  (hγ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- The source jet is the actual ordinary derivative of every time slice. -/
theorem sourceDeriv_hasDerivAt {γ : ℝ × ℝ → E} (hγ : ContDiff ℝ ∞ γ) (t s : ℝ) :
    HasDerivAt (fun x => γ (t, x)) (sourceDeriv γ (t, s)) s := by
  exact ((hγ.differentiable (by simp) (t, s)).hasFDerivAt).comp_hasDerivAt
    (f := fun x : ℝ => (t, x)) s ((hasDerivAt_const s t).prodMk (hasDerivAt_id s))

/-- Source jets commute with continuous linear observation maps. -/
theorem sourceDeriv_comp_clm {γ : ℝ × ℝ → E} (hγ : ContDiff ℝ ∞ γ)
    (L : E →L[ℝ] F) (p : ℝ × ℝ) :
    sourceDeriv (fun q => L (γ q)) p = L (sourceDeriv γ p) := by
  have hd := L.hasFDerivAt.comp p (hγ.differentiable (by simp) p).hasFDerivAt
  change fderiv ℝ (fun q => L (γ q)) p (0, 1) = L (fderiv ℝ γ p (0, 1))
  exact congrArg (fun D : (ℝ × ℝ) →L[ℝ] F => D (0, 1)) hd.fderiv

/-- The second joint source jet equals the second ordinary slice derivative. -/
theorem sourceDeriv_twice_eq {γ : ℝ × ℝ → E} (hγ : ContDiff ℝ ∞ γ) (t s : ℝ) :
    sourceDeriv (sourceDeriv γ) (t, s) = deriv (deriv (fun x => γ (t, x))) s := by
  have he : (fun x => sourceDeriv γ (t, x)) = deriv (fun x => γ (t, x)) := by
    funext x
    exact (sourceDeriv_hasDerivAt hγ t x).deriv.symm
  rw [← he]
  exact (sourceDeriv_hasDerivAt (sourceDeriv_smooth hγ) t s).deriv.symm

end SourceDerivative

/-- Three equal values of a smooth scalar function force a vanishing second
derivative between the outer two source points. -/
theorem three_equal_values_force_second_zero {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {a b c : ℝ} (hab : a < b) (hbc : b < c) (heab : f a = f b) (hebc : f b = f c) :
    ∃ x ∈ Ioo a c, deriv (deriv f) x = 0 := by
  obtain ⟨u, hu, heu⟩ := exists_deriv_eq_zero hab hf.continuous.continuousOn heab
  obtain ⟨v, hv, hev⟩ := exists_deriv_eq_zero hbc hf.continuous.continuousOn hebc
  have huv : u < v := hu.2.trans hv.1
  have hdf : Continuous (deriv f) := hf.continuous_deriv (by simp)
  obtain ⟨x, hx, hex⟩ := exists_deriv_eq_zero huv hdf.continuousOn (heu.trans hev.symm)
  exact ⟨x, ⟨hu.1.trans hx.1, hx.2.trans hv.2⟩, hex⟩

/-- A uniformly nonzero second derivative excludes three distinct equal values
on an interval. No sign choice and no unproved local normal form is used. -/
theorem no_three_equal_of_second_ne_zero {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {a b : ℝ} (hsecond : ∀ x ∈ Ioo a b, deriv (deriv f) x ≠ 0)
    {x y z : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (hz : z ∈ Ioo a b)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hexy : f x = f y) (hexz : f x = f z) : False := by
  have hsort : ∀ {p q r : ℝ}, p ∈ Ioo a b → q ∈ Ioo a b → r ∈ Ioo a b →
      p < q → q < r → f p = f q → f q = f r → False := by
    intro p q r hp _ hr hpq hqr hepq heqr
    obtain ⟨w, hw, hew⟩ := three_equal_values_force_second_zero hf hpq hqr hepq heqr
    exact hsecond w ⟨hp.1.trans hw.1, hw.2.trans hr.2⟩ hew
  rcases lt_or_gt_of_ne hxy with hxy | hxy
  · rcases lt_or_gt_of_ne hyz with hyz | hyz
    · exact hsort hx hy hz hxy hyz hexy (hexy.symm.trans hexz)
    · rcases lt_or_gt_of_ne hxz with hxz | hxz
      · exact hsort hx hz hy hxz hyz hexz (hexz.symm.trans hexy)
      · exact hsort hz hx hy hxz hxy hexz.symm hexy
  · rcases lt_or_gt_of_ne hxz with hxz | hxz
    · exact hsort hy hx hz hxy hxz hexy.symm hexz
    · rcases lt_or_gt_of_ne hyz with hyz | hyz
      · exact hsort hy hz hx hyz hxz (hexy.symm.trans hexz) hexz.symm
      · exact hsort hz hy hx hyz hxy (hexz.symm.trans hexy) hexy.symm

/-- A nonzero scalar second source derivative gives a uniform time/source
rectangle with no three distinct source points sharing a scalar value. -/
theorem exists_scalar_no_triple_near {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hsecond : sourceDeriv (sourceDeriv f) (0, 0) ≠ 0) :
    ∃ ε > 0, ∀ t ∈ Ioo (-ε) ε, ∀ x ∈ Ioo (-ε) ε, ∀ y ∈ Ioo (-ε) ε,
      ∀ z ∈ Ioo (-ε) ε, x ≠ y → x ≠ z → y ≠ z →
        f (t, x) = f (t, y) → f (t, x) = f (t, z) → False := by
  have hs := (sourceDeriv_smooth (sourceDeriv_smooth hf)).continuous.continuousAt.eventually_ne hsecond
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨ε, hε, ?_⟩
  intro t ht x hx y hy z hz hxy hxz hyz hexy hexz
  apply no_three_equal_of_second_ne_zero (hf.comp (contDiff_const.prodMk contDiff_id))
    (a := -ε) (b := ε) ?_ hx hy hz hxy hxz hyz hexy hexz
  intro s hs
  change deriv (deriv (fun q => f (t, q))) s ≠ 0
  rw [← sourceDeriv_twice_eq hf]
  apply hball
  rw [Metric.mem_ball, Prod.dist_eq]
  simpa only [Real.dist_eq, sub_zero] using max_lt (abs_lt.mpr ht) (abs_lt.mpr hs)

/-- A nonzero actual second source vector excludes local triple points of a
planar family, uniformly in time. This applies at every ordinary cusp. -/
theorem exists_no_triple_near {γ : ℝ × ℝ → Plane} (hγ : ContDiff ℝ ∞ γ)
    (hsecond : sourceDeriv (sourceDeriv γ) (0, 0) ≠ 0) :
    ∃ ε > 0, ∀ t ∈ Ioo (-ε) ε, ∀ x ∈ Ioo (-ε) ε, ∀ y ∈ Ioo (-ε) ε,
      ∀ z ∈ Ioo (-ε) ε, x ≠ y → x ≠ z → y ≠ z →
        γ (t, x) = γ (t, y) → γ (t, x) = γ (t, z) → False := by
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, sourceDeriv (sourceDeriv γ) (0, 0) i ≠ 0 := by
    by_contra hn
    push_neg at hn
    exact hsecond (funext hn)
  let L : Plane →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let f : ℝ × ℝ → ℝ := fun p => L (γ p)
  have hf : ContDiff ℝ ∞ f := L.contDiff.comp hγ
  have hfirst : sourceDeriv f = fun p => L (sourceDeriv γ p) :=
    funext (sourceDeriv_comp_clm hγ L)
  have hsecond' : sourceDeriv (sourceDeriv f) (0, 0) ≠ 0 := by
    rw [hfirst, sourceDeriv_comp_clm (sourceDeriv_smooth hγ) L]
    exact hi
  obtain ⟨ε, hε, he⟩ := exists_scalar_no_triple_near hf hsecond'
  refine ⟨ε, hε, ?_⟩
  intro t ht x hx y hy z hz hxy hxz hyz hexy hexz
  exact he t ht x hx y hy z hz hxy hxz hyz (congrArg L hexy) (congrArg L hexz)

/-- Equal endpoint values and parallel endpoint tangents, after a linear
observation, force zeros of both the second and third scalar derivatives. -/
theorem equal_endvalues_flat_ends {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {a b : ℝ} (hab : a < b) (he : f a = f b)
    (ha : deriv f a = 0) (hb : deriv f b = 0) :
    ∃ u ∈ Ioo a b, ∃ q ∈ Ioo a b,
      deriv (deriv f) u = 0 ∧ deriv (deriv (deriv f)) q = 0 := by
  have hd : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have hdd : ContDiff ℝ ∞ (deriv (deriv f)) := (contDiff_infty_iff_deriv.mp hd).2
  obtain ⟨v, hv, hev⟩ := exists_deriv_eq_zero hab hf.continuous.continuousOn he
  obtain ⟨u, hu, heu⟩ := exists_deriv_eq_zero hv.1 hd.continuous.continuousOn (ha.trans hev.symm)
  obtain ⟨w, hw, hew⟩ := exists_deriv_eq_zero hv.2 hd.continuous.continuousOn (hev.trans hb.symm)
  obtain ⟨q, hq, heq⟩ := exists_deriv_eq_zero (hu.2.trans hw.1)
    hdd.continuous.continuousOn (heu.trans hew.symm)
  exact ⟨u, ⟨hu.1, hu.2.trans hv.2⟩, q,
    ⟨hu.1.trans hq.1, hq.2.trans hw.2⟩, heu, heq⟩

open GenericPlanarMovie

/-- A nonzero plane vector gives a nonzero determinant covector. -/
theorem detRightCLM_ne_zero {v : Plane} (hv : v ≠ 0) : detRightCLM v ≠ 0 := by
  intro hz
  apply hv
  funext i
  fin_cases i
  · have h := congrArg (fun L : Plane →L[ℝ] ℝ => L ![0, 1]) hz
    simpa [detRightCLM] using h
  · have h := congrArg (fun L : Plane →L[ℝ] ℝ => L ![1, 0]) hz
    simpa [detRightCLM] using h

/-- Two dependent actual planar tangents have a common nonzero annihilator,
even when one or both tangent vectors vanish. -/
theorem exists_common_annihilator {v w : Plane} (hdet : detPlane v w = 0) :
    ∃ L : Plane →L[ℝ] ℝ, L ≠ 0 ∧ L v = 0 ∧ L w = 0 := by
  by_cases hv : v = 0
  · by_cases hw : w = 0
    · refine ⟨ContinuousLinearMap.proj 0, ?_, by simp [hv], by simp [hw]⟩
      intro h
      have he := congrArg (fun L : Plane →L[ℝ] ℝ => L ![1, 0]) h
      norm_num at he
    · refine ⟨detRightCLM w, detRightCLM_ne_zero hw, by simp [hv], ?_⟩
      simp [detRightCLM, mul_comm]
  · refine ⟨detRightCLM v, detRightCLM_ne_zero hv, ?_, ?_⟩
    · simp [detRightCLM, mul_comm]
    · exact hdet

/-- Coordinates of a continuous linear functional on the actual coordinate plane. -/
theorem plane_linear_apply (L : Plane →L[ℝ] ℝ) (v : Plane) :
    L v = v 0 * L ![1, 0] + v 1 * L ![0, 1] := by
  have hv : v = v 0 • ![1, (0 : ℝ)] + v 1 • ![0, (1 : ℝ)] := by
    funext i
    fin_cases i <;> simp
  calc L v = L (v 0 • ![1, (0 : ℝ)] + v 1 • ![0, (1 : ℝ)]) := congrArg L hv
       _ = _ := by rw [map_add, map_smul, map_smul]; rfl

/-- A nonzero determinant forbids a common nonzero linear annihilator. -/
theorem annihilator_eq_zero_of_det_ne_zero {v w : Plane} (hdet : detPlane v w ≠ 0)
    (L : Plane →L[ℝ] ℝ) (hv : L v = 0) (hw : L w = 0) : L = 0 := by
  rw [plane_linear_apply L v] at hv
  rw [plane_linear_apply L w] at hw
  have ha : L ![1, 0] * detPlane v w = 0 := by
    dsimp [detPlane]
    linear_combination w 1 * hv - v 1 * hw
  have hb : L ![0, 1] * detPlane v w = 0 := by
    dsimp [detPlane]
    linear_combination v 0 * hw - w 0 * hv
  have ha0 := (mul_eq_zero.mp ha).resolve_right hdet
  have hb0 := (mul_eq_zero.mp hb).resolve_right hdet
  ext p
  rw [plane_linear_apply]
  simp [ha0, hb0]

/-- Linear observations commute with ordinary differentiation of the actual
source slice. -/
theorem deriv_clm_slice {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ : ℝ × ℝ → E} (hγ : ContDiff ℝ ∞ γ) (L : E →L[ℝ] F) (t s : ℝ) :
    deriv (fun x => L (γ (t, x))) s = L (sourceDeriv γ (t, s)) :=
  (L.hasFDerivAt.comp_hasDerivAt (f := fun x => γ (t, x)) s
    (sourceDeriv_hasDerivAt hγ t s)).deriv

/-- Uniform mixed-point nondegeneracy of the actual second and third source
jets follows from their nonzero determinant at the event. -/
theorem exists_mixed_jet_det_ne_zero {γ : ℝ × ℝ → Plane} (hγ : ContDiff ℝ ∞ γ)
    (hjet : detPlane (sourceDeriv (sourceDeriv γ) (0, 0))
      (sourceDeriv (sourceDeriv (sourceDeriv γ)) (0, 0)) ≠ 0) :
    ∃ ε > 0, ∀ t ∈ Ioo (-ε) ε, ∀ x ∈ Ioo (-ε) ε, ∀ y ∈ Ioo (-ε) ε,
      detPlane (sourceDeriv (sourceDeriv γ) (t, x))
        (sourceDeriv (sourceDeriv (sourceDeriv γ)) (t, y)) ≠ 0 := by
  let A := sourceDeriv (sourceDeriv γ)
  let B := sourceDeriv (sourceDeriv (sourceDeriv γ))
  have hA : ContDiff ℝ ∞ A := sourceDeriv_smooth (sourceDeriv_smooth hγ)
  have hB : ContDiff ℝ ∞ B := sourceDeriv_smooth hA
  let F : ℝ × (ℝ × ℝ) → ℝ := fun p => detPlane (A (p.1, p.2.1)) (B (p.1, p.2.2))
  have hF : Continuous F := by
    have hAc := hA.continuous
    have hBc := hB.continuous
    dsimp [F, detPlane]
    fun_prop
  have hne : ∀ᶠ p in 𝓝 ((0, (0, 0)) : ℝ × (ℝ × ℝ)), F p ≠ 0 :=
    hF.continuousAt.eventually_ne hjet
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hne
  refine ⟨ε, hε, ?_⟩
  intro t ht x hx y hy
  change F (t, (x, y)) ≠ 0
  apply hball
  rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
  simpa only [Real.dist_eq, sub_zero] using
    max_lt (abs_lt.mpr ht) (max_lt (abs_lt.mpr hx) (abs_lt.mpr hy))

/-- Ordinary cusp 2/3-jet nondegeneracy excludes every sufficiently nearby
OFF-DIAGONAL tangential double. The proof uses four actual Rolle applications;
it assumes neither cusp classification nor a pre-existing normal-form chart. -/
theorem exists_no_tangential_double_near {γ : ℝ × ℝ → Plane} (hγ : ContDiff ℝ ∞ γ)
    (hjet : detPlane (sourceDeriv (sourceDeriv γ) (0, 0))
      (sourceDeriv (sourceDeriv (sourceDeriv γ)) (0, 0)) ≠ 0) :
    ∃ ε > 0, ∀ t ∈ Ioo (-ε) ε, ∀ x ∈ Ioo (-ε) ε, ∀ y ∈ Ioo (-ε) ε,
      x ≠ y → γ (t, x) = γ (t, y) →
        detPlane (sourceDeriv γ (t, x)) (sourceDeriv γ (t, y)) ≠ 0 := by
  obtain ⟨ε, hε, hmixed⟩ := exists_mixed_jet_det_ne_zero hγ hjet
  have hordered : ∀ t ∈ Ioo (-ε) ε, ∀ a ∈ Ioo (-ε) ε, ∀ b ∈ Ioo (-ε) ε,
      a < b → γ (t, a) = γ (t, b) →
        detPlane (sourceDeriv γ (t, a)) (sourceDeriv γ (t, b)) ≠ 0 := by
    intro t ht a ha b hb hab he hdet
    obtain ⟨L, hL, hLa, hLb⟩ := exists_common_annihilator hdet
    let f : ℝ → ℝ := fun s => L (γ (t, s))
    have hf : ContDiff ℝ ∞ f := L.contDiff.comp (hγ.comp (contDiff_const.prodMk contDiff_id))
    have hd : deriv f = fun s => L (sourceDeriv γ (t, s)) :=
      funext (deriv_clm_slice hγ L t)
    have hdd : deriv (deriv f) = fun s => L (sourceDeriv (sourceDeriv γ) (t, s)) := by
      rw [hd]
      exact funext (deriv_clm_slice (sourceDeriv_smooth hγ) L t)
    have hddd : deriv (deriv (deriv f)) = fun s => L (sourceDeriv (sourceDeriv (sourceDeriv γ)) (t, s)) := by
      rw [hdd]
      exact funext (deriv_clm_slice (sourceDeriv_smooth (sourceDeriv_smooth hγ)) L t)
    obtain ⟨u, hu, q, hq, heu, heq⟩ := equal_endvalues_flat_ends hf hab (congrArg L he)
      (by simpa only [hd] using hLa) (by simpa only [hd] using hLb)
    have huε : u ∈ Ioo (-ε) ε := ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩
    have hqε : q ∈ Ioo (-ε) ε := ⟨ha.1.trans hq.1, hq.2.trans hb.2⟩
    apply hL
    apply annihilator_eq_zero_of_det_ne_zero (hmixed t ht u huε q hqε) L
    · simpa only [hdd] using heu
    · simpa only [hddd] using heq
  refine ⟨ε, hε, ?_⟩
  intro t ht x hx y hy hxy he
  rcases lt_or_gt_of_ne hxy with hxy | hxy
  · exact hordered t ht x hx y hy hxy he
  · have hn := hordered t ht y hy x hx hxy he.symm
    intro hz
    apply hn
    dsimp [detPlane] at hz ⊢
    linarith

/-- Source jets transport through actual affine time/source translations. -/
theorem sourceDeriv_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ × ℝ → E} (hγ : ContDiff ℝ ∞ γ) (a p : ℝ × ℝ) :
    sourceDeriv (fun q => γ (q + a)) p = sourceDeriv γ (p + a) := by
  have hd := ((hγ.differentiable (by simp) (p + a)).hasFDerivAt).comp p
    ((hasFDerivAt_id (𝕜 := ℝ) p).add_const a)
  have he := congrArg (fun L : (ℝ × ℝ) →L[ℝ] E => L (0, 1)) hd.fderiv
  simpa [sourceDeriv, Function.comp_def] using he

/-- A single neighbourhood provides both exclusions needed to keep RI points
out of the closure of the RII and RIII event loci. The hypotheses are actual
jets of the smooth movie, not local normal forms or exclusion certificates. -/
theorem exists_cusp_separation {γ : ℝ × ℝ → Plane} (hγ : ContDiff ℝ ∞ γ)
    (hjet : detPlane (sourceDeriv (sourceDeriv γ) (0, 0))
      (sourceDeriv (sourceDeriv (sourceDeriv γ)) (0, 0)) ≠ 0) :
    ∃ ε > 0,
      (∀ t ∈ Ioo (-ε) ε, ∀ x ∈ Ioo (-ε) ε, ∀ y ∈ Ioo (-ε) ε,
        ∀ z ∈ Ioo (-ε) ε, x ≠ y → x ≠ z → y ≠ z →
          γ (t, x) = γ (t, y) → γ (t, x) = γ (t, z) → False) ∧
      (∀ t ∈ Ioo (-ε) ε, ∀ x ∈ Ioo (-ε) ε, ∀ y ∈ Ioo (-ε) ε,
        x ≠ y → γ (t, x) = γ (t, y) →
          detPlane (sourceDeriv γ (t, x)) (sourceDeriv γ (t, y)) ≠ 0) := by
  have hsecond : sourceDeriv (sourceDeriv γ) (0, 0) ≠ 0 := by
    intro hz
    apply hjet
    simp [hz, detPlane]
  obtain ⟨ε₁, hε₁, hthree⟩ := exists_no_triple_near hγ hsecond
  obtain ⟨ε₂, hε₂, htwo⟩ := exists_no_tangential_double_near hγ hjet
  have hleft : ∀ {x : ℝ}, x ∈ Ioo (-(min ε₁ ε₂)) (min ε₁ ε₂) → x ∈ Ioo (-ε₁) ε₁ := by
    intro x hx
    have hm := min_le_left ε₁ ε₂
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hright : ∀ {x : ℝ}, x ∈ Ioo (-(min ε₁ ε₂)) (min ε₁ ε₂) → x ∈ Ioo (-ε₂) ε₂ := by
    intro x hx
    have hm := min_le_right ε₁ ε₂
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_, ?_⟩
  · intro t ht x hx y hy z hz
    exact hthree t (hleft ht) x (hleft hx) y (hleft hy) z (hleft hz)
  · intro t ht x hx y hy
    exact htwo t (hright ht) x (hright hx) y (hright hy)

end KnotHolonomy.Unknotting.DiagramEquivalence.CuspGeometry





