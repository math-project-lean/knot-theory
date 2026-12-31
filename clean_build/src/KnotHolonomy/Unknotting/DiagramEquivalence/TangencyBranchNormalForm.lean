import KnotHolonomy.Unknotting.DiagramEquivalence.PlanarNormalForms
import KnotHolonomy.Unknotting.DiagramEquivalence.CuspGeometry
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Actual branch coordinates at a generic planar tangency

The input consists of two actual smooth branch families and the surjective
differential of their actual coincidence/determinant test. Local source and
plane coordinates are constructed by the inverse function theorem. All
conclusions are local analytic coordinates, prior to collar or support gluing.
-/

noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.TangencyBranchNormalForm
open GenericPlanarMovie

abbrev Source := ℝ × ℝ
abbrev Variables := ℝ × (ℝ × ℝ)

/-- Actual first source derivative of a branch. -/
def ds (γ : Source → Plane) : Source → Plane := CuspGeometry.sourceDeriv γ

/-- Actual time derivative of a branch. -/
def dt (γ : Source → Plane) (p : Source) : Plane := fderiv ℝ γ p (1,0)

theorem ds_contDiff {γ : Source → Plane} (hγ : ContDiff ℝ ∞ γ) : ContDiff ℝ ∞ (ds γ) :=
  CuspGeometry.sourceDeriv_smooth hγ

theorem ds_hasDerivAt {γ : Source → Plane} (hγ : ContDiff ℝ ∞ γ) (t s : ℝ) :
    HasDerivAt (fun u => γ (t,u)) (ds γ (t,s)) s :=
  CuspGeometry.sourceDeriv_hasDerivAt hγ t s

/-- A positively oriented transverse vector to the given nonzero tangent. -/
def rotate (v : Plane) : Plane := ![-v 1, v 0]

def frameMap (v : Plane) : Source →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (rotate v)

@[simp] theorem frameMap_apply (v : Plane) (p : Source) :
    frameMap v p = p.1 • v + p.2 • rotate v := rfl

theorem normSquare_ne_zero {v : Plane} (hv : v ≠ 0) : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by
  intro h
  have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 1)]
  have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0)]
  apply hv
  ext i
  fin_cases i <;> assumption

def frameInverse (v w : Plane) : Source :=
  ((v 0 * w 0 + v 1 * w 1) / (v 0 ^ 2 + v 1 ^ 2),
   (v 0 * w 1 - v 1 * w 0) / (v 0 ^ 2 + v 1 ^ 2))

theorem frameInverse_left {v : Plane} (hv : v ≠ 0) (p : Source) :
    frameInverse v (frameMap v p) = p := by
  apply Prod.ext <;> simp [frameInverse, frameMap_apply, rotate] <;>
    field_simp [normSquare_ne_zero hv] <;> ring

theorem frameInverse_right {v : Plane} (hv : v ≠ 0) (w : Plane) :
    frameMap v (frameInverse v w) = w := by
  ext i
  fin_cases i <;> simp [frameInverse, frameMap_apply, rotate] <;>
    field_simp [normSquare_ne_zero hv] <;> ring

/-- An actual linear coordinate frame sends the first tangent to the horizontal unit vector. -/
def frameEquiv (v : Plane) (hv : v ≠ 0) : Source ≃L[ℝ] Plane :=
  (LinearEquiv.ofBijective (frameMap v).toLinearMap
    ⟨Function.LeftInverse.injective (frameInverse_left hv),
      Function.RightInverse.surjective (frameInverse_right hv)⟩).toContinuousLinearEquiv

@[simp] theorem frameEquiv_apply (v : Plane) (hv : v ≠ 0) (p : Source) :
    frameEquiv v hv p = p.1 • v + p.2 • rotate v := rfl

@[simp] theorem frameEquiv_horizontal (v : Plane) (hv : v ≠ 0) :
    (frameEquiv v hv).symm v = (1,0) := by
  apply (frameEquiv v hv).injective
  simp

theorem det_frame_coordinate (v : Plane) (hv : v ≠ 0) (w : Plane) :
    detPlane v w = (v 0 ^ 2 + v 1 ^ 2) * ((frameEquiv v hv).symm w).2 := by
  have hw : w = ((frameEquiv v hv).symm w).1 • v +
      ((frameEquiv v hv).symm w).2 • rotate v := by
    simpa only [frameEquiv_apply] using ((frameEquiv v hv).apply_symm_apply w).symm
  calc
    detPlane v w = detPlane v (((frameEquiv v hv).symm w).1 • v +
      ((frameEquiv v hv).symm w).2 • rotate v) := congrArg (detPlane v) hw
    _ = _ := by simp [detPlane, rotate]; ring

/-- Nonzero parallel tangents are related by an actual nonzero scalar in the constructed frame. -/
theorem parallel_in_frame {v w : Plane} (hv : v ≠ 0) (hw : w ≠ 0) (hdet : detPlane v w = 0) :
    ∃ ell : ℝ, ell ≠ 0 ∧ w = ell • v ∧ (frameEquiv v hv).symm w = (ell,0) := by
  let L := (frameEquiv v hv).symm
  have hy : (L w).2 = 0 := by
    have h := det_frame_coordinate v hv w
    rw [hdet] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (normSquare_ne_zero hv)
  have he : L w = ((L w).1,0) := Prod.ext rfl hy
  have hwv : w = (L w).1 • v := by
    have h := congrArg (frameEquiv v hv) he
    simpa [L] using h
  refine ⟨(L w).1, ?_, hwv, he⟩
  intro hz
  exact hw (by simpa [hz] using hwv)

/-- The literal RII coincidence and tangent-determinant detector. -/
def tangencyTest (γ₀ γ₁ : Source → Plane) (p : Variables) : Plane × ℝ :=
  (γ₀ (p.1,p.2.1) - γ₁ (p.1,p.2.2), detPlane (ds γ₀ (p.1,p.2.1)) (ds γ₁ (p.1,p.2.2)))

theorem tangencyTest_contDiff {γ₀ γ₁ : Source → Plane}
    (h₀ : ContDiff ℝ ∞ γ₀) (h₁ : ContDiff ℝ ∞ γ₁) : ContDiff ℝ ∞ (tangencyTest γ₀ γ₁) := by
  have hL : ContDiff ℝ ∞ (fun p : Variables => (p.1,p.2.1)) := contDiff_fst.prodMk contDiff_snd.fst
  have hR : ContDiff ℝ ∞ (fun p : Variables => (p.1,p.2.2)) := contDiff_fst.prodMk contDiff_snd.snd
  have hv₀ := (ds_contDiff h₀).comp hL
  have hv₁ := (ds_contDiff h₁).comp hR
  apply ((h₀.comp hL).sub (h₁.comp hR)).prodMk
  exact (((ContinuousLinearMap.proj 0).contDiff.comp hv₀).mul
    ((ContinuousLinearMap.proj 1).contDiff.comp hv₁)).sub
      (((ContinuousLinearMap.proj 1).contDiff.comp hv₀).mul
        ((ContinuousLinearMap.proj 0).contDiff.comp hv₁))

/-- Actual differentiation of the determinant of two vector curves. -/
theorem hasDerivAt_det {f g : ℝ → Plane} {v w : Plane} {t : ℝ}
    (hf : HasDerivAt f v t) (hg : HasDerivAt g w t) :
    HasDerivAt (fun s => detPlane (f s) (g s))
      (detPlane v (g t) + detPlane (f t) w) t := by
  have hf₀ := (ContinuousLinearMap.proj 0 : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hf
  have hf₁ := (ContinuousLinearMap.proj 1 : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hf
  have hg₀ := (ContinuousLinearMap.proj 0 : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hg
  have hg₁ := (ContinuousLinearMap.proj 1 : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hg
  convert (hf₀.mul hg₁).sub (hf₁.mul hg₀) using 1
  · rfl
  · simp [detPlane]
    ring

/-- The first component of the actual detector differential is the actual branch-difference differential. -/
theorem tangencyTest_fderiv_first {γ₀ γ₁ : Source → Plane}
    (h₀ : ContDiff ℝ ∞ γ₀) (h₁ : ContDiff ℝ ∞ γ₁) (v : Variables) :
    (fderiv ℝ (tangencyTest γ₀ γ₁) (0,0) v).1 =
      fderiv ℝ γ₀ (0,0) (v.1,v.2.1) - fderiv ℝ γ₁ (0,0) (v.1,v.2.2) := by
  have h := ((tangencyTest_contDiff h₀ h₁).differentiable (by simp) (0,0)).hasFDerivAt.fst
  have hL : HasFDerivAt (fun p : Variables => γ₀ (p.1,p.2.1))
      ((fderiv ℝ γ₀ (0,0)).comp
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) (0,0) :=
    (h₀.differentiable (by simp) (0,0)).hasFDerivAt.comp (0,0)
      (hasFDerivAt_fst.prodMk (hasFDerivAt_fst.comp (0,0) hasFDerivAt_snd))
  have hR : HasFDerivAt (fun p : Variables => γ₁ (p.1,p.2.2))
      ((fderiv ℝ γ₁ (0,0)).comp
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) (0,0) :=
    (h₁.differentiable (by simp) (0,0)).hasFDerivAt.comp (0,0)
      (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.comp (0,0) hasFDerivAt_snd))
  exact congrArg (fun A : Variables →L[ℝ] Plane => A v) (h.unique (hL.sub hR))

/-- Surjectivity forces nonzero relative motion in the normal direction. -/
theorem normal_time_ne_zero {γ₀ γ₁ : Source → Plane}
    (h₀ : ContDiff ℝ ∞ γ₀) (h₁ : ContDiff ℝ ∞ γ₁)
    (hs : Surjective (fderiv ℝ (tangencyTest γ₀ γ₁) (0,0)))
    (N : Plane →L[ℝ] ℝ) (hN : Surjective N)
    (ha : N (ds γ₀ (0,0)) = 0) (hb : N (ds γ₁ (0,0)) = 0) :
    N (dt γ₁ (0,0) - dt γ₀ (0,0)) ≠ 0 := by
  intro hz
  obtain ⟨y, hy⟩ := hN 1
  obtain ⟨v, hv⟩ := hs (y,0)
  have hfirst := congrArg Prod.fst hv
  rw [tangencyTest_fderiv_first h₀ h₁] at hfirst
  have he := congrArg N hfirst
  rw [map_sub, hy] at he
  change ((N.comp (fderiv ℝ γ₀ (0,0))) (v.1,v.2.1)) -
    ((N.comp (fderiv ℝ γ₁ (0,0))) (v.1,v.2.2)) = 1 at he
  rw [PlanarNormalForms.linear_apply_pair (N.comp (fderiv ℝ γ₀ (0,0))) (v.1,v.2.1),
    PlanarNormalForms.linear_apply_pair (N.comp (fderiv ℝ γ₁ (0,0))) (v.1,v.2.2)] at he
  have ht : N (dt γ₁ (0,0)) = N (dt γ₀ (0,0)) := by
    exact sub_eq_zero.mp (by simpa only [map_sub] using hz)
  change v.1 * N (dt γ₀ (0,0)) + v.2.1 * N (ds γ₀ (0,0)) -
    (v.1 * N (dt γ₁ (0,0)) + v.2.2 * N (ds γ₁ (0,0))) = 1 at he
  simp [ha,hb,ht] at he

/-- The actual detector derivative on the tangential kernel direction records relative curvature. -/
theorem tangencyTest_fderiv_kernel {γ₀ γ₁ : Source → Plane}
    (h₀ : ContDiff ℝ ∞ γ₀) (h₁ : ContDiff ℝ ∞ γ₁) (ell : ℝ)
    (hb : ds γ₁ (0,0) = ell • ds γ₀ (0,0)) :
    fderiv ℝ (tangencyTest γ₀ γ₁) (0,0) (0,(ell,1)) =
      (0, detPlane (ds γ₀ (0,0)) (ds (ds γ₁) (0,0) - ell^2 • ds (ds γ₀) (0,0))) := by
  let c : ℝ → Variables := fun s => (0,(ell*s,s))
  have hc : HasDerivAt c (0,(ell,1)) 0 := by
    simpa [c] using (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
      (((hasDerivAt_id 0).const_mul ell).prodMk (hasDerivAt_id 0))
  have hd := ((tangencyTest_contDiff h₀ h₁).differentiable (by simp) (0,0)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hc (by simp [c]; rfl)
  have hi : HasDerivAt (fun s : ℝ => ell*s) ell 0 := by
    simpa using (hasDerivAt_id 0).const_mul ell
  have hγ₀ : HasDerivAt (fun s : ℝ => γ₀ (0,ell*s)) (ell • ds γ₀ (0,0)) 0 := by
    simpa only [Function.comp_def] using! (ds_hasDerivAt h₀ 0 0).scomp_of_eq 0 hi (by simp)
  have hv₀ : HasDerivAt (fun s : ℝ => ds γ₀ (0,ell*s)) (ell • ds (ds γ₀) (0,0)) 0 := by
    simpa only [Function.comp_def] using! (ds_hasDerivAt (ds_contDiff h₀) 0 0).scomp_of_eq 0 hi (by simp)
  have hv₁ := ds_hasDerivAt (ds_contDiff h₁) 0 0
  have htest := (hγ₀.sub (ds_hasDerivAt h₁ 0 0)).prodMk (hasDerivAt_det hv₀ hv₁)
  have he := hd.unique htest
  rw [he]
  apply Prod.ext
  · simp [hb]
  · simp [hb, detPlane]
    ring

/-- A regular RII detector has nonzero relative normal curvature. -/
theorem normal_curvature_ne_zero {γ₀ γ₁ : Source → Plane}
    (h₀ : ContDiff ℝ ∞ γ₀) (h₁ : ContDiff ℝ ∞ γ₁)
    (hs : Surjective (fderiv ℝ (tangencyTest γ₀ γ₁) (0,0)))
    (ell : ℝ) (hb : ds γ₁ (0,0) = ell • ds γ₀ (0,0)) :
    detPlane (ds γ₀ (0,0)) (ds (ds γ₁) (0,0) - ell^2 • ds (ds γ₀) (0,0)) ≠ 0 := by
  intro hz
  have hinj : Injective (fderiv ℝ (tangencyTest γ₀ γ₁) (0,0)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Variables, Plane, Module.finrank_prod])
      (f := (fderiv ℝ (tangencyTest γ₀ γ₁) (0,0)).toLinearMap)).mpr hs
  have he : fderiv ℝ (tangencyTest γ₀ γ₁) (0,0) (0,(ell,1)) =
      fderiv ℝ (tangencyTest γ₀ γ₁) (0,0) 0 := by
    rw [tangencyTest_fderiv_kernel h₀ h₁ ell hb, hz, map_zero]
    rfl
  have hh := congrArg (fun p : Variables => p.2.2) (hinj he)
  norm_num at hh

/-- The derivative of a time-preserving source graph coordinate is invertible. -/
theorem sourceLevel_derivative_bijective (D : Source →L[ℝ] ℝ) (hs : D (0,1) ≠ 0) :
    Bijective ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod D) := by
  constructor
  · intro p q hpq
    change (p.1,D p) = (q.1,D q) at hpq
    have ht := (Prod.mk.inj hpq).1
    have he := (Prod.mk.inj hpq).2
    apply Prod.ext ht
    rw [PlanarNormalForms.linear_apply_pair D p, PlanarNormalForms.linear_apply_pair D q, ht] at he
    exact (mul_left_inj' hs).mp (by linarith : p.2 * D (0,1) = q.2 * D (0,1))
  · rintro ⟨t,z⟩
    refine ⟨(t, (z - t * D (1,0)) / D (0,1)), ?_⟩
    change (t,D (t,(z - t * D (1,0)) / D (0,1))) = (t,z)
    apply Prod.ext
    · rfl
    · change D (t,(z - t * D (1,0)) / D (0,1)) = z
      rw [PlanarNormalForms.linear_apply_pair]
      dsimp
      field_simp [hs]
      ring

/-- Actual IFT coordinates use the branch's first planar coordinate as source. -/
theorem exists_sourceLevel_chart {x : Source → ℝ} (hx : ContDiff ℝ ∞ x)
    (hs : fderiv ℝ x (0,0) (0,1) ≠ 0) :
    ∃ e : OpenPartialHomeomorph Source Source,
      (∀ p, e p = (p.1,x p)) ∧ (0,0) ∈ e.source ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  let D := fderiv ℝ x (0,0)
  let A := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod D
  let L : Source ≃L[ℝ] Source :=
    (LinearEquiv.ofBijective A.toLinearMap (sourceLevel_derivative_bijective D hs)).toContinuousLinearEquiv
  have hD : HasFDerivAt (fun p : Source => (p.1,x p)) (L : Source →L[ℝ] Source) (0,0) :=
    hasFDerivAt_fst.prodMk (hx.differentiable (by simp) (0,0)).hasFDerivAt
  exact exists_smooth_inverse_chart (contDiff_fst.prodMk hx) L hD

/-- A scalar smooth germ in the actual two-dimensional source/time plane has a global representative. -/
theorem exists_global_source_germ {f : Source → ℝ} {U : Set Source}
    (hU : IsOpen U) (h0 : (0 : Source) ∈ U) (hf : ContDiffOn ℝ ∞ f U) :
    ∃ g : Source → ℝ, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 (0 : Source)] f := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  let b : ContDiffBump (0 : Source) :=
    { rIn := r / 4, rOut := r / 2, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  have hbsub : tsupport b ⊆ U := by
    rw [b.tsupport_eq]
    intro p hp
    apply hball
    apply Metric.mem_ball.mpr
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hp) (by change r / 2 < r; linarith)
  refine ⟨fun p => b p * f p, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro p
    by_cases hp : p ∈ U
    · exact b.contDiffAt.mul ((hf p hp).contDiffAt (hU.mem_nhds hp))
    · have hn : p ∉ tsupport b := fun h => hp (hbsub h)
      have he := notMem_tsupport_iff_eventuallyEq.mp hn
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [he] with q hq
      simp [hq]
  · filter_upwards [b.eventuallyEq_one] with p hp
    simp only [hp, Pi.one_apply, one_mul]

/-- Actual graph coordinates produced as output of the IFT construction.
The graph and its smoothness are not input assumptions of the existence theorem. -/
structure BranchGraphCoordinates (x y : Source → ℝ) where
  chart : OpenPartialHomeomorph Source Source
  graph : Source → ℝ
  chart_formula : ∀ p, chart p = (p.1,x p)
  origin_source : (0,0) ∈ chart.source
  origin_target : (0,0) ∈ chart.target
  chart_zero : chart (0,0) = (0,0)
  chart_smooth : ContDiffOn ℝ ∞ chart chart.source
  inverse_smooth : ContDiffOn ℝ ∞ chart.symm chart.target
  graph_smooth : ContDiff ℝ ∞ graph
  graph_zero : graph (0,0) = y (0,0)
  graph_identity : ∀ᶠ p in 𝓝 ((0,0) : Source), graph (p.1,x p) = y p
  inverse_time : ∀ p ∈ chart.target, (chart.symm p).1 = p.1
  inverse_graph : ∀ᶠ p in 𝓝 ((0,0) : Source), p ∈ chart.target ∧
    x (p.1,(chart.symm p).2) = p.2 ∧ y (p.1,(chart.symm p).2) = graph p

/-- A regular first coordinate turns the actual branch into a graph by constructed local source coordinates. -/
theorem exists_branchGraphCoordinates {x y : Source → ℝ}
    (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) (hx0 : x (0,0) = 0)
    (hxs : fderiv ℝ x (0,0) (0,1) ≠ 0) : Nonempty (BranchGraphCoordinates x y) := by
  obtain ⟨e, he, he0, hes, het⟩ := exists_sourceLevel_chart hx hxs
  have hev : e (0,0) = (0,0) := by rw [he,hx0]
  have het0 : (0,0) ∈ e.target := hev ▸ e.map_source he0
  have hei : e.symm (0,0) = (0,0) := by
    calc e.symm (0,0) = e.symm (e (0,0)) := congrArg e.symm hev.symm
         _ = (0,0) := e.left_inv he0
  let f : Source → ℝ := y ∘ e.symm
  have hf : ContDiffOn ℝ ∞ f e.target := hy.comp_contDiffOn het
  obtain ⟨g,hg,hgf⟩ := exists_global_source_germ e.open_target het0 hf
  have hg0 : g (0,0) = y (0,0) := by
    have h := hgf.self_of_nhds
    change g (0,0) = y (e.symm (0,0)) at h
    exact h.trans (congrArg y hei)
  have hinv (p : Source) (hp : p ∈ e.target) : (e.symm p).1 = p.1 := by
    have h := congrArg Prod.fst (e.right_inv hp)
    simpa only [he] using h
  have hforward : ∀ᶠ p in 𝓝 ((0,0) : Source), g (p.1,x p) = y p := by
    have hc : ContinuousAt e (0,0) := (e.continuousOn (0,0) he0).continuousAt (e.open_source.mem_nhds he0)
    change Tendsto e (𝓝 ((0,0) : Source)) (𝓝 (e (0,0))) at hc
    rw [hev] at hc
    have hct : Tendsto e (𝓝 ((0,0) : Source)) (𝓝 ((0,0) : Source)) := hc
    have hfg : ∀ᶠ p in 𝓝 ((0,0) : Source), g (e p) = f (e p) := hct.eventually hgf
    filter_upwards [e.open_source.mem_nhds he0, hfg] with p hp hgp
    rw [he] at hgp
    calc g (p.1,x p) = f (e p) := by simpa only [he] using hgp
         _ = y p := by dsimp [f]; rw [e.left_inv hp]
  refine ⟨⟨e,g,he,he0,het0,hev,hes,het,hg,hg0,hforward,hinv,?_⟩⟩
  filter_upwards [e.open_target.mem_nhds het0,hgf] with p hp hgp
  have hfirst := hinv p hp
  have hpcoord : e.symm p = (p.1,(e.symm p).2) := Prod.ext hfirst rfl
  have hxinv : x (e.symm p) = p.2 := by
    have h := congrArg Prod.snd (e.right_inv hp)
    simpa only [he] using h
  refine ⟨hp,?_,?_⟩
  · exact (congrArg x hpcoord.symm).trans hxinv
  · exact (congrArg y hpcoord.symm).trans hgp.symm

/-- Differentiate the actual local graph identity, retaining both independent directions. -/
theorem graph_fderiv_identity {x y g : Source → ℝ}
    (hx : ContDiff ℝ ∞ x) (_hy : ContDiff ℝ ∞ y) (hg : ContDiff ℝ ∞ g)
    (hx0 : x (0,0) = 0)
    (heq : ∀ᶠ p in 𝓝 ((0,0) : Source), g (p.1,x p) = y p) (v : Source) :
    fderiv ℝ g (0,0) (v.1, fderiv ℝ x (0,0) v) = fderiv ℝ y (0,0) v := by
  have hd := (hg.differentiable (by simp) ((0 : ℝ),x (0,0))).hasFDerivAt.comp (0,0)
    (hasFDerivAt_fst.prodMk (hx.differentiable (by simp) (0,0)).hasFDerivAt)
  have hfun : (fun p => g (p.1,x p)) =ᶠ[𝓝 ((0,0) : Source)] y := heq
  have he := congrArg (fun A : Source →L[ℝ] ℝ => A v) (hd.fderiv.symm.trans hfun.fderiv_eq)
  change fderiv ℝ g (0,x (0,0)) (v.1,fderiv ℝ x (0,0) v) = fderiv ℝ y (0,0) v at he
  simpa only [hx0] using he

/-- A horizontal actual source tangent gives zero graph slope and preserves normal time speed. -/
theorem graph_first_jets {x y g : Source → ℝ}
    (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) (hg : ContDiff ℝ ∞ g)
    (hx0 : x (0,0) = 0) (hxs : fderiv ℝ x (0,0) (0,1) ≠ 0)
    (hys : fderiv ℝ y (0,0) (0,1) = 0)
    (heq : ∀ᶠ p in 𝓝 ((0,0) : Source), g (p.1,x p) = y p) :
    fderiv ℝ g (0,0) (0,1) = 0 ∧
      fderiv ℝ g (0,0) (1,0) = fderiv ℝ y (0,0) (1,0) := by
  have hs := graph_fderiv_identity hx hy hg hx0 heq (0,1)
  rw [PlanarNormalForms.linear_apply_pair, hys] at hs
  simp only [zero_mul, zero_add] at hs
  have hgs : fderiv ℝ g (0,0) (0,1) = 0 := (mul_eq_zero.mp hs).resolve_left hxs
  refine ⟨hgs,?_⟩
  have ht := graph_fderiv_identity hx hy hg hx0 heq (1,0)
  rw [PlanarNormalForms.linear_apply_pair,hgs] at ht
  simpa using ht

/-- Actual second differentiation of a local graph identity at a horizontal tangent. -/
theorem graph_second_deriv {g : Source → ℝ} {r f : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hr : ContDiff ℝ ∞ r) (hf : ContDiff ℝ ∞ f)
    (hr0 : r 0 = 0) (hgs : fderiv ℝ g (0,0) (0,1) = 0)
    (heq : ∀ᶠ s in 𝓝 (0 : ℝ), g (0,r s) = f s) :
    deriv (deriv f) 0 = (deriv r 0)^2 *
      fderiv ℝ (fderiv ℝ g) (0,0) (0,1) (0,1) := by
  let C : ℝ → Source := fun s => (0,r s)
  let V : ℝ → Source := fun s => (0,deriv r s)
  have hC0 : C 0 = (0,0) := by simp [C,hr0]
  have hV0 : V 0 = (deriv r 0) • ((0 : ℝ),1) := by ext <;> simp [V]
  have hDC : HasDerivAt C ((deriv r 0) • ((0 : ℝ),1)) 0 := by
    simpa [C] using (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
      (hr.differentiable (by simp) 0).hasDerivAt
  have hdr : ContDiff ℝ ∞ (deriv r) := (contDiff_infty_iff_deriv.mp hr).2
  have hDV : HasDerivAt V ((deriv (deriv r) 0) • ((0 : ℝ),1)) 0 := by
    simpa [V] using (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
      (hdr.differentiable (by simp) 0).hasDerivAt
  have hDD : HasDerivAt (fun s => fderiv ℝ g (C s))
      (fderiv ℝ (fderiv ℝ g) (0,0) ((deriv r 0) • ((0 : ℝ),1))) 0 := by
    have h := ((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (C 0)).hasFDerivAt.comp_hasDerivAt 0 hDC
    simpa only [hC0,Function.comp_def] using! h
  have hprod := hDD.clm_apply hDV
  have hactual : (fun s => fderiv ℝ g (C s) (V s)) = deriv (fun s => g (C s)) := by
    funext s
    exact ((hg.differentiable (by simp) (C s)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s (0 : ℝ)).prodMk (hr.differentiable (by simp) s).hasDerivAt)).deriv.symm
  have hge : (fun s => fderiv ℝ g (C s) (V s)) =ᶠ[𝓝 (0 : ℝ)] deriv f := by
    rw [hactual]
    have hfun : (fun s => g (C s)) =ᶠ[𝓝 (0 : ℝ)] f := heq
    exact hfun.deriv
  have hdf : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have hfD := (hdf.differentiable (by simp) 0).hasDerivAt.congr_of_eventuallyEq hge
  have h := (hprod.unique hfD).symm
  rw [hC0,hV0] at h
  have hb : fderiv ℝ (fderiv ℝ g) (0,0) ((deriv r 0) • ((0 : ℝ),1))
      ((deriv r 0) • ((0 : ℝ),1)) =
      (deriv r 0)^2 * fderiv ℝ (fderiv ℝ g) (0,0) (0,1) (0,1) := by
    let H := fderiv ℝ (fderiv ℝ g) (0,0)
    let a := deriv r 0
    let e : Source := (0,1)
    change H (a • e) (a • e) = a^2 * H e e
    calc
      H (a • e) (a • e) = a • H e (a • e) := by
        simpa only [smul_apply] using!
          congrArg (fun M : Source →L[ℝ] ℝ => M (a • e)) (H.map_smul a e)
      _ = a • (a • H e e) := congrArg (fun z : ℝ => a • z) ((H e).map_smul a e)
      _ = a^2 * H e e := by simp only [smul_eq_mul,pow_two]; ring
  have hl : fderiv ℝ g (0,0) ((deriv (deriv r) 0) • ((0 : ℝ),1)) = 0 := by
    rw [map_smul,hgs,smul_zero]
  rw [hb,hl,add_zero] at h
  exact h

/-- A local graph's source Hessian is the actual second derivative of its source slice. -/
theorem second_slice_eq_hessian {f : Source → ℝ} (hf : ContDiff ℝ ∞ f) :
    deriv (deriv (fun s => f (0,s))) 0 =
      fderiv ℝ (fderiv ℝ f) (0,0) (0,1) (0,1) := by
  have hD := ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (0,0)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ)))
  have h := hD.clm_apply (hasDerivAt_const (0 : ℝ) ((0 : ℝ),1))
  have he : (fun s => fderiv ℝ f (0,s) (0,1)) = deriv (fun s => f (0,s)) := by
    funext s
    exact ((hf.differentiable (by simp) (0,s)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s (0 : ℝ)).prodMk (hasDerivAt_id s))).deriv.symm
  change HasDerivAt (fun s => fderiv ℝ f (0,s) (0,1))
    (fderiv ℝ (fderiv ℝ f) (0,0) (0,1) (0,1) + fderiv ℝ f (0,0) 0) 0 at h
  rw [he] at h
  simpa using h.deriv

/-- A fixed linear observation of a centered actual branch. -/
def observe (L : Plane →L[ℝ] ℝ) (q : Plane) (γ : Source → Plane) (p : Source) : ℝ :=
  L (γ p - q)

theorem observe_contDiff {γ : Source → Plane} (hγ : ContDiff ℝ ∞ γ)
    (L : Plane →L[ℝ] ℝ) (q : Plane) : ContDiff ℝ ∞ (observe L q γ) :=
  L.contDiff.comp (hγ.sub contDiff_const)

theorem observe_fderiv {γ : Source → Plane} (hγ : ContDiff ℝ ∞ γ)
    (L : Plane →L[ℝ] ℝ) (q : Plane) (p v : Source) :
    fderiv ℝ (observe L q γ) p v = L (fderiv ℝ γ p v) := by
  have h := L.hasFDerivAt.comp p ((hγ.differentiable (by simp) p).hasFDerivAt.sub_const q)
  exact congrArg (fun A : Source →L[ℝ] ℝ => A v) h.fderiv

theorem observe_source_deriv {γ : Source → Plane} (hγ : ContDiff ℝ ∞ γ)
    (L : Plane →L[ℝ] ℝ) (q : Plane) (t s : ℝ) :
    deriv (fun u => observe L q γ (t,u)) s = L (ds γ (t,s)) :=
  (L.hasFDerivAt.comp_hasDerivAt s ((ds_hasDerivAt hγ t s).sub_const q)).deriv

theorem observe_source_second {γ : Source → Plane} (hγ : ContDiff ℝ ∞ γ)
    (L : Plane →L[ℝ] ℝ) (q : Plane) :
    deriv (deriv (fun u => observe L q γ (0,u))) 0 = L (ds (ds γ) (0,0)) := by
  have he : deriv (fun u => observe L q γ (0,u)) = fun u => L (ds γ (0,u)) :=
    funext (observe_source_deriv hγ L q 0)
  rw [he]
  exact (L.hasFDerivAt.comp_hasDerivAt 0 (ds_hasDerivAt (ds_contDiff hγ) 0 0)).deriv

/-- Source Hessians respect subtraction of actual smooth graph heights. -/
theorem source_hessian_sub {f g : Source → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    fderiv ℝ (fderiv ℝ (fun p => f p - g p)) (0,0) (0,1) (0,1) =
      fderiv ℝ (fderiv ℝ f) (0,0) (0,1) (0,1) -
        fderiv ℝ (fderiv ℝ g) (0,0) (0,1) (0,1) := by
  have he : fderiv ℝ (fun p => f p - g p) = fun p => fderiv ℝ f p - fderiv ℝ g p :=
    funext (fun p => fderiv_sub (hf.differentiable (by simp) p) (hg.differentiable (by simp) p))
  have hd := ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (0,0)).hasFDerivAt.sub
    ((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (0,0)).hasFDerivAt
  have hdEq : fderiv ℝ (fun p => fderiv ℝ f p - fderiv ℝ g p) (0,0) =
      fderiv ℝ (fderiv ℝ f) (0,0) - fderiv ℝ (fderiv ℝ g) (0,0) := by
    simpa only [Pi.sub_apply] using! hd.fderiv
  rw [he,hdEq]
  rfl

def firstObservation (L : Plane ≃L[ℝ] Source) : Plane →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp L.toContinuousLinearMap

def secondObservation (L : Plane ≃L[ℝ] Source) : Plane →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp L.toContinuousLinearMap

/-- Reduced scalar fold data constructed from actual two-branch geometry. -/
structure ReducedBranches (γ₀ γ₁ : Source → Plane) where
  frame : Plane ≃L[ℝ] Source
  center : Plane
  center_left : γ₀ (0,0) = center
  center_right : γ₁ (0,0) = center
  left : BranchGraphCoordinates (observe (firstObservation frame) center γ₀)
    (observe (secondObservation frame) center γ₀)
  right : BranchGraphCoordinates (observe (firstObservation frame) center γ₁)
    (observe (secondObservation frame) center γ₁)
  height_zero : right.graph (0,0) - left.graph (0,0) = 0
  height_time : fderiv ℝ (fun p => right.graph p - left.graph p) (0,0) (1,0) ≠ 0
  height_source : fderiv ℝ (fun p => right.graph p - left.graph p) (0,0) (0,1) = 0
  height_second : fderiv ℝ (fderiv ℝ (fun p => right.graph p - left.graph p))
    (0,0) (0,1) (0,1) ≠ 0

/-- Construct actual graph reduction and all fold jets from only the actual generic tangency detector. -/
theorem exists_reducedBranches {γ₀ γ₁ : Source → Plane}
    (h₀ : ContDiff ℝ ∞ γ₀) (h₁ : ContDiff ℝ ∞ γ₁)
    (hevent : γ₀ (0,0) = γ₁ (0,0))
    (ha : ds γ₀ (0,0) ≠ 0) (hb : ds γ₁ (0,0) ≠ 0)
    (hparallel : detPlane (ds γ₀ (0,0)) (ds γ₁ (0,0)) = 0)
    (hregular : Surjective (fderiv ℝ (tangencyTest γ₀ γ₁) (0,0))) :
    Nonempty (ReducedBranches γ₀ γ₁) := by
  let L := (frameEquiv (ds γ₀ (0,0)) ha).symm
  let q := γ₀ (0,0)
  let A := firstObservation L
  let N := secondObservation L
  obtain ⟨ell,hell,hbell,hbframe⟩ := parallel_in_frame ha hb hparallel
  have hA₀ : A (ds γ₀ (0,0)) = 1 := by
    change ((frameEquiv (ds γ₀ (0,0)) ha).symm (ds γ₀ (0,0))).1 = 1
    rw [frameEquiv_horizontal]
  have hN₀ : N (ds γ₀ (0,0)) = 0 := by
    change ((frameEquiv (ds γ₀ (0,0)) ha).symm (ds γ₀ (0,0))).2 = 0
    rw [frameEquiv_horizontal]
  have hA₁ : A (ds γ₁ (0,0)) = ell := congrArg Prod.fst hbframe
  have hN₁ : N (ds γ₁ (0,0)) = 0 := congrArg Prod.snd hbframe
  have hNs : Surjective N := by
    intro y
    refine ⟨frameEquiv (ds γ₀ (0,0)) ha (0,y), ?_⟩
    change ((frameEquiv (ds γ₀ (0,0)) ha).symm (frameEquiv (ds γ₀ (0,0)) ha (0,y))).2 = y
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have hNt := normal_time_ne_zero h₀ h₁ hregular N hNs hN₀ hN₁
  have hNc : N (ds (ds γ₁) (0,0) - ell^2 • ds (ds γ₀) (0,0)) ≠ 0 := by
    intro hz
    apply normal_curvature_ne_zero h₀ h₁ hregular ell hbell
    have h := det_frame_coordinate (ds γ₀ (0,0)) ha
      (ds (ds γ₁) (0,0) - ell^2 • ds (ds γ₀) (0,0))
    change _ = _ * N (ds (ds γ₁) (0,0) - ell^2 • ds (ds γ₀) (0,0)) at h
    simpa only [hz,mul_zero] using h
  let x₀ := observe A q γ₀
  let y₀ := observe N q γ₀
  let x₁ := observe A q γ₁
  let y₁ := observe N q γ₁
  have hx₀ := observe_contDiff h₀ A q
  have hy₀ := observe_contDiff h₀ N q
  have hx₁ := observe_contDiff h₁ A q
  have hy₁ := observe_contDiff h₁ N q
  have hx₀0 : x₀ (0,0) = 0 := by simp [x₀,observe,q]
  have hy₀0 : y₀ (0,0) = 0 := by simp [y₀,observe,q]
  have hx₁0 : x₁ (0,0) = 0 := by simp [x₁,observe,q,← hevent]
  have hy₁0 : y₁ (0,0) = 0 := by simp [y₁,observe,q,← hevent]
  have hx₀s : fderiv ℝ x₀ (0,0) (0,1) = 1 :=
    (observe_fderiv h₀ A q (0,0) (0,1)).trans hA₀
  have hy₀s : fderiv ℝ y₀ (0,0) (0,1) = 0 :=
    (observe_fderiv h₀ N q (0,0) (0,1)).trans hN₀
  have hx₁s : fderiv ℝ x₁ (0,0) (0,1) = ell :=
    (observe_fderiv h₁ A q (0,0) (0,1)).trans hA₁
  have hy₁s : fderiv ℝ y₁ (0,0) (0,1) = 0 :=
    (observe_fderiv h₁ N q (0,0) (0,1)).trans hN₁
  obtain ⟨G₀⟩ := exists_branchGraphCoordinates hx₀ hy₀ hx₀0 (by rw [hx₀s]; norm_num)
  obtain ⟨G₁⟩ := exists_branchGraphCoordinates hx₁ hy₁ hx₁0 (by rw [hx₁s]; exact hell)
  have hj₀ := graph_first_jets hx₀ hy₀ G₀.graph_smooth hx₀0
    (by rw [hx₀s]; norm_num) hy₀s G₀.graph_identity
  have hj₁ := graph_first_jets hx₁ hy₁ G₁.graph_smooth hx₁0
    (by rw [hx₁s]; exact hell) hy₁s G₁.graph_identity
  have he₀ : ∀ᶠ s in 𝓝 (0 : ℝ), G₀.graph (0,x₀ (0,s)) = y₀ (0,s) :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually G₀.graph_identity
  have he₁ : ∀ᶠ s in 𝓝 (0 : ℝ), G₁.graph (0,x₁ (0,s)) = y₁ (0,s) :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually G₁.graph_identity
  have hsecond₀ := graph_second_deriv G₀.graph_smooth
    (hx₀.comp (contDiff_const.prodMk contDiff_id)) (hy₀.comp (contDiff_const.prodMk contDiff_id))
    hx₀0 hj₀.1 he₀
  have hsecond₁ := graph_second_deriv G₁.graph_smooth
    (hx₁.comp (contDiff_const.prodMk contDiff_id)) (hy₁.comp (contDiff_const.prodMk contDiff_id))
    hx₁0 hj₁.1 he₁
  change deriv (deriv (fun s => observe N q γ₀ (0,s))) 0 =
    (deriv (fun s => observe A q γ₀ (0,s)) 0)^2 * _ at hsecond₀
  change deriv (deriv (fun s => observe N q γ₁ (0,s))) 0 =
    (deriv (fun s => observe A q γ₁ (0,s)) 0)^2 * _ at hsecond₁
  rw [observe_source_second h₀, observe_source_deriv h₀, hA₀, one_pow, one_mul] at hsecond₀
  rw [observe_source_second h₁, observe_source_deriv h₁, hA₁] at hsecond₁
  have hkD : fderiv ℝ (fun p => G₁.graph p - G₀.graph p) (0,0) =
      fderiv ℝ G₁.graph (0,0) - fderiv ℝ G₀.graph (0,0) :=
    fderiv_sub (G₁.graph_smooth.differentiable (by simp) (0,0))
      (G₀.graph_smooth.differentiable (by simp) (0,0))
  refine ⟨⟨L,q,rfl,hevent.symm,G₀,G₁,?_,?_,?_,?_⟩⟩
  · rw [G₁.graph_zero,G₀.graph_zero]
    change y₁ (0,0) - y₀ (0,0) = 0
    rw [hy₁0,hy₀0,sub_self]
  · rw [hkD]
    change fderiv ℝ G₁.graph (0,0) (1,0) - fderiv ℝ G₀.graph (0,0) (1,0) ≠ 0
    rw [hj₁.2,hj₀.2,observe_fderiv h₁,observe_fderiv h₀]
    exact (by simpa only [map_sub,dt] using! hNt)
  · rw [hkD]
    change fderiv ℝ G₁.graph (0,0) (0,1) - fderiv ℝ G₀.graph (0,0) (0,1) = 0
    rw [hj₁.1,hj₀.1,sub_self]
  · intro hz
    rw [source_hessian_sub G₁.graph_smooth G₀.graph_smooth] at hz
    have heH := sub_eq_zero.mp hz
    apply hNc
    rw [map_sub,map_smul]
    change N (ds (ds γ₁) (0,0)) - ell^2 * N (ds (ds γ₀) (0,0)) = 0
    rw [hsecond₁,hsecond₀,heH]
    ring

/-- An actual one-dimensional source chart obtained by taking a time fibre of the constructed IFT chart. -/
def BranchGraphCoordinates.sourceSlice {x y : Source → ℝ} (G : BranchGraphCoordinates x y)
    (hx : ContDiff ℝ ∞ x) (t : ℝ) : OpenPartialHomeomorph ℝ ℝ where
  toFun s := x (t,s)
  invFun u := (G.chart.symm (t,u)).2
  source := {s | (t,s) ∈ G.chart.source}
  target := {u | (t,u) ∈ G.chart.target}
  map_source' := by
    intro s hs
    have h := G.chart.map_source hs
    change (t,x (t,s)) ∈ G.chart.target
    simpa only [G.chart_formula] using h
  map_target' := by
    intro u hu
    have hp : G.chart.symm (t,u) = (t,(G.chart.symm (t,u)).2) :=
      Prod.ext (G.inverse_time (t,u) hu) rfl
    exact hp ▸ G.chart.map_target hu
  left_inv' := by
    intro s hs
    have h := congrArg Prod.snd (G.chart.left_inv hs)
    simpa only [G.chart_formula] using h
  right_inv' := by
    intro u hu
    have h : x (G.chart.symm (t,u)) = u := by
      simpa only [G.chart_formula] using congrArg Prod.snd (G.chart.right_inv hu)
    have hp : G.chart.symm (t,u) = (t,(G.chart.symm (t,u)).2) :=
      Prod.ext (G.inverse_time (t,u) hu) rfl
    exact (congrArg x hp.symm).trans h
  open_source := G.chart.open_source.preimage (continuous_const.prodMk continuous_id)
  open_target := G.chart.open_target.preimage (continuous_const.prodMk continuous_id)
  continuousOn_toFun := (hx.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  continuousOn_invFun := G.inverse_smooth.continuousOn.snd.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun _ hu => hu)

theorem BranchGraphCoordinates.sourceSlice_smooth {x y : Source → ℝ}
    (G : BranchGraphCoordinates x y) (hx : ContDiff ℝ ∞ x) (t : ℝ) :
    ContDiffOn ℝ ∞ (G.sourceSlice hx t) (G.sourceSlice hx t).source ∧
      ContDiffOn ℝ ∞ (G.sourceSlice hx t).symm (G.sourceSlice hx t).target := by
  constructor
  · exact (hx.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
  · exact G.inverse_smooth.snd.comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hu => hu)

/-- Centered linear plane coordinates are an actual global smooth diffeomorphism. -/
def affinePlane (L : Plane ≃L[ℝ] Source) (q : Plane) : Plane ≃ₘ[ℝ] Source where
  toFun z := L (z-q)
  invFun w := q + L.symm w
  left_inv z := by
    change q + L.symm (L (z-q)) = z
    rw [L.symm_apply_apply]
    abel
  right_inv w := by
    change L (q + L.symm w - q) = w
    rw [show q + L.symm w - q = L.symm w by abel]
    exact L.apply_symm_apply w
  contMDiff_toFun := (L.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff
  contMDiff_invFun := (contDiff_const.add L.symm.contDiff).contMDiff

/-- The first actual branch is flattened by a genuine time-dependent plane shear. -/
def flattenBranchPlane {γ₀ γ₁ : Source → Plane} (R : ReducedBranches γ₀ γ₁) (t : ℝ) :
    Plane ≃ₘ[ℝ] Source :=
  (affinePlane R.frame R.center).trans
    (PlanarNormalForms.graphFlatten (fun x => R.left.graph (t,x))
      (R.left.graph_smooth.comp (contDiff_const.prodMk contDiff_id)))

@[simp] theorem flattenBranchPlane_apply {γ₀ γ₁ : Source → Plane}
    (R : ReducedBranches γ₀ γ₁) (t : ℝ) (z : Plane) :
    flattenBranchPlane R t z =
      ((R.frame (z-R.center)).1,
        (R.frame (z-R.center)).2 - R.left.graph (t,(R.frame (z-R.center)).1)) := rfl

theorem flattenBranchPlane_joint_contDiff {γ₀ γ₁ : Source → Plane}
    (R : ReducedBranches γ₀ γ₁) :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => flattenBranchPlane R p.1 p.2) := by
  have hF : ContDiff ℝ ∞ (fun p : ℝ × Plane => R.frame (p.2-R.center)) :=
    R.frame.contDiff.comp (contDiff_snd.sub contDiff_const)
  exact hF.fst.prodMk (hF.snd.sub
    (R.left.graph_smooth.comp (contDiff_fst.prodMk hF.fst)))

/-- Actual local two-branch RII normal coordinates. These are analytic chart data;
no compact support, common collar, diagram generator, or global equivalence is included. -/
structure BranchNormalForm (γ₀ γ₁ : Source → Plane) where
  scale : ℝ
  scale_ne_zero : scale ≠ 0
  commonSource : OpenPartialHomeomorph ℝ ℝ
  common_origin : 0 ∈ commonSource.source
  common_zero : commonSource 0 = 0
  common_smooth : ContDiffOn ℝ ∞ commonSource commonSource.source
  common_inverse_smooth : ContDiffOn ℝ ∞ commonSource.symm commonSource.target
  source₀ : ℝ → OpenPartialHomeomorph ℝ ℝ
  source₁ : ℝ → OpenPartialHomeomorph ℝ ℝ
  source₀_origin : 0 ∈ (source₀ 0).source
  source₁_origin : 0 ∈ (source₁ 0).source
  source₀_zero : source₀ 0 0 = 0
  source₁_zero : source₁ 0 0 = 0
  source₀_smooth : ∀ t, ContDiffOn ℝ ∞ (source₀ t) (source₀ t).source ∧
    ContDiffOn ℝ ∞ (source₀ t).symm (source₀ t).target
  source₁_smooth : ∀ t, ContDiffOn ℝ ∞ (source₁ t) (source₁ t).source ∧
    ContDiffOn ℝ ∞ (source₁ t).symm (source₁ t).target
  source₀_joint : ContDiff ℝ ∞ (fun p : Source => source₀ p.1 p.2)
  source₁_joint : ContDiff ℝ ∞ (fun p : Source => source₁ p.1 p.2)
  source₀_inverse_joint : ContDiffAt ℝ ∞ (fun p : Source => (source₀ p.1).symm p.2) (0,0)
  source₁_inverse_joint : ContDiffAt ℝ ∞ (fun p : Source => (source₁ p.1).symm p.2) (0,0)
  plane : ℝ → OpenPartialHomeomorph Plane Source
  plane_smooth : ∀ t, ContDiffOn ℝ ∞ (plane t) (plane t).source ∧
    ContDiffOn ℝ ∞ (plane t).symm (plane t).target
  plane_joint : ∀ t z, z ∈ (plane t).source →
    ContDiffAt ℝ ∞ (fun p : ℝ × Plane => plane p.1 p.2) (t,z)
  normal_form : ∀ᶠ p in 𝓝 ((0,0) : Source),
    p.2 ∈ commonSource.source ∧ p.2 ∈ (source₀ p.1).target ∧ p.2 ∈ (source₁ p.1).target ∧
    γ₀ (p.1,(source₀ p.1).symm p.2) ∈ (plane p.1).source ∧
    γ₁ (p.1,(source₁ p.1).symm p.2) ∈ (plane p.1).source ∧
    plane p.1 (γ₀ (p.1,(source₀ p.1).symm p.2)) = (commonSource p.2,0) ∧
    plane p.1 (γ₁ (p.1,(source₁ p.1).symm p.2)) =
      (commonSource p.2,(commonSource p.2)^2-p.1/scale)

/-- Package the previously constructed actual branch graph reduction into actual plane and source charts. -/
theorem ReducedBranches.exists_normalForm_with_plane_guard {γ₀ γ₁ : Source → Plane}
    (R : ReducedBranches γ₀ γ₁) (h₀ : ContDiff ℝ ∞ γ₀) (h₁ : ContDiff ℝ ∞ γ₁) :
    ∃ N : BranchNormalForm γ₀ γ₁,
      ∀ᶠ q in 𝓝 ((0,γ₀ (0,0)) : ℝ × Plane), q.2 ∈ (N.plane q.1).source := by
  let k : Source → ℝ := fun p => R.right.graph p - R.left.graph p
  have hk : ContDiff ℝ ∞ k := R.right.graph_smooth.sub R.left.graph_smooth
  obtain ⟨c,e,P,hc,he0,hev,hes,hei,hPs,hPjoint,hPguard,hnormal⟩ :=
    PlanarNormalForms.exists_tangency_normal_form_with_plane_guard hk R.height_zero R.height_time R.height_source R.height_second
  let Q : ℝ → Plane ≃ₘ[ℝ] Source := flattenBranchPlane R
  let W : ℝ → OpenPartialHomeomorph Plane Source := fun t =>
    (Q t).toHomeomorph.toOpenPartialHomeomorph.trans (P t)
  have hWs : ∀ t, ContDiffOn ℝ ∞ (W t) (W t).source ∧
      ContDiffOn ℝ ∞ (W t).symm (W t).target := by
    intro t
    constructor
    · exact (hPs t).1.comp (Q t).contMDiff.contDiff.contDiffOn (fun _ hp => hp.2)
    · exact (Q t).symm.contMDiff.contDiff.comp_contDiffOn
        ((hPs t).2.mono (fun _ hp => hp.1))
  have hWjoint : ∀ t z, z ∈ (W t).source →
      ContDiffAt ℝ ∞ (fun p : ℝ × Plane => W p.1 p.2) (t,z) := by
    intro t z hz
    exact (hPjoint t (Q t z) hz.2).comp (t,z)
      (contDiffAt_fst.prodMk (flattenBranchPlane_joint_contDiff R).contDiffAt)
  have hgraphZero : R.left.graph (0,0) = 0 := by
    rw [R.left.graph_zero]
    simp [observe,R.center_left]
  have hQcenter : Q 0 (γ₀ (0,0)) = (0,0) := by
    rw [R.center_left]
    change ((R.frame (R.center-R.center)).1,
      (R.frame (R.center-R.center)).2-R.left.graph (0,(R.frame (R.center-R.center)).1)) = (0,0)
    simp [hgraphZero]
  have hWguard : ∀ᶠ q in 𝓝 ((0,γ₀ (0,0)) : ℝ × Plane),
      q.2 ∈ (W q.1).source := by
    have htend : Tendsto (fun q : ℝ × Plane => (q.1,Q q.1 q.2))
        (𝓝 ((0,γ₀ (0,0)) : ℝ × Plane)) (𝓝 ((0,0) : ℝ × Source)) := by
      have hc : Continuous (fun q : ℝ × Plane => (q.1,Q q.1 q.2)) :=
        (contDiff_fst.prodMk (flattenBranchPlane_joint_contDiff R)).continuous
      have hv : ((0 : ℝ),Q 0 (γ₀ (0,0))) = ((0,0) : ℝ × Source) := by
        apply Prod.ext
        · rfl
        · exact hQcenter
      exact hv ▸ hc.tendsto ((0,γ₀ (0,0)) : ℝ × Plane)
    filter_upwards [htend.eventually hPguard] with q hq
    exact ⟨Set.mem_univ _,hq⟩
  have hx₀ := observe_contDiff h₀ (firstObservation R.frame) R.center
  have hx₁ := observe_contDiff h₁ (firstObservation R.frame) R.center
  let S₀ := R.left.sourceSlice hx₀
  let S₁ := R.right.sourceSlice hx₁
  have hzero₀ : S₀ 0 0 = 0 := by
    change observe (firstObservation R.frame) R.center γ₀ (0,0) = 0
    simp [observe,R.center_left]
  have hzero₁ : S₁ 0 0 = 0 := by
    change observe (firstObservation R.frame) R.center γ₁ (0,0) = 0
    simp [observe,R.center_right]
  refine ⟨{
    scale := c
    scale_ne_zero := hc
    commonSource := e
    common_origin := he0
    common_zero := hev
    common_smooth := hes
    common_inverse_smooth := hei
    source₀ := S₀
    source₁ := S₁
    source₀_origin := R.left.origin_source
    source₁_origin := R.right.origin_source
    source₀_zero := hzero₀
    source₁_zero := hzero₁
    source₀_smooth := R.left.sourceSlice_smooth hx₀
    source₁_smooth := R.right.sourceSlice_smooth hx₁
    source₀_joint := hx₀
    source₁_joint := hx₁
    source₀_inverse_joint := (R.left.inverse_smooth.snd (0,0) R.left.origin_target).contDiffAt
      (R.left.chart.open_target.mem_nhds R.left.origin_target)
    source₁_inverse_joint := (R.right.inverse_smooth.snd (0,0) R.right.origin_target).contDiffAt
      (R.right.chart.open_target.mem_nhds R.right.origin_target)
    plane := W
    plane_smooth := hWs
    plane_joint := hWjoint
    normal_form := ?_ },hWguard⟩
  have heneigh : ∀ᶠ p in 𝓝 ((0,0) : Source), p.2 ∈ e.source :=
    continuous_snd.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds he0)
  filter_upwards [R.left.inverse_graph,R.right.inverse_graph,hnormal,heneigh] with p hl hr hn he
  have hQ₀ : Q p.1 (γ₀ (p.1,(S₀ p.1).symm p.2)) = (p.2,0) := by
    change (observe (firstObservation R.frame) R.center γ₀ (p.1,(R.left.chart.symm p).2),
      observe (secondObservation R.frame) R.center γ₀ (p.1,(R.left.chart.symm p).2) -
        R.left.graph (p.1,observe (firstObservation R.frame) R.center γ₀ (p.1,(R.left.chart.symm p).2))) = _
    rw [hl.2.1,hl.2.2]
    simp
  have hQ₁ : Q p.1 (γ₁ (p.1,(S₁ p.1).symm p.2)) = (p.2,k p) := by
    change (observe (firstObservation R.frame) R.center γ₁ (p.1,(R.right.chart.symm p).2),
      observe (secondObservation R.frame) R.center γ₁ (p.1,(R.right.chart.symm p).2) -
        R.left.graph (p.1,observe (firstObservation R.frame) R.center γ₁ (p.1,(R.right.chart.symm p).2))) = _
    rw [hr.2.1,hr.2.2]
  have hm₀ : γ₀ (p.1,(S₀ p.1).symm p.2) ∈ (W p.1).source := by
    constructor
    · trivial
    · change Q p.1 (γ₀ (p.1,(S₀ p.1).symm p.2)) ∈ (P p.1).source
      rw [hQ₀]
      exact hn.1
  have hm₁ : γ₁ (p.1,(S₁ p.1).symm p.2) ∈ (W p.1).source := by
    constructor
    · trivial
    · change Q p.1 (γ₁ (p.1,(S₁ p.1).symm p.2)) ∈ (P p.1).source
      rw [hQ₁]
      exact hn.2.1
  refine ⟨he,hl.1,hr.1,hm₀,hm₁,?_,?_⟩
  · change P p.1 (Q p.1 (γ₀ (p.1,(S₀ p.1).symm p.2))) = _
    rw [hQ₀]
    exact hn.2.2.1
  · change P p.1 (Q p.1 (γ₁ (p.1,(S₁ p.1).symm p.2))) = _
    rw [hQ₁]
    exact hn.2.2.2

/-- Preserve the original raw normal-form interface for existing callers. -/
theorem ReducedBranches.exists_normalForm {γ₀ γ₁ : Source → Plane}
    (R : ReducedBranches γ₀ γ₁) (h₀ : ContDiff ℝ ∞ γ₀) (h₁ : ContDiff ℝ ∞ γ₁) :
    Nonempty (BranchNormalForm γ₀ γ₁) := by
  obtain ⟨N,_⟩ := R.exists_normalForm_with_plane_guard h₀ h₁
  exact ⟨N⟩
/-- Actual generic two-branch tangency produces actual RII local normal coordinates.
Every graph, source chart, plane chart, and scalar fold condition is derived here.
The conclusion is local; global collar matching and fixed-generator completeness are separate. -/
theorem exists_tangency_branch_normal_form {γ₀ γ₁ : Source → Plane}
    (h₀ : ContDiff ℝ ∞ γ₀) (h₁ : ContDiff ℝ ∞ γ₁)
    (hevent : γ₀ (0,0) = γ₁ (0,0))
    (ha : ds γ₀ (0,0) ≠ 0) (hb : ds γ₁ (0,0) ≠ 0)
    (hparallel : detPlane (ds γ₀ (0,0)) (ds γ₁ (0,0)) = 0)
    (hregular : Surjective (fderiv ℝ (tangencyTest γ₀ γ₁) (0,0))) :
    Nonempty (BranchNormalForm γ₀ γ₁) := by
  obtain ⟨R⟩ := exists_reducedBranches h₀ h₁ hevent ha hb hparallel hregular
  exact R.exists_normalForm h₀ h₁

/-- Actual generic tangency additionally supplies a whole-plane spacetime
source neighborhood around its actual centered branch event. -/
theorem exists_tangency_branch_normal_form_with_plane_guard {γ₀ γ₁ : Source → Plane}
    (h₀ : ContDiff ℝ ∞ γ₀) (h₁ : ContDiff ℝ ∞ γ₁)
    (hevent : γ₀ (0,0) = γ₁ (0,0))
    (ha : ds γ₀ (0,0) ≠ 0) (hb : ds γ₁ (0,0) ≠ 0)
    (hparallel : detPlane (ds γ₀ (0,0)) (ds γ₁ (0,0)) = 0)
    (hregular : Surjective (fderiv ℝ (tangencyTest γ₀ γ₁) (0,0))) :
    ∃ N : BranchNormalForm γ₀ γ₁,
      ∀ᶠ q in 𝓝 ((0,γ₀ (0,0)) : ℝ × Plane), q.2 ∈ (N.plane q.1).source := by
  obtain ⟨R⟩ := exists_reducedBranches h₀ h₁ hevent ha hb hparallel hregular
  exact R.exists_normalForm_with_plane_guard h₀ h₁
end KnotHolonomy.Unknotting.DiagramEquivalence.TangencyBranchNormalForm





