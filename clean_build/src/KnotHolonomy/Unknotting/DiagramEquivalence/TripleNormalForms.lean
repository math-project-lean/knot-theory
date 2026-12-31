import KnotHolonomy.Unknotting.DiagramEquivalence.PlanarNormalForms
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi

/-!
# Actual local coordinates for an ordinary planar triple event

The reduced axes-plus-graph construction uses genuine parameter-preserving
inverse-function charts. No Reidemeister normal form or coordinate chart is
an input to the final reduced theorem.
-/

noncomputable section
open Set Function Filter Module
open scoped Topology ContDiff

namespace KnotHolonomy.Unknotting.DiagramEquivalence.TripleNormalForms
open PlanarNormalForms

section Slice
variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]

/-- A parameter-preserving local homeomorphism also preserves the parameter
under its actual inverse on the target. -/
theorem inverse_preserves_time (e : OpenPartialHomeomorph (ℝ × E) (ℝ × F))
    (he : ∀ p, (e p).1 = p.1) {q : ℝ × F} (hq : q ∈ e.target) :
    (e.symm q).1 = q.1 := by
  have h := congrArg Prod.fst (e.right_inv hq)
  rw [he] at h
  exact h

/-- A fiber of an actual time-preserving chart is an actual partial chart. -/
def sliceChart (e : OpenPartialHomeomorph (ℝ × E) (ℝ × F))
    (he : ∀ p, (e p).1 = p.1) (t : ℝ) : OpenPartialHomeomorph E F where
  toFun x := (e (t, x)).2
  invFun y := (e.symm (t, y)).2
  source := {x | (t, x) ∈ e.source}
  target := {y | (t, y) ∈ e.target}
  map_source' := by
    intro x hx
    have hpair : (t, (e (t, x)).2) = e (t, x) := Prod.ext (he (t, x)).symm rfl
    change (t, (e (t, x)).2) ∈ e.target
    rw [hpair]
    exact e.map_source hx
  map_target' := by
    intro y hy
    have hpair : (t, (e.symm (t, y)).2) = e.symm (t, y) :=
      Prod.ext (inverse_preserves_time e he hy).symm rfl
    change (t, (e.symm (t, y)).2) ∈ e.source
    rw [hpair]
    exact e.map_target hy
  left_inv' := by
    intro x hx
    have hpair : (t, (e (t, x)).2) = e (t, x) := Prod.ext (he (t, x)).symm rfl
    change (e.symm (t, (e (t, x)).2)).2 = x
    rw [hpair]
    exact congrArg Prod.snd (e.left_inv hx)
  right_inv' := by
    intro y hy
    have hpair : (t, (e.symm (t, y)).2) = e.symm (t, y) :=
      Prod.ext (inverse_preserves_time e he hy).symm rfl
    change (e (t, (e.symm (t, y)).2)).2 = y
    rw [hpair]
    exact congrArg Prod.snd (e.right_inv hy)
  open_source := e.open_source.preimage (continuous_const.prodMk continuous_id)
  open_target := e.open_target.preimage (continuous_const.prodMk continuous_id)
  continuousOn_toFun := continuous_snd.comp_continuousOn
    (e.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => hx))
  continuousOn_invFun := continuous_snd.comp_continuousOn
    (e.continuousOn_symm.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => hx))

@[simp] theorem sliceChart_apply (e : OpenPartialHomeomorph (ℝ × E) (ℝ × F))
    (he : ∀ p, (e p).1 = p.1) (t : ℝ) (x : E) :
    sliceChart e he t x = (e (t, x)).2 := rfl

@[simp] theorem sliceChart_symm_apply (e : OpenPartialHomeomorph (ℝ × E) (ℝ × F))
    (he : ∀ p, (e p).1 = p.1) (t : ℝ) (x : F) :
    (sliceChart e he t).symm x = (e.symm (t, x)).2 := rfl

end Slice

section SmoothSlice
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smoothness of both actual slice coordinates. -/
theorem sliceChart_smooth (e : OpenPartialHomeomorph (ℝ × E) (ℝ × F))
    (he : ∀ p, (e p).1 = p.1) (hs : ContDiffOn ℝ ∞ e e.source)
    (hi : ContDiffOn ℝ ∞ e.symm e.target) (t : ℝ) :
    ContDiffOn ℝ ∞ (sliceChart e he t) (sliceChart e he t).source ∧
    ContDiffOn ℝ ∞ (sliceChart e he t).symm (sliceChart e he t).target := by
  constructor
  · exact contDiff_snd.comp_contDiffOn
      (hs.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hx => hx))
  · exact contDiff_snd.comp_contDiffOn
      (hi.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hx => hx))

/-- The slice maps are jointly smooth in time and source. -/
theorem sliceChart_joint_smooth (e : OpenPartialHomeomorph (ℝ × E) (ℝ × F))
    (he : ∀ p, (e p).1 = p.1) (hs : ContDiffOn ℝ ∞ e e.source)
    {p : ℝ × E} (hp : p ∈ e.source) :
    ContDiffAt ℝ ∞ (fun q : ℝ × E => sliceChart e he q.1 q.2) p :=
  contDiffAt_snd.comp p ((hs p hp).contDiffAt (e.open_source.mem_nhds hp))

/-- The inverse slice maps are jointly smooth too. -/
theorem sliceChart_joint_inverse_smooth (e : OpenPartialHomeomorph (ℝ × E) (ℝ × F))
    (he : ∀ p, (e p).1 = p.1) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    {p : ℝ × F} (hp : p ∈ e.target) :
    ContDiffAt ℝ ∞ (fun q : ℝ × F => (sliceChart e he q.1).symm q.2) p :=
  contDiffAt_snd.comp p ((hi p hp).contDiffAt (e.open_target.mem_nhds hp))

end SmoothSlice

/-- The derivative of `(t,x) ↦ (t,g(t,x))` is invertible when `g_x ≠ 0`. -/
theorem spaceLevel_derivative_bijective (D : (ℝ × ℝ) →L[ℝ] ℝ)
    (ha : D (0, 1) ≠ 0) :
    Bijective ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod D) := by
  constructor
  · intro p q hpq
    change (p.1, D p) = (q.1, D q) at hpq
    have hfirst : p.1 = q.1 := (Prod.mk.inj hpq).1
    have hsecond : D p = D q := (Prod.mk.inj hpq).2
    apply Prod.ext hfirst
    rw [linear_apply_pair D p, linear_apply_pair D q, hfirst] at hsecond
    exact (mul_left_inj' ha).mp (by linarith : p.2 * D (0, 1) = q.2 * D (0, 1))
  · intro p
    refine ⟨(p.1, (p.2 - p.1 * D (1, 0)) / D (0, 1)), ?_⟩
    apply Prod.ext
    · rfl
    · change D (p.1, (p.2 - p.1 * D (1, 0)) / D (0, 1)) = p.2
      rw [linear_apply_pair]
      dsimp
      field_simp [ha]
      <;> ring

/-- A source-coordinate inverse chart constructed from the actual spatial derivative. -/
theorem exists_spaceLevel_chart {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hx : fderiv ℝ g (0, 0) (0, 1) ≠ 0) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      (∀ p, e p = (p.1, g p)) ∧ (0, 0) ∈ e.source ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  let D := fderiv ℝ g (0, 0)
  let A := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod D
  let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    (LinearEquiv.ofBijective A.toLinearMap (spaceLevel_derivative_bijective D hx)).toContinuousLinearEquiv
  have hL : HasFDerivAt (fun p : ℝ × ℝ => (p.1, g p))
      (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, 0) := by
    change HasFDerivAt (fun p : ℝ × ℝ => (p.1, g p))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod D) (0, 0)
    exact hasFDerivAt_fst.prodMk (hg.differentiable (by simp) (0, 0)).hasFDerivAt
  exact exists_smooth_inverse_chart (contDiff_fst.prodMk hg) L hL

/-- A scalar scale is a partial homeomorphism on the open set where the scale
is nonzero. Empty fibers for zero scale make the family globally definable. -/
def scalarScale (c : ℝ) : OpenPartialHomeomorph ℝ ℝ where
  toFun x := x / c
  invFun x := x * c
  source := {x : ℝ | c ≠ 0}
  target := {x : ℝ | c ≠ 0}
  map_source' := by intro x hx; exact hx
  map_target' := by intro x hx; exact hx
  left_inv' := by intro x hx; change c ≠ 0 at hx; simp [hx]
  right_inv' := by intro x hx; change c ≠ 0 at hx; simp [hx]
  open_source := isOpen_const
  open_target := isOpen_const
  continuousOn_toFun := (continuous_id.div_const c).continuousOn
  continuousOn_invFun := (continuous_id.mul continuous_const).continuousOn

@[simp] theorem scalarScale_apply (c x : ℝ) : scalarScale c x = x / c := rfl
@[simp] theorem scalarScale_symm_apply (c x : ℝ) : (scalarScale c).symm x = x * c := rfl

/-- Both scalar coordinate maps are smooth on their actual domains. -/
theorem scalarScale_smooth (c : ℝ) :
    ContDiffOn ℝ ∞ (scalarScale c) (scalarScale c).source ∧
    ContDiffOn ℝ ∞ (scalarScale c).symm (scalarScale c).target :=
  ⟨(contDiff_id.div_const c).contDiffOn, (contDiff_id.mul contDiff_const).contDiffOn⟩

/-- The actual smooth time factor of the graph intercept. -/
def interceptFactor (k : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  hadamardFactor (fun s : ℝ => k (s, 0)) 0 t 1

/-- Time division is constructed by the actual averaged derivative. -/
theorem interceptFactor_spec {k : ℝ × ℝ → ℝ} (hk : ContDiff ℝ ∞ k)
    (hk0 : k (0, 0) = 0) :
    ContDiff ℝ ∞ (interceptFactor k) ∧
      interceptFactor k 0 = fderiv ℝ k (0, 0) (1, 0) ∧
      ∀ t, k (t, 0) = t * interceptFactor k t := by
  let a : ℝ → ℝ := fun t => k (t, 0)
  have ha : ContDiff ℝ ∞ a := hk.comp (contDiff_id.prodMk contDiff_const)
  refine ⟨(ha.contDiff_hadamardFactor a 0).clm_apply contDiff_const, ?_, ?_⟩
  · have hd := ((hk.differentiable (by simp) (0, 0)).hasFDerivAt).comp_hasDerivAt
      (f := fun t : ℝ => (t, 0)) 0 ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 0))
    simpa [interceptFactor, a, Function.comp_def] using congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hd.hasFDerivAt.fderiv
  · intro t
    have ht := ContDiff.sub_eq_hadamardFactor_apply a (ha.of_le (by norm_num)) 0 t
    have hlin : hadamardFactor a 0 t t = t * hadamardFactor a 0 t 1 := by
      simpa using (hadamardFactor a 0 t).map_smul t (1 : ℝ)
    simpa [a, hk0, hlin, interceptFactor] using ht

/-- The actual horizontal source chart after division by the time factor. -/
def scaledSlice (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (he : ∀ p, (e p).1 = p.1) (b : ℝ → ℝ) (t : ℝ) : OpenPartialHomeomorph ℝ ℝ :=
  (sliceChart e he t).trans (scalarScale (b t))

@[simp] theorem scaledSlice_apply (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (he : ∀ p, (e p).1 = p.1) (b : ℝ → ℝ) (t x : ℝ) :
    scaledSlice e he b t x = (e (t, x)).2 / b t := rfl

@[simp] theorem scaledSlice_symm_apply (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (he : ∀ p, (e p).1 = p.1) (b : ℝ → ℝ) (t x : ℝ) :
    (scaledSlice e he b t).symm x = (e.symm (t, x * b t)).2 := rfl

@[simp] theorem scaledSlice_source (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (he : ∀ p, (e p).1 = p.1) (b : ℝ → ℝ) (t x : ℝ) :
    x ∈ (scaledSlice e he b t).source ↔ (t, x) ∈ e.source ∧ b t ≠ 0 := Iff.rfl

@[simp] theorem scaledSlice_target (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (he : ∀ p, (e p).1 = p.1) (b : ℝ → ℝ) (t x : ℝ) :
    x ∈ (scaledSlice e he b t).target ↔ b t ≠ 0 ∧ (t, x * b t) ∈ e.target := Iff.rfl

/-- The scaled source coordinates are smooth in both directions. -/
theorem scaledSlice_smooth (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (he : ∀ p, (e p).1 = p.1) (hs : ContDiffOn ℝ ∞ e e.source)
    (hi : ContDiffOn ℝ ∞ e.symm e.target) (b : ℝ → ℝ) (t : ℝ) :
    ContDiffOn ℝ ∞ (scaledSlice e he b t) (scaledSlice e he b t).source ∧
    ContDiffOn ℝ ∞ (scaledSlice e he b t).symm (scaledSlice e he b t).target := by
  have hS := sliceChart_smooth e he hs hi t
  have hB := scalarScale_smooth (b t)
  exact ⟨hB.1.comp (hS.1.mono inter_subset_left) inter_subset_right,
    hS.2.comp (hB.2.mono inter_subset_left) inter_subset_right⟩

/-- Joint smoothness of the source coordinate including movie time. -/
theorem scaledSlice_joint_smooth (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (he : ∀ p, (e p).1 = p.1) (hs : ContDiffOn ℝ ∞ e e.source)
    (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) {p : ℝ × ℝ}
    (hp : p.2 ∈ (scaledSlice e he b p.1).source) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => scaledSlice e he b q.1 q.2) p := by
  have hp' := (scaledSlice_source e he b p.1 p.2).mp hp
  exact (sliceChart_joint_smooth e he hs hp'.1).div
    (hb.contDiffAt.comp p contDiffAt_fst) hp'.2

/-- Joint smoothness of the actual inverse source coordinate. -/
theorem scaledSlice_joint_inverse_smooth (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (he : ∀ p, (e p).1 = p.1) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) {p : ℝ × ℝ}
    (hp : p.2 ∈ (scaledSlice e he b p.1).target) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (scaledSlice e he b q.1).symm q.2) p := by
  have hp' := (scaledSlice_target e he b p.1 p.2).mp hp
  have hiAt := (hi (p.1, p.2 * b p.1) hp'.2).contDiffAt (e.open_target.mem_nhds hp'.2)
  exact (contDiffAt_snd.comp (p.1, p.2 * b p.1) hiAt).comp p
    (contDiffAt_fst.prodMk (contDiffAt_snd.mul (hb.contDiffAt.comp p contDiffAt_fst)))

/-- The constructed plane chart, preserving both coordinate axes. -/
def reducedPlane (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (he : ∀ p, (e p).1 = p.1) (b : ℝ → ℝ) (t : ℝ) :
    OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) :=
  (scaledSlice e he b t).prod (scalarScale (b t))

@[simp] theorem reducedPlane_apply (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (he : ∀ p, (e p).1 = p.1) (b : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    reducedPlane e he b t p = ((e (t, p.1)).2 / b t, p.2 / b t) := rfl

@[simp] theorem reducedPlane_symm_apply (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (he : ∀ p, (e p).1 = p.1) (b : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    (reducedPlane e he b t).symm p = ((e.symm (t, p.1 * b t)).2, p.2 * b t) := rfl

/-- Both plane coordinate maps are smooth on their actual domains. -/
theorem reducedPlane_smooth (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (he : ∀ p, (e p).1 = p.1) (hs : ContDiffOn ℝ ∞ e e.source)
    (hi : ContDiffOn ℝ ∞ e.symm e.target) (b : ℝ → ℝ) (t : ℝ) :
    ContDiffOn ℝ ∞ (reducedPlane e he b t) (reducedPlane e he b t).source ∧
    ContDiffOn ℝ ∞ (reducedPlane e he b t).symm (reducedPlane e he b t).target :=
  ⟨(scaledSlice_smooth e he hs hi b t).1.prodMap (scalarScale_smooth (b t)).1,
    (scaledSlice_smooth e he hs hi b t).2.prodMap (scalarScale_smooth (b t)).2⟩

/-- Forward plane coordinates are jointly smooth in time and position. -/
theorem reducedPlane_joint_smooth (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (he : ∀ p, (e p).1 = p.1) (hs : ContDiffOn ℝ ∞ e e.source)
    (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) {q : ℝ × (ℝ × ℝ)}
    (hq : q.2 ∈ (reducedPlane e he b q.1).source) :
    ContDiffAt ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => reducedPlane e he b p.1 p.2) q := by
  have hx := scaledSlice_joint_smooth e he hs b hb (p := (q.1, q.2.1)) hq.1
  exact (hx.comp q (contDiffAt_fst.prodMk (contDiffAt_fst.comp q contDiffAt_snd))).prodMk
    ((contDiffAt_snd.comp q contDiffAt_snd).div (hb.contDiffAt.comp q contDiffAt_fst) hq.2)

/-- Inverse plane coordinates are jointly smooth in time and position. -/
theorem reducedPlane_joint_inverse_smooth (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (he : ∀ p, (e p).1 = p.1) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) {q : ℝ × (ℝ × ℝ)}
    (hq : q.2 ∈ (reducedPlane e he b q.1).target) :
    ContDiffAt ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (reducedPlane e he b p.1).symm p.2) q := by
  have hx := scaledSlice_joint_inverse_smooth e he hi b hb (p := (q.1, q.2.1)) hq.1
  exact (hx.comp q (contDiffAt_fst.prodMk (contDiffAt_fst.comp q contDiffAt_snd))).prodMk
    ((contDiffAt_snd.comp q contDiffAt_snd).mul (hb.contDiffAt.comp q contDiffAt_fst))

/-- Reduced ordinary RIII: the coordinate axes and the graph `y=k(t,x)`
are sent to the coordinate axes and EXACTLY `y=x+t`. The time-dependent
source and plane charts, including their jointly smooth inverses, are all
constructed from the two actual nonzero partial derivatives. -/
theorem exists_reduced_triple_normal_form_with_plane_guard {k : ℝ × ℝ → ℝ}
    (hk : ContDiff ℝ ∞ k) (hk0 : k (0, 0) = 0)
    (hkx : fderiv ℝ k (0, 0) (0, 1) ≠ 0)
    (hkt : fderiv ℝ k (0, 0) (1, 0) ≠ 0) :
    ∃ (b : ℝ → ℝ) (R : ℝ → OpenPartialHomeomorph ℝ ℝ)
      (P : ℝ → OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)),
      ContDiff ℝ ∞ b ∧ b 0 ≠ 0 ∧ 0 ∈ (R 0).source ∧ (0, 0) ∈ (P 0).source ∧
      (∀ t, ContDiffOn ℝ ∞ (R t) (R t).source ∧
        ContDiffOn ℝ ∞ (R t).symm (R t).target ∧
        ContDiffOn ℝ ∞ (P t) (P t).source ∧
        ContDiffOn ℝ ∞ (P t).symm (P t).target) ∧
      (∀ q : ℝ × ℝ, q.2 ∈ (R q.1).source →
        ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => R p.1 p.2) q) ∧
      (∀ q : ℝ × ℝ, q.2 ∈ (R q.1).target →
        ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (R p.1).symm p.2) q) ∧
      (∀ q : ℝ × (ℝ × ℝ), q.2 ∈ (P q.1).source →
        ContDiffAt ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => P p.1 p.2) q) ∧
      (∀ q : ℝ × (ℝ × ℝ), q.2 ∈ (P q.1).target →
        ContDiffAt ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (P p.1).symm p.2) q) ∧
      (∀ᶠ q in 𝓝 ((0, 0) : ℝ × (ℝ × ℝ)), q.2 ∈ (P q.1).source) ∧
      ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ),
        p.2 ∈ (R p.1).source ∧ (p.2, 0) ∈ (P p.1).source ∧
        (0, p.2) ∈ (P p.1).source ∧ (p.2, k p) ∈ (P p.1).source ∧
        P p.1 (p.2, 0) = (R p.1 p.2, 0) ∧
        P p.1 (0, p.2) = (0, p.2 / b p.1) ∧
        P p.1 (p.2, k p) = (R p.1 p.2, R p.1 p.2 + p.1) := by
  let a : ℝ → ℝ := fun t => k (t, 0)
  let g : ℝ × ℝ → ℝ := fun p => k p - k (p.1, 0)
  have hg : ContDiff ℝ ∞ g := hk.sub (hk.comp (contDiff_fst.prodMk contDiff_const))
  have hspace : fderiv ℝ g (0, 0) (0, 1) = fderiv ℝ k (0, 0) (0, 1) := by
    have hd := ((hg.differentiable (by simp) (0, 0)).hasFDerivAt).comp_hasDerivAt
      (f := fun x : ℝ => (0, x)) 0 ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id 0))
    have hd' := (((hk.differentiable (by simp) (0, 0)).hasFDerivAt).comp_hasDerivAt
      (f := fun x : ℝ => (0, x)) 0 ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id 0))).sub_const (k (0, 0))
    exact hd.unique hd'
  obtain ⟨e, heq, he0, hes, hei⟩ := exists_spaceLevel_chart hg (hspace ▸ hkx)
  have he : ∀ p, (e p).1 = p.1 := fun p => by rw [heq]
  let b := interceptFactor k
  obtain ⟨hb, hb0, hba⟩ := interceptFactor_spec hk hk0
  have hbne : b 0 ≠ 0 := by change interceptFactor k 0 ≠ 0; rw [hb0]; exact hkt
  let R := scaledSlice e he b
  let P := reducedPlane e he b
  have hr0 : 0 ∈ (R 0).source := ⟨he0, hbne⟩
  have hp0 : (0, 0) ∈ (P 0).source := ⟨hr0, hbne⟩
  refine ⟨b, R, P, hb, hbne, hr0, hp0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    exact ⟨(scaledSlice_smooth e he hes hei b t).1,
      (scaledSlice_smooth e he hes hei b t).2,
      (reducedPlane_smooth e he hes hei b t).1,
      (reducedPlane_smooth e he hes hei b t).2⟩
  · intro q hq
    exact scaledSlice_joint_smooth e he hes b hb hq
  · intro q hq
    exact scaledSlice_joint_inverse_smooth e he hei b hb hq
  · intro q hq
    exact reducedPlane_joint_smooth e he hes b hb hq
  · intro q hq
    exact reducedPlane_joint_inverse_smooth e he hei b hb hq
  · have hmem : ∀ᶠ q in 𝓝 ((0, 0) : ℝ × (ℝ × ℝ)), (q.1, q.2.1) ∈ e.source :=
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt.preimage_mem_nhds
        (e.open_source.mem_nhds he0)
    have hbn : ∀ᶠ q in 𝓝 ((0, 0) : ℝ × (ℝ × ℝ)), b q.1 ≠ 0 :=
      (hb.continuous.comp continuous_fst).continuousAt.eventually_ne hbne
    filter_upwards [hmem, hbn] with q hq hbp
    exact ⟨⟨hq, hbp⟩, hbp⟩
  · have hmem : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), p ∈ e.source := e.open_source.mem_nhds he0
    have hmem0 : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), (p.1, 0) ∈ e.source :=
      (continuous_fst.prodMk continuous_const).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds he0)
    have hbn : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), b p.1 ≠ 0 :=
      (hb.continuous.comp continuous_fst).continuousAt.eventually_ne hbne
    filter_upwards [hmem, hmem0, hbn] with p hp hpzero hbp
    have hrs : p.2 ∈ (R p.1).source := ⟨hp, hbp⟩
    have hrzero : 0 ∈ (R p.1).source := ⟨hpzero, hbp⟩
    refine ⟨hrs, ⟨hrs, hbp⟩, ⟨hrzero, hbp⟩, ⟨hrs, hbp⟩, ?_, ?_, ?_⟩
    · change ((e (p.1, p.2)).2 / b p.1, 0 / b p.1) = _
      simp only [zero_div]
      rfl
    · change ((e (p.1, 0)).2 / b p.1, p.2 / b p.1) = _
      rw [heq]
      simp [g]
    · change ((e (p.1, p.2)).2 / b p.1, k p / b p.1) =
        ((e (p.1, p.2)).2 / b p.1, (e (p.1, p.2)).2 / b p.1 + p.1)
      simp only [heq]
      change (g p / b p.1, k p / b p.1) = (g p / b p.1, g p / b p.1 + p.1)
      apply Prod.ext
      · rfl
      dsimp [g]
      rw [hba p.1]
      field_simp [hbp]
      <;> ring

theorem exists_reduced_triple_normal_form {k : ℝ × ℝ → ℝ}
    (hk : ContDiff ℝ ∞ k) (hk0 : k (0, 0) = 0)
    (hkx : fderiv ℝ k (0, 0) (0, 1) ≠ 0)
    (hkt : fderiv ℝ k (0, 0) (1, 0) ≠ 0) :
    ∃ (b : ℝ → ℝ) (R : ℝ → OpenPartialHomeomorph ℝ ℝ)
      (P : ℝ → OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)),
      ContDiff ℝ ∞ b ∧ b 0 ≠ 0 ∧ 0 ∈ (R 0).source ∧ (0, 0) ∈ (P 0).source ∧
      (∀ t, ContDiffOn ℝ ∞ (R t) (R t).source ∧
        ContDiffOn ℝ ∞ (R t).symm (R t).target ∧
        ContDiffOn ℝ ∞ (P t) (P t).source ∧
        ContDiffOn ℝ ∞ (P t).symm (P t).target) ∧
      (∀ q : ℝ × ℝ, q.2 ∈ (R q.1).source →
        ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => R p.1 p.2) q) ∧
      (∀ q : ℝ × ℝ, q.2 ∈ (R q.1).target →
        ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (R p.1).symm p.2) q) ∧
      (∀ q : ℝ × (ℝ × ℝ), q.2 ∈ (P q.1).source →
        ContDiffAt ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => P p.1 p.2) q) ∧
      (∀ q : ℝ × (ℝ × ℝ), q.2 ∈ (P q.1).target →
        ContDiffAt ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (P p.1).symm p.2) q) ∧
      ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ),
        p.2 ∈ (R p.1).source ∧ (p.2, 0) ∈ (P p.1).source ∧
        (0, p.2) ∈ (P p.1).source ∧ (p.2, k p) ∈ (P p.1).source ∧
        P p.1 (p.2, 0) = (R p.1 p.2, 0) ∧
        P p.1 (0, p.2) = (0, p.2 / b p.1) ∧
        P p.1 (p.2, k p) = (R p.1 p.2, R p.1 p.2 + p.1) := by
  obtain ⟨b, R, P, hb, hb0, hR0, hP0, hsm, hRj, hRij, hPj, hPij, _, hm⟩ :=
    exists_reduced_triple_normal_form_with_plane_guard hk hk0 hkx hkt
  exact ⟨b, R, P, hb, hb0, hR0, hP0, hsm, hRj, hRij, hPj, hPij, hm⟩

section ParameterizedInverse
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- An actual invertible spatial derivative makes the full time-preserving
Jacobian invertible; time motion need not vanish. -/
theorem parameter_block_bijective (D : (ℝ × E) →L[ℝ] F)
    (A : E ≃L[ℝ] F) (hA : ∀ v, D (0, v) = A v) :
    Bijective ((ContinuousLinearMap.fst ℝ ℝ E).prod D) := by
  have hsplit : ∀ p : ℝ × E, D p = p.1 • D (1, 0) + A p.2 := by
    intro p
    have hp : p = p.1 • ((1 : ℝ), (0 : E)) + (0, p.2) := by ext <;> simp
    calc D p = D (p.1 • ((1 : ℝ), (0 : E)) + (0, p.2)) := congrArg D hp
         _ = _ := by rw [map_add, map_smul, hA]
  constructor
  · intro p q hpq
    change (p.1, D p) = (q.1, D q) at hpq
    have ht := (Prod.mk.inj hpq).1
    have hv := (Prod.mk.inj hpq).2
    apply Prod.ext ht
    apply A.injective
    rw [hsplit p, hsplit q, ht] at hv
    exact add_left_cancel hv
  · intro q
    refine ⟨(q.1, A.symm (q.2 - q.1 • D (1, 0))), ?_⟩
    apply Prod.ext
    · rfl
    · change D (q.1, A.symm (q.2 - q.1 • D (1, 0))) = q.2
      rw [hsplit]
      simp

/-- Parameter-preserving IFT as an actual chart with smooth inverse on its
entire target. The only linear input is the actual spatial derivative. -/
theorem exists_parameter_preserving_chart {f : ℝ × E → F} (hf : ContDiff ℝ ∞ f)
    (A : E ≃L[ℝ] F) (hA : ∀ v, fderiv ℝ f (0, 0) (0, v) = A v) :
    ∃ e : OpenPartialHomeomorph (ℝ × E) (ℝ × F),
      (∀ p, e p = (p.1, f p)) ∧ (0, 0) ∈ e.source ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  let D := fderiv ℝ f (0, 0)
  let L := (ContinuousLinearMap.fst ℝ ℝ E).prod D
  let T : (ℝ × E) ≃L[ℝ] (ℝ × F) :=
    (LinearEquiv.ofBijective L.toLinearMap (parameter_block_bijective D A hA)).toContinuousLinearEquiv
  have hT : HasFDerivAt (fun p : ℝ × E => (p.1, f p))
      (T : (ℝ × E) →L[ℝ] (ℝ × F)) (0, 0) := by
    change HasFDerivAt (fun p : ℝ × E => (p.1, f p))
      ((ContinuousLinearMap.fst ℝ ℝ E).prod D) (0, 0)
    exact hasFDerivAt_fst.prodMk (hf.differentiable (by simp) (0, 0)).hasFDerivAt
  exact exists_smooth_inverse_chart (contDiff_fst.prodMk hf) T hT

end ParameterizedInverse

/-- Two actual independent vectors in a two-dimensional real target define
an actual continuous linear frame, with its action identified pointwise. -/
theorem exists_two_vector_frame {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (hF : Module.finrank ℝ F = 2) (v w : F)
    (hvw : LinearIndependent ℝ ![v, w]) :
    ∃ A : (ℝ × ℝ) ≃L[ℝ] F, ∀ p, A p = p.1 • v + p.2 • w := by
  let B : Basis (Fin 2) ℝ F := basisOfLinearIndependentOfCardEqFinrank hvw (by simpa using hF.symm)
  let A : (ℝ × ℝ) ≃L[ℝ] F :=
    ((LinearEquiv.finTwoArrow ℝ ℝ).symm.trans B.equivFun.symm).toContinuousLinearEquiv
  refine ⟨A, ?_⟩
  intro p
  change B.equivFun.symm ![p.1, p.2] = _
  rw [Basis.equivFun_symm_apply]
  simp [B, Fin.sum_univ_two]

/-- Actual source tangent at the reference event. -/
def branchVelocity {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (γ : ℝ × ℝ → F) : F := fderiv ℝ γ (0, 0) (0, 1)

section Branches
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The tangent is the actual derivative of the zero-time branch. -/
theorem branchVelocity_eq_deriv {γ : ℝ × ℝ → F} (hγ : ContDiff ℝ ∞ γ) :
    branchVelocity γ = deriv (fun s => γ (0, s)) 0 := by
  exact (((hγ.differentiable (by simp) (0, 0)).hasFDerivAt).comp_hasDerivAt
    (f := fun s : ℝ => (0, s)) 0 ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id 0))).deriv.symm

/-- Exact spatial derivative of the pair difference, computed from the actual
branch derivatives along arbitrary source directions. -/
theorem difference_spatial_derivative {γ₀ γ₁ : ℝ × ℝ → F}
    (h₀ : ContDiff ℝ ∞ γ₀) (h₁ : ContDiff ℝ ∞ γ₁) (v : ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × (ℝ × ℝ) => γ₀ (p.1, p.2.1) - γ₁ (p.1, p.2.2))
      (0, 0) (0, v) = v.1 • branchVelocity γ₀ - v.2 • branchVelocity γ₁ := by
  let f : ℝ × (ℝ × ℝ) → F := fun p => γ₀ (p.1, p.2.1) - γ₁ (p.1, p.2.2)
  have hf : ContDiff ℝ ∞ f :=
    (h₀.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).sub
      (h₁.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))
  have hp : HasDerivAt (fun s : ℝ => ((0 : ℝ), (s * v.1, s * v.2))) (0, v) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
      (((hasDerivAt_id 0).mul_const v.1).prodMk ((hasDerivAt_id 0).mul_const v.2))
  have hd := ((hf.differentiable (by simp) (0, 0)).hasFDerivAt).comp_hasDerivAt_of_eq
    0 hp (by ext <;> simp)
  have hp₀ : HasDerivAt (fun s : ℝ => ((0 : ℝ), s * v.1)) (0, v.1) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk ((hasDerivAt_id 0).mul_const v.1)
  have hp₁ : HasDerivAt (fun s : ℝ => ((0 : ℝ), s * v.2)) (0, v.2) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk ((hasDerivAt_id 0).mul_const v.2)
  have hd₀ := ((h₀.differentiable (by simp) (0, 0)).hasFDerivAt).comp_hasDerivAt_of_eq
    0 hp₀ (by simp)
  have hd₁ := ((h₁.differentiable (by simp) (0, 0)).hasFDerivAt).comp_hasDerivAt_of_eq
    0 hp₁ (by simp)
  have he : fderiv ℝ f (0, 0) (0, v) =
      fderiv ℝ γ₀ (0, 0) (0, v.1) - fderiv ℝ γ₁ (0, 0) (0, v.2) := hd.unique (hd₀.sub hd₁)
  have hv₀ : fderiv ℝ γ₀ (0, 0) (0, v.1) = v.1 • branchVelocity γ₀ := by
    simpa [branchVelocity] using (fderiv ℝ γ₀ (0, 0)).map_smul v.1 ((0 : ℝ), 1)
  have hv₁ : fderiv ℝ γ₁ (0, 0) (0, v.2) = v.2 • branchVelocity γ₁ := by
    simpa [branchVelocity] using (fderiv ℝ γ₁ (0, 0)).map_smul v.2 ((0 : ℝ), 1)
  simpa only [hv₀, hv₁] using he

/-- The inverse function theorem constructs globally smooth representatives of
the two implicit source parameters; the defining zero equation is local. -/
theorem exists_smooth_zero_pair {f : ℝ × (ℝ × ℝ) → F} (hf : ContDiff ℝ ∞ f)
    (hf0 : f (0, 0) = 0) (A : (ℝ × ℝ) ≃L[ℝ] F)
    (hA : ∀ v, fderiv ℝ f (0, 0) (0, v) = A v) :
    ∃ u v : ℝ → ℝ, ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v ∧ u 0 = 0 ∧ v 0 = 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), f (t, (u t, v t)) = 0 := by
  obtain ⟨e, he, he0, hes, hei⟩ := exists_parameter_preserving_chart hf A hA
  have heval : e (0, 0) = (0, 0) := by rw [he, hf0]
  have het0 : (0, 0) ∈ e.target := heval ▸ e.map_source he0
  have heinv : e.symm (0, 0) = (0, 0) := by
    calc e.symm (0, 0) = e.symm (e (0, 0)) := congrArg e.symm heval.symm
         _ = (0, 0) := e.left_inv he0
  let U : Set ℝ := {t | (t, (0 : F)) ∈ e.target}
  have hU : IsOpen U := e.open_target.preimage (continuous_id.prodMk continuous_const)
  let u₀ : ℝ → ℝ := fun t => (e.symm (t, 0)).2.1
  let v₀ : ℝ → ℝ := fun t => (e.symm (t, 0)).2.2
  have hroot : ContDiffOn ℝ ∞ (fun t => (e.symm (t, (0 : F))).2) U :=
    contDiff_snd.comp_contDiffOn
      (hei.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ ht => ht))
  obtain ⟨u, hu, hueq⟩ := exists_global_smooth_germ hU het0
    (contDiff_fst.comp_contDiffOn hroot)
  obtain ⟨v, hv, hveq⟩ := exists_global_smooth_germ hU het0
    (contDiff_snd.comp_contDiffOn hroot)
  have hu0 : u 0 = 0 := hueq.self_of_nhds.trans (congrArg (fun p => p.2.1) heinv)
  have hv0 : v 0 = 0 := hveq.self_of_nhds.trans (congrArg (fun p => p.2.2) heinv)
  refine ⟨u, v, hu, hv, hu0, hv0, ?_⟩
  filter_upwards [hU.mem_nhds het0, hueq, hveq] with t ht hut hvt
  have hinv := e.right_inv ht
  rw [he] at hinv
  have htime : (e.symm (t, 0)).1 = t := congrArg Prod.fst hinv
  have hzero : f (e.symm (t, 0)) = 0 := congrArg Prod.snd hinv
  have hpair : e.symm (t, 0) = (t, (u t, v t)) :=
    Prod.ext htime (Prod.ext hut.symm hvt.symm)
  rw [hpair] at hzero
  exact hzero

/-- Two transverse actual branches have an actual smooth moving intersection,
with its two source roots constructed rather than postulated. -/
theorem exists_two_branch_intersection {γ₀ γ₁ : ℝ × ℝ → F}
    (hF : Module.finrank ℝ F = 2) (h₀ : ContDiff ℝ ∞ γ₀) (h₁ : ContDiff ℝ ∞ γ₁)
    (hbase : γ₀ (0, 0) = γ₁ (0, 0))
    (htrans : LinearIndependent ℝ ![branchVelocity γ₀, branchVelocity γ₁]) :
    ∃ u v : ℝ → ℝ, ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v ∧ u 0 = 0 ∧ v 0 = 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), γ₀ (t, u t) = γ₁ (t, v t) := by
  obtain ⟨A, hA⟩ := exists_two_vector_frame hF (branchVelocity γ₀) (branchVelocity γ₁) htrans
  let N : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)
  let B := N.trans A
  let f : ℝ × (ℝ × ℝ) → F := fun p => γ₀ (p.1, p.2.1) - γ₁ (p.1, p.2.2)
  have hf : ContDiff ℝ ∞ f :=
    (h₀.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).sub
      (h₁.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))
  have hf0 : f (0, 0) = 0 := by simp [f, hbase]
  have hB : ∀ v, fderiv ℝ f (0, 0) (0, v) = B v := by
    intro v
    rw [difference_spatial_derivative h₀ h₁]
    change v.1 • branchVelocity γ₀ - v.2 • branchVelocity γ₁ = A (v.1, -v.2)
    rw [hA]
    simp [sub_eq_add_neg]
  obtain ⟨u, v, hu, hv, hu0, hv0, hroot⟩ := exists_smooth_zero_pair hf hf0 B hB
  refine ⟨u, v, hu, hv, hu0, hv0, ?_⟩
  filter_upwards [hroot] with t ht
  exact sub_eq_zero.mp ht

end Branches

section StraightenPair
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Subtracting a time-only center does not change the actual spatial
Jacobian of the sum of two branches. -/
theorem sum_center_spatial_derivative {γ₀ γ₁ : ℝ × ℝ → F} {c : ℝ → F}
    (h₀ : ContDiff ℝ ∞ γ₀) (h₁ : ContDiff ℝ ∞ γ₁) (hc : ContDiff ℝ ∞ c) (v : ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × (ℝ × ℝ) => γ₀ (p.1, p.2.1) + γ₁ (p.1, p.2.2) - c p.1)
      (0, 0) (0, v) = v.1 • branchVelocity γ₀ + v.2 • branchVelocity γ₁ := by
  have hneg : branchVelocity (fun p => -γ₁ p) = -branchVelocity γ₁ := by
    have hn := ((h₁.differentiable (by simp) (0, 0)).hasFDerivAt).neg
    simpa [branchVelocity] using congrArg (fun L : (ℝ × ℝ) →L[ℝ] F => L (0, 1)) hn.fderiv
  have hsum := difference_spatial_derivative h₀ h₁.neg v
  simp only [Pi.neg_apply, sub_neg_eq_add, hneg, smul_neg] at hsum
  let G : ℝ × (ℝ × ℝ) → F := fun p => γ₀ (p.1, p.2.1) + γ₁ (p.1, p.2.2)
  have hG : ContDiff ℝ ∞ G :=
    (h₀.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).add
      (h₁.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))
  have hC : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => c p.1)
      ((fderiv ℝ c 0).comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) (0, 0) :=
    ((hc.differentiable (by simp) 0).hasFDerivAt).comp
      (f := (Prod.fst : ℝ × (ℝ × ℝ) → ℝ)) (0, 0) hasFDerivAt_fst
  have hd := ((hG.differentiable (by simp) (0, 0)).hasFDerivAt).sub hC
  have hv := congrArg (fun L : (ℝ × (ℝ × ℝ)) →L[ℝ] F => L (0, v)) hd.fderiv
  simpa [Function.comp_def, Pi.sub_def, hsum, G, sub_neg_eq_add] using hv

/-- A smooth shift of the source that fixes zero at time zero leaves the
reference source tangent unchanged. -/
theorem shifted_branchVelocity {γ : ℝ × ℝ → F} {u : ℝ → ℝ}
    (hγ : ContDiff ℝ ∞ γ) (hu : ContDiff ℝ ∞ u) (hu0 : u 0 = 0) :
    branchVelocity (fun p : ℝ × ℝ => γ (p.1, u p.1 + p.2)) = branchVelocity γ := by
  have hs : ContDiff ℝ ∞ (fun p : ℝ × ℝ => γ (p.1, u p.1 + p.2)) :=
    hγ.comp (contDiff_fst.prodMk ((hu.comp contDiff_fst).add contDiff_snd))
  rw [branchVelocity_eq_deriv hs, branchVelocity_eq_deriv hγ]
  simp only [hu0, zero_add]

/-- First-two-branch straightening: the intersection source parameters and
an actual jointly smooth plane-chart family are constructed from transversality.
The inverse charts send the two actual branches to the coordinate axes. -/
theorem exists_two_branch_straightening {γ₀ γ₁ : ℝ × ℝ → F}
    (hF : Module.finrank ℝ F = 2) (h₀ : ContDiff ℝ ∞ γ₀) (h₁ : ContDiff ℝ ∞ γ₁)
    (hbase : γ₀ (0, 0) = γ₁ (0, 0))
    (htrans : LinearIndependent ℝ ![branchVelocity γ₀, branchVelocity γ₁]) :
    ∃ (u v : ℝ → ℝ) (Q : ℝ → OpenPartialHomeomorph (ℝ × ℝ) F),
      ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v ∧ u 0 = 0 ∧ v 0 = 0 ∧
      (0, 0) ∈ (Q 0).source ∧
      (∀ t, ContDiffOn ℝ ∞ (Q t) (Q t).source ∧ ContDiffOn ℝ ∞ (Q t).symm (Q t).target) ∧
      (∀ q : ℝ × (ℝ × ℝ), q.2 ∈ (Q q.1).source →
        ContDiffAt ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => Q p.1 p.2) q) ∧
      (∀ q : ℝ × F, q.2 ∈ (Q q.1).target →
        ContDiffAt ℝ ∞ (fun p : ℝ × F => (Q p.1).symm p.2) q) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), γ₀ (t, u t) = γ₁ (t, v t)) ∧
      ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ),
        (p.2, 0) ∈ (Q p.1).source ∧ (0, p.2) ∈ (Q p.1).source ∧
        Q p.1 (p.2, 0) = γ₀ (p.1, u p.1 + p.2) ∧
        Q p.1 (0, p.2) = γ₁ (p.1, v p.1 + p.2) ∧
        (Q p.1).symm (γ₀ (p.1, u p.1 + p.2)) = (p.2, 0) ∧
        (Q p.1).symm (γ₁ (p.1, v p.1 + p.2)) = (0, p.2) := by
  obtain ⟨u, v, hu, hv, hu0, hv0, hroot⟩ := exists_two_branch_intersection hF h₀ h₁ hbase htrans
  let A : ℝ × ℝ → F := fun p => γ₀ (p.1, u p.1 + p.2)
  let B : ℝ × ℝ → F := fun p => γ₁ (p.1, v p.1 + p.2)
  let c : ℝ → F := fun t => γ₀ (t, u t)
  have hA : ContDiff ℝ ∞ A := h₀.comp (contDiff_fst.prodMk ((hu.comp contDiff_fst).add contDiff_snd))
  have hB : ContDiff ℝ ∞ B := h₁.comp (contDiff_fst.prodMk ((hv.comp contDiff_fst).add contDiff_snd))
  have hc : ContDiff ℝ ∞ c := h₀.comp (contDiff_id.prodMk hu)
  have hAv : branchVelocity A = branchVelocity γ₀ := shifted_branchVelocity h₀ hu hu0
  have hBv : branchVelocity B = branchVelocity γ₁ := shifted_branchVelocity h₁ hv hv0
  obtain ⟨L, hL⟩ := exists_two_vector_frame hF (branchVelocity γ₀) (branchVelocity γ₁) htrans
  let Ψ : ℝ × (ℝ × ℝ) → F := fun p => A (p.1, p.2.1) + B (p.1, p.2.2) - c p.1
  have hΨ : ContDiff ℝ ∞ Ψ :=
    ((hA.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).add
      (hB.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))).sub (hc.comp contDiff_fst)
  have hdΨ : ∀ w, fderiv ℝ Ψ (0, 0) (0, w) = L w := by
    intro w
    rw [sum_center_spatial_derivative hA hB hc, hAv, hBv, hL]
  obtain ⟨e, heq, he0, hes, hei⟩ := exists_parameter_preserving_chart hΨ L hdΨ
  have he : ∀ p, (e p).1 = p.1 := fun p => by rw [heq]
  let Q := sliceChart e he
  refine ⟨u, v, Q, hu, hv, hu0, hv0, he0, sliceChart_smooth e he hes hei,
    (fun q hq => sliceChart_joint_smooth e he hes hq),
    (fun q hq => sliceChart_joint_inverse_smooth e he hei hq), hroot, ?_⟩
  have hm₀ : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), (p.1, (p.2, 0)) ∈ e.source :=
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds he0)
  have hm₁ : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), (p.1, (0, p.2)) ∈ e.source :=
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds he0)
  have hr : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), γ₀ (p.1, u p.1) = γ₁ (p.1, v p.1) :=
    (continuous_fst.continuousAt : ContinuousAt (fun p : ℝ × ℝ => p.1) (0, 0)).eventually hroot
  filter_upwards [hm₀, hm₁, hr] with p hp₀ hp₁ hpr
  have hq₀ : (p.2, 0) ∈ (Q p.1).source := hp₀
  have hq₁ : (0, p.2) ∈ (Q p.1).source := hp₁
  have he₀ : Q p.1 (p.2, 0) = γ₀ (p.1, u p.1 + p.2) := by
    change (e (p.1, (p.2, 0))).2 = _
    rw [heq]
    simp [Ψ, A, B, c, ← hpr]
  have he₁ : Q p.1 (0, p.2) = γ₁ (p.1, v p.1 + p.2) := by
    change (e (p.1, (0, p.2))).2 = _
    rw [heq]
    simp [Ψ, A, B, c]
  refine ⟨hq₀, hq₁, he₀, he₁, ?_, ?_⟩
  · rw [← he₀]
    exact (Q p.1).left_inv hq₀
  · rw [← he₁]
    exact (Q p.1).left_inv hq₁

end StraightenPair

end KnotHolonomy.Unknotting.DiagramEquivalence.TripleNormalForms













