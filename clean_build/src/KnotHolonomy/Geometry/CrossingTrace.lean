import KnotHolonomy.Unknotting.Crossing
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Module

/-!
# The actual radial trace of one crossing homotopy

The cylinder `[-1,1] × Circle` is mapped to real four-space by
`(t,z) ↦ (3/4 + t/8) • H.family t z`.  Its boundary radii are `5/8` and
`7/8`.  This is local annulus geometry; it does not assert that this cylinder
has been capped or glued into an `ImmersedDisk`.
-/

noncomputable section
open Set Function
open scoped Manifold ContDiff EuclideanSpace InnerProductSpace
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace KnotHolonomy.Geometry.CrossingTrace
open KnotHolonomy.Unknotting
open KnotHolonomy.Unknotting.KnotType

abbrev E4 := AmbientFour
abbrev cylinderModel := (𝓘(ℝ, ℝ)).prod (𝓡 1)

/-- The strictly increasing radial coordinate of the actual annulus. -/
def radius (t : ℝ) : ℝ := 3 / 4 + t / 8

@[simp] theorem radius_zero : radius 0 = 3 / 4 := by norm_num [radius]
@[simp] theorem radius_neg_one : radius (-1) = 5 / 8 := by norm_num [radius]
@[simp] theorem radius_one : radius 1 = 7 / 8 := by norm_num [radius]

theorem radius_pos {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : 0 < radius t := by
  dsimp [radius]
  linarith [ht.1]

theorem radius_lt_one {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : radius t < 1 := by
  dsimp [radius]
  linarith [ht.2]

theorem radius_injective : Injective radius := by
  intro t s h
  dsimp [radius] at h
  linarith

theorem radius_hasDerivAt (t : ℝ) : HasDerivAt radius (1 / 8) t := by
  convert! ((hasDerivAt_id t).div_const 8).const_add (3 / 4 : ℝ) using 1

variable {K L : Representative}

/-- The existing sphere family, viewed in its literal ambient real four-space. -/
def ambientFamily (H : CrossingHomotopy K L) (p : ℝ × Circle) : E4 := H.family p.1 p.2

@[simp] theorem ambientFamily_norm (H : CrossingHomotopy K L) (p : ℝ × Circle) :
    ‖ambientFamily H p‖ = 1 := mem_sphere_zero_iff_norm.mp (H.family p.1 p.2).property

/-- The actual radial annulus trace, defined smoothly on the whole open cylinder. -/
def trace (H : CrossingHomotopy K L) (p : ℝ × Circle) : E4 :=
  radius p.1 • ambientFamily H p

theorem ambientFamily_smooth (H : CrossingHomotopy K L) :
    ContMDiff cylinderModel 𝓘(ℝ, E4) ∞ (ambientFamily H) :=
  contMDiff_coe_sphere.comp H.smooth

theorem trace_smooth (H : CrossingHomotopy K L) :
    ContMDiff cylinderModel 𝓘(ℝ, E4) ∞ (trace H) := by
  have hr : ContMDiff cylinderModel 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Circle => radius p.1) := by
    have hr : ContDiff ℝ ∞ radius := by unfold radius; fun_prop
    exact hr.contMDiff.comp contMDiff_fst
  exact hr.smul (ambientFamily_smooth H)

/-- Both ends are the literal scaled endpoint representatives. -/
theorem trace_source (H : CrossingHomotopy K L) (z : Circle) :
    trace H (-1, z) = (5 / 8 : ℝ) • (K z : E4) := by
  simp [trace, ambientFamily, H.source]

theorem trace_target (H : CrossingHomotopy K L) (z : Circle) :
    trace H (1, z) = (7 / 8 : ℝ) • (L z : E4) := by
  simp [trace, ambientFamily, H.target]

theorem trace_norm (H : CrossingHomotopy K L) (p : ℝ × Circle)
    (hp : p.1 ∈ Icc (-1 : ℝ) 1) : ‖trace H p‖ = radius p.1 := by
  simp [trace, norm_smul, Real.norm_eq_abs, abs_of_pos (radius_pos hp)]

theorem trace_mem_open_ball (H : CrossingHomotopy K L) (p : ℝ × Circle)
    (hp : p.1 ∈ Icc (-1 : ℝ) 1) : trace H p ∈ Metric.ball (0 : E4) 1 := by
  simpa [Metric.mem_ball, dist_zero_right, trace_norm H p hp] using radius_lt_one hp

/-- Equality of trace images forces equality of the actual time coordinate. -/
theorem time_eq_of_trace_eq (H : CrossingHomotopy K L) {p q : ℝ × Circle}
    (hp : p.1 ∈ Icc (-1 : ℝ) 1) (hq : q.1 ∈ Icc (-1 : ℝ) 1)
    (heq : trace H p = trace H q) : p.1 = q.1 := by
  apply radius_injective
  simpa only [trace_norm H p hp, trace_norm H q hq] using congrArg norm heq

/-- The entire coincidence relation consists of the diagonal and the witnessed event pair. -/
theorem trace_eq_iff (H : CrossingHomotopy K L) (p q : ℝ × Circle)
    (hp : p.1 ∈ Icc (-1 : ℝ) 1) (hq : q.1 ∈ Icc (-1 : ℝ) 1) :
    trace H p = trace H q ↔ p = q ∨
      (p = (0, H.first) ∧ q = (0, H.second)) ∨
      (p = (0, H.second) ∧ q = (0, H.first)) := by
  constructor
  · intro heq
    have ht := time_eq_of_trace_eq H hp hq heq
    have hab : H.family p.1 p.2 = H.family p.1 q.2 := by
      apply Subtype.ext
      have hs : radius p.1 • ambientFamily H p = radius p.1 •
          (H.family p.1 q.2 : E4) := by
        simpa only [trace, ambientFamily, ← ht] using heq
      exact (smul_right_injective E4 (ne_of_gt (radius_pos hp)) hs)
    by_cases hxy : p.2 = q.2
    · exact Or.inl (Prod.ext ht hxy)
    · have ht0 : p.1 = 0 := by
        by_contra hne
        exact hxy (H.injective_off_event p.1 hp hne hab)
      have hpair := H.only_double_pair p.2 q.2 hxy (by simpa [ht0] using hab)
      rcases hpair with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact Or.inr (Or.inl ⟨Prod.ext ht0 hx, Prod.ext (ht.symm.trans ht0) hy⟩)
      · exact Or.inr (Or.inr ⟨Prod.ext ht0 hx, Prod.ext (ht.symm.trans ht0) hy⟩)
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · simp [trace, ambientFamily, H.double_point]
    · simp [trace, ambientFamily, H.double_point]

/-- The actual distinguished double image lies strictly inside the unit four-ball. -/
def eventImage (H : CrossingHomotopy K L) : E4 := trace H (0, H.first)

/-- Actual image points with two distinct preimages in the open annulus. -/
def doubleImages (H : CrossingHomotopy K L) : Set E4 :=
  {x | ∃ p : ℝ × Circle, p.1 ∈ Ioo (-1 : ℝ) 1 ∧
    ∃ q : ℝ × Circle, q.1 ∈ Ioo (-1 : ℝ) 1 ∧ p ≠ q ∧ trace H p = x ∧ trace H q = x}

theorem doubleImages_eq_singleton (H : CrossingHomotopy K L) :
    doubleImages H = {eventImage H} := by
  ext x
  constructor
  · rintro ⟨p, hp, q, hq, hpq, hpx, hqx⟩
    have heq := (trace_eq_iff H p q ⟨hp.1.le, hp.2.le⟩ ⟨hq.1.le, hq.2.le⟩).mp
      (hpx.trans hqx.symm)
    rcases heq with heq | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hpq heq).elim
    · exact Set.mem_singleton_iff.mpr hpx.symm
    · apply Set.mem_singleton_iff.mpr
      simpa [eventImage, trace, ambientFamily, H.double_point] using hpx.symm
  · intro hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    refine ⟨(0, H.first), by constructor <;> norm_num,
      (0, H.second), by constructor <;> norm_num, ?_, rfl, ?_⟩
    · intro h
      exact H.distinct (congrArg Prod.snd h)
    · simp [eventImage, trace, ambientFamily, H.double_point]

theorem doubleImages_finite (H : CrossingHomotopy K L) : (doubleImages H).Finite := by
  rw [doubleImages_eq_singleton]
  exact Set.finite_singleton _

theorem doubleImages_ncard (H : CrossingHomotopy K L) : (doubleImages H).ncard = 1 := by
  rw [doubleImages_eq_singleton, Set.ncard_singleton]

/-- There are no three pairwise distinct source points over any actual trace image. -/
theorem trace_noTriple (H : CrossingHomotopy K L) (p q r : ℝ × Circle)
    (hp : p.1 ∈ Icc (-1 : ℝ) 1) (hq : q.1 ∈ Icc (-1 : ℝ) 1)
    (hr : r.1 ∈ Icc (-1 : ℝ) 1)
    (hpq : trace H p = trace H q) (hpr : trace H p = trace H r) :
    p = q ∨ p = r ∨ q = r := by
  rcases (trace_eq_iff H p q hp hq).mp hpq with h | ⟨hp', hq'⟩ | ⟨hp', hq'⟩
  · exact Or.inl h
  · rcases (trace_eq_iff H p r hp hr).mp hpr with h | ⟨hp'', hr'⟩ | ⟨hp'', hr'⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (hq'.trans hr'.symm))
    · exact (H.distinct (congrArg Prod.snd (hp'.symm.trans hp''))).elim
  · rcases (trace_eq_iff H p r hp hr).mp hpr with h | ⟨hp'', hr'⟩ | ⟨hp'', hr'⟩
    · exact Or.inr (Or.inl h)
    · exact (H.distinct (congrArg Prod.snd (hp''.symm.trans hp'))).elim
    · exact Or.inr (Or.inr (hq'.trans hr'.symm))

/-- Derivatives of curves in the actual unit sphere are orthogonal to their basepoint.
This conclusion is derived by differentiating the constant squared norm. -/
theorem inner_deriv_eq_zero {f : ℝ → E4} {v : E4} {t : ℝ}
    (hf : HasDerivAt f v t) (hn : ∀ s, ‖f s‖ = 1) : ⟪f t, v⟫_ℝ = 0 := by
  have heq : (fun s => ⟪f s, f s⟫_ℝ) = (fun _ : ℝ => (1 : ℝ)) := by
    funext s
    rw [real_inner_self_eq_norm_sq, hn s]
    norm_num
  have hi := hf.inner ℝ hf
  rw [heq] at hi
  have hh := hi.unique (hasDerivAt_const t (1 : ℝ))
  have hinner : ⟪v, f t⟫_ℝ = ⟪f t, v⟫_ℝ := real_inner_comm _ _
  rw [hinner] at hh
  linarith

/-- The actual sphere event basepoint. -/
def eventBase (H : CrossingHomotopy K L) : E4 := H.family 0 H.first

@[simp] theorem eventBase_norm (H : CrossingHomotopy K L) : ‖eventBase H‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (H.family 0 H.first).property

theorem event_tangent_orthogonality (H : CrossingHomotopy K L) :
    ⟪eventBase H, H.firstTangent⟫_ℝ = 0 ∧
    ⟪eventBase H, H.secondTangent⟫_ℝ = 0 ∧
    ⟪eventBase H, H.firstVelocity⟫_ℝ = 0 ∧
    ⟪eventBase H, H.secondVelocity⟫_ℝ = 0 := by
  have norm_curve (f : ℝ → Circle) : ∀ s, ‖(H.family 0 (f s) : E4)‖ = 1 :=
    fun s => mem_sphere_zero_iff_norm.mp (H.family 0 (f s)).property
  have norm_time (z : Circle) : ∀ t, ‖(H.family t z : E4)‖ = 1 :=
    fun t => mem_sphere_zero_iff_norm.mp (H.family t z).property
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [eventBase, H.firstCurve_zero] using
      inner_deriv_eq_zero H.firstTangent_deriv (norm_curve H.firstCurve)
  · simpa [eventBase, H.secondCurve_zero, ← H.double_point] using
      inner_deriv_eq_zero H.secondTangent_deriv (norm_curve H.secondCurve)
  · exact inner_deriv_eq_zero H.firstVelocity_deriv (norm_time H.first)
  · simpa [eventBase, ← H.double_point] using
      inner_deriv_eq_zero H.secondVelocity_deriv (norm_time H.second)

/-- Four literal derivatives in first-sheet `(time,curve)` then second-sheet order. -/
def eventVectors (H : CrossingHomotopy K L) : Fin 4 → E4 :=
  ![(1 / 8 : ℝ) • eventBase H + (3 / 4 : ℝ) • H.firstVelocity,
    (3 / 4 : ℝ) • H.firstTangent,
    (1 / 8 : ℝ) • eventBase H + (3 / 4 : ℝ) • H.secondVelocity,
    (3 / 4 : ℝ) • H.secondTangent]

theorem eventVectors_first_time (H : CrossingHomotopy K L) :
    HasDerivAt (fun t => trace H (t, H.first)) (eventVectors H 0) 0 := by
  convert! (radius_hasDerivAt 0).smul H.firstVelocity_deriv using 1
  simp [eventVectors, eventBase, add_comm]

theorem eventVectors_first_curve (H : CrossingHomotopy K L) :
    HasDerivAt (fun s => trace H (0, H.firstCurve s)) (eventVectors H 1) 0 := by
  convert! H.firstTangent_deriv.const_smul (3 / 4 : ℝ) using 1
  simp [trace, ambientFamily]
  funext s
  rfl

theorem eventVectors_second_time (H : CrossingHomotopy K L) :
    HasDerivAt (fun t => trace H (t, H.second)) (eventVectors H 2) 0 := by
  convert! (radius_hasDerivAt 0).smul H.secondVelocity_deriv using 1
  simp [eventVectors, eventBase, ← H.double_point, add_comm]

theorem eventVectors_second_curve (H : CrossingHomotopy K L) :
    HasDerivAt (fun s => trace H (0, H.secondCurve s)) (eventVectors H 3) 0 := by
  convert! H.secondTangent_deriv.const_smul (3 / 4 : ℝ) using 1
  simp [trace, ambientFamily]
  funext s
  rfl

/-- The actual derivative directions on the two trace sheets are independent in `ℝ⁴`.
The radial component supplies the fourth direction; all sphere derivatives are
proved orthogonal to that component by `event_tangent_orthogonality`. -/
theorem eventVectors_linearIndependent (H : CrossingHomotopy K L) :
    LinearIndependent ℝ (eventVectors H) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hc' :
      c 0 • ((1 / 8 : ℝ) • eventBase H + (3 / 4 : ℝ) • H.firstVelocity) +
      c 1 • ((3 / 4 : ℝ) • H.firstTangent) +
      c 2 • ((1 / 8 : ℝ) • eventBase H + (3 / 4 : ℝ) • H.secondVelocity) +
      c 3 • ((3 / 4 : ℝ) • H.secondTangent) = 0 := by
    simpa [Fin.sum_univ_succ, eventVectors, add_assoc] using hc
  obtain ⟨ha, hb, hv, hw⟩ := event_tangent_orthogonality H
  have hn : ⟪eventBase H, eventBase H⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, eventBase_norm]
    norm_num
  have hr := congrArg (fun x : E4 => ⟪eventBase H, x⟫_ℝ) hc'
  simp only [inner_add_right, real_inner_smul_right, inner_zero_right,
    ha, hb, hv, hw, hn, mul_zero, add_zero, mul_one] at hr
  have h2 : c 2 = -c 0 := by linarith
  have h3 :
      (c 1 * (3 / 4 : ℝ)) • H.firstTangent +
      (c 3 * (3 / 4 : ℝ)) • H.secondTangent +
      (c 0 * (3 / 4 : ℝ)) • (H.firstVelocity - H.secondVelocity) = 0 := by
    calc
      _ = c 0 • ((1 / 8 : ℝ) • eventBase H + (3 / 4 : ℝ) • H.firstVelocity) +
          c 1 • ((3 / 4 : ℝ) • H.firstTangent) +
          (-c 0) • ((1 / 8 : ℝ) • eventBase H + (3 / 4 : ℝ) • H.secondVelocity) +
          c 3 • ((3 / 4 : ℝ) • H.secondTangent) := by module
      _ = 0 := by simpa only [h2] using hc'
  have hsum : ∑ j : Fin 3,
      (![c 1 * (3 / 4 : ℝ), c 3 * (3 / 4 : ℝ), c 0 * (3 / 4 : ℝ)] : Fin 3 → ℝ) j •
      (![H.firstTangent, H.secondTangent, H.firstVelocity - H.secondVelocity] : Fin 3 → E4) j
      = 0 := by
    simpa [Fin.sum_univ_succ, add_assoc] using h3
  have hcoeff := Fintype.linearIndependent_iff.mp H.transverse _ hsum
  have h0 : c 0 = 0 := by have hh := hcoeff 2; simp at hh; linarith
  have h1 : c 1 = 0 := by have hh := hcoeff 0; simp at hh; linarith
  have h3' : c 3 = 0 := by have hh := hcoeff 1; simp at hh; linarith
  have h2' : c 2 = 0 := by rw [h2, h0, neg_zero]
  fin_cases i <;> assumption

/-- Every actual ambient differential of the sphere family is tangent to the sphere. -/
theorem ambientFamily_deriv_orthogonal (H : CrossingHomotopy K L)
    (p : ℝ × Circle) (v : TangentSpace cylinderModel p) :
    ⟪ambientFamily H p, mvfderiv cylinderModel (ambientFamily H) p v⟫_ℝ = 0 := by
  have hfamily := (H.smooth p).mdifferentiableAt (by simp)
  have hcoe := (contMDiff_coe_sphere (m := ∞) (n := 3) (H.family p.1 p.2)).mdifferentiableAt (by simp)
  have hcomp : mvfderiv cylinderModel (ambientFamily H) p =
      (mvfderiv (𝓡 3) (Subtype.val : S3 → E4) (H.family p.1 p.2)).comp
        (mfderiv cylinderModel (𝓡 3) (fun q : ℝ × Circle => H.family q.1 q.2) p) :=
    mvfderiv_comp p hcoe hfamily
  rw [hcomp]
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mp
  dsimp only [ambientFamily]
  rw [← range_mvfderiv_subtypeVal (n := 3) (H.family p.1 p.2)]
  exact ⟨_, rfl⟩

/-- The real radial derivative depends only on the actual time tangent coordinate. -/
theorem radius_mvfderiv_apply (p : ℝ × Circle) (v : TangentSpace cylinderModel p) :
    mvfderiv cylinderModel (fun q : ℝ × Circle => radius q.1) p v = (1 / 8 : ℝ) * v.1 := by
  have hr := (radius_hasDerivAt p.1).differentiableAt.mdifferentiableAt
  change mvfderiv cylinderModel (radius ∘ Prod.fst) p v = _
  rw [mvfderiv_comp p hr mdifferentiableAt_fst, mvfderiv_eq_fderiv,
    (radius_hasDerivAt p.1).hasFDerivAt.fderiv]
  simp [mfderiv_fst, NormedSpace.fromTangentSpace, tangentSpaceCastModel]
  change v.1 * (8 : ℝ)⁻¹ = (8 : ℝ)⁻¹ * v.1
  exact mul_comm _ _

/-- The ambient trace differential, with its explicit nonzero radial component. -/
theorem trace_mvfderiv_apply (H : CrossingHomotopy K L)
    (p : ℝ × Circle) (v : TangentSpace cylinderModel p) :
    mvfderiv cylinderModel (trace H) p v =
      radius p.1 • mvfderiv cylinderModel (ambientFamily H) p v +
        ((1 / 8 : ℝ) * v.1) • ambientFamily H p := by
  have hr : MDifferentiableAt cylinderModel 𝓘(ℝ, ℝ)
      (fun q : ℝ × Circle => radius q.1) p := by
    exact (radius_hasDerivAt p.1).differentiableAt.mdifferentiableAt.comp p mdifferentiableAt_fst
  have hf := ((ambientFamily_smooth H) p).mdifferentiableAt (by simp)
  change mvfderiv cylinderModel (fun q : ℝ × Circle => radius q.1 • ambientFamily H q) p v = _
  rw [mvfderiv_fun_smul hr hf]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, radius_mvfderiv_apply]

/-- The radial pairing detects exactly the time component of a trace tangent. -/
theorem trace_deriv_radial_pairing (H : CrossingHomotopy K L)
    (p : ℝ × Circle) (v : TangentSpace cylinderModel p) :
    ⟪ambientFamily H p, mvfderiv cylinderModel (trace H) p v⟫_ℝ = (1 / 8 : ℝ) * v.1 := by
  rw [trace_mvfderiv_apply, inner_add_right, real_inner_smul_right,
    ambientFamily_deriv_orthogonal, real_inner_smul_right, real_inner_self_eq_norm_sq,
    ambientFamily_norm]
  ring

/-- Restricting a product tangent with zero time component gives the actual spatial derivative. -/
theorem ambientFamily_mvfderiv_zero_time (H : CrossingHomotopy K L)
    (p : ℝ × Circle) (v : TangentSpace cylinderModel p) (ht : v.1 = 0) :
    mvfderiv cylinderModel (ambientFamily H) p v =
      mvfderiv (𝓡 1) (fun z : Circle => (H.family p.1 z : E4)) p.2 v.2 := by
  have hf := ((ambientFamily_smooth H) p).mdifferentiableAt (by simp)
  unfold mvfderiv
  simp only [ContinuousLinearMap.comp_apply]
  rw [mfderiv_prod_eq_add_apply hf, ht, map_zero, zero_add]
  rfl

/-- Sphere inclusion preserves the supplied actual spatial immersion. -/
theorem ambientFamily_spatial_deriv_injective (H : CrossingHomotopy K L)
    (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) (z : Circle) :
    Injective (mvfderiv (𝓡 1) (fun w : Circle => (H.family t w : E4)) z) := by
  have hfamily := (H.regular t ht z).mdifferentiableAt
  have hcoe := (contMDiff_coe_sphere (m := ∞) (n := 3) (H.family t z)).mdifferentiableAt (by simp)
  change Injective (mvfderiv (𝓡 1) ((Subtype.val : S3 → E4) ∘ H.family t) z)
  rw [mvfderiv_comp z hcoe hfamily]
  exact (injective_mvfderiv_subtypeVal_sphere (n := 3) (H.family t z)).comp
    (H.regular t ht z).mfderiv_injective

/-- The actual two-dimensional trace differential is injective throughout the closed cylinder. -/
theorem trace_mvfderiv_injective (H : CrossingHomotopy K L)
    (p : ℝ × Circle) (hp : p.1 ∈ Icc (-1 : ℝ) 1) :
    Injective (mvfderiv cylinderModel (trace H) p) := by
  have hker : ∀ v : TangentSpace cylinderModel p,
      mvfderiv cylinderModel (trace H) p v = 0 → v = 0 := by
    intro v hv
    have htime := trace_deriv_radial_pairing H p v
    rw [hv, inner_zero_right] at htime
    have ht : v.1 = 0 := by linarith
    have hspace : mvfderiv (𝓡 1) (fun z : Circle => (H.family p.1 z : E4)) p.2 v.2 = 0 := by
      rw [trace_mvfderiv_apply, ht, mul_zero, zero_smul, add_zero,
        ambientFamily_mvfderiv_zero_time H p v ht] at hv
      exact (smul_eq_zero_iff_right (ne_of_gt (radius_pos hp))).mp hv
    have hs : v.2 = 0 :=
      ambientFamily_spatial_deriv_injective H p.1 hp p.2 (by simpa using hspace)
    exact Prod.ext ht hs
  intro u v huv
  have hz : mvfderiv cylinderModel (trace H) p (u - v) = 0 := by
    rw [map_sub, huv, sub_self]
  exact sub_eq_zero.mp (hker (u - v) hz)

/-- The radial trace is an actual differential immersion, not a record of a putative disk. -/
theorem trace_isDiffImmersionAt (H : CrossingHomotopy K L)
    (p : ℝ × Circle) (hp : p.1 ∈ Icc (-1 : ℝ) 1) :
    IsDiffImmersionAt cylinderModel 𝓘(ℝ, E4) (trace H) p := by
  apply IsDiffImmersionAt.of_injective_of_finiteDimensional
  intro u v huv
  apply trace_mvfderiv_injective H p hp
  exact congrArg (NormedSpace.fromTangentSpace (trace H p)) huv

/-- An actual curve derivative belongs to the range of the actual cylinder differential. -/
theorem curve_deriv_mem_trace_range (H : CrossingHomotopy K L)
    {γ : ℝ → ℝ × Circle} (hγ : ContMDiff 𝓘(ℝ, ℝ) cylinderModel ∞ γ)
    {p : ℝ × Circle} (hγ0 : γ 0 = p) {v : E4}
    (hv : HasDerivAt (fun s => trace H (γ s)) v 0) :
    v ∈ (mvfderiv cylinderModel (trace H) p).range := by
  subst p
  refine ⟨mfderiv 𝓘(ℝ, ℝ) cylinderModel γ 0 (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)), ?_⟩
  have hf := ((trace_smooth H) (γ 0)).mdifferentiableAt (by simp)
  have hg := (hγ 0).mdifferentiableAt (by simp)
  have hcomp := congrArg (fun T => T (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)))
    (mvfderiv_comp 0 hf hg)
  have hd : fderiv ℝ (trace H ∘ γ) 0 = ContinuousLinearMap.toSpanSingleton ℝ v := by
    convert! hv.hasFDerivAt.fderiv using 1
  rw [mvfderiv_eq_fderiv, hd] at hcomp
  simpa [NormedSpace.fromTangentSpace, tangentSpaceCastModel] using hcomp.symm

/-- The four witnessed vectors lie in the actual two sheet tangent ranges. -/
theorem eventVectors_mem_sheet_ranges (H : CrossingHomotopy K L) :
    (eventVectors H 0 ∈ (mvfderiv cylinderModel (trace H) (0, H.first)).range) ∧
    (eventVectors H 1 ∈ (mvfderiv cylinderModel (trace H) (0, H.first)).range) ∧
    (eventVectors H 2 ∈ (mvfderiv cylinderModel (trace H) (0, H.second)).range) ∧
    (eventVectors H 3 ∈ (mvfderiv cylinderModel (trace H) (0, H.second)).range) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact curve_deriv_mem_trace_range H
      (contMDiff_id.prodMk contMDiff_const) rfl (eventVectors_first_time H)
  · exact curve_deriv_mem_trace_range H
      (contMDiff_const.prodMk H.firstCurve_smooth)
      (by simp [H.firstCurve_zero]) (eventVectors_first_curve H)
  · exact curve_deriv_mem_trace_range H
      (contMDiff_id.prodMk contMDiff_const) rfl (eventVectors_second_time H)
  · exact curve_deriv_mem_trace_range H
      (contMDiff_const.prodMk H.secondCurve_smooth)
      (by simp [H.secondCurve_zero]) (eventVectors_second_curve H)

/-- The two actual tangent planes at the unique double image span real four-space. -/
theorem trace_event_transverse (H : CrossingHomotopy K L) :
    (mvfderiv cylinderModel (trace H) (0, H.first)).range ⊔
      (mvfderiv cylinderModel (trace H) (0, H.second)).range = ⊤ := by
  have hspan : Submodule.span ℝ (Set.range (eventVectors H)) = ⊤ :=
    (eventVectors_linearIndependent H).span_eq_top_of_card_eq_finrank
      (by simp)
  apply top_unique
  rw [← hspan]
  apply Submodule.span_le.mpr
  rintro x ⟨i, rfl⟩
  obtain ⟨h0, h1, h2, h3⟩ := eventVectors_mem_sheet_ranges H
  fin_cases i
  · exact Submodule.mem_sup_left h0
  · exact Submodule.mem_sup_left h1
  · exact Submodule.mem_sup_right h2
  · exact Submodule.mem_sup_right h3

/-- Every distinct coincident pair of trace sheets meets transversely in actual four-space. -/
theorem trace_transverse_of_eq (H : CrossingHomotopy K L) (p q : ℝ × Circle)
    (hp : p.1 ∈ Icc (-1 : ℝ) 1) (hq : q.1 ∈ Icc (-1 : ℝ) 1)
    (hpq : p ≠ q) (heq : trace H p = trace H q) :
    (mvfderiv cylinderModel (trace H) p).range ⊔
      (mvfderiv cylinderModel (trace H) q).range = ⊤ := by
  rcases (trace_eq_iff H p q hp hq).mp heq with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (hpq h).elim
  · exact trace_event_transverse H
  · simpa only [sup_comm] using trace_event_transverse H

@[simp] theorem eventImage_norm (H : CrossingHomotopy K L) : ‖eventImage H‖ = 3 / 4 := by
  unfold eventImage
  rw [trace_norm H (0, H.first) (by constructor <;> norm_num), radius_zero]

end KnotHolonomy.Geometry.CrossingTrace









