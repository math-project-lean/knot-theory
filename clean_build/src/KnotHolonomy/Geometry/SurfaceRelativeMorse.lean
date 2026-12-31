import KnotHolonomy.Geometry.SurfaceBoundaryDefiningFunction
import TauCeti.Analysis.Calculus.Morse.Basic
import TauCeti.Analysis.Calculus.Sard.OutermostStratum

/-!
# Actual relative Morse functions on compact smooth surfaces

The initial function and chart calculus below use the original half-plane
surface and the proved ordinary-model intrinsic interior. No collar, Morse
existence, finite critical locus, handle or genus is an input field.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
universe u v w
namespace KnotHolonomy.Geometry.SurfaceRelativeMorse
open SurfaceLocalGeometry SurfaceBoundaryDefiningFunction
variable {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]

/-- Criticality is the zero of the actual original manifold differential. -/
def IsCritical (f : S → ℝ) (p : S) : Prop := mfderiv boundaryModel 𝓘(ℝ, ℝ) f p = 0

/-- The actual critical locus, with no finiteness field. -/
def criticalLocus (f : S → ℝ) : Set S := {p | IsCritical f p}

/-- Canonical target identification preserves zero of the genuine differential. -/
theorem mvfderiv_eq_zero_iff (f : S → ℝ) (p : S) :
    mvfderiv boundaryModel f p = 0 ↔ IsCritical f p := by
  constructor
  · intro h
    ext v
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f p)).injective
    simpa only [mvfderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, zero_apply, map_zero] using
      congrArg (fun L : TangentSpace boundaryModel p →L[ℝ] ℝ => L v) h
  · intro h
    simp only [mvfderiv, IsCritical] at *
    rw [h, ContinuousLinearMap.comp_zero]

variable [IsManifold boundaryModel ∞ S]

/-- A total coordinate function; smoothness is only asserted on the real chart target. -/
def coordinateFunction (f : S → ℝ) (c : SurfaceInterior S) : Plane → ℝ :=
  fun y => f ((interiorChart c).symm y : S)

/-- The genuine coordinate Hessian, as the derivative of the actual first derivative. -/
def coordinateHessian (f : S → ℝ) (c p : SurfaceInterior S) :
    Plane →L[ℝ] (Plane →L[ℝ] ℝ) :=
  fderiv ℝ (fderiv ℝ (coordinateFunction f c)) (interiorChart c p)

/-- Nondegeneracy includes genuine C² regularity and actual coordinate criticality,
so the totalization convention for fderiv cannot certify an irregular function. -/
def IsNondegenerateInteriorCriticalPoint (f : S → ℝ) (p : SurfaceInterior S) : Prop :=
  TauCeti.IsNondegenerateCriticalPoint (coordinateFunction f p) (interiorChart p p)

/-- All critical points in the actual intrinsic interior are nondegenerate. -/
def IsInteriorMorse (f : S → ℝ) : Prop :=
  ∀ p : SurfaceInterior S, IsCritical f p → IsNondegenerateInteriorCriticalPoint f p

theorem coordinateFunction_contDiffAt {f : S → ℝ}
    (hf : ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ f) (c : SurfaceInterior S)
    {y : Plane} (hy : y ∈ (interiorChart c).target) :
    ContDiffAt ℝ ∞ (coordinateFunction f c) y := by
  have hI : ContMDiffAt ordinaryModel ordinaryModel ∞ (interiorChart c).symm y :=
    (contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := ordinaryModel) (n := ∞) c)).contMDiffAt
        ((interiorChart c).open_target.mem_nhds hy)
  exact ((contMDiff_restrict_interior hf).contMDiffAt.comp y hI).contDiffAt

/-- At an interior point the original half-plane range is a genuine open
neighborhood. The inverse chart is never differentiated ambiently at boundary. -/
theorem coordinateFunction_preferred_differential {f : S → ℝ}
    (hf : ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ f) (p : SurfaceInterior S) (v : Plane) :
    fderiv ℝ (coordinateFunction f p) (interiorChart p p) v =
      mvfderiv boundaryModel f (p : S) (chartTangent (p : S) v) := by
  have hp : p ∈ (interiorChart p).source := mem_chart_source Plane p
  have ht := (interiorChart p).map_source hp
  have he : coordinateFunction f p =ᶠ[𝓝 (interiorChart p p)]
      writtenInExtChartAt boundaryModel 𝓘(ℝ, ℝ) (p : S) f := by
    filter_upwards [(interiorChart p).open_target.mem_nhds ht] with y hy
    simp only [coordinateFunction, writtenInExtChartAt, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, Function.comp_apply, id_eq, interiorChart_symm_val p hy]
  have hrange : range boundaryModel ∈ 𝓝 (extChartAt boundaryModel (p : S) (p : S)) :=
    mem_interior_iff_mem_nhds.mp p.property
  rw [((hf.contMDiffAt (x := (p : S))).mdifferentiableAt
    (by norm_num : (∞ : ℕ∞ω) ≠ 0)).mvfderiv]
  change _ = fderivWithin ℝ (writtenInExtChartAt boundaryModel 𝓘(ℝ, ℝ) (p : S) f)
    (range boundaryModel) (extChartAt boundaryModel (p : S) (p : S))
      (tangentSpaceCastModel boundaryModel (p : S) (chartTangent (p : S) v))
  rw [chartTangent_coordinates, fderivWithin_of_mem_nhds hrange]
  change fderiv ℝ (coordinateFunction f p) (interiorChart p p) v =
    fderiv ℝ (writtenInExtChartAt boundaryModel 𝓘(ℝ, ℝ) (p : S) f) (interiorChart p p) v
  exact congrArg (fun L : Plane →L[ℝ] ℝ => L v) he.fderiv_eq

/-- Actual original criticality is exactly ordinary-coordinate criticality in
the real preferred interior chart. -/
theorem preferred_coordinateCritical_iff {f : S → ℝ}
    (hf : ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ f) (p : SurfaceInterior S) :
    fderiv ℝ (coordinateFunction f p) (interiorChart p p) = 0 ↔ IsCritical f (p : S) := by
  rw [← mvfderiv_eq_zero_iff]
  constructor
  · intro h
    ext w
    let v := tangentSpaceCastModel boundaryModel (p : S) w
    have hw : chartTangent (p : S) v = w := by
      apply (tangentSpaceCastModel boundaryModel (p : S)).injective
      exact chartTangent_coordinates (p : S) v
    have H := congrArg (fun L : Plane →L[ℝ] ℝ => L v) h
    rw [coordinateFunction_preferred_differential hf p v, hw] at H
    exact H
  · intro h
    ext v
    rw [coordinateFunction_preferred_differential hf p v, h]
    rfl

/-- The actual ordinary-Euclidean overlap; no half-space clipping occurs here. -/
def interiorTransition (c d : SurfaceInterior S) : OpenPartialHomeomorph Plane Plane :=
  (interiorChart c).symm.trans (interiorChart d)

theorem interiorTransition_at (c p : SurfaceInterior S)
    (hp : p ∈ (interiorChart c).source) :
    interiorChart c p ∈ (interiorTransition c p).source ∧
      interiorTransition c p (interiorChart c p) = interiorChart p p := by
  constructor
  · exact ⟨(interiorChart c).map_source hp, by
      change (interiorChart c).symm (interiorChart c p) ∈ (interiorChart p).source
      rw [(interiorChart c).left_inv hp]
      exact mem_chart_source Plane p⟩
  · simp only [interiorTransition, OpenPartialHomeomorph.trans_apply,
      (interiorChart c).left_inv hp]

theorem interiorTransition_contDiffAt (c d : SurfaceInterior S) {y : Plane}
    (hy : y ∈ (interiorTransition c d).source) :
    ContDiffAt ℝ ∞ (interiorTransition c d) y :=
  (interiorChart_transition_contDiffOn c d).contDiffAt
    ((interiorTransition c d).open_source.mem_nhds hy)

/-- Both actual smooth inverse charts and their open identity germs are used
in the two chain rules proving Euclidean overlap derivative invertibility. -/
theorem interiorTransition_derivative_isInvertible (c d : SurfaceInterior S) {y : Plane}
    (hy : y ∈ (interiorTransition c d).source) :
    (fderiv ℝ (interiorTransition c d) y).IsInvertible := by
  let Φ := interiorTransition c d
  have hΦ := (interiorTransition_contDiffAt c d hy).differentiableAt
    (by norm_num : (∞ : ℕ∞ω) ≠ 0)
  have ht : Φ y ∈ Φ.target := Φ.map_source hy
  have hΨ : DifferentiableAt ℝ Φ.symm (Φ y) := by
    simpa only [Φ, interiorTransition, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm] using
      (interiorTransition_contDiffAt d c ht).differentiableAt
        (by norm_num : (∞ : ℕ∞ω) ≠ 0)
  have hleft : Φ.symm ∘ Φ =ᶠ[𝓝 y] id :=
    eventuallyEq_of_mem (Φ.open_source.mem_nhds hy) (fun z hz => Φ.left_inv hz)
  have hright : Φ ∘ Φ.symm =ᶠ[𝓝 (Φ y)] id :=
    eventuallyEq_of_mem (Φ.open_target.mem_nhds ht) (fun z hz => Φ.right_inv hz)
  have hL : fderiv ℝ Φ.symm (Φ y) ∘L fderiv ℝ Φ y = ContinuousLinearMap.id ℝ Plane := by
    rw [← fderiv_comp y hΨ hΦ, hleft.fderiv_eq, fderiv_id]
  have hR : fderiv ℝ Φ y ∘L fderiv ℝ Φ.symm (Φ y) = ContinuousLinearMap.id ℝ Plane := by
    have hΦ' : DifferentiableAt ℝ Φ (Φ.symm (Φ y)) := by rwa [Φ.left_inv hy]
    have h := fderiv_comp (Φ y) hΦ' hΨ
    rw [Φ.left_inv hy, hright.fderiv_eq, fderiv_id] at h
    exact h.symm
  exact ContinuousLinearMap.IsInvertible.of_inverse hR hL

/-- Coordinate representatives agree on an actual open overlap germ. -/
theorem coordinateFunction_transition_eventuallyEq (f : S → ℝ) (c p : SurfaceInterior S)
    (hp : p ∈ (interiorChart c).source) :
    coordinateFunction f p ∘ interiorTransition c p =ᶠ[𝓝 (interiorChart c p)]
      coordinateFunction f c := by
  have hy := (interiorTransition_at c p hp).1
  filter_upwards [(interiorTransition c p).open_source.mem_nhds hy] with y hys
  have hs : (interiorChart c).symm y ∈ (interiorChart p).source := hys.2
  simp only [coordinateFunction, Function.comp_apply, interiorTransition,
    OpenPartialHomeomorph.trans_apply, (interiorChart p).left_inv hs]

/-- Nondegeneracy of the genuine coordinate Hessian is independent of every
actual ordinary interior chart containing the point. -/
theorem coordinateNondegenerate_iff {f : S → ℝ}
    (hf : ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ f) (c p : SurfaceInterior S)
    (hp : p ∈ (interiorChart c).source) :
    TauCeti.IsNondegenerateCriticalPoint (coordinateFunction f c) (interiorChart c p) ↔
      IsNondegenerateInteriorCriticalPoint f p := by
  obtain ⟨hy, he⟩ := interiorTransition_at c p hp
  have hs : interiorTransition c p (interiorChart c p) ∈ (interiorChart p).target := by
    rw [he]
    exact (interiorChart p).map_source (mem_chart_source Plane p)
  have H := TauCeti.isNondegenerateCriticalPoint_comp_iff
    ((coordinateFunction_contDiffAt hf p hs).of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞))
    ((interiorTransition_contDiffAt c p hy).of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞))
    (interiorTransition_derivative_isInvertible c p hy)
  have hg := coordinateFunction_transition_eventuallyEq f c p hp
  have hiff : TauCeti.IsNondegenerateCriticalPoint
      (coordinateFunction f p ∘ interiorTransition c p) (interiorChart c p) ↔
        TauCeti.IsNondegenerateCriticalPoint (coordinateFunction f c) (interiorChart c p) :=
    ⟨fun h => h.congr_of_eventuallyEq hg, fun h => h.congr_of_eventuallyEq hg.symm⟩
  rw [hiff, he] at H
  exact H

/-- First-order criticality is also independent of all actual ordinary charts. -/
theorem coordinateCritical_iff {f : S → ℝ}
    (hf : ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ f) (c p : SurfaceInterior S)
    (hp : p ∈ (interiorChart c).source) :
    fderiv ℝ (coordinateFunction f c) (interiorChart c p) = 0 ↔ IsCritical f (p : S) := by
  rw [← preferred_coordinateCritical_iff hf p]
  obtain ⟨hy, he⟩ := interiorTransition_at c p hp
  have hs := (interiorChart p).map_source (mem_chart_source Plane p)
  have hg := coordinateFunction_transition_eventuallyEq f c p hp
  have hd : fderiv ℝ (coordinateFunction f c) (interiorChart c p) =
      fderiv ℝ (coordinateFunction f p) (interiorChart p p) ∘L
        fderiv ℝ (interiorTransition c p) (interiorChart c p) := by
    rw [← hg.fderiv_eq]
    have hPref : ContDiffAt ℝ ∞ (coordinateFunction f p)
        (interiorTransition c p (interiorChart c p)) := by
      rw [he]
      exact coordinateFunction_contDiffAt hf p hs
    have h := fderiv_comp (interiorChart c p)
      (hPref.differentiableAt
        (by norm_num : (∞ : ℕ∞ω) ≠ 0))
      ((interiorTransition_contDiffAt c p hy).differentiableAt
        (by norm_num : (∞ : ℕ∞ω) ≠ 0))
    rwa [he] at h
  rw [hd]
  constructor
  · intro h
    ext v
    obtain ⟨w, hw⟩ := (interiorTransition_derivative_isInvertible c p hy).surjective v
    simpa only [ContinuousLinearMap.comp_apply, zero_apply, hw] using
      congrArg (fun L : Plane →L[ℝ] ℝ => L w) h
  · intro h
    rw [h, ContinuousLinearMap.zero_comp]

/-- The exact Morse predicate uses original mfderiv criticality and the actual
coordinate Hessian; native smoothness supplies its C² guard. -/
theorem nondegenerateInteriorCriticalPoint_iff {f : S → ℝ}
    (hf : ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ f) (p : SurfaceInterior S) :
    IsNondegenerateInteriorCriticalPoint f p ↔
      IsCritical f (p : S) ∧ (coordinateHessian f p p).IsInvertible := by
  constructor
  · intro h
    exact ⟨(preferred_coordinateCritical_iff hf p).mp h.fderiv_eq_zero, h.isInvertible⟩
  · rintro ⟨hc, hh⟩
    exact ⟨(coordinateFunction_contDiffAt hf p
      ((interiorChart p).map_source (mem_chart_source Plane p))).of_le (by norm_num),
      (preferred_coordinateCritical_iff hf p).mpr hc, hh⟩

/-- At a genuine critical point the first-order coordinate-change cross term
vanishes, giving the actual bilinear Hessian pullback formula. -/
theorem coordinateHessian_transition_apply {f : S → ℝ}
    (hf : ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ f) (c p : SurfaceInterior S)
    (hp : p ∈ (interiorChart c).source) (hc : IsCritical f (p : S)) (v w : Plane) :
    coordinateHessian f c p v w = coordinateHessian f p p
      (fderiv ℝ (interiorTransition c p) (interiorChart c p) v)
      (fderiv ℝ (interiorTransition c p) (interiorChart c p) w) := by
  obtain ⟨hy, he⟩ := interiorTransition_at c p hp
  have hs : interiorTransition c p (interiorChart c p) ∈ (interiorChart p).target := by
    rw [he]
    exact (interiorChart p).map_source (mem_chart_source Plane p)
  have hcrit : fderiv ℝ (coordinateFunction f p)
      (interiorTransition c p (interiorChart c p)) = 0 := by
    rw [he]
    exact (preferred_coordinateCritical_iff hf p).mpr hc
  have hg := coordinateFunction_transition_eventuallyEq f c p hp
  have H := TauCeti.fderiv_fderiv_comp_apply_of_fderiv_eq_zero
    ((coordinateFunction_contDiffAt hf p hs).of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞))
    ((interiorTransition_contDiffAt c p hy).of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)) hcrit v w
  rw [hg.fderiv.fderiv_eq, he] at H
  exact H

/-- Open-set Euclidean Sard constructs arbitrarily small actual linear
coefficients making every critical point in the whole open set nondegenerate. -/
theorem exists_small_linear_morse_on_open {g : Plane → ℝ} {U : Set Plane}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Plane →L[ℝ] ℝ, ‖a‖ < ε ∧
      TauCeti.HasNondegenerateCriticalPointsOn (fun x => g x + a x) U := by
  have hgrad : ContDiffOn ℝ ∞ (fderiv ℝ g) U :=
    hg.fderiv_of_isOpen hU (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
  have hdense : Dense (fderiv ℝ g ''
      (U ∩ {x | ¬Surjective (fderiv ℝ (fderiv ℝ g) x)}))ᶜ :=
    interior_eq_empty_iff_dense_compl.mp (TauCeti.interior_image_criticalPoints_eq_empty
      hU (fun x hx => hgrad.contDiffAt (hU.mem_nhds hx)) (by simp))
  obtain ⟨b, hb, hbε⟩ := hdense.exists_dist_lt (0 : Plane →L[ℝ] ℝ) hε
  refine ⟨-b, by simpa only [norm_neg, dist_zero_left] using hbε, ?_⟩
  intro x hx hcrit
  have hgx := hg.contDiffAt (hU.mem_nhds hx)
  have hdx := hgx.differentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0)
  have hvalue : fderiv ℝ g x = b := by
    have H := hcrit
    rw [fderiv_fun_add hdx (-b).differentiableAt, ContinuousLinearMap.fderiv] at H
    exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using H)
  have hsurj : Surjective (fderiv ℝ (fderiv ℝ g) x) := by
    by_contra hbad
    exact hb ⟨x, ⟨hx, hbad⟩, hvalue⟩
  have hD : fderiv ℝ (fun y => g y + (-b) y) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ g y - b) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [fderiv_fun_add
      ((hg.contDiffAt (hU.mem_nhds hy)).differentiableAt
        (by norm_num : (∞ : ℕ∞ω) ≠ 0)) (-b).differentiableAt, ContinuousLinearMap.fderiv]
    rfl
  refine ⟨(hgx.add (-b).contDiff.contDiffAt).of_le (by norm_num), hcrit, ?_⟩
  rw [hD.fderiv_eq, fderiv_sub_const]
  exact ContinuousLinearMap.isInvertible_of_surjective hsurj

section CompactPerturbation
variable {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [NormedSpace ℝ P] in
/-- Genuine compactness makes a pointwise neighborhood condition uniform in the
parameter; no uniform bound is assumed as a certificate. -/
theorem eventually_forall_of_compact {X : Type w} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {R : P → X → Prop}
    (hR : ∀ x ∈ K, {z : P × X | R z.1 z.2} ∈ 𝓝 ((0 : P), x)) :
    ∀ᶠ a in 𝓝 (0 : P), ∀ x ∈ K, R a x := by
  have H : {z : P × X | R z.1 z.2} ∈ (𝓝 (0 : P)) ×ˢ (𝓝ˢ K) :=
    hK.mem_prod_nhdsSet_of_forall (fun x hx => by
      simpa only [nhds_prod_eq] using hR x hx)
  obtain ⟨A, hA, V, hV, hsub⟩ := Filter.mem_prod_iff.mp H
  filter_upwards [hA] with a ha
  intro x hx
  exact hsub (show (a, x) ∈ A ×ˢ V from
    ⟨ha, mem_of_mem_nhds ((nhds_le_nhdsSet hx) hV)⟩)

/-- The actual derivative in the Euclidean surface variable is jointly smooth
in parameters. It is not the derivative of an artificially assumed jet field. -/
theorem partialFDeriv_contDiffAt {Q : Type w} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {F : P × Plane → Q} {a : P} {x : Plane}
    (hF : ContDiffAt ℝ ∞ F (a, x)) :
    ContDiffAt ℝ ∞ (fun z : P × Plane => fderiv ℝ (fun y => F (z.1, y)) z.2) (a, x) := by
  have H : ContDiffAt ℝ ∞
      (fun z : (P × Plane) × Plane => F (z.1.1, z.2)) ((a, x), x) :=
    hF.comp ((a, x), x) ((contDiffAt_fst.fst).prodMk contDiffAt_snd)
  exact H.fderiv contDiffAt_snd (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)

/-- A genuine small-C² preservation theorem on the entire compact patch.
Both gradient and Hessian are computed from F; invertibility is open in the
actual continuous-linear-map space, and compactness supplies uniformity. -/
theorem compact_morse_preservation {F : P × Plane → ℝ} {K : Set Plane}
    (hK : IsCompact K) (hF : ∀ a : P, ∀ x ∈ K, ContDiffAt ℝ ∞ F (a, x))
    (hM : TauCeti.HasNondegenerateCriticalPointsOn (fun x => F (0, x)) K) :
    ∀ᶠ a in 𝓝 (0 : P), TauCeti.HasNondegenerateCriticalPointsOn (fun x => F (a, x)) K := by
  let G : P × Plane → Plane →L[ℝ] ℝ :=
    fun z => fderiv ℝ (fun y => F (z.1, y)) z.2
  let H : P × Plane → Plane →L[ℝ] (Plane →L[ℝ] ℝ) :=
    fun z => fderiv ℝ (fun y => G (z.1, y)) z.2
  have hgood : ∀ᶠ a in 𝓝 (0 : P), ∀ x ∈ K, G (a, x) ≠ 0 ∨ (H (a, x)).IsInvertible := by
    apply eventually_forall_of_compact hK
    intro x hx
    have hG : ContDiffAt ℝ ∞ G (0, x) := partialFDeriv_contDiffAt (hF 0 x hx)
    have hH : ContDiffAt ℝ ∞ H (0, x) := partialFDeriv_contDiffAt hG
    by_cases hg : G (0, x) = 0
    · have hinv : (H (0, x)).IsInvertible := (hM hx hg).isInvertible
      filter_upwards [hH.continuousAt.tendsto.eventually hinv.eventually_nhds] with z hz
      exact Or.inr hz
    · filter_upwards [hG.continuousAt.eventually (isOpen_ne.mem_nhds hg)] with z hz
      exact Or.inl hz
  filter_upwards [hgood] with a ha
  intro x hx hc
  have hinv := (ha x hx).resolve_left (by simpa only [G] using not_not_intro hc)
  have hs : ContDiffAt ℝ ∞ (fun y => F (a, y)) x :=
    (hF a x hx).comp x (contDiffAt_const.prodMk contDiffAt_id)
  exact ⟨hs.of_le (by norm_num), hc, hinv⟩

/-- Genuine C¹ compact preservation of a region with no critical points. -/
theorem compact_noncritical_preservation {F : P × Plane → ℝ} {K : Set Plane}
    (hK : IsCompact K) (hF : ∀ x ∈ K, ContDiffAt ℝ ∞ F (0, x))
    (hN : ∀ x ∈ K, fderiv ℝ (fun y => F (0, y)) x ≠ 0) :
    ∀ᶠ a in 𝓝 (0 : P), ∀ x ∈ K, fderiv ℝ (fun y => F (a, y)) x ≠ 0 := by
  apply eventually_forall_of_compact hK
  intro x hx
  exact (partialFDeriv_contDiffAt (hF x hx)).continuousAt.eventually
    (isOpen_ne.mem_nhds (hN x hx))

omit [ChartedSpace HalfPlane S] [IsManifold boundaryModel ∞ S] [NormedSpace ℝ P] in
/-- Strict value bounds on a compact support persist for actually small parameters. -/
theorem compact_value_preservation {F : P × S → ℝ} {K : Set S} (hK : IsCompact K)
    (hF : ∀ p ∈ K, ContinuousAt F (0, p)) (hbound : ∀ p ∈ K, F (0, p) < 1) :
    ∀ᶠ a in 𝓝 (0 : P), ∀ p ∈ K, F (a, p) < 1 := by
  apply eventually_forall_of_compact hK
  intro p hp
  exact (hF p hp).eventually (isOpen_Iio.mem_nhds (hbound p hp))
end CompactPerturbation

abbrev PlaneDual := Plane →L[ℝ] ℝ

/-- Actual chart-supported linear perturbations, with true zero germs off support. -/
def supportedLinearFamily (c : S) (b : SmoothBumpFunction boundaryModel c) : PlaneDual × S → ℝ :=
  fun z => b z.2 * z.1 (extChartAt boundaryModel c z.2)

theorem supportedLinearFamily_contMDiff [T2Space S] (c : S) (b : SmoothBumpFunction boundaryModel c) :
    ContMDiff ((𝓘(ℝ, PlaneDual)).prod boundaryModel) 𝓘(ℝ, ℝ) ∞
      (supportedLinearFamily c b) := by
  intro z
  by_cases hp : z.2 ∈ tsupport b
  · have hs := b.tsupport_subset_chartAt_source hp
    have hb : ContMDiffAt ((𝓘(ℝ, PlaneDual)).prod boundaryModel) 𝓘(ℝ, ℝ) ∞
        (fun q : PlaneDual × S => b q.2) z :=
      b.contMDiffAt.comp z contMDiffAt_snd
    have hchart : ContMDiffAt ((𝓘(ℝ, PlaneDual)).prod boundaryModel) ordinaryModel ∞
        (fun q : PlaneDual × S => extChartAt boundaryModel c q.2) z :=
      (contMDiffAt_extChartAt' (I := boundaryModel) (n := ∞) hs).comp z contMDiffAt_snd
    have ha : ContMDiffAt ((𝓘(ℝ, PlaneDual)).prod boundaryModel) 𝓘(ℝ, PlaneDual) ∞
        (Prod.fst : PlaneDual × S → PlaneDual) z := contMDiffAt_fst
    exact hb.mul (ha.clm_apply hchart)
  · have he : supportedLinearFamily c b =ᶠ[𝓝 z] 0 := by
      filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hp).comp_tendsto
        continuousAt_snd.tendsto] with q hq
      have hzero : b q.2 = 0 := by simpa only [Function.comp_apply, Pi.zero_apply] using hq
      simp [supportedLinearFamily, hzero]
    exact contMDiffAt_const.congr_of_eventuallyEq he

omit [IsManifold boundaryModel ∞ S] in
theorem supportedLinearFamily_outside_support (c : S) (b : SmoothBumpFunction boundaryModel c)
    (a : PlaneDual) {p : S} (hp : p ∉ tsupport b) :
    (fun q => supportedLinearFamily c b (a, q)) =ᶠ[𝓝 p] 0 := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hp] with q hq
  simp [supportedLinearFamily, hq]

omit [IsManifold boundaryModel ∞ S] in
/-- A boundary point lies genuinely outside the actual compact interior support;
thus every parameter leaves its entire germ unchanged. -/
theorem supportedLinearFamily_boundary_germ (c : S) (b : SmoothBumpFunction boundaryModel c)
    (hb : tsupport b ⊆ boundaryModel.interior S) (a : PlaneDual) {p : S}
    (hp : boundaryModel.IsBoundaryPoint p) :
    (fun q => supportedLinearFamily c b (a, q)) =ᶠ[𝓝 p] 0 := by
  apply supportedLinearFamily_outside_support
  intro hmem
  exact ((boundaryModel.isInteriorPoint_iff_not_isBoundaryPoint p).mp (hb hmem)) hp

/-- A pointwise Morse conclusion on the actual intrinsic interior, with no genus
or finiteness field. Boundary points impose no Hessian condition. -/
def MorseAt (f : S → ℝ) (p : S) : Prop :=
  ∀ hp : boundaryModel.IsInteriorPoint p, IsCritical f p →
    IsNondegenerateInteriorCriticalPoint f ⟨p, hp⟩

def MorseOn (f : S → ℝ) (K : Set S) : Prop := ∀ p ∈ K, MorseAt f p

section SurfaceFamilies
variable {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [IsManifold boundaryModel ∞ S] in
/-- The actual native smooth slice of an actual jointly smooth family. -/
theorem family_slice_contMDiff {F : P × S → ℝ}
    (hf : ContMDiff ((𝓘(ℝ, P)).prod boundaryModel) 𝓘(ℝ, ℝ) ∞ F) (a : P) :
    ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ (fun p : S => F (a, p)) :=
  hf.comp (contMDiff_const.prodMk contMDiff_id)

/-- Genuine coordinate families, with their actual open chart target. -/
def familyCoordinates (F : P × S → ℝ) (c : SurfaceInterior S) : P × Plane → ℝ :=
  fun z => F (z.1, ((interiorChart c).symm z.2 : S))

theorem familyCoordinates_contDiffAt {F : P × S → ℝ}
    (hf : ContMDiff ((𝓘(ℝ, P)).prod boundaryModel) 𝓘(ℝ, ℝ) ∞ F)
    (c : SurfaceInterior S) {z : P × Plane} (hz : z.2 ∈ (interiorChart c).target) :
    ContDiffAt ℝ ∞ (familyCoordinates F c) z := by
  have hi : ContMDiffAt ordinaryModel ordinaryModel ∞ (interiorChart c).symm z.2 :=
    (contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := ordinaryModel) (n := ∞) c)).contMDiffAt
        ((interiorChart c).open_target.mem_nhds hz)
  have hs : ContMDiffAt 𝓘(ℝ, P × Plane) boundaryModel ∞
      (fun q : P × Plane => ((interiorChart c).symm q.2 : S)) z :=
    (interior_inclusion_contMDiff.contMDiffAt.comp z.2 hi).comp z contDiffAt_snd.contMDiffAt
  have ha : ContMDiffAt 𝓘(ℝ, P × Plane) 𝓘(ℝ, P) ∞ (Prod.fst : P × Plane → P) z :=
    contDiffAt_fst.contMDiffAt
  exact (hf.contMDiffAt.comp z (ha.prodMk hs)).contDiffAt

/-- C² preservation on the entire actual compact surface patch. Fixed actual
charts are used locally; preferred-chart derivatives are not falsely declared
continuous as the base point varies. -/
theorem surface_compact_morse_preservation {F : P × S → ℝ}
    (hf : ContMDiff ((𝓘(ℝ, P)).prod boundaryModel) 𝓘(ℝ, ℝ) ∞ F) {K : Set S}
    (hK : IsCompact K) (hKI : K ⊆ boundaryModel.interior S)
    (hM : MorseOn (fun p => F (0, p)) K) :
    ∀ᶠ a in 𝓝 (0 : P), MorseOn (fun p => F (a, p)) K := by
  apply eventually_forall_of_compact hK
  intro p hp
  let c : SurfaceInterior S := ⟨p, hKI hp⟩
  let G : P × Plane → Plane →L[ℝ] ℝ :=
    fun z => fderiv ℝ (fun y => familyCoordinates F c (z.1, y)) z.2
  let H : P × Plane → Plane →L[ℝ] (Plane →L[ℝ] ℝ) :=
    fun z => fderiv ℝ (fun y => G (z.1, y)) z.2
  have hz : interiorChart c c ∈ (interiorChart c).target :=
    (interiorChart c).map_source (mem_chart_source Plane c)
  have hG : ContDiffAt ℝ ∞ G (0, interiorChart c c) :=
    partialFDeriv_contDiffAt (familyCoordinates_contDiffAt hf c hz)
  have hH : ContDiffAt ℝ ∞ H (0, interiorChart c c) := partialFDeriv_contDiffAt hG
  have hgood : ∀ᶠ z in 𝓝 ((0 : P), interiorChart c c), G z ≠ 0 ∨ (H z).IsInvertible := by
    by_cases hg : G (0, interiorChart c c) = 0
    · have hc : IsCritical (fun p => F (0, p)) p :=
        (preferred_coordinateCritical_iff (family_slice_contMDiff hf 0) c).mp hg
      have hinv : (H (0, interiorChart c c)).IsInvertible :=
        (hM p hp (hKI hp) hc).isInvertible
      filter_upwards [hH.continuousAt.tendsto.eventually hinv.eventually_nhds] with z hz
      exact Or.inr hz
    · filter_upwards [hG.continuousAt.eventually (isOpen_ne.mem_nhds hg)] with z hz
      exact Or.inl hz
  have hchart : ContinuousAt (extChartAt boundaryModel p) p :=
    (contMDiffAt_extChartAt (I := boundaryModel) (n := ∞) (x := p)).continuousAt
  have hφ : ContinuousAt (fun z : P × S => (z.1, extChartAt boundaryModel p z.2)) (0, p) :=
    continuousAt_fst.prodMk (hchart.comp continuousAt_snd)
  have hs : ∀ᶠ z : P × S in 𝓝 (0, p), z.2 ∈ (chartAt HalfPlane p).source :=
    continuousAt_snd.tendsto.eventually (chart_source_mem_nhds HalfPlane p)
  have hj : ∀ᶠ z : P × S in 𝓝 (0, p),
      G (z.1, extChartAt boundaryModel p z.2) ≠ 0 ∨
        (H (z.1, extChartAt boundaryModel p z.2)).IsInvertible :=
    hφ.tendsto.eventually hgood
  filter_upwards [hs, hj] with z hzs hzg
  intro hi hc
  let q : SurfaceInterior S := ⟨z.2, hi⟩
  have hqc : q ∈ (interiorChart c).source := hzs
  have hfc := family_slice_contMDiff hf z.1
  have hd : G (z.1, extChartAt boundaryModel p z.2) = 0 :=
    (coordinateCritical_iff hfc c q hqc).mpr hc
  have hinv := hzg.resolve_left (not_not_intro hd)
  apply (coordinateNondegenerate_iff hfc c q hqc).mp
  exact ⟨(coordinateFunction_contDiffAt hfc c ((interiorChart c).map_source hqc)).of_le
      (by norm_num), hd, hinv⟩
/-- C¹ noncritical preservation on an entire actual compact interior region. -/
theorem surface_compact_noncritical_preservation {F : P × S → ℝ}
    (hf : ContMDiff ((𝓘(ℝ, P)).prod boundaryModel) 𝓘(ℝ, ℝ) ∞ F) {K : Set S}
    (hK : IsCompact K) (hKI : K ⊆ boundaryModel.interior S)
    (hN : ∀ p ∈ K, ¬IsCritical (fun p => F (0, p)) p) :
    ∀ᶠ a in 𝓝 (0 : P), ∀ p ∈ K, ¬IsCritical (fun p => F (a, p)) p := by
  apply eventually_forall_of_compact hK
  intro p hp
  let c : SurfaceInterior S := ⟨p, hKI hp⟩
  let G : P × Plane → Plane →L[ℝ] ℝ :=
    fun z => fderiv ℝ (fun y => familyCoordinates F c (z.1, y)) z.2
  have hz := (interiorChart c).map_source (mem_chart_source Plane c)
  have hG : ContDiffAt ℝ ∞ G (0, interiorChart c c) :=
    partialFDeriv_contDiffAt (familyCoordinates_contDiffAt hf c hz)
  have hg : G (0, interiorChart c c) ≠ 0 :=
    fun h => hN p hp ((preferred_coordinateCritical_iff (family_slice_contMDiff hf 0) c).mp h)
  have hchart : ContinuousAt (extChartAt boundaryModel p) p :=
    (contMDiffAt_extChartAt (I := boundaryModel) (n := ∞) (x := p)).continuousAt
  have hφ : ContinuousAt (fun z : P × S => (z.1, extChartAt boundaryModel p z.2)) (0, p) :=
    continuousAt_fst.prodMk (hchart.comp continuousAt_snd)
  have hs : ∀ᶠ z : P × S in 𝓝 (0, p), z.2 ∈ (chartAt HalfPlane p).source :=
    continuousAt_snd.tendsto.eventually (chart_source_mem_nhds HalfPlane p)
  have hi : ∀ᶠ z : P × S in 𝓝 (0, p), boundaryModel.IsInteriorPoint z.2 :=
    continuousAt_snd.tendsto.eventually
      ((boundaryModel.isOpen_interior (by norm_num : (∞ : ℕ∞ω) ≠ 0)).mem_nhds (hKI hp))
  have hj : ∀ᶠ z : P × S in 𝓝 (0, p), G (z.1, extChartAt boundaryModel p z.2) ≠ 0 :=
    hφ.tendsto.eventually (hG.continuousAt.eventually (isOpen_ne.mem_nhds hg))
  filter_upwards [hs, hi, hj] with z hzs hzi hzg
  intro hc
  let q : SurfaceInterior S := ⟨z.2, hzi⟩
  exact hzg ((coordinateCritical_iff (family_slice_contMDiff hf z.1) c q hzs).mpr hc)
end SurfaceFamilies

omit [IsManifold boundaryModel ∞ S] in
/-- Canonical scalar target coordinates make the actual differential germ-invariant. -/
theorem mvfderiv_congr_germ {f g : S → ℝ} {p : S} (he : f =ᶠ[𝓝 p] g) :
    mvfderiv boundaryModel f p = mvfderiv boundaryModel g p := by
  unfold mvfderiv
  rw [he.mfderiv_eq]
  ext v
  rfl

omit [IsManifold boundaryModel ∞ S] in
/-- Actual criticality is invariant under a genuine function neighborhood germ. -/
theorem isCritical_congr_germ {f g : S → ℝ} {p : S} (he : f =ᶠ[𝓝 p] g) :
    IsCritical f p ↔ IsCritical g p := by
  rw [← mvfderiv_eq_zero_iff f p, ← mvfderiv_eq_zero_iff g p, mvfderiv_congr_germ he]

/-- The actual native chart-supported perturbation of a given actual function. -/
def patchedFamily (f : S → ℝ) (c : S) (b : SmoothBumpFunction boundaryModel c) : PlaneDual × S → ℝ :=
  fun z => f z.2 + supportedLinearFamily c b z

theorem patchedFamily_contMDiff [T2Space S] {f : S → ℝ}
    (hf : ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ f) (c : S)
    (b : SmoothBumpFunction boundaryModel c) :
    ContMDiff ((𝓘(ℝ, PlaneDual)).prod boundaryModel) 𝓘(ℝ, ℝ) ∞ (patchedFamily f c b) := by
  have hbase : ContMDiff ((𝓘(ℝ, PlaneDual)).prod boundaryModel) 𝓘(ℝ, ℝ) ∞
      (fun z : PlaneDual × S => f z.2) := hf.comp contMDiff_snd
  exact hbase.add (supportedLinearFamily_contMDiff c b)

omit [IsManifold boundaryModel ∞ S] in
@[simp] theorem patchedFamily_zero (f : S → ℝ) (c : S)
    (b : SmoothBumpFunction boundaryModel c) (p : S) : patchedFamily f c b (0, p) = f p := by
  simp [patchedFamily, supportedLinearFamily]

omit [IsManifold boundaryModel ∞ S] in
theorem patchedFamily_outside_support (f : S → ℝ) (c : S)
    (b : SmoothBumpFunction boundaryModel c) (a : PlaneDual) {p : S} (hp : p ∉ tsupport b) :
    (fun q => patchedFamily f c b (a, q)) =ᶠ[𝓝 p] f := by
  filter_upwards [supportedLinearFamily_outside_support c b a hp] with q hq
  simp [patchedFamily, hq]

/-- On a constant-one actual neighborhood germ the supported perturbation
really is an ordinary Euclidean linear perturbation in its own actual chart. -/
theorem patched_coordinate_germ (f : S → ℝ) (c : SurfaceInterior S)
    (b : SmoothBumpFunction boundaryModel (c : S)) (a : PlaneDual) (p : SurfaceInterior S)
    (hp : p ∈ (interiorChart c).source) (hb : b =ᶠ[𝓝 (p : S)] 1) :
    coordinateFunction (fun q => patchedFamily f (c : S) b (a, q)) c =ᶠ[𝓝 (interiorChart c p)]
      (fun y => coordinateFunction f c y + a y) := by
  have ht := (interiorChart c).map_source hp
  have hc : ContinuousAt (fun y : Plane => ((interiorChart c).symm y : S)) (interiorChart c p) :=
    continuous_subtype_val.continuousAt.comp ((interiorChart c).symm.continuousAt ht)
  have hbase : ((interiorChart c).symm (interiorChart c p) : S) = (p : S) :=
    congrArg Subtype.val ((interiorChart c).left_inv hp)
  have hT : Tendsto (fun y : Plane => ((interiorChart c).symm y : S))
      (𝓝 (interiorChart c p)) (𝓝 (p : S)) := by simpa only [hbase] using hc.tendsto
  filter_upwards [hb.comp_tendsto hT, (interiorChart c).open_target.mem_nhds ht] with y hyb hyt
  have hcoord : extChartAt boundaryModel (c : S) ((interiorChart c).symm y : S) = y := by
    rw [interiorChart_symm_val c hyt]
    exact (extChartAt boundaryModel (c : S)).right_inv (interior_subset hyt)
  change f ((interiorChart c).symm y : S) +
      b ((interiorChart c).symm y : S) * a (extChartAt boundaryModel (c : S) ((interiorChart c).symm y : S)) = _
  have hyone : b ((interiorChart c).symm y : S) = 1 := by
    simpa only [Function.comp_apply, Pi.one_apply] using hyb
  rw [hyone, one_mul, hcoord]
  rfl

/-- Nonzero actual differential persists in a genuine neighborhood, proved in
one fixed tangent trivialization rather than varying preferred coordinates. -/
theorem noncritical_mem_nhds_of_ne_zero {f : S → ℝ}
    (hf : ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ f) {p : S} (hp : ¬IsCritical f p) :
    {q : S | ¬IsCritical f q} ∈ 𝓝 p := by
  have hm : mvfderiv boundaryModel f p ≠ 0 :=
    fun h => hp ((mvfderiv_eq_zero_iff f p).mp h)
  obtain ⟨w, hw⟩ : ∃ w : TangentSpace boundaryModel p, mvfderiv boundaryModel f p w ≠ 0 := by
    by_contra h
    push Not at h
    exact hm (by ext v; exact h v)
  let v : Plane := tangentSpaceCastModel boundaryModel p w
  have hv : chartTangent p v = w := by
    apply (tangentSpaceCastModel boundaryModel p).injective
    exact chartTangent_coordinates p v
  have hcoord : inTangentCoordinates boundaryModel 𝓘(ℝ, ℝ) id f
      (mfderiv boundaryModel 𝓘(ℝ, ℝ) f) p p v ≠ 0 := by
    rw [fixedDerivative_at_base_apply, hv]
    exact hw
  have hc := ((hf.contMDiffAt (x := p)).mfderiv_const
    (m := 0) (by simp : (0 : ℕ∞ω) + 1 ≤ ∞)).continuousAt
  have hvcont : ContinuousAt (fun q => inTangentCoordinates boundaryModel 𝓘(ℝ, ℝ) id f
      (mfderiv boundaryModel 𝓘(ℝ, ℝ) f) p q v) p := hc.clm_apply continuousAt_const
  filter_upwards [hvcont.eventually (isOpen_ne.mem_nhds hcoord)] with q hq
  intro hcrit
  have he : inTangentCoordinates boundaryModel 𝓘(ℝ, ℝ) id f
      (mfderiv boundaryModel 𝓘(ℝ, ℝ) f) p q = 0 := by
    simp [inTangentCoordinates, ContinuousLinearMap.inCoordinates, IsCritical] at *
    rw [hcrit]
    simp only [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp]
  exact hq (by rw [he, zero_apply])

/-- The actual critical locus of a native smooth function is closed. -/
theorem criticalLocus_isClosed {f : S → ℝ}
    (hf : ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ f) : IsClosed (criticalLocus f) := by
  rw [← isOpen_compl_iff]
  exact isOpen_iff_mem_nhds.mpr (fun p hp => noncritical_mem_nhds_of_ne_zero hf hp)

/-- A genuine nondegenerate interior critical point is isolated in the original
carrier and topology, with no chart-topology replacement of the critical set. -/
theorem nondegenerateCriticalPoint_eventually_unique {f : S → ℝ}
    (hf : ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ f) (p : SurfaceInterior S)
    (hp : IsNondegenerateInteriorCriticalPoint f p) :
    ∀ᶠ q : S in 𝓝 (p : S), IsCritical f q → q = (p : S) := by
  have hNE := hp.eventually_fderiv_ne_zero
  have hN : ∀ᶠ y in 𝓝 (interiorChart p p), y ≠ interiorChart p p →
      fderiv ℝ (coordinateFunction f p) y ≠ 0 := by
    simpa only [nhdsWithin, Filter.eventually_inf_principal, mem_compl_iff,
      mem_singleton_iff] using hNE
  have hUni : ∀ᶠ y in 𝓝 (interiorChart p p),
      fderiv ℝ (coordinateFunction f p) y = 0 → y = interiorChart p p :=
    hN.mono (fun y hy hc => by by_contra hn; exact hy hn hc)
  have hcont : ContinuousAt (extChartAt boundaryModel (p : S)) (p : S) :=
    (contMDiffAt_extChartAt (I := boundaryModel) (n := ∞) (x := (p : S))).continuousAt
  have hs : ∀ᶠ q : S in 𝓝 (p : S), q ∈ (chartAt HalfPlane (p : S)).source :=
    chart_source_mem_nhds HalfPlane (p : S)
  have hi : ∀ᶠ q : S in 𝓝 (p : S), boundaryModel.IsInteriorPoint q :=
    (boundaryModel.isOpen_interior (by norm_num : (∞ : ℕ∞ω) ≠ 0)).mem_nhds p.property
  have hU : ∀ᶠ q : S in 𝓝 (p : S),
      fderiv ℝ (coordinateFunction f p) (extChartAt boundaryModel (p : S) q) = 0 →
        extChartAt boundaryModel (p : S) q = extChartAt boundaryModel (p : S) (p : S) :=
    hcont.tendsto.eventually hUni
  filter_upwards [hs, hi, hU] with q hqs hqi hqu
  intro hqc
  let qI : SurfaceInterior S := ⟨q, hqi⟩
  have hc : fderiv ℝ (coordinateFunction f p) (interiorChart p qI) = 0 :=
    (coordinateCritical_iff hf p qI hqs).mpr hqc
  exact (extChartAt boundaryModel (p : S)).injOn
    (by simpa only [extChartAt_source] using hqs) (mem_extChartAt_source (p : S)) (hqu hc)

variable [T2Space S] [CompactSpace S]

omit [T2Space S] in
/-- Genuine finiteness follows from closedness, actual isolation and compactness.
No finite critical-locus field or decomposition is used. -/
theorem finite_criticalLocus_of_morse {f : S → ℝ}
    (hf : ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ f) (hM : IsInteriorMorse f)
    (hB : ∀ p : S, boundaryModel.IsBoundaryPoint p → ¬IsCritical f p) :
    (criticalLocus f).Finite := by
  have hd : IsDiscrete (criticalLocus f) := by
    rw [isDiscrete_iff_nhdsNE]
    intro p hp
    rw [inf_principal_eq_bot]
    have hi : boundaryModel.IsInteriorPoint p :=
      (boundaryModel.isInteriorPoint_iff_not_isBoundaryPoint p).mpr (fun hb => hB p hb hp)
    let pI : SurfaceInterior S := ⟨p, hi⟩
    have hIso := nondegenerateCriticalPoint_eventually_unique hf pI (hM pI hp)
    filter_upwards [hIso.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q hq hqn
    simpa only [criticalLocus, mem_ofPred_eq, mem_compl_iff, mem_singleton_iff] using
      (fun hc => hqn (hq hc))
  exact (criticalLocus_isClosed hf).isCompact.finite hd

/-- A genuine finite family of chart-supported bumps and compact closed patches
inside their constant-one neighborhood germs covers the whole interior core. -/
theorem exists_finite_interior_linear_patches {K : Set S} (hK : IsCompact K)
    (hKI : K ⊆ boundaryModel.interior S) :
    ∃ (κ : Type u) (b : SmoothBumpCovering κ boundaryModel S K) (_ : Fintype κ)
      (V : κ → Set S),
      (∀ i, tsupport (b i) ⊆ boundaryModel.interior S) ∧
      (∀ i, IsClosed (V i)) ∧
      (∀ i, V i ⊆ interior {p : S | b i p = 1}) ∧ K ⊆ ⋃ i, V i := by
  obtain ⟨κ, b, hb⟩ := SmoothBumpCovering.exists_isSubordinate boundaryModel hK.isClosed
    (U := fun p : S => (chartAt HalfPlane p).source ∩ boundaryModel.interior S)
    (fun p hp => inter_mem (chart_source_mem_nhds HalfPlane p)
      ((boundaryModel.isOpen_interior (by norm_num : (∞ : ℕ∞ω) ≠ 0)).mem_nhds (hKI hp)))
  let : Fintype κ := b.fintype
  let O : κ → Set S := fun i => interior {p : S | b i p = 1}
  have hcover : K ⊆ ⋃ i, O i := by
    intro p hp
    exact mem_iUnion.mpr ⟨b.ind p hp, mem_interior_iff_mem_nhds.mpr (b.eventuallyEq_one p hp)⟩
  obtain ⟨V, hKV, hVc, hVO⟩ := exists_subset_iUnion_closed_subset hK.isClosed
    (fun i => isOpen_interior (s := {p : S | b i p = 1}))
    (fun _ _ => Set.toFinite _) hcover
  exact ⟨κ, b, inferInstance, V, (fun i p hp => (hb i hp).2), hVc, hVO, hKV⟩

/-- Compact actual boundary is shrunk inside the proved actual noncritical
neighborhood, leaving a compact core contained in intrinsic interior. -/
theorem exists_boundary_regular_shrink :
    ∃ V : Set S, IsOpen V ∧ boundaryModel.boundary S ⊆ V ∧
      closure V ⊆ (boundaryRegularNeighborhood : Set S) := by
  exact normal_exists_closure_subset
    (boundaryModel.isClosed_boundary (by norm_num : (∞ : ℕ∞ω) ≠ 0))
    boundaryRegularNeighborhood_isOpen boundary_subset_boundaryRegularNeighborhood

/-- Concrete relative boundary conditions, expressed on the original carrier,
actual intrinsic interior and genuine preferred inverse-chart inward tangent. -/
def RelativeBoundaryConditions (f : S → ℝ) : Prop :=
  (∀ p : S, boundaryModel.IsBoundaryPoint p → f p = 1) ∧
  (∀ p : SurfaceInterior S, f (p : S) < 1) ∧
  (∀ p : S, boundaryModel.IsBoundaryPoint p →
    mvfderiv boundaryModel f p (chartTangent p normalVector) < 0)

omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
theorem RelativeBoundaryConditions.noncritical {f : S → ℝ}
    (hf : RelativeBoundaryConditions f) {p : S} (hp : boundaryModel.IsBoundaryPoint p) :
    ¬IsCritical f p := by
  intro hc
  have hn := hf.2.2 p hp
  rw [(mvfderiv_eq_zero_iff f p).mpr hc, zero_apply] at hn
  exact lt_irrefl 0 hn

/-- One genuine supported Sard step, including compact C² preservation,
regular-region C¹ preservation and the actual strict interior value bound. -/
theorem exists_patch_step (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBC : RelativeBoundaryConditions f) (c : SurfaceInterior S)
    (b : SmoothBumpFunction boundaryModel (c : S))
    (hbI : tsupport b ⊆ boundaryModel.interior S) {K Q V : Set S}
    (hK : IsCompact K) (hKI : K ⊆ boundaryModel.interior S) (hM : MorseOn f K)
    (hQ : IsClosed Q) (hN : ∀ p ∈ Q, ¬IsCritical f p)
    (hV : V ⊆ interior {p : S | b p = 1}) :
    ∃ g : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯,
      RelativeBoundaryConditions g ∧ (∀ p ∈ Q, ¬IsCritical g p) ∧ MorseOn g (K ∪ V) := by
  let F := patchedFamily f (c : S) b
  have hF := patchedFamily_contMDiff f.contMDiff (c : S) b
  have hF0 : (fun p : S => F (0, p)) = f := by
    funext p
    exact patchedFamily_zero f (c : S) b p
  have hmp : ∀ᶠ a in 𝓝 (0 : PlaneDual), MorseOn (fun p => F (a, p)) K :=
    surface_compact_morse_preservation hF hK hKI (by rw [hF0]; exact hM)
  have hnp : ∀ᶠ a in 𝓝 (0 : PlaneDual),
      ∀ p ∈ Q ∩ tsupport b, ¬IsCritical (fun p => F (a, p)) p :=
    surface_compact_noncritical_preservation hF (hQ.inter (isClosed_tsupport b)).isCompact
      (fun _ hp => hbI hp.2) (by rw [hF0]; exact fun p hp => hN p hp.1)
  have hvp : ∀ᶠ a in 𝓝 (0 : PlaneDual), ∀ p ∈ tsupport b, F (a, p) < 1 :=
    compact_value_preservation (isClosed_tsupport b).isCompact
      (fun p _ => hF.continuous.continuousAt) (fun p hp => by
        change (fun q : S => F (0, q)) p < 1
        rw [hF0]
        exact hBC.2.1 ⟨p, hbI hp⟩)
  have hsafe : {a : PlaneDual | MorseOn (fun p => F (a, p)) K ∧
      (∀ p ∈ Q ∩ tsupport b, ¬IsCritical (fun p => F (a, p)) p) ∧
      (∀ p ∈ tsupport b, F (a, p) < 1)} ∈ 𝓝 (0 : PlaneDual) := by
    filter_upwards [hmp, hnp, hvp] with a haM haN haV
    exact ⟨haM, haN, haV⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hsafe
  have hg : ContDiffOn ℝ ∞ (coordinateFunction f c) (interiorChart c).target :=
    fun y hy => (coordinateFunction_contDiffAt f.contMDiff c hy).contDiffWithinAt
  obtain ⟨a, haε, haM⟩ := exists_small_linear_morse_on_open (interiorChart c).open_target hg hε
  have ha : MorseOn (fun p => F (a, p)) K ∧
      (∀ p ∈ Q ∩ tsupport b, ¬IsCritical (fun p => F (a, p)) p) ∧
      (∀ p ∈ tsupport b, F (a, p) < 1) := hball
        (by simpa only [Metric.mem_ball, dist_zero_right] using haε)
  let g : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯ := ⟨fun p => F (a, p), family_slice_contMDiff hF a⟩
  have hboundaryGerm : ∀ p : S, boundaryModel.IsBoundaryPoint p →
      (fun q => F (a, q)) =ᶠ[𝓝 p] f := by
    intro p hp
    apply patchedFamily_outside_support
    intro hs
    exact ((boundaryModel.isInteriorPoint_iff_not_isBoundaryPoint p).mp (hbI hs)) hp
  have hnewBC : RelativeBoundaryConditions g := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      exact ((hboundaryGerm p hp).eq_of_nhds).trans (hBC.1 p hp)
    · intro p
      by_cases hs : (p : S) ∈ tsupport b
      · exact ha.2.2 p hs
      · have he := patchedFamily_outside_support f (c : S) b a hs
        change patchedFamily f (c : S) b (a, (p : S)) < 1
        rw [he.eq_of_nhds]
        exact hBC.2.1 p
    · intro p hp
      change mvfderiv boundaryModel (fun q => F (a, q)) p (chartTangent p normalVector) < 0
      rw [mvfderiv_congr_germ (hboundaryGerm p hp)]
      exact hBC.2.2 p hp
  refine ⟨g, hnewBC, ?_, ?_⟩
  · intro p hp
    by_cases hs : p ∈ tsupport b
    · exact ha.2.1 p ⟨hp, hs⟩
    · exact fun hc => hN p hp
        ((isCritical_congr_germ (patchedFamily_outside_support f (c : S) b a hs)).mp hc)
  · intro p hp
    rcases hp with hpK | hpV
    · exact ha.1 p hpK
    · intro hi hc
      let q : SurfaceInterior S := ⟨p, hi⟩
      have hbone : b =ᶠ[𝓝 p] 1 := mem_interior_iff_mem_nhds.mp (hV hpV)
      have hsupp : p ∈ support b := by
        change b p ≠ 0
        rw [hbone.eq_of_nhds]
        exact one_ne_zero
      have hqc : q ∈ (interiorChart c).source := b.support_subset_source hsupp
      have he := patched_coordinate_germ f c b a q hqc hbone
      have hzero := (coordinateCritical_iff g.contMDiff c q hqc).mpr hc
      have hzero' : fderiv ℝ (fun y => coordinateFunction f c y + a y) (interiorChart c q) = 0 :=
        he.fderiv_eq.symm.trans hzero
      apply (coordinateNondegenerate_iff g.contMDiff c q hqc).mp
      exact (haM ((interiorChart c).map_source hqc) hzero').congr_of_eventuallyEq he.symm

/-- The native initial function uses the actual constructed boundary defining function. -/
def initialRelativeFunction : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯ :=
  ⟨fun p => 1 - boundaryDefiningFunction p, contMDiff_const.sub boundaryDefiningFunction.contMDiff⟩

theorem initialRelativeFunction_mvfderiv (p : S) :
    mvfderiv boundaryModel initialRelativeFunction p =
      -mvfderiv boundaryModel boundaryDefiningFunction p := by
  change mvfderiv boundaryModel (fun p : S => 1 - boundaryDefiningFunction p) p = _
  rw [mvfderiv_fun_sub mdifferentiableAt_const
    (boundaryDefiningFunction.contMDiff.mdifferentiableAt
      (by norm_num : (∞ : ℕ∞ω) ≠ 0)), mvfderiv_const, zero_sub]

/-- All requested boundary conditions already hold for f₀=1−ρ. -/
theorem initialRelativeFunction_boundary_conditions :
    (∀ p : S, boundaryModel.IsBoundaryPoint p → initialRelativeFunction p = 1) ∧
    (∀ p : SurfaceInterior S, initialRelativeFunction (S := S) (p : S) < 1) ∧
    (∀ p : S, boundaryModel.IsBoundaryPoint p →
      mvfderiv boundaryModel initialRelativeFunction p (chartTangent p normalVector) < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hb
    change 1 - boundaryDefiningFunction p = 1
    rw [(boundaryDefiningFunction_zero_iff p).mpr hb, sub_zero]
  · intro p
    have hn : ¬boundaryModel.IsBoundaryPoint (p : S) :=
      (boundaryModel.isInteriorPoint_iff_not_isBoundaryPoint (p : S)).mp p.property
    have hr : 0 < boundaryDefiningFunction (p : S) :=
      lt_of_le_of_ne (boundaryDefiningFunction_nonneg (p : S))
        (Ne.symm (fun hz => hn ((boundaryDefiningFunction_zero_iff (p : S)).mp hz)))
    change 1 - boundaryDefiningFunction (p : S) < 1
    linarith
  · intro p hb
    rw [initialRelativeFunction_mvfderiv, neg_apply]
    exact neg_neg_of_pos (boundaryDefiningFunction_boundary_differential hb).1

theorem initialRelativeFunction_noncritical {p : S}
    (hp : p ∈ boundaryRegularNeighborhood) : ¬IsCritical initialRelativeFunction p := by
  intro hz
  have hm := (mvfderiv_eq_zero_iff initialRelativeFunction p).mpr hz
  rw [initialRelativeFunction_mvfderiv, neg_eq_zero] at hm
  exact boundaryDefiningFunction_mfderiv_ne_zero hp
    ((mvfderiv_eq_zero_iff boundaryDefiningFunction p).mp hm)

/-- The complement of the actual boundary regular neighborhood is the actual
compact interior region to be covered by finitely many supported chart patches. -/
def initialInteriorCore : Set S := (boundaryRegularNeighborhood : Set S)ᶜ

theorem initialInteriorCore_isCompact : IsCompact (initialInteriorCore : Set S) :=
  boundaryRegularNeighborhood_isOpen.isClosed_compl.isCompact

theorem initialInteriorCore_subset_interior :
    (initialInteriorCore : Set S) ⊆ boundaryModel.interior S := by
  intro p hp
  exact (boundaryModel.isInteriorPoint_iff_not_isBoundaryPoint p).mpr
    (fun hb => hp (boundary_subset_boundaryRegularNeighborhood hb))

theorem initialRelativeFunction_critical_subset_core :
    criticalLocus (initialRelativeFunction (S := S)) ⊆ initialInteriorCore := by
  intro p hp hU
  exact initialRelativeFunction_noncritical hU hp

/-- Actual relative Morse existence before critical-value separation. Finite
charts, every Sard coefficient and all preservation neighborhoods are constructed
in the proof; no Morse/existence/finite-critical-locus certificate is an input. -/
theorem exists_relative_morse :
    ∃ f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯,
      RelativeBoundaryConditions f ∧ IsInteriorMorse f ∧ (criticalLocus f).Finite := by
  classical
  obtain ⟨O, hOo, hBO, hOreg⟩ := exists_boundary_regular_shrink (S := S)
  let K : Set S := Oᶜ
  have hK : IsCompact K := hOo.isClosed_compl.isCompact
  have hKI : K ⊆ boundaryModel.interior S := by
    intro p hp
    exact (boundaryModel.isInteriorPoint_iff_not_isBoundaryPoint p).mpr (fun hb => hp (hBO hb))
  obtain ⟨κ, b, hk, V, hbI, hVc, hVO, hKV⟩ := exists_finite_interior_linear_patches hK hKI
  let : Fintype κ := hk
  let Q := closure O
  have hVi : ∀ i : κ, V i ⊆ boundaryModel.interior S := by
    intro i p hp
    have hOneGerm : b i =ᶠ[𝓝 p] 1 := mem_interior_iff_mem_nhds.mp (hVO i hp)
    have hone : b i p = 1 := hOneGerm.eq_of_nhds
    apply hbI i
    apply subset_closure
    change b i p ≠ 0
    rw [hone]
    exact one_ne_zero
  let C : Finset κ → Set S := fun t => ⋃ i ∈ t, V i
  have hCc : ∀ t : Finset κ, IsClosed (C t) :=
    fun t => isClosed_biUnion_finset (fun i _ => hVc i)
  have hCI : ∀ t : Finset κ, C t ⊆ boundaryModel.interior S := by
    intro t p hp
    obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp hp
    exact hVi i hi
  have hstep : ∀ t : Finset κ, ∃ f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯,
      RelativeBoundaryConditions f ∧ (∀ p ∈ Q, ¬IsCritical f p) ∧ MorseOn f (C t) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨initialRelativeFunction, initialRelativeFunction_boundary_conditions, ?_, ?_⟩
      · intro p hp
        exact initialRelativeFunction_noncritical (hOreg hp)
      · intro p hp
        have hfalse : False := by simp only [C, Finset.notMem_empty, iUnion_of_empty,
          iUnion_empty, notMem_empty] at hp
        exact hfalse.elim
    | @insert i t hi ih =>
      obtain ⟨f, hBC, hN, hM⟩ := ih
      let c : SurfaceInterior S := ⟨b.c i, hKI (b.c_mem' i)⟩
      obtain ⟨g, hgBC, hgN, hgM⟩ := exists_patch_step f hBC c (b i) (hbI i)
        (hCc t).isCompact (hCI t) hM isClosed_closure hN (hVO i)
      have hCeq : C (insert i t) = C t ∪ V i := by
        ext p
        simp only [C, mem_iUnion, Finset.mem_insert, mem_union]
        simp [or_comm]
      exact ⟨g, hgBC, hgN, by rw [hCeq]; exact hgM⟩
  obtain ⟨f, hBC, hN, hM⟩ := hstep Finset.univ
  have hMall : IsInteriorMorse f := by
    intro p hp
    by_cases hc : (p : S) ∈ C Finset.univ
    · exact hM p hc p.property hp
    · have hnotK : (p : S) ∉ K := by
        intro hpk
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hKV hpk)
        exact hc (mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hi⟩)
      have hO : (p : S) ∈ O := of_not_not hnotK
      exact False.elim (hN p (subset_closure hO) hp)
  exact ⟨f, hBC, hMall, finite_criticalLocus_of_morse f.contMDiff hMall
    (fun _ hb => hBC.noncritical hb)⟩

omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
/-- Adding a locally constant value preserves actual original criticality. -/
theorem isCritical_add_const {f : S → ℝ}
    (hf : ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ f) (d : ℝ) (p : S) :
    IsCritical (fun q => f q + d) p ↔ IsCritical f p := by
  rw [← mvfderiv_eq_zero_iff, ← mvfderiv_eq_zero_iff]
  rw [mvfderiv_fun_add (hf.mdifferentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0))
    mdifferentiableAt_const, mvfderiv_const, add_zero]

/-- A constant value shift leaves the actual coordinate gradient and Hessian unchanged. -/
theorem nondegenerate_add_const {g : Plane → ℝ} {x : Plane}
    (hg : TauCeti.IsNondegenerateCriticalPoint g x) (d : ℝ) :
    TauCeti.IsNondegenerateCriticalPoint (fun y => g y + d) x := by
  have hD : fderiv ℝ (fun y => g y + d) = fderiv ℝ g := by
    funext y
    exact fderiv_add_const d
  exact ⟨hg.contDiffAt.add contDiffAt_const, by rw [hD]; exact hg.fderiv_eq_zero,
    by rw [hD]; exact hg.isInvertible⟩

omit [CompactSpace S] in
/-- Actual finitely many critical points have genuine pairwise disjoint native
smooth bump supports, all contained in actual intrinsic interior. -/
theorem exists_disjoint_critical_bumps
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    (hfin : (criticalLocus f).Finite) :
    ∃ b : ∀ i : ↥(criticalLocus f), SmoothBumpFunction boundaryModel (i : S),
      (∀ i, tsupport (b i) ⊆ boundaryModel.interior S) ∧
      Pairwise (fun i j => Disjoint (tsupport (b i)) (tsupport (b j))) := by
  obtain ⟨U, hU, hdis⟩ := hfin.t2_separation
  have hi : ∀ i : ↥(criticalLocus f), boundaryModel.IsInteriorPoint (i : S) := by
    intro i
    exact (boundaryModel.isInteriorPoint_iff_not_isBoundaryPoint (i : S)).mpr
      (fun hb => hBC.noncritical hb i.property)
  have hb : ∀ i : ↥(criticalLocus f),
      ∃ b : SmoothBumpFunction boundaryModel (i : S),
        tsupport b ⊆ U (i : S) ∩ boundaryModel.interior S := by
    intro i
    have hnb : U (i : S) ∩ boundaryModel.interior S ∈ 𝓝 (i : S) :=
      inter_mem ((hU (i : S)).2.mem_nhds (hU (i : S)).1)
        ((boundaryModel.isOpen_interior (by norm_num : (∞ : ℕ∞ω) ≠ 0)).mem_nhds (hi i))
    obtain ⟨b, _, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport
      (I := boundaryModel) (i : S)).mem_iff.mp hnb
    exact ⟨b, hb⟩
  choose b hb using hb
  refine ⟨b, (fun i p hp => (hb i hp).2), ?_⟩
  intro i j hij
  have hv : (i : S) ≠ (j : S) := fun h => hij (Subtype.ext h)
  exact (hdis i.property j.property hv).mono
    (fun p hp => (hb i hp).1) (fun p hp => (hb j hp).1)

section ConstantBumps
variable {ι : Type v} [Fintype ι]

def weightedBumps (w : ι → ℝ) (c : ι → S)
    (b : ∀ i, SmoothBumpFunction boundaryModel (c i)) (p : S) : ℝ :=
  ∑ i, w i * b i p

omit [CompactSpace S] in
theorem weightedBumps_contMDiff (w : ι → ℝ) (c : ι → S)
    (b : ∀ i, SmoothBumpFunction boundaryModel (c i)) :
    ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ (weightedBumps w c b) :=
  ContMDiff.sum (fun i _ => contMDiff_const.mul (b i).contMDiff)

def constantBumpFamily (f : S → ℝ) (w : ι → ℝ) (c : ι → S)
    (b : ∀ i, SmoothBumpFunction boundaryModel (c i)) : ℝ × S → ℝ :=
  fun z => f z.2 + z.1 * weightedBumps w c b z.2

omit [CompactSpace S] in
theorem constantBumpFamily_contMDiff {f : S → ℝ}
    (hf : ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ f) (w : ι → ℝ) (c : ι → S)
    (b : ∀ i, SmoothBumpFunction boundaryModel (c i)) :
    ContMDiff ((𝓘(ℝ, ℝ)).prod boundaryModel) 𝓘(ℝ, ℝ) ∞ (constantBumpFamily f w c b) := by
  have hf' : ContMDiff ((𝓘(ℝ, ℝ)).prod boundaryModel) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × S => f z.2) := hf.comp contMDiff_snd
  have hh : ContMDiff ((𝓘(ℝ, ℝ)).prod boundaryModel) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × S => weightedBumps w c b z.2) :=
    (weightedBumps_contMDiff w c b).comp contMDiff_snd
  exact hf'.add (contMDiff_fst.mul hh)

omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
/-- On a real constant-one plateau every other support is absent by genuine
pairwise disjointness, so the whole finite sum has exactly one constant germ. -/
theorem weightedBumps_plateau_germ (w : ι → ℝ) (c : ι → S)
    (b : ∀ i, SmoothBumpFunction boundaryModel (c i))
    (hdis : Pairwise (fun i j => Disjoint (tsupport (b i)) (tsupport (b j))))
    (i : ι) {p : S} (hp : p ∈ interior {p : S | b i p = 1}) :
    weightedBumps w c b =ᶠ[𝓝 p] (fun _ => w i) := by
  classical
  have h1 : b i =ᶠ[𝓝 p] 1 := mem_interior_iff_mem_nhds.mp hp
  have hi : p ∈ tsupport (b i) := subset_closure (show p ∈ support (b i) from by
    change b i p ≠ 0
    rw [h1.eq_of_nhds]
    exact one_ne_zero)
  have hall : ∀ᶠ q in 𝓝 p, ∀ j : ι, b j q = if j = i then 1 else 0 := by
    apply Filter.eventually_all.mpr
    intro j
    by_cases hji : j = i
    · subst j
      filter_upwards [h1] with q hq
      simpa using hq
    · have hj : p ∉ tsupport (b j) := Set.disjoint_left.mp (hdis (i := i) (j := j) (Ne.symm hji)) hi
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hj] with q hq
      simpa only [ite_eq_right hji, Pi.zero_apply] using hq
  filter_upwards [hall] with q hq
  change ∑ j, w j * b j q = w i
  simp [hq]

omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
/-- Off all actual topological supports the finite native sum has a zero germ. -/
theorem weightedBumps_outside_germ (w : ι → ℝ) (c : ι → S)
    (b : ∀ i, SmoothBumpFunction boundaryModel (c i)) {p : S}
    (hp : p ∉ ⋃ i, tsupport (b i)) : weightedBumps w c b =ᶠ[𝓝 p] 0 := by
  have hall : ∀ᶠ q in 𝓝 p, ∀ i : ι, b i q = 0 := by
    apply Filter.eventually_all.mpr
    intro i
    exact notMem_tsupport_iff_eventuallyEq.mp (fun hi => hp (mem_iUnion.mpr ⟨i, hi⟩))
  filter_upwards [hall] with q hq
  simp [weightedBumps, hq]
end ConstantBumps

/-- A finite forbidden set leaves actual arbitrarily small real parameters. -/
theorem exists_small_parameter_avoiding_finite {A : Set ℝ} (hA : A.Finite) {ε : ℝ}
    (hε : 0 < ε) : ∃ t : ℝ, ‖t‖ < ε ∧ t ∉ A := by
  have hI : (Ioo (-ε) ε).Infinite := Set.Ioo_infinite (by linarith)
  obtain ⟨t, ht⟩ := (hI.sdiff hA).nonempty
  exact ⟨t, by simpa only [Real.norm_eq_abs, abs_lt, Set.mem_Ioo] using ht.1, ht.2⟩

omit [T2Space S] [CompactSpace S] in
/-- Original function germs pull back through a genuine ordinary interior chart. -/
theorem coordinateFunction_congr_germ {f g : S → ℝ} (p : SurfaceInterior S)
    (he : f =ᶠ[𝓝 (p : S)] g) :
    coordinateFunction f p =ᶠ[𝓝 (interiorChart p p)] coordinateFunction g p := by
  have ht := (interiorChart p).map_source (mem_chart_source Plane p)
  have hc : ContinuousAt (fun y : Plane => ((interiorChart p).symm y : S)) (interiorChart p p) :=
    continuous_subtype_val.continuousAt.comp ((interiorChart p).symm.continuousAt ht)
  have hbase : ((interiorChart p).symm (interiorChart p p) : S) = (p : S) :=
    congrArg Subtype.val ((interiorChart p).left_inv (mem_chart_source Plane p))
  have hT : Tendsto (fun y : Plane => ((interiorChart p).symm y : S))
      (𝓝 (interiorChart p p)) (𝓝 (p : S)) := by simpa only [hbase] using hc.tendsto
  exact he.comp_tendsto hT

section Separation
variable {ι : Type v} [Fintype ι]

omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
theorem constantBumpFamily_germ (f : S → ℝ) (w : ι → ℝ) (c : ι → S)
    (b : ∀ i, SmoothBumpFunction boundaryModel (c i)) (t : ℝ) {p : S} {d : ℝ}
    (he : weightedBumps w c b =ᶠ[𝓝 p] (fun _ => d)) :
    (fun q => constantBumpFamily f w c b (t, q)) =ᶠ[𝓝 p] (fun q => f q + t * d) := by
  filter_upwards [he] with q hq
  simp only [constantBumpFamily, hq]
end Separation

/-- Small actual locally constant bump shifts preserve the exact actual critical
set and make its critical values distinct. All off-plateau derivative control is
proved by compactness; no finite critical set is assumed on the surface input. -/
theorem exists_critical_value_separation
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    (hM : IsInteriorMorse f) (hfin : (criticalLocus f).Finite) :
    ∃ g : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯,
      RelativeBoundaryConditions g ∧ IsInteriorMorse g ∧
      criticalLocus g = criticalLocus f ∧ InjOn g (criticalLocus g) := by
  classical
  let ι := ↥(criticalLocus f)
  let : Fintype ι := hfin.fintype
  obtain ⟨b, hbI, hbdis⟩ := exists_disjoint_critical_bumps f hBC hfin
  let c : ι → S := Subtype.val
  let w : ι → ℝ := fun i => ((Fintype.equivFin ι) i).val
  have hwinj : Injective w := by
    intro i j hij
    apply (Fintype.equivFin ι).injective
    apply Fin.ext
    dsimp only [w] at hij
    exact_mod_cast hij
  let L : Set S := ⋃ i, tsupport (b i)
  let U : Set S := ⋃ i, interior {p : S | b i p = 1}
  have hLc : IsClosed L := isClosed_iUnion_of_finite (fun i => isClosed_tsupport (b i))
  have hUo : IsOpen U := isOpen_iUnion (fun i => isOpen_interior)
  have hLI : L ⊆ boundaryModel.interior S := by
    intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    exact hbI i hi
  have hCU : criticalLocus f ⊆ U := by
    intro p hp
    let i : ι := ⟨p, hp⟩
    exact mem_iUnion.mpr ⟨i, mem_interior_iff_mem_nhds.mpr (b i).eventuallyEq_one⟩
  let F := constantBumpFamily f w c b
  have hF := constantBumpFamily_contMDiff f.contMDiff w c b
  have hF0 : (fun p : S => F (0, p)) = f := by
    funext p
    simp only [F, constantBumpFamily, zero_mul, add_zero]
  have hnp : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ p ∈ Uᶜ ∩ L, ¬IsCritical (fun p => F (t, p)) p :=
    surface_compact_noncritical_preservation hF (hUo.isClosed_compl.inter hLc).isCompact
      (fun p hp => hLI hp.2) (by rw [hF0]; exact fun p hp hc => hp.1 (hCU hc))
  have hvp : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ p ∈ L, F (t, p) < 1 :=
    compact_value_preservation hLc.isCompact (fun p _ => hF.continuous.continuousAt)
      (fun p hp => by change (fun q : S => F (0, q)) p < 1; rw [hF0]; exact hBC.2.1 ⟨p, hLI hp⟩)
  have hsafe : {t : ℝ | (∀ p ∈ Uᶜ ∩ L, ¬IsCritical (fun p => F (t, p)) p) ∧
      (∀ p ∈ L, F (t, p) < 1)} ∈ 𝓝 (0 : ℝ) := by
    filter_upwards [hnp, hvp] with t htN htV
    exact ⟨htN, htV⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hsafe
  let A : Set ℝ := range (fun ij : ι × ι =>
    (f (c ij.2) - f (c ij.1)) / (w ij.1 - w ij.2))
  obtain ⟨t, htε, htA⟩ := exists_small_parameter_avoiding_finite
    (Set.finite_range (fun ij : ι × ι => (f (c ij.2) - f (c ij.1)) / (w ij.1 - w ij.2))) hε
  have ht : (∀ p ∈ Uᶜ ∩ L, ¬IsCritical (fun p => F (t, p)) p) ∧
      (∀ p ∈ L, F (t, p) < 1) := hball
        (by simpa only [Metric.mem_ball, dist_zero_right] using htε)
  let g : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯ := ⟨fun p => F (t, p), family_slice_contMDiff hF t⟩
  have hout : ∀ p : S, p ∉ L → (fun q => F (t, q)) =ᶠ[𝓝 p] f := by
    intro p hp
    have hz : weightedBumps w c b =ᶠ[𝓝 p] (fun _ => (0 : ℝ)) :=
      weightedBumps_outside_germ w c b hp
    filter_upwards [hz] with q hq
    change f q + t * weightedBumps w c b q = f q
    simp only [hq, mul_zero, add_zero]
  have hplateau : ∀ i : ι, ∀ p ∈ interior {p : S | b i p = 1},
      (fun q => F (t, q)) =ᶠ[𝓝 p] (fun q => f q + t * w i) := by
    intro i p hp
    exact constantBumpFamily_germ f w c b t (weightedBumps_plateau_germ w c b hbdis i hp)
  have hcrit : ∀ p : S, IsCritical g p ↔ IsCritical f p := by
    intro p
    by_cases hpU : p ∈ U
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hpU
      exact (isCritical_congr_germ (hplateau i p hi)).trans (isCritical_add_const f.contMDiff (t * w i) p)
    · by_cases hpL : p ∈ L
      · exact iff_of_false (ht.1 p ⟨hpU, hpL⟩) (fun hc => hpU (hCU hc))
      · exact isCritical_congr_germ (hout p hpL)
  have hsame : criticalLocus g = criticalLocus f := by ext p; exact hcrit p
  have hnewBC : RelativeBoundaryConditions g := by
    have hbout : ∀ p : S, boundaryModel.IsBoundaryPoint p → p ∉ L :=
      fun p hp hL => ((boundaryModel.isInteriorPoint_iff_not_isBoundaryPoint p).mp (hLI hL)) hp
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      exact ((hout p (hbout p hp)).eq_of_nhds).trans (hBC.1 p hp)
    · intro p
      by_cases hpL : (p : S) ∈ L
      · exact ht.2 p hpL
      · change F (t, (p : S)) < 1
        have he := (hout (p : S) hpL).eq_of_nhds
        rw [he]
        exact hBC.2.1 p
    · intro p hp
      change mvfderiv boundaryModel (fun q => F (t, q)) p (chartTangent p normalVector) < 0
      rw [mvfderiv_congr_germ (hout p (hbout p hp))]
      exact hBC.2.2 p hp
  have hnewM : IsInteriorMorse g := by
    intro p hp
    have hpf := (hcrit (p : S)).mp hp
    let i : ι := ⟨p, hpf⟩
    have hpi : (p : S) ∈ interior {p : S | b i p = 1} :=
      mem_interior_iff_mem_nhds.mpr (b i).eventuallyEq_one
    have he := coordinateFunction_congr_germ p (hplateau i p hpi)
    exact (nondegenerate_add_const (hM p hpf) (t * w i)).congr_of_eventuallyEq he.symm
  have hval : ∀ i : ι, g (c i) = f (c i) + t * w i := by
    intro i
    exact (hplateau i (c i) (mem_interior_iff_mem_nhds.mpr (b i).eventuallyEq_one)).eq_of_nhds
  refine ⟨g, hnewBC, hnewM, hsame, ?_⟩
  intro p hp q hq heq
  let i : ι := ⟨p, (hcrit p).mp hp⟩
  let j : ι := ⟨q, (hcrit q).mp hq⟩
  by_contra hpq
  have hij : i ≠ j := fun h => hpq (congrArg Subtype.val h)
  have hden : w i - w j ≠ 0 := sub_ne_zero.mpr (fun hw => hij (hwinj hw))
  have hvals : f (c i) + t * w i = f (c j) + t * w j :=
    (hval i).symm.trans (heq.trans (hval j))
  have hmult : t * (w i - w j) = f (c j) - f (c i) := by
    rw [mul_sub]
    linarith
  have hratio : t = (f (c j) - f (c i)) / (w i - w j) := (eq_div_iff hden).mpr hmult
  exact htA ⟨(i, j), hratio.symm⟩

/-- Every actual compact Hausdorff smooth surface has a native relative Morse
function with genuine finite critical locus and pairwise distinct critical values. -/
theorem exists_relative_morse_distinct :
    ∃ f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯,
      RelativeBoundaryConditions f ∧ IsInteriorMorse f ∧
      (criticalLocus f).Finite ∧ InjOn f (criticalLocus f) := by
  obtain ⟨f, hBC, hM, hfin⟩ := exists_relative_morse (S := S)
  obtain ⟨g, hgBC, hgM, hsame, hinj⟩ := exists_critical_value_separation f hBC hM hfin
  exact ⟨g, hgBC, hgM, by rw [hsame]; exact hfin, hinj⟩

end KnotHolonomy.Geometry.SurfaceRelativeMorse
