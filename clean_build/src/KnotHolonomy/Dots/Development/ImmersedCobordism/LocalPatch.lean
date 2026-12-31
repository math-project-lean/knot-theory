import KnotHolonomy.Dots.SharedGeometry
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Genuine local patches of the supplied immersed disk

This file starts with the literal Euclidean map in `SharedGeometry.ImmersedDisk`.
No punctured manifold, cobordism certificate, or count identity is assumed.
-/
noncomputable section
open Set Function Filter
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000

namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

/-- An injective differential of the actual smooth map gives an injective neighborhood.
The proof uses strict differentiability and a finite-dimensional lower bound. -/
theorem exists_injective_nhds {f : E2 → E4} {p : E2}
    (hf : ContDiff ℝ ∞ f) (hi : Injective (fderiv ℝ f p)) :
    ∃ s : Set E2, s ∈ 𝓝 p ∧ InjOn f s := by
  obtain ⟨C, hC, hbound⟩ :=
    (fderiv ℝ f p).toLinearMap.injective_iff_antilipschitz.mp hi
  let c : ℝ≥0 := (2 * C)⁻¹
  have hc : 0 < c := by positivity
  obtain ⟨s, hs, happ⟩ :=
    (hf.hasStrictFDerivAt (by simp)).approximates_deriv_on_nhds (Or.inr hc)
  refine ⟨s, hs, ?_⟩
  intro x hx y hy hxy
  have ha := happ x hx y hy
  have hb := hbound.le_mul_dist x y
  have hCr : (0 : ℝ) < C := hC
  have hce : (C : ℝ) * (c : ℝ) = 1 / 2 := by
    change (C : ℝ) * (2 * (C : ℝ))⁻¹ = 1 / 2
    field_simp
  have ha' : ‖fderiv ℝ f p (x - y)‖ ≤ (c : ℝ) * ‖x - y‖ := by
    simpa only [hxy, sub_self, zero_sub, norm_neg] using ha
  have hb' : ‖x - y‖ ≤ (C : ℝ) * ‖fderiv ℝ f p (x - y)‖ := by
    change ‖x - y‖ ≤ (C : ℝ) * ‖fderiv ℝ f p x - fderiv ℝ f p y‖ at hb
    rwa [← map_sub] at hb
  have hzero : ‖x - y‖ = 0 := by
    have := mul_le_mul_of_nonneg_left ha' hCr.le
    rw [← mul_assoc, hce] at this
    nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- A regular source point has a genuinely embedded compact local patch. -/
theorem exists_embedded_closedBall (d : ImmersedDisk K) {p : E2}
    (hp : p ∈ interiorD2) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall p r ⊆ interiorD2 ∧
      InjOn d.map (Metric.closedBall p r) := by
  obtain ⟨s, hs, hi⟩ := exists_injective_nhds d.smooth
    (d.regular p (interiorD2_subset_closedD2 hp))
  have hu : s ∩ interiorD2 ∈ 𝓝 p :=
    inter_mem hs (Metric.isOpen_ball.mem_nhds hp)
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu
  exact ⟨r, hr, fun _ hx => (hsub hx).2, hi.mono (fun _ hx => (hsub hx).1)⟩

/-- Finite actual double images cannot exhaust an open injective source patch. -/
theorem exists_single_sheet_interior (d : ImmersedDisk K) :
    ∃ p ∈ interiorD2, d.map p ∉ doubleImages d.map := by
  have hz : (0 : E2) ∈ interiorD2 := by simp [interiorD2]
  obtain ⟨s, hs, hi⟩ := exists_injective_nhds d.smooth
    (d.regular 0 (interiorD2_subset_closedD2 hz))
  let t := s ∩ interiorD2
  have ht : t ∈ 𝓝 (0 : E2) :=
    inter_mem hs (Metric.isOpen_ball.mem_nhds hz)
  have htinf : t.Infinite := infinite_of_mem_nhds 0 ht
  have himg : (d.map '' t).Infinite :=
    htinf.image (hi.mono inter_subset_left)
  obtain ⟨x, hx, hnot⟩ := himg.sdiff d.finiteDoubleImages |>.nonempty
  obtain ⟨p, hp, rfl⟩ := hx
  exact ⟨p, hp.2, hnot⟩

/-- An interior image cannot also be a boundary image, by the literal radial collar. -/
theorem interior_of_closed_preimage (d : ImmersedDisk K) {p q : E2}
    (hp : p ∈ interiorD2) (hq : q ∈ closedD2) (heq : d.map q = d.map p) :
    q ∈ interiorD2 := by
  have hqn : ‖q‖ ≤ 1 := by simpa [closedD2, dist_zero_right] using hq
  rcases lt_or_eq_of_le hqn with hlt | he
  · simpa [interiorD2, dist_zero_right] using hlt
  · obtain ⟨z, rfl⟩ := exists_circlePoint_of_norm_eq_one q he
    have := d.interior_mem p hp
    rw [← heq, d.boundary_eq, ambientKnot_norm] at this
    exact (lt_irrefl _ this).elim

/-- The chosen image has exactly one preimage even in the closed disk. -/
theorem unique_closed_preimage (d : ImmersedDisk K) {p : E2}
    (hp : p ∈ interiorD2) (hsingle : d.map p ∉ doubleImages d.map)
    {q : E2} (hq : q ∈ closedD2) (heq : d.map q = d.map p) : q = p := by
  by_contra hne
  exact hsingle ⟨q, interior_of_closed_preimage d hp hq heq, p, hp, hne, heq, rfl⟩


/-- Restriction to an injective compact source ball is a closed topological embedding. -/
theorem closedBall_isClosedEmbedding (d : ImmersedDisk K) {p : E2} {r : ℝ}
    (hi : InjOn d.map (Metric.closedBall p r)) :
    Topology.IsClosedEmbedding (fun q : Metric.closedBall p r => d.map q) := by
  exact (d.smooth.continuous.comp continuous_subtype_val).isClosedEmbedding
    (fun x y h => Subtype.ext (hi x.property y.property h))

/-- Compactness of the rest of the disk isolates the single sheet in ambient space. -/
theorem exists_ambient_isolation (d : ImmersedDisk K) {p : E2}
    (hp : p ∈ interiorD2) (hsingle : d.map p ∉ doubleImages d.map)
    {U : Set E2} (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ closedD2,
      d.map q ∈ Metric.ball (d.map p) ε → q ∈ U := by
  have hcompact : IsCompact (closedD2 \ U) :=
    (isCompact_closedBall (0 : E2) 1).diff hU
  have himage : IsClosed (d.map '' (closedD2 \ U)) :=
    (hcompact.image d.smooth.continuous).isClosed
  have hnot : d.map p ∉ d.map '' (closedD2 \ U) := by
    rintro ⟨q, hq, heq⟩
    exact hq.2 (by rwa [unique_closed_preimage d hp hsingle hq.1 heq])
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp
    (himage.isOpen_compl.mem_nhds hnot)
  refine ⟨ε, hε, ?_⟩
  intro q hq hdist
  by_contra hn
  exact hsub hdist ⟨q, ⟨hq, hn⟩, rfl⟩

/-- There is a uniform compact patch containing no preimage of any actual double image.
The actual map is embedded on it, and every point of the patch has just one closed-disk preimage. -/
theorem exists_clean_patch (d : ImmersedDisk K) :
    ∃ p ∈ interiorD2, ∃ r : ℝ, 0 < r ∧
      Metric.closedBall p r ⊆ interiorD2 ∧
      InjOn d.map (Metric.closedBall p r) ∧
      ∀ q ∈ Metric.closedBall p r, d.map q ∉ doubleImages d.map := by
  obtain ⟨p, hp, hsingle⟩ := exists_single_sheet_interior d
  obtain ⟨s, hs, hi⟩ := exists_injective_nhds d.smooth
    (d.regular p (interiorD2_subset_closedD2 hp))
  have hopen : IsOpen (d.map ⁻¹' (doubleImages d.map)ᶜ) :=
    d.finiteDoubleImages.isClosed.isOpen_compl.preimage d.smooth.continuous
  have hnhds : (s ∩ interiorD2) ∩ d.map ⁻¹' (doubleImages d.map)ᶜ ∈ 𝓝 p :=
    inter_mem (inter_mem hs (Metric.isOpen_ball.mem_nhds hp)) (hopen.mem_nhds hsingle)
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnhds
  exact ⟨p, hp, r, hr, fun _ hx => (hsub hx).1.2,
    hi.mono (fun _ hx => (hsub hx).1.1), fun _ hx => (hsub hx).2⟩

/-- The actual disk map has a genuine smooth chart normal form at each closed-disk point. -/
theorem disk_isImmersionAt (d : ImmersedDisk K) {p : E2} (hp : p ∈ closedD2) :
    Manifold.IsImmersionAt 𝓘(ℝ, E2) 𝓘(ℝ, E4) ∞ d.map p :=
  KnotHolonomy.Unknotting.DiagramEquivalence.isImmersionAt_of_injective_fderiv
    d.smooth p (d.regular p hp)

end KnotHolonomy.Dots.Development.ImmersedCobordism
