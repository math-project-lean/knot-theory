import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramRealization
import KnotHolonomy.Unknotting.DiagramEquivalence.ChartDiffeotopy
import KnotHolonomy.Unknotting.DiagramEquivalence.IsotopyExtension
import Mathlib.Tactic

/-!
# Height independence for actual spatial realizations of plane diagrams

A compatible height has only smoothness and the strict ordering prescribed by
actual diagram crossings. Embeddings are constructed from these properties.
Convex interpolation preserves all strict crossing orders on the unit interval;
actual isotopy extension then supplies the ambient motion between the lifts.
-/

noncomputable section
open Set
open scoped Manifold ContDiff

namespace KnotHolonomy.Unknotting.DiagramEquivalence

namespace PlanarLift

/-- Smoothness, planar differential regularity, and actual height separation
construct a genuine smooth embedding, including its immersion normal form. -/
theorem lift_isSmoothEmbedding {γ : Circle → Plane} {height : Circle → ℝ}
    (hγ : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ γ)
    (hh : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ height)
    (hregular : ∀ z, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) γ z)
    (hsep : ∀ x y, x ≠ y → γ x = γ y → height x ≠ height y) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (lift γ height) :=
  ⟨circle_isImmersion_of_isDiffImmersionAt (lift_contMDiff hγ hh)
      (lift_isDiffImmersionAt hγ hh hregular),
    (lift_isClosedEmbedding hγ hh hsep).isEmbedding⟩

end PlanarLift

/-- A smooth real height whose strict crossing orders are precisely the diagram's
independent over/under data. No spatial embedding or isotopy is an input field. -/
structure CompatibleHeight (D : Diagram) (h : Circle → ℝ) : Prop where
  smooth : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ h
  order : ∀ c : OrderedDouble D.curve, h c.val.1 > h c.val.2 ↔ D.over c = true

namespace CompatibleHeight

/-- The already constructed finite interpolation is compatible with its diagram. -/
theorem canonical (D : Diagram) : CompatibleHeight D D.diagramHeight :=
  ⟨D.diagramHeight_contMDiff, D.diagramHeight_gt_iff_over⟩

theorem lt_of_over_false {D : Diagram} {h : Circle → ℝ}
    (hh : CompatibleHeight D h) (c : OrderedDouble D.curve) (hc : D.over c = false) :
    h c.val.1 < h c.val.2 := by
  apply (hh.order (swapDouble c)).mpr
  simp [D.over_swap, hc]

/-- Coherence for the swapped pair upgrades the false branch to a strict
opposite inequality, so all actual double pairs are separated. -/
theorem separates {D : Diagram} {h : Circle → ℝ} (hh : CompatibleHeight D h)
    (x y : Circle) (hxy : x ≠ y) (hcurve : D.curve x = D.curve y) : h x ≠ h y := by
  let c : OrderedDouble D.curve := ⟨(x, y), hxy, hcurve⟩
  cases hc : D.over c
  · exact ne_of_lt (hh.lt_of_over_false c hc)
  · exact ne_of_gt ((hh.order c).mpr hc)

/-- The actual spatial lift of every compatible height is a smooth embedding. -/
theorem lift_isSmoothEmbedding {D : Diagram} {h : Circle → ℝ}
    (hh : CompatibleHeight D h) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, PlanarLift.Space) ∞ (PlanarLift.lift D.curve h) :=
  PlanarLift.lift_isSmoothEmbedding D.smooth hh.smooth D.regular hh.separates

end CompatibleHeight

namespace Diagram

/-- Realize an independently specified compatible height as an actual smooth
circle embedding in the same fixed three-sphere chart. -/
def realizationWithHeight (D : Diagram) (h : Circle → ℝ) (hh : CompatibleHeight D h) :
    KnotType.Representative :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding
    (SphereChart.embedding ∘ PlanarLift.lift D.curve h)
    ⟨EndpointEmbedding.embedding_comp_isImmersion hh.lift_isSmoothEmbedding.isImmersion,
      SphereChart.embedding.isEmbedding.comp hh.lift_isSmoothEmbedding.isEmbedding⟩

@[simp] theorem realizationWithHeight_apply (D : Diagram) (h : Circle → ℝ)
    (hh : CompatibleHeight D h) (z : Circle) :
    D.realizationWithHeight h hh z = SphereChart.embedding (PlanarLift.lift D.curve h z) := rfl

@[simp] theorem realizationWithHeight_canonical (D : Diagram) :
    D.realizationWithHeight D.diagramHeight (CompatibleHeight.canonical D) = D.realization := by
  ext z
  rfl

end Diagram

namespace HeightIndependence

/-- Ordinary convex interpolation of two height functions. -/
def convexHeight (h g : Circle → ℝ) (t : ℝ) (z : Circle) : ℝ :=
  (1 - t) * h z + t * g z

@[simp] theorem convexHeight_zero (h g : Circle → ℝ) (z : Circle) :
    convexHeight h g 0 z = h z := by simp [convexHeight]

@[simp] theorem convexHeight_one (h g : Circle → ℝ) (z : Circle) :
    convexHeight h g 1 z = g z := by simp [convexHeight]

private theorem strict_convex_combination {a b c d t : ℝ}
    (hab : a < b) (hcd : c < d) (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) * a + t * c < (1 - t) * b + t * d := by
  by_cases hz : t = 0
  · simpa [hz] using hab
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hz)
  have hp : 0 < t * (d - c) := mul_pos htpos (sub_pos.mpr hcd)
  have hq : 0 ≤ (1 - t) * (b - a) :=
    mul_nonneg (sub_nonneg.mpr ht.2) (le_of_lt (sub_pos.mpr hab))
  nlinarith

/-- Convex interpolation preserves exactly the specified strict crossing order. -/
theorem compatible_convexHeight {D : Diagram} {h g : Circle → ℝ}
    (hh : CompatibleHeight D h) (hg : CompatibleHeight D g)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : CompatibleHeight D (convexHeight h g t) := by
  refine ⟨(contMDiff_const.mul hh.smooth).add (contMDiff_const.mul hg.smooth), ?_⟩
  intro c
  cases hc : D.over c
  · have hs := strict_convex_combination (hh.lt_of_over_false c hc)
      (hg.lt_of_over_false c hc) ht
    simp only [Bool.false_eq_true, iff_false]
    exact not_lt.mpr (le_of_lt hs)
  · have hs := strict_convex_combination ((hh.order c).mpr hc) ((hg.order c).mpr hc) ht
    simp only [iff_true]
    exact hs

/-- The whole interpolation is jointly smooth, including both endpoints. -/
theorem convexHeight_contMDiff {D : Diagram} {h g : Circle → ℝ}
    (hh : CompatibleHeight D h) (hg : CompatibleHeight D g) :
    ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × Circle => convexHeight h g p.1 p.2) :=
  ((contMDiff_const.sub contMDiff_fst).mul (hh.smooth.comp contMDiff_snd)).add
    (contMDiff_fst.mul (hg.smooth.comp contMDiff_snd))

/-- The actual three-dimensional interpolation family. -/
def family (D : Diagram) (h g : Circle → ℝ) (p : ℝ × Circle) : PlanarLift.Space :=
  PlanarLift.lift D.curve (convexHeight h g p.1) p.2

theorem family_contMDiff {D : Diagram} {h g : Circle → ℝ}
    (hh : CompatibleHeight D h) (hg : CompatibleHeight D g) :
    ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 1)) 𝓘(ℝ, PlanarLift.Space) ∞ (family D h g) := by
  apply contMDiff_pi_space.mpr
  intro i
  fin_cases i
  · exact ((contMDiff_pi_space.mp D.smooth) 0).comp contMDiff_snd
  · exact ((contMDiff_pi_space.mp D.smooth) 1).comp contMDiff_snd
  · exact convexHeight_contMDiff hh hg

theorem family_slice_isSmoothEmbedding {D : Diagram} {h g : Circle → ℝ}
    (hh : CompatibleHeight D h) (hg : CompatibleHeight D g)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, PlanarLift.Space) ∞
      (fun z => family D h g (t, z)) :=
  (compatible_convexHeight hh hg t ht).lift_isSmoothEmbedding

@[simp] theorem family_zero (D : Diagram) (h g : Circle → ℝ) (z : Circle) :
    family D h g (0, z) = PlanarLift.lift D.curve h z := by
  simp [family, PlanarLift.lift]

@[simp] theorem family_one (D : Diagram) (h g : Circle → ℝ) (z : Circle) :
    family D h g (1, z) = PlanarLift.lift D.curve g z := by
  simp [family, PlanarLift.lift]

end HeightIndependence
/-- An actual jointly smooth isotopy of coordinate-space circle embeddings
induces ambient equivalence in S³. The ambient motion is constructed by the
proved Euclidean isotopy-extension theorem and compact-support chart extension. -/
theorem ambientEquiv_of_chartIsotopy
    (F : ℝ × Circle → PlanarLift.Space)
    (hF : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 1)) 𝓘(ℝ, PlanarLift.Space) ∞ F)
    (hemb : ∀ t ∈ Icc (0 : ℝ) 1,
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, PlanarLift.Space) ∞ (fun z => F (t, z)))
    {K L : KnotType.Representative}
    (hK : ∀ z, K z = SphereChart.embedding (F (0, z)))
    (hL : ∀ z, L z = SphereChart.embedding (F (1, z))) : KnotType.AmbientEquiv K L := by
  obtain ⟨Φ, S, hS, hfix, hmove⟩ := exists_circle_endpoint_diffeotopy F hF hemb
  let Ψ := chartDiffeotopy SphereChart.northPole Φ S hS hfix
  apply KnotType.AmbientEquiv.of_diffeotopy Ψ
  intro z
  rw [hK z, hL z]
  change chartDiffeotopy SphereChart.northPole Φ S hS hfix
      (1, SphereChart.embeddingAt SphereChart.northPole (F (0, z))) =
    SphereChart.embeddingAt SphereChart.northPole (F (1, z))
  rw [chartDiffeotopy_apply_embedding]
  exact congrArg (SphereChart.embeddingAt SphereChart.northPole) (hmove z)

/-- Two independently supplied compatible heights are related by an actual
ambient S³ diffeotopy, constructed from their convex interpolation. -/
theorem height_realization_ambientEquiv {D : Diagram} {h g : Circle → ℝ}
    (hh : CompatibleHeight D h) (hg : CompatibleHeight D g) :
    KnotType.AmbientEquiv (D.realizationWithHeight h hh) (D.realizationWithHeight g hg) := by
  apply ambientEquiv_of_chartIsotopy (HeightIndependence.family D h g)
    (HeightIndependence.family_contMDiff hh hg)
    (HeightIndependence.family_slice_isSmoothEmbedding hh hg)
  · intro z
    simp only [Diagram.realizationWithHeight_apply, HeightIndependence.family_zero]
  · intro z
    simp only [Diagram.realizationWithHeight_apply, HeightIndependence.family_one]

/-- Actual smooth knot classes are independent of the compatible height. -/
theorem height_realization_eq {D : Diagram} {h g : Circle → ℝ}
    (hh : CompatibleHeight D h) (hg : CompatibleHeight D g) :
    KnotType.mk (D.realizationWithHeight h hh) = KnotType.mk (D.realizationWithHeight g hg) :=
  (KnotType.mk_eq_mk_iff _ _).mpr (height_realization_ambientEquiv hh hg)

/-- Every compatible-height realization has the canonical diagram knot class. -/
theorem height_realization_eq_canonical {D : Diagram} {h : Circle → ℝ}
    (hh : CompatibleHeight D h) :
    KnotType.mk (D.realizationWithHeight h hh) = D.realize := by
  simpa only [Diagram.realizationWithHeight_canonical, Diagram.realize] using
    height_realization_eq hh (CompatibleHeight.canonical D)

end KnotHolonomy.Unknotting.DiagramEquivalence


