import KnotHolonomy.Unknotting.DiagramEquivalence.GenericDiagram
import KnotHolonomy.Unknotting.DiagramEquivalence.ChartRepresentatives

/-!
# Every actual smooth knot type is realized by an independent plane diagram

A small generic perturbation of a genuine coordinate-space embedding is joined
to it by the actual embedded radial family. The proved isotopy-extension theorem
turns this family into an ambient sphere motion. Actual height independence
then identifies its endpoint with the canonical diagram realization.

Finally, the proved fixed-chart representative construction moves every actual
sphere knot off the chart pole by a genuine diffeotopy. This yields surjectivity
of Diagram.realize, without a Reidemeister-completeness or diagram-coverage
assumption. No crossing-cost equality is asserted here.
-/

noncomputable section
open Set Function
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

namespace KnotHolonomy.Unknotting.DiagramEquivalence
namespace DiagramCoverage

open FinitePerturbation

/-- The actual radial coefficient family of spatial curves. -/
def radialFamily (f : GenericDiagram.SpatialCurve) (a : GenericDiagram.Param)
    (p : ℝ × Circle) : Space := GenericDiagram.spaceCurve f (p.1 • a) p.2

/-- Coefficient linearity identifies the radial family with ordinary spatial interpolation. -/
theorem radialFamily_eq (f : GenericDiagram.SpatialCurve) (a : GenericDiagram.Param)
    (p : ℝ × Circle) :
    radialFamily f a p = f p.2 + p.1 • vectorEval a p.2 := by
  change f p.2 + vectorEval (p.1 • a) p.2 = _
  rw [← vectorEvalCLM_apply, map_smul, vectorEvalCLM_apply]

@[simp] theorem radialFamily_zero (f : GenericDiagram.SpatialCurve)
    (a : GenericDiagram.Param) (z : Circle) : radialFamily f a (0, z) = f z := by
  simp [radialFamily]

@[simp] theorem radialFamily_one (f : GenericDiagram.SpatialCurve)
    (a : GenericDiagram.Param) (z : Circle) :
    radialFamily f a (1, z) = GenericDiagram.spaceCurve f a z := by
  simp [radialFamily]

/-- The actual radial interpolation is jointly smooth in time and circle point. -/
theorem radialFamily_contMDiff {f : GenericDiagram.SpatialCurve}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) (a : GenericDiagram.Param) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ (radialFamily f a) := by
  simp only [show radialFamily f a = (fun p : ℝ × Circle => f p.2 + p.1 • vectorEval a p.2)
    from funext (radialFamily_eq f a)]
  apply contMDiff_pi_space.mpr
  intro i
  exact (((contMDiff_pi_space.mp hf) i).comp contMDiff_snd).add
    (contMDiff_fst.mul ((eval_slice_contMDiff (a i)).comp contMDiff_snd))

end DiagramCoverage

/-- Every genuine smooth coordinate-space circle embedding has a diagram with exactly its
actual ambient knot type after re-embedding in the fixed sphere chart. -/
theorem exists_diagram_of_spaceEmbedding (R : ChartRepresentatives.SpaceRepresentative) :
    ∃ D : Diagram, D.realize = KnotType.mk (ChartRepresentatives.realizeSpace R) := by
  obtain ⟨a, D, h, _hsmall, hpath, _hcurve, hh, hlift⟩ :=
    GenericDiagram.exists_small_diagram R.isSmoothEmbedding 1 (by norm_num)
  have hamb : KnotType.AmbientEquiv (ChartRepresentatives.realizeSpace R)
      (D.realizationWithHeight h hh) := by
    apply ambientEquiv_of_chartIsotopy (DiagramCoverage.radialFamily R a)
      (DiagramCoverage.radialFamily_contMDiff R.contMDiff a) hpath
    · intro z
      rw [ChartRepresentatives.realizeSpace_apply, DiagramCoverage.radialFamily_zero]
    · intro z
      rw [Diagram.realizationWithHeight_apply, DiagramCoverage.radialFamily_one]
      exact congrArg SphereChart.embedding (congrFun hlift z)
  have hm := (KnotType.mk_eq_mk_iff _ _).mpr hamb
  exact ⟨D, (hm.trans (height_realization_eq_canonical hh)).symm⟩

/-- The unbundled-map form assumes only the actual Mathlib smooth-embedding predicate. -/
theorem exists_diagram_of_isSmoothEmbedding {f : Circle → SphereChart.R3}
    (hf : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, SphereChart.R3) ∞ f) :
    ∃ D : Diagram, D.realize = KnotType.mk
      (ChartRepresentatives.realizeSpace (TauCeti.SmoothEmbedding.ofIsSmoothEmbedding f hf)) :=
  exists_diagram_of_spaceEmbedding (TauCeti.SmoothEmbedding.ofIsSmoothEmbedding f hf)

/-- Every actual smooth knot type in S³ is the canonical realization of an independently
specified genuine smooth planar diagram. Coverage is proved, not assumed. -/
theorem diagram_realize_surjective : Function.Surjective Diagram.realize := by
  intro k
  obtain ⟨K, hK⟩ := KnotType.mk_surjective k
  obtain ⟨D, hD⟩ := exists_diagram_of_spaceEmbedding (ChartRepresentatives.fixedChartRepresentative K)
  refine ⟨D, hD.trans ?_⟩
  exact (ChartRepresentatives.mk_realizeSpace_fixedChartRepresentative K).trans hK

/-- Explicit existential form of full actual diagram coverage. -/
theorem exists_diagram_realizing (k : KnotType.Knot) : ∃ D : Diagram, D.realize = k :=
  diagram_realize_surjective k

end KnotHolonomy.Unknotting.DiagramEquivalence
