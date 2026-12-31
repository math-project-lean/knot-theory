import KnotHolonomy.Dots.Development.SphereIntegration.TubeArclengthSourceMeasure
import KnotHolonomy.Dots.Development.SphereIntegration.TubeArclengthCovector
import KnotHolonomy.Dots.Development.SphereIntegration.TubeCartesianExtension

/-! Genuine local arclength/normal coordinates and the actual Cartesian source frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Unknotting.DiagramEquivalence

/-- The true arclength partial chart times the unchanged normal plane. -/
def tubeArclengthSourceChart (K : Representative) (c : Circle) :
    OpenPartialHomeomorph Source (ℝ × E2) :=
  (tubeArclengthChart K c).prod (Homeomorph.refl E2).toOpenPartialHomeomorph

theorem tubeArclengthSourceChart_apply (K : Representative) (c : Circle) (x : Source) :
    tubeArclengthSourceChart K c x = (tubeArclengthChart K c x.1, x.2) := rfl

theorem tubeArclengthSourceChart_symm_apply (K : Representative) (c : Circle) (q : ℝ × E2) :
    (tubeArclengthSourceChart K c).symm q = tubeArclengthSourceParam K c q := rfl

theorem tubeArclengthSourceChart_source (K : Representative) (c : Circle) :
    (tubeArclengthSourceChart K c).source = {x : Source | x.1 ∈ tubeLongitudeArc c} := by
  ext x
  simp [tubeArclengthSourceChart, tubeArclengthChart_source]

theorem tubeArclengthSourceChart_target (K : Representative) (c : Circle) :
    (tubeArclengthSourceChart K c).target = (tubeArclengthChart K c).target ×ˢ Set.univ := rfl

theorem tubeArclengthSourceChart_contMDiffAt (K : Representative) (c : Circle) {x : Source}
    (hx : x ∈ (tubeArclengthSourceChart K c).source) :
    ContMDiffAt sourceModel 𝓘(ℝ, ℝ × E2) ∞ (tubeArclengthSourceChart K c) x := by
  have hs : x.1 ∈ (tubeArclengthChart K c).source := hx.1
  exact ((tubeArclengthChart_contMDiffAt K c hs).comp x contMDiffAt_fst).prodMk_space contMDiffAt_snd

theorem tubeArclengthSourceParam_contMDiff (K : Representative) (c : Circle) :
    ContMDiff 𝓘(ℝ, ℝ × E2) sourceModel ∞ (tubeArclengthSourceParam K c) :=
  ((tubeArclengthChart_symm_contMDiff K c).comp contDiff_fst.contMDiff).prodMk contDiff_snd.contMDiff

/-- The entire native differential keeps true speed in its longitudinal row. -/
theorem tubeArclengthSourceChart_mvfderiv (K : Representative) (c : Circle) {x : Source}
    (hx : x ∈ (tubeArclengthSourceChart K c).source) (u : TangentSpace sourceModel x) :
    mvfderiv sourceModel (tubeArclengthSourceChart K c) x u =
      (tubeLongitudinalSpeed K x.1 * tubeLongitudeForm x.1 u.1, u.2) := by
  have hf := (tubeArclengthSourceChart_contMDiffAt K c hx).mdifferentiableAt (by simp)
  have hs := (tubeArclengthChart_contMDiffAt K c hx.1).mdifferentiableAt (by simp)
  have h0 := congrArg (fun L => L u) (mvfderiv_comp x differentiableAt_fst.mdifferentiableAt hf)
  have h1 := congrArg (fun L => L u) (mvfderiv_comp x differentiableAt_snd.mdifferentiableAt hf)
  rw [mvfderiv_eq_fderiv, fderiv_fst] at h0
  rw [mvfderiv_eq_fderiv, fderiv_snd] at h1
  have hh := congrArg (fun L => L u) (mvfderiv_comp x hs mdifferentiableAt_fst)
  rw [mfderiv_fst, tubeArclengthChart_mvfderiv K c hx.1] at hh
  apply Prod.ext
  · exact h0.symm.trans hh
  · change (mvfderiv sourceModel (tubeArclengthSourceChart K c) x u).2 = u.2
    change mvfderiv sourceModel Prod.snd x u = _ at h1
    rw [mvfderiv, mfderiv_snd] at h1
    exact h1.symm

/-- Each genuine unit Cartesian source field becomes its positive constant coordinate field. -/
theorem tubeArclengthSourceChart_frame (K : Representative) (c : Circle) {x : Source}
    (hx : x ∈ (tubeArclengthSourceChart K c).source) (i : Fin 3) :
    mvfderiv sourceModel (tubeArclengthSourceChart K c) x (tubeCartesianSourceFrame K x i) =
      ![((1 : ℝ), (0 : E2)), (0, EuclideanSpace.single 0 1), (0, EuclideanSpace.single 1 1)] i := by
  rw [tubeArclengthSourceChart_mvfderiv K c hx]
  fin_cases i <;> simp [tubeCartesianSourceFrame, tubeLongitudeForm_angularDirection,
    (tubeLongitudinalSpeed_pos K x.1).ne']

/-- The normal coordinate and its actual Euclidean radius are unchanged. -/
theorem tubeArclengthSourceParam_normal (K : Representative) (c : Circle) (q : ℝ × E2) :
    (tubeArclengthSourceParam K c q).2 = q.2 ∧ ‖(tubeArclengthSourceParam K c q).2‖ = ‖q.2‖ :=
  ⟨rfl, rfl⟩

end KnotHolonomy.Dots.Development.SphereIntegration
