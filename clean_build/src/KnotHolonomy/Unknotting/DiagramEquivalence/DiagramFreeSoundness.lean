import KnotHolonomy.Unknotting.DiagramEquivalence.HeightIndependence
import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramMoves
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

/-!
# Actual soundness of source reparametrization and planar motion

These two independent generators preserve the actual spatial knot class.
Height independence is used after constructing the appropriate real spatial
embedding family. No Reidemeister case is assumed or included in a purported
full `FreeStep` soundness theorem here.
-/

noncomputable section
open Set
open scoped Manifold ContDiff

namespace KnotHolonomy.Unknotting.DiagramEquivalence

namespace SourceReparametrization

/-- Pulling back the canonical height along the actual source change gives a
compatible height for the reparametrized independent plane diagram. -/
theorem compatible_pullback {D E : Diagram} (r : SourceReparametrization D E) :
    CompatibleHeight E (D.diagramHeight ∘ r.change) := by
  refine ⟨D.diagramHeight_contMDiff.comp r.change.contMDiff, ?_⟩
  intro c
  rw [r.over_eq c]
  exact D.diagramHeight_gt_iff_over (sourceDouble D E r.change r.curve_eq c)

/-- The noncanonical-height realization is literally the source reparametrization
of the original actual embedding. -/
theorem realizationWithHeight_eq {D E : Diagram} (r : SourceReparametrization D E) :
    E.realizationWithHeight (D.diagramHeight ∘ r.change) r.compatible_pullback =
      D.realization.compDiffeomorph r.change := by
  apply TauCeti.SmoothEmbedding.ext
  intro z
  change SphereChart.embedding (PlanarLift.lift E.curve (D.diagramHeight ∘ r.change) z) =
    SphereChart.embedding (PlanarLift.lift D.curve D.diagramHeight (r.change z))
  apply congrArg SphereChart.embedding
  ext i
  fin_cases i
  · exact congrFun (r.curve_eq z) 0
  · exact congrFun (r.curve_eq z) 1
  · rfl

/-- The actual unoriented knot type is unchanged by the independent source move. -/
theorem sound {D E : Diagram} (r : SourceReparametrization D E) : D.realize = E.realize := by
  calc
    D.realize = KnotType.mk (D.realization.compDiffeomorph r.change) :=
      (KnotType.mk_compDiffeomorph D.realization r.change).symm
    _ = KnotType.mk (E.realizationWithHeight (D.diagramHeight ∘ r.change) r.compatible_pullback) :=
      congrArg KnotType.mk r.realizationWithHeight_eq.symm
    _ = E.realize := height_realization_eq_canonical r.compatible_pullback

end SourceReparametrization

namespace PlanarMotion

/-- A genuine globally smooth real-time map into the unit interval. -/
def smoothTime (t : ℝ) : unitInterval :=
  ⟨Real.smoothTransition t, Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩

@[simp] theorem smoothTime_zero : smoothTime 0 = 0 := by
  apply Subtype.ext
  exact Real.smoothTransition.zero

@[simp] theorem smoothTime_one : smoothTime 1 = 1 := by
  apply Subtype.ext
  exact Real.smoothTransition.one

theorem smoothTime_contMDiff : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ smoothTime := by
  apply contMDiff_iff_comp_subtypeVal_Icc.mpr
  exact ⟨Real.smoothTransition.continuous.subtype_mk _, Real.smoothTransition.contDiff.contMDiff⟩

/-- The actual plane curve moved by the given time-slice diffeomorphism. -/
def planarCurve {D E : Diagram} (r : PlanarMotion D E) (t : ℝ) (z : Circle) : Plane :=
  r.motion (smoothTime t, D.curve z)

theorem planarCurve_contMDiff {D E : Diagram} (r : PlanarMotion D E) :
    ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞
      (fun p : ℝ × Circle => r.planarCurve p.1 p.2) :=
  r.motion.contMDiff.comp
    ((smoothTime_contMDiff.comp contMDiff_fst).prodMk (D.smooth.comp contMDiff_snd))

theorem planarCurve_slice_contMDiff {D E : Diagram} (r : PlanarMotion D E) (t : ℝ) :
    ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ (r.planarCurve t) :=
  (r.motion.timeSlice (smoothTime t)).contMDiff.comp D.smooth

theorem planarCurve_regular {D E : Diagram} (r : PlanarMotion D E) (t : ℝ) (z : Circle) :
    IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) (r.planarCurve t) z :=
  (((r.motion.timeSlice (smoothTime t)).isLocalDiffeomorph (D.curve z)).isDiffImmersionAt
    (by simp)).comp (D.regular z)

/-- The original height still separates all double pairs, because the moved
plane curve differs by an injective actual planar diffeomorphism. -/
theorem height_separates {D E : Diagram} (r : PlanarMotion D E) (t : ℝ)
    (x y : Circle) (hxy : x ≠ y) (hplane : r.planarCurve t x = r.planarCurve t y) :
    D.diagramHeight x ≠ D.diagramHeight y :=
  D.diagramHeight_separates x y hxy ((r.motion.timeSlice (smoothTime t)).injective hplane)

/-- An actual spatial family; its vertical coordinate is the original smooth height. -/
def spatialFamily {D E : Diagram} (r : PlanarMotion D E) (p : ℝ × Circle) : PlanarLift.Space :=
  PlanarLift.lift (r.planarCurve p.1) D.diagramHeight p.2

theorem spatialFamily_contMDiff {D E : Diagram} (r : PlanarMotion D E) :
    ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 1)) 𝓘(ℝ, PlanarLift.Space) ∞ r.spatialFamily := by
  apply contMDiff_pi_space.mpr
  intro i
  fin_cases i
  · exact (contMDiff_pi_space.mp r.planarCurve_contMDiff) 0
  · exact (contMDiff_pi_space.mp r.planarCurve_contMDiff) 1
  · exact D.diagramHeight_contMDiff.comp contMDiff_snd

/-- Every spatial slice is constructed as a genuine smooth embedding. -/
theorem spatialFamily_isSmoothEmbedding {D E : Diagram} (r : PlanarMotion D E) (t : ℝ) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, PlanarLift.Space) ∞
      (fun z => r.spatialFamily (t, z)) :=
  PlanarLift.lift_isSmoothEmbedding (r.planarCurve_slice_contMDiff t)
    D.diagramHeight_contMDiff (r.planarCurve_regular t) (r.height_separates t)

@[simp] theorem spatialFamily_zero {D E : Diagram} (r : PlanarMotion D E) (z : Circle) :
    r.spatialFamily (0, z) = D.spaceCurve z := by
  simp [spatialFamily, planarCurve, PlanarLift.lift, Diagram.spaceCurve]

@[simp] theorem spatialFamily_one {D E : Diagram} (r : PlanarMotion D E) (z : Circle) :
    r.spatialFamily (1, z) = PlanarLift.lift E.curve D.diagramHeight z := by
  change ![r.motion (smoothTime 1, D.curve z) 0,
    r.motion (smoothTime 1, D.curve z) 1, D.diagramHeight z] = _
  rw [smoothTime_one, ← TauCeti.Diffeotopy.final_apply, ← r.curve_eq z]
  rfl

/-- The moved diagram retains exactly the original height's strict orders. -/
theorem compatible_originalHeight {D E : Diagram} (r : PlanarMotion D E) :
    CompatibleHeight E D.diagramHeight := by
  refine ⟨D.diagramHeight_contMDiff, ?_⟩
  intro c
  rw [r.over_eq c]
  exact D.diagramHeight_gt_iff_over (planarDouble D E r.motion.final r.curve_eq c)

/-- The independent planar motion preserves the actual S³ knot class. The
ambient S³ diffeotopy comes from the proved compact-support isotopy extension;
no extension of a possibly unbounded planar product map at infinity is assumed. -/
theorem sound {D E : Diagram} (r : PlanarMotion D E) : D.realize = E.realize := by
  have ha : KnotType.AmbientEquiv D.realization
      (E.realizationWithHeight D.diagramHeight r.compatible_originalHeight) := by
    apply ambientEquiv_of_chartIsotopy r.spatialFamily r.spatialFamily_contMDiff
      (fun t _ => r.spatialFamily_isSmoothEmbedding t)
    · intro z
      simp only [Diagram.realization_apply, spatialFamily_zero]
    · intro z
      simp only [Diagram.realizationWithHeight_apply, spatialFamily_one]
  calc
    D.realize = KnotType.mk (E.realizationWithHeight D.diagramHeight r.compatible_originalHeight) :=
      (KnotType.mk_eq_mk_iff _ _).mpr ha
    _ = E.realize := height_realization_eq_canonical r.compatible_originalHeight

end PlanarMotion
end KnotHolonomy.Unknotting.DiagramEquivalence

