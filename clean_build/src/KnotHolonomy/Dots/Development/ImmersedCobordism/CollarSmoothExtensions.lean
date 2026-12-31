import KnotHolonomy.Dots.Development.ImmersedCobordism.CollarProductOrientation

/-! # Literal globally smooth Euclidean extensions of all four collar formulas -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- The outer ambient formula extends smoothly across boundary time zero into E4. -/
theorem outerShellCollar_extension_smooth :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E4) ∞
      (fun w : UnitS3 × ℝ => (1 - w.2) • (w.1 : E4)) := by
  exact (contMDiff_const.sub contMDiff_snd).smul (contMDiff_coe_sphere.comp contMDiff_fst)

/-- The actual globally smooth straightening supplies the inner ambient extension. -/
theorem innerShellCollar_extension_smooth (d : ImmersedDisk K) :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E4) ∞
      (fun w : UnitS3 × ℝ => (punctureGeometry d).chart (((punctureGeometry d).radius + w.2) • (w.1 : E4))) := by
  exact (punctureGeometry d).smooth.contMDiff.comp
    ((contMDiff_const.add contMDiff_snd).smul (contMDiff_coe_sphere.comp contMDiff_fst))

theorem outerSourceCollar_extension_smooth :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E2) ∞
      (fun w : Circle × ℝ => (1 - w.2) • circlePoint w.1) :=
  (contMDiff_const.sub contMDiff_snd).smul
    (KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_contMDiff.comp contMDiff_fst)

theorem innerSourceCollar_extension_smooth (d : ImmersedDisk K) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E2) ∞
      (fun w : Circle × ℝ => (punctureGeometry d).center +
        ((punctureGeometry d).radius + w.2) • circlePoint w.1) :=
  contMDiff_const.add ((contMDiff_const.add contMDiff_snd).smul
    (KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_contMDiff.comp contMDiff_fst))

end KnotHolonomy.Dots.Development.ImmersedCobordism
