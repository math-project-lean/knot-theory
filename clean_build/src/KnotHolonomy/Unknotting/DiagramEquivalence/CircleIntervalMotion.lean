import KnotHolonomy.Unknotting.DiagramEquivalence.IsotopyExtension
import KnotHolonomy.Unknotting.DiagramEquivalence.ChartDiffeotopy
import KnotHolonomy.Unknotting.DiagramEquivalence.PlanarLift

/-!
# Actual sphere motions between two embedded spatial movie slices

Affine time reparameterization reduces an arbitrary interval to the proved
compactly supported circle isotopy extension. The actual compact Euclidean
motion is extended across the north pole, preserving the fixed sphere chart.
The hypotheses concern actual spatial embeddings, not diagram equivalences.
-/

noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Unknotting.DiagramEquivalence.CircleIntervalMotion

abbrev Space := PlanarLift.Space

/-- An actual sphere diffeotopy transports the two spatial slices whenever all
intermediate affine-time slices are genuine smooth embeddings. -/
theorem exists_sphere_interval_motion (F : ℝ × Circle → Space)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ F)
    (a b : ℝ)
    (hemb : ∀ s ∈ Icc (0 : ℝ) 1,
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞
        (fun z => F ((1 - s) * a + s * b, z))) :
    ∃ Ψ : TauCeti.Diffeotopy (𝓡 3) ∞ KnotType.S3,
      ∀ z, Ψ.final (SphereChart.embedding (F (a, z))) =
        SphereChart.embedding (F (b, z)) := by
  let G : ℝ × Circle → Space := fun p => F ((1 - p.1) * a + p.1 * b, p.2)
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ G := by
    exact hF.comp
      ((((contMDiff_const.sub contMDiff_fst).mul contMDiff_const).add
        (contMDiff_fst.mul contMDiff_const)).prodMk contMDiff_snd)
  obtain ⟨Φ, L, hL, hfix, hmove⟩ := exists_circle_endpoint_diffeotopy G hG hemb
  have hmove' (z : Circle) : Φ.final (F (a, z)) = F (b, z) := by
    simpa only [G, sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] using hmove z
  refine ⟨chartDiffeotopy SphereChart.northPole Φ L hL hfix, ?_⟩
  intro z
  change chartDiffeotopy SphereChart.northPole Φ L hL hfix
    (1, SphereChart.embeddingAt SphereChart.northPole (F (a, z))) = _
  rw [chartDiffeotopy_apply_embedding]
  change SphereChart.embedding (Φ.final (F (a, z))) = _
  rw [hmove' z]

/-- Ordered interval form: no embeddings outside the specified interval are
required, even though the smooth movie itself is globally defined. -/
theorem exists_sphere_interval_motion_of_ordered (F : ℝ × Circle → Space)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ F)
    {a b : ℝ} (hab : a ≤ b)
    (hemb : ∀ t ∈ Icc a b,
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun z => F (t, z))) :
    ∃ Ψ : TauCeti.Diffeotopy (𝓡 3) ∞ KnotType.S3,
      ∀ z, Ψ.final (SphereChart.embedding (F (a, z))) =
        SphereChart.embedding (F (b, z)) := by
  apply exists_sphere_interval_motion F hF a b
  intro s hs
  apply hemb
  constructor <;> nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hab),
    mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hab)]

end KnotHolonomy.Unknotting.DiagramEquivalence.CircleIntervalMotion
