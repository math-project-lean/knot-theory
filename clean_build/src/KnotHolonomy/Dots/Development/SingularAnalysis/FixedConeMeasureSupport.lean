import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeFiniteVolume
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Fresh reconstruction: full support and positive finite mass of the literal
native patched-cone measure. The proof uses its actual open complement inclusion
and the proved positive metric density, without replacing it by round volume. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SphereIntegration

namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone

/-- Genuine native complement measure is positive on every nonempty open set. -/
theorem complementMeasure_fullSupport (K : Representative) :
    (complementMeasure K).IsOpenPosMeasure := by
  exact Measure.IsOpenPosMeasure.comap ((volume : Measure KnotHolonomy.Dots.SharedGeometry.E4).toSphere)
    (complement_isOpen K).isOpenEmbedding_subtypeVal

/-- The actual patched metric density preserves full support for every nonzero cone parameter. -/
theorem patchedConeMeasure_fullSupport (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) :
    (patchedConeMeasure K nu).IsOpenPosMeasure := by
  let := complementMeasure_fullSupport K
  have h : ae (complementMeasure K) ≤ ae (patchedConeMeasure K nu) := by
    intro s hs
    exact (ae_patchedConeMeasure_iff K hnu (fun p => p ∈ s)).mp hs
  exact h.absolutelyContinuous_of_ae.isOpenPosMeasure

/-- A literal complement base point witnesses positive actual spatial mass. -/
theorem patchedConeMeasure_univ_pos (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (b : Complement K) : 0 < patchedConeMeasure K nu univ := by
  let : Nonempty (Complement K) := ⟨b⟩
  let := patchedConeMeasure_fullSupport K hnu
  exact isOpen_univ.measure_pos (patchedConeMeasure K nu) univ_nonempty

/-- Positivity and the separately proved finite-volume theorem give positive real total mass. -/
theorem patchedConeMeasure_real_univ_pos (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (b : Complement K) : 0 < (patchedConeMeasure K nu).real univ := by
  let := patchedConeMeasure_isFinite K hnu
  exact ENNReal.toReal_pos (patchedConeMeasure_univ_pos K hnu.ne' b).ne' (measure_ne_top _ _)

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
