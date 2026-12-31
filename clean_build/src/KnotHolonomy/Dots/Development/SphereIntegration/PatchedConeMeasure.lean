import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeVolumeAnchor
import KnotHolonomy.Dots.Development.SphereIntegration.ComplementMeasure

/-! The measure obtained from the actual native patched metric's intrinsic
positive square-root Gram determinant relative to the proved native round
measure. Its coordinate determinant characterization is proved separately. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory Metric Module Manifold
open scoped InnerProductSpace Manifold ContDiff Matrix ENNReal

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ReferenceConnection

/-- Continuity is valid even at degenerate parameter zero; strict positivity
and metric interpretation below require the proved nonzero parameter. -/
theorem patchedConeVolumeRatio_continuous (K : Representative) (nu : ℝ) (z₀ : Circle) :
    Continuous (patchedConeVolumeRatio K nu z₀) :=
  Real.continuous_sqrt.comp (patchedConeGram_det_contMDiff K nu z₀).continuous

/-- Canonical actual patched-cone measure. The auxiliary anchor is immaterial
by the proved determinant invariance, and no round volume substitution is made. -/
def patchedConeMeasure (K : Representative) (nu : ℝ) : Measure (Complement K) :=
  (complementMeasure K).withDensity (fun p => ENNReal.ofReal (patchedConeVolumeRatio K nu 1 p))

theorem patchedConeMeasure_eq_withDensity (K : Representative) (nu : ℝ) (z₀ : Circle) :
    patchedConeMeasure K nu = (complementMeasure K).withDensity
      (fun p => ENNReal.ofReal (patchedConeVolumeRatio K nu z₀ p)) := by
  unfold patchedConeMeasure
  apply congrArg (fun w : Complement K → ENNReal => (complementMeasure K).withDensity w)
  funext p
  exact congrArg ENNReal.ofReal (patchedConeVolumeRatio_anchor_independent K nu 1 z₀ p)

instance patchedConeMeasure_sigmaFinite (K : Representative) (nu : ℝ) :
    SigmaFinite (patchedConeMeasure K nu) := by
  unfold patchedConeMeasure
  infer_instance

/-- Nonnegative integration uses the actual metric determinant, including
possibly infinite integrals; no Bochner totalization is involved. -/
theorem patchedConeMeasure_lintegral (K : Representative) (nu : ℝ) (z₀ : Circle)
    (f : Complement K → ENNReal) (hf : Measurable f) :
    (∫⁻ p, f p ∂patchedConeMeasure K nu) =
      ∫⁻ p, ENNReal.ofReal (patchedConeVolumeRatio K nu z₀ p) * f p ∂complementMeasure K := by
  rw [patchedConeMeasure_eq_withDensity K nu z₀,
    lintegral_withDensity_eq_lintegral_mul _
      (patchedConeVolumeRatio_continuous K nu z₀).measurable.ennreal_ofReal hf]
  rfl

/-- Positive finite metric density preserves exactly the native a.e. relation. -/
theorem ae_patchedConeMeasure_iff (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (P : Complement K → Prop) :
    (∀ᵐ p ∂patchedConeMeasure K nu, P p) ↔ ∀ᵐ p ∂complementMeasure K, P p := by
  rw [patchedConeMeasure, ae_withDensity_iff
    (patchedConeVolumeRatio_continuous K nu 1).measurable.ennreal_ofReal]
  have hpos (p : Complement K) : ENNReal.ofReal (patchedConeVolumeRatio K nu 1 p) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (patchedConeVolumeRatio_pos K hnu 1 p)).ne'
  constructor
  · intro h
    filter_upwards [h] with p hp
    exact hp (hpos p)
  · intro h
    filter_upwards [h] with p hp
    exact fun _ => hp

theorem patchedConeGram_outside_cutoff (K : Representative) (nu : ℝ) (z₀ : Circle)
    {p : Complement K} (hp : p ∉ cutoffRegion K) : patchedConeGram K nu z₀ p = 1 := by
  ext i j
  rw [patchedConeGram_apply, patchedConeInner_outside_cutoff K nu hp,
    complementRoundFrame_basis_inner]
  rfl

/-- Exact agreement with native round volume density off the patch, with no
assumption about the smaller tube's measure. -/
theorem patchedConeVolumeRatio_outside_cutoff (K : Representative) (nu : ℝ) (z₀ : Circle)
    {p : Complement K} (hp : p ∉ cutoffRegion K) : patchedConeVolumeRatio K nu z₀ p = 1 := by
  rw [patchedConeVolumeRatio, patchedConeGram_outside_cutoff K nu z₀ hp, Matrix.det_one, Real.sqrt_one]

end KnotHolonomy.Dots.Development.SphereIntegration
