import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupSiteAttachment

/-! # Actual smooth attaching diffeomorphism on the nonexceptional chart overlap -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal ComplexConjugate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem siteAttachment_inverse_smooth {d : ImmersedDisk K} {y : ActualDoublePoint d} (s : DoublePointSite d y) :
    ContMDiffOn 𝓘(ℝ, E4) 𝓘(ℝ, ℂ × ℂ) ∞ (blowupAttachment s.chart).symm
      (blowupAttachment s.chart).target := by
  have hs : ContMDiffOn 𝓘(ℝ, E4) 𝓘(ℝ, E4) ∞ s.chart.symm (blowupAttachment s.chart).target :=
    s.smooth_symm.contMDiffOn.mono (fun _ hv => hv.1)
  exact realBlowdownInverse_smoothOn.comp hs (fun _ hv => hv.2)

def siteAttachmentSource {d : ImmersedDisk K} {y : ActualDoublePoint d} (s : DoublePointSite d y) :
    TopologicalSpace.Opens LocalBlowup :=
  ⟨(blowupAttachment s.chart).source, (blowupAttachment s.chart).open_source⟩

def siteAttachmentTarget {d : ImmersedDisk K} {y : ActualDoublePoint d} (s : DoublePointSite d y) :
    TopologicalSpace.Opens E4 :=
  ⟨(blowupAttachment s.chart).target, (blowupAttachment s.chart).open_target⟩

/-- A genuine attaching diffeomorphism with explicit previously proved inverse.
It retains the actual site's Jacobian sign; no orientation normalization or
quotient gluing is silently included in this construction. -/
def siteAttachmentDiffeomorph {d : ImmersedDisk K} {y : ActualDoublePoint d} (s : DoublePointSite d y) :
    Diffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, E4) (siteAttachmentSource s) (siteAttachmentTarget s) ∞ where
  toEquiv := (blowupAttachment s.chart).toHomeomorphSourceTarget.toEquiv
  contMDiff_toFun := by
    apply (ContMDiff.subtypeVal_comp_iff (siteAttachmentTarget s) _).mp
    exact (siteBlowdown_smooth s).comp (contMDiff_subtype_val (U := siteAttachmentSource s))
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff (siteAttachmentSource s) _).mp
    exact (siteAttachment_inverse_smooth s).comp_contMDiff
      (contMDiff_subtype_val (U := siteAttachmentTarget s)) (fun v => v.property)

@[simp] theorem siteAttachmentDiffeomorph_val {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (x : siteAttachmentSource s) :
    (siteAttachmentDiffeomorph s x).val = s.chart (realBlowdown x.val) := rfl

@[simp] theorem siteAttachmentDiffeomorph_symm_val {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (v : siteAttachmentTarget s) :
    ((siteAttachmentDiffeomorph s).symm v).val = realBlowdownInverse (s.chart.symm v.val) := rfl

end KnotHolonomy.Dots.Development.ImmersedCobordism
