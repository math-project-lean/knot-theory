import KnotHolonomy.Dots.Development.ImmersedCobordism.SignedBlowupSheets

/-! # The normalized actual attaching diffeomorphism and preserved radius cuts -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal ComplexConjugate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem normalizedAttachment_target {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) :
    (blowupAttachment (normalizedSiteChart s)).target = s.chart.target \ {y.val} := by
  rw [blowupAttachment_target]
  have heq : {v | v ∈ (normalizedSiteChart s).target ∧ (normalizedSiteChart s).symm v ≠ 0} =
      {v | v ∈ s.chart.target ∧ s.chart.symm v ≠ 0} := by
    ext v
    simp only [mem_ofPred_eq, normalizedSiteChart_target, normalizedSiteChart_symm_apply,
      ne_eq, (siteNormalizer s).symm.map_eq_zero_iff]
  rw [heq, ← blowupAttachment_target, siteAttachment_target]

theorem normalizedAttachment_inverse_smooth {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) :
    ContMDiffOn 𝓘(ℝ, E4) 𝓘(ℝ, ℂ × ℂ) ∞ (blowupAttachment (normalizedSiteChart s)).symm
      (blowupAttachment (normalizedSiteChart s)).target := by
  have hs : ContMDiffOn 𝓘(ℝ, E4) 𝓘(ℝ, E4) ∞ (normalizedSiteChart s).symm
      (blowupAttachment (normalizedSiteChart s)).target :=
    (normalizedSiteChart_inverse_smooth s).contMDiffOn.mono (fun _ hv => hv.1)
  exact realBlowdownInverse_smoothOn.comp hs (fun _ hv => hv.2)

def normalizedAttachmentSource {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) : TopologicalSpace.Opens LocalBlowup :=
  ⟨(blowupAttachment (normalizedSiteChart s)).source, (blowupAttachment (normalizedSiteChart s)).open_source⟩

def normalizedAttachmentTarget {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) : TopologicalSpace.Opens E4 :=
  ⟨(blowupAttachment (normalizedSiteChart s)).target, (blowupAttachment (normalizedSiteChart s)).open_target⟩

/-- Both smooth directions and actual inverse identities precede this Diffeomorph. -/
def normalizedAttachmentDiffeomorph {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) :
    Diffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, E4) (normalizedAttachmentSource s) (normalizedAttachmentTarget s) ∞ where
  toEquiv := (blowupAttachment (normalizedSiteChart s)).toHomeomorphSourceTarget.toEquiv
  contMDiff_toFun := by
    apply (ContMDiff.subtypeVal_comp_iff (normalizedAttachmentTarget s) _).mp
    exact (normalizedSiteBlowdown_smooth s).comp (contMDiff_subtype_val (U := normalizedAttachmentSource s))
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff (normalizedAttachmentSource s) _).mp
    exact (normalizedAttachment_inverse_smooth s).comp_contMDiff
      (contMDiff_subtype_val (U := normalizedAttachmentTarget s)) (fun v => v.property)

@[simp] theorem normalizedAttachmentDiffeomorph_val {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (x : normalizedAttachmentSource s) :
    (normalizedAttachmentDiffeomorph s x).val = s.chart (siteNormalizer s (realBlowdown x.val)) := rfl

@[simp] theorem normalizedAttachmentDiffeomorph_symm_val {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (v : normalizedAttachmentTarget s) :
    ((normalizedAttachmentDiffeomorph s).symm v).val =
      realBlowdownInverse ((siteNormalizer s).symm (s.chart.symm v.val)) := rfl

/-- The same physical compact cut still maps into the old shell interior. -/
theorem normalizedSiteBlowdown_closedBall_subset {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) :
    normalizedSiteBlowdown s '' localBlowupClosedBall s.radius ⊆ interior (PuncturedSpace d) := by
  rintro v ⟨x, hx, rfl⟩
  have hh : normalizedSiteChart s (realBlowdown x) ∈
      normalizedSiteChart s '' Metric.closedBall (0 : E4) s.radius := ⟨_, hx, rfl⟩
  rw [normalizedSiteChart_image_closedBall] at hh
  exact s.closed_image_interior hh

theorem normalizedSiteBlowdown_image_radiusSphere {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) :
    normalizedSiteBlowdown s '' localBlowupRadiusSphere s.radius = coordinateSphere s.chart s.radius := by
  rw [← normalizedSiteChart_coordinateSphere s s.radius]
  apply Subset.antisymm
  · rintro v ⟨x, hx, rfl⟩
    exact ⟨realBlowdown x, hx, rfl⟩
  · rintro v ⟨w, hw, rfl⟩
    have hw0 : w ≠ 0 := by
      intro h
      subst w
      have hh : (0 : ℝ) = s.radius := by simpa using hw
      linarith [s.radius_pos]
    refine ⟨realBlowdownInverse w, ?_, ?_⟩
    · change realBlowdown (realBlowdownInverse w) ∈ Metric.sphere (0 : E4) s.radius
      rwa [realBlowdown_inverse w hw0]
    · change normalizedSiteChart s (realBlowdown (realBlowdownInverse w)) = normalizedSiteChart s w
      rw [realBlowdown_inverse w hw0]

end KnotHolonomy.Dots.Development.ImmersedCobordism
