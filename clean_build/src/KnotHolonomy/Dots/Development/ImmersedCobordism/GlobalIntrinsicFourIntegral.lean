import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalExteriorIntegration

/-! # Intrinsic integration of actual global four-forms

The actual positive reference covector and its concrete measure agree in the
proved complete native/exterior chart cover. The scalar ratio has an exact
frame-independent characterization. Coordinate results retain genuine
integrability and the orientation sign of each old exterior chart.
-/
noncomputable section
open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold ENNReal
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry HalfspaceAtlas

abbrev GlobalFourFormIntegrable (d : ImmersedDisk K) (α : GlobalBlowupFourForm d) : Prop :=
  Integrable (fun q => globalBlowupFourFormRatio d q (α q)) (globalReferenceMeasure d)

def globalBlowupIntrinsicIntegral (d : ImmersedDisk K) (α : GlobalBlowupFourForm d) : ℝ :=
  ∫ q : GlobalBlowup d, globalBlowupFourFormRatio d q (α q) ∂globalReferenceMeasure d

theorem globalBlowupFourFormRatio_zero (d : ImmersedDisk K) (q : GlobalBlowup d) :
    globalBlowupFourFormRatio d q 0 = 0 := by
  unfold globalBlowupFourFormRatio
  simp

theorem globalFourFormIntegralOn_native (d : ImmersedDisk K) (α : GlobalBlowupFourForm d)
    (hα : GlobalFourFormIntegrable d α) (y : ActualDoublePoint d) (b : Bool) :
    IntegrableOn (globalFourFormNativeCoefficient d α (globalCompactFormNativeChart d y b))
      (globalCompactFormNativeChart d y b).target volume ∧
      (∫ q in (globalCompactFormNativeChart d y b).source,
        globalBlowupFourFormRatio d q (α q) ∂globalReferenceMeasure d) =
        ∫ v in (globalCompactFormNativeChart d y b).target,
          globalFourFormNativeCoefficient d α (globalCompactFormNativeChart d y b) v := by
  have h := globalReferenceMeasure_native_integral d y b (fun q => globalBlowupFourFormRatio d q (α q)) hα.integrableOn
  have he : (fun v => globalReferenceNativeDensity d y b v *
      globalBlowupFourFormRatio d ((globalCompactFormNativeChart d y b).symm v)
        (α ((globalCompactFormNativeChart d y b).symm v))) =ᵐ[volume.restrict (globalCompactFormNativeChart d y b).target]
      globalFourFormNativeCoefficient d α (globalCompactFormNativeChart d y b) := by
    filter_upwards [ae_restrict_mem (globalCompactFormNativeChart d y b).open_target.measurableSet] with v hv
    rw [globalFourFormNativeCoefficient_ratio d α y b v hv, mul_comm]
  exact ⟨h.1.congr he, h.2.trans (integral_congr_ae he)⟩

def globalFourFormExteriorOrientedCoefficient (d : ImmersedDisk K) (α : GlobalBlowupFourForm d)
    (a : globalExteriorOpen d) (v : E4) : ℝ :=
  (|orientationDensity (oldShellAmbientChartAt d a.val) v| / orientationDensity (oldShellAmbientChartAt d a.val) v) *
    globalFourFormExtendedCoefficient d α (.inl a) v

theorem globalFourFormExteriorOrientedCoefficient_ratio (d : ImmersedDisk K) (α : GlobalBlowupFourForm d)
    (a : globalExteriorOpen d) (v : E4) (hv : v ∈ globalExteriorCoordinateDomain d a) :
    globalFourFormExteriorOrientedCoefficient d α a v =
      |orientationDensity (oldShellAmbientChartAt d a.val) v| *
        globalBlowupFourFormRatio d (((globalExteriorChart d a).extend (𝓡∂ 4)).symm v)
          (α (((globalExteriorChart d a).extend (𝓡∂ 4)).symm v)) := by
  rw [globalFourFormExteriorOrientedCoefficient, globalFourFormExtendedCoefficient_exterior d α a v hv]
  have hc := orientationDensity_ne_zero _ (globalExteriorChart_extended_target_subset d a hv)
  field_simp

theorem globalFourFormIntegralOn_exterior (d : ImmersedDisk K) (α : GlobalBlowupFourForm d)
    (hα : GlobalFourFormIntegrable d α) (a : globalExteriorOpen d) :
    IntegrableOn (globalFourFormExteriorOrientedCoefficient d α a) (globalExteriorCoordinateDomain d a) volume ∧
      (∫ q in (globalExteriorChart d a).source,
        globalBlowupFourFormRatio d q (α q) ∂globalReferenceMeasure d) =
        ∫ v in globalExteriorCoordinateDomain d a, globalFourFormExteriorOrientedCoefficient d α a v := by
  have h := globalReferenceMeasure_exterior_integral d a (fun q => globalBlowupFourFormRatio d q (α q)) hα.integrableOn
  have he : (fun v => |orientationDensity (oldShellAmbientChartAt d a.val) v| *
      globalBlowupFourFormRatio d (((globalExteriorChart d a).extend (𝓡∂ 4)).symm v)
        (α (((globalExteriorChart d a).extend (𝓡∂ 4)).symm v))) =ᵐ[volume.restrict (globalExteriorCoordinateDomain d a)]
      globalFourFormExteriorOrientedCoefficient d α a := by
    filter_upwards [ae_restrict_mem (globalExteriorCoordinateDomain_measurable d a)] with v hv
    exact (globalFourFormExteriorOrientedCoefficient_ratio d α a v hv).symm
  exact ⟨h.1.congr he, h.2.trans (integral_congr_ae he)⟩

/-- A real integral over the entire actual global quotient, reduced to a supporting actual native chart. -/
theorem globalBlowupIntrinsicIntegral_native_supported (d : ImmersedDisk K) (α : GlobalBlowupFourForm d)
    (hα : GlobalFourFormIntegrable d α) (y : ActualDoublePoint d) (b : Bool)
    (hsupp : ∀ q : GlobalBlowup d, q ∉ (globalCompactFormNativeChart d y b).source → α q = 0) :
    IntegrableOn (globalFourFormNativeCoefficient d α (globalCompactFormNativeChart d y b))
      (globalCompactFormNativeChart d y b).target volume ∧
      globalBlowupIntrinsicIntegral d α = ∫ v in (globalCompactFormNativeChart d y b).target,
        globalFourFormNativeCoefficient d α (globalCompactFormNativeChart d y b) v := by
  have h := globalFourFormIntegralOn_native d α hα y b
  refine ⟨h.1,?_⟩
  have he : (∫ q in (globalCompactFormNativeChart d y b).source,
      globalBlowupFourFormRatio d q (α q) ∂globalReferenceMeasure d) = globalBlowupIntrinsicIntegral d α := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro q hq
    rw [hsupp q hq, globalBlowupFourFormRatio_zero]
  exact he.symm.trans h.2

end KnotHolonomy.Dots.Development.ImmersedCobordism
