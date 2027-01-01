import KnotHolonomy.Dots.Development.SphereIntegration.ComplementDensityCoordinates
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeMeasure
import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualMetric
import Lean.Util.CollectAxioms

/-! The literal physical boundary measure, extended by zero across the knot,
and its original stereographic coordinate density. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 800000
open Set Function MeasureTheory
open scoped ENNReal Topology

namespace P038.BoundaryDensity
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SphereIntegration

def physicalBoundaryMeasure (K : Representative) (nu : ℝ) : Measure S3 :=
  Measure.map (fun p : Complement K => p.val) (patchedConeMeasure K nu)

theorem physicalBoundaryMeasure_knot (K : Representative) (nu : ℝ) :
    physicalBoundaryMeasure K nu (complementOpen K : Set S3)ᶜ = 0 := by
  rw [physicalBoundaryMeasure,
    Measure.map_apply continuous_subtype_val.measurable
      (complementOpen K).isOpen.isClosed_compl.measurableSet]
  have hpre : (fun p : Complement K => p.val) ⁻¹' (complementOpen K : Set S3)ᶜ = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact hp p.property
  rw [hpre, measure_empty]

/-- Exact product of original round chart density and original patched
metric volume ratio, with the original coordinate extension outside range. -/
theorem patchedCone_coordinate_measure (K : Representative) (nu : ℝ) (z₀ : Circle) :
    Measure.map (complementCoordinates K z₀) (patchedConeMeasure K nu) =
      volume.withDensity (fun x => ENNReal.ofReal (chartDensity x) *
        complementCoordinateExtension K z₀
          (fun p => ENNReal.ofReal (patchedConeVolumeRatio K nu z₀ p)) x) := by
  rw [patchedConeMeasure_eq_withDensity K nu z₀]
  exact complementMeasure_map_withDensity_coordinates K z₀ _
    (patchedConeVolumeRatio_continuous K nu z₀).measurable.ennreal_ofReal

theorem patchedCone_coordinate_density_at (K : Representative) (nu : ℝ)
    (z₀ : Circle) (p : Complement K) :
    ENNReal.ofReal (chartDensity (complementCoordinates K z₀ p)) *
      complementCoordinateExtension K z₀
        (fun q => ENNReal.ofReal (patchedConeVolumeRatio K nu z₀ q))
          (complementCoordinates K z₀ p) =
      ENNReal.ofReal (chartDensity (complementCoordinates K z₀ p)) *
        ENNReal.ofReal (patchedConeVolumeRatio K nu z₀ p) := by
  rw [complementCoordinateExtension_apply]

#print axioms physicalBoundaryMeasure_knot
#print axioms patchedCone_coordinate_measure

end P038.BoundaryDensity
