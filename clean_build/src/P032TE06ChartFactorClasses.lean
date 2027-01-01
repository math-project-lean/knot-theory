import P032TE06ProductChart
import P032TE06CubeCalibration
import P032TE06LocalProductNaturality
import P032TE06ModuleIso

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory DifferentialGeometry.Topology Set

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW PD04 PD05 PD06 DG01 DG01.RationalCap

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space X] [T2Space Y]

theorem originalChartNeighborhoodIso_hom (e : OpenPartialHomeomorph X (V 2))
    (p : X) (hp : p ∈ e.source) (r : ℕ) :
    (integralLocalHomologyNeighborhoodIso r p e.source e.open_source hp).hom.hom =
      integralRelativeHomologyMap (X := e.source) (Y := X) r (originalChartInclusion e).hom
        (originalChartInclusion_avoids e p hp) := by
  rfl

theorem originalChartInclusion_integral_surjective (e : OpenPartialHomeomorph X (V 2))
    (p : X) (hp : p ∈ e.source) (r : ℕ) :
    Function.Surjective (integralRelativeHomologyMap (X := e.source) (Y := X) r (originalChartInclusion e).hom
      (originalChartInclusion_avoids e p hp)) := by
  rw [← originalChartNeighborhoodIso_hom e p hp r]
  exact P032ModuleIso.hom_surjective
    (integralLocalHomologyNeighborhoodIso r p e.source e.open_source hp)

/-- Excision supplies a genuine source class with both actual map readbacks.
Only its two proved properties are needed by the product calculation. -/
theorem originalChartIntegralPreimage_exists (e : OpenPartialHomeomorph X (V 2))
    (p : X) (hp : p ∈ e.source) (r : ℕ) (a : integralLocalHomology r p) :
    ∃ z : integralLocalHomology (X := e.source) r (originalChartSourcePoint e p hp),
      integralRelativeHomologyMap (X := e.source) (Y := X) r (originalChartInclusion e).hom
        (originalChartInclusion_avoids e p hp) z = a ∧
      integralRelativeHomologyMap (X := e.source) (Y := V 2) r (originalChartRead e p).hom
        (originalChartRead_avoids e p hp) z = physicalChartToZero r e p hp a := by
  obtain ⟨z,hz⟩ := originalChartInclusion_integral_surjective e p hp r a
  refine ⟨z,hz,?_⟩
  have h := physicalRead_push_class (U := e.source) r e (originalChartInclusion e).hom
    (fun z => z.property) p hp (originalChartInclusion_avoids e p hp) z
  have hv := congrArg (fun t : integralLocalHomology r p => physicalChartToZero r e p hp t) hz
  exact h.symm.trans hv

theorem originalChartNormalizer_inverse_read {k : ℕ} (e : OpenPartialHomeomorph X (V k))
    (p : X) (hp : p ∈ e.source) (r : ℕ) (μ : integralLocalHomology r (0 : V k)) :
    physicalChartToZero r e p hp ((actualPhysicalChartNormalizingIso r e p hp).inv.hom μ) = μ := by
  have h := P032ModuleIso.hom_inv (actualPhysicalChartNormalizingIso r e p hp) μ
  rw [actualPhysicalChartNormalizingIso_hom r e p hp] at h
  exact h

#print axioms originalChartIntegralPreimage_exists
#print axioms originalChartNormalizer_inverse_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
