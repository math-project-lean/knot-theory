import KnotHolonomy.ContractRevision20261109.SourceActualCapRelativeNormalFrame

/-!
Actual local normal readouts in the same cap immersion charts.
The chart derivative and the global generated frame give a real two-dimensional
coordinate transition. Its kernel and invertibility are derived from the same
original cap tangent image, rather than supplied as a bundle matching premise.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapNormalReadout
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SurfaceLocalGeometry SurfaceBoundaryDefiningFunction
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapCollarField SourceActualCapNormalComplement

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capNormalChartReadout (p q : CapSurface x) : E4 →L[ℝ] ℂ :=
  (ContinuousLinearMap.snd ℝ Plane ℂ).comp
    (fderiv ℝ (capAmbientChart x d p) ((sourceCap x d).map q))

@[simp] theorem capNormalChartReadout_apply (p q : CapSurface x) (y : E4) :
    capNormalChartReadout x d p q y=
      (fderiv ℝ (capAmbientChart x d p) ((sourceCap x d).map q) y).2 := rfl

theorem capNormalChartReadout_tangent (p q : CapSurface x)
    (hq : q∈(capSurfaceChart x d p).source) (v : TangentSpace boundaryModel q) :
    capNormalChartReadout x d p q (mvfderiv boundaryModel (sourceCap x d).map q v)=0 := by
  rw [capNormalChartReadout_apply,capAmbientChart_embedding_derivative x d p q hq v]

theorem capNormalChartReadout_zero_iff (p q : CapSurface x)
    (hq : q∈(capSurfaceChart x d p).source) (y : E4) :
    capNormalChartReadout x d p q y=0 ↔
      y∈(mvfderiv boundaryModel (sourceCap x d).map q).range := by
  constructor
  · intro h
    change ∃ v, mvfderiv boundaryModel (sourceCap x d).map q v=y
    obtain ⟨v,hv⟩ := capSurfaceChart_derivative_surjective x d p q hq
      (fderiv ℝ (capAmbientChart x d p) ((sourceCap x d).map q) y).1
    refine ⟨v,?_⟩
    have he : fderiv ℝ (capAmbientChart x d p) ((sourceCap x d).map q)
        (mvfderiv boundaryModel (sourceCap x d).map q v)=
      fderiv ℝ (capAmbientChart x d p) ((sourceCap x d).map q) y := by
      rw [capAmbientChart_embedding_derivative x d p q hq v,hv]
      apply Prod.ext
      · rfl
      · exact h.symm
    have hi := capAmbientChart_inverse_derivative x d p _ (capAmbientChart_maps_cap x d p q hq)
    have hh := congrArg (fderiv ℝ (capAmbientChart x d p).symm
      (capAmbientChart x d p ((sourceCap x d).map q))) he
    change (fderiv ℝ (capAmbientChart x d p).symm
      (capAmbientChart x d p ((sourceCap x d).map q))).comp
        (fderiv ℝ (capAmbientChart x d p) ((sourceCap x d).map q))
          (mvfderiv boundaryModel (sourceCap x d).map q v)=
      (fderiv ℝ (capAmbientChart x d p).symm
        (capAmbientChart x d p ((sourceCap x d).map q))).comp
          (fderiv ℝ (capAmbientChart x d p) ((sourceCap x d).map q)) y at hh
    simpa only [hi,ContinuousLinearMap.id_apply] using hh
  · rintro ⟨v,hv⟩
    change mvfderiv boundaryModel (sourceCap x d).map q v=y at hv
    rw [←hv,capNormalChartReadout_tangent x d p q hq]

def capNormalChartTransition (p q : CapSurface x) : (ℝ × ℝ) →L[ℝ] ℂ :=
  (capNormalChartReadout x d p q).comp (capNormalFrame x d q)

theorem capNormalChartTransition_injective (p q : CapSurface x)
    (hq : q∈(capSurfaceChart x d p).source) :
    Injective (capNormalChartTransition x d p q) := by
  apply (capNormalChartTransition x d p q).toLinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro z hz
  change capNormalChartReadout x d p q (capNormalFrame x d q z)=0 at hz
  have h := (capNormalCoordinates_zero_iff x d q _).mpr
    ((capNormalChartReadout_zero_iff x d p q hq _).mp hz)
  simpa only [capNormalCoordinates_frame] using h

theorem capNormalChartTransition_bijective (p q : CapSurface x)
    (hq : q∈(capSurfaceChart x d p).source) :
    Bijective (capNormalChartTransition x d p q) := by
  have hd : Module.finrank ℝ (ℝ × ℝ)=Module.finrank ℝ ℂ := by
    simp [Module.finrank_prod,Complex.finrank_real_complex]
  exact ⟨capNormalChartTransition_injective x d p q hq,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp
      (capNormalChartTransition_injective x d p q hq)⟩

theorem capNormalChartReadout_coordinates (p q : CapSurface x)
    (hq : q∈(capSurfaceChart x d p).source) (y : E4) :
    capNormalChartTransition x d p q (capNormalCoordinates x d q y)=
      capNormalChartReadout x d p q y := by
  have hs := (capNormalSplitting x d q).apply_symm_apply y
  have he := congrArg (capNormalChartReadout x d p q) hs
  change capNormalChartReadout x d p q
    (mvfderiv boundaryModel (sourceCap x d).map q ((capNormalSplitting x d q).symm y).1+
      capNormalFrame x d q ((capNormalSplitting x d q).symm y).2)=_ at he
  rw [map_add,capNormalChartReadout_tangent x d p q hq,zero_add] at he
  exact he

#print axioms capNormalChartReadout_zero_iff
#print axioms capNormalChartTransition_bijective
#print axioms capNormalChartReadout_coordinates
end KnotHolonomy.ContractRevision20261109.SourceActualCapNormalReadout
