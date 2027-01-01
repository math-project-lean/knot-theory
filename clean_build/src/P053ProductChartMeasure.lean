import P053NativeChartMeasure
import BoundaryDensityCoordinateMeasure
import P037CylinderInverseDerivative

/-! Whole translated cylinder chart measures, built from the literal
boundary chart measure and the unchanged Lebesgue raw-time product. -/
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxErrors 20
open Set Function MeasureTheory Filter
open scoped Topology ENNReal
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceActualCapSphereRegularity
open Geometry.GG41Product Geometry.GG41ProductMeasure

namespace P053.ProductChartMeasure
universe u v

/-- A volume-preserving coordinate equivalence transports the actual
restricted density. Only continuity on the actual domain is used. -/
theorem transport_density_on
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (e : X ≃ᵐ Y) (mu : Measure X) (nu : Measure Y)
    (he : MeasurePreserving e mu nu) (U : Set Y) (hU : MeasurableSet U)
    (rho : Y → ℝ≥0∞) (hrho : ContinuousOn rho U)
    (rhoX : X → ℝ≥0∞) (hread : ∀ x, e x ∈ U → rhoX x = rho (e x)) :
    Measure.map e ((mu.restrict (e ⁻¹' U)).withDensity rhoX) =
      (nu.restrict U).withDensity rho := by
  let r := U.piecewise rho (fun _ => 0)
  have hr : Measurable r := hrho.measurable_piecewise continuous_const.continuousOn hU
  have hfirst : (mu.restrict (e ⁻¹' U)).withDensity rhoX =
      (mu.restrict (e ⁻¹' U)).withDensity (r ∘ e) := by
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (e.measurable hU)] with x hx
    have hxU : e x ∈ U := hx
    exact (hread x hxU).trans (by simp [r,hxU])
  have hlast : (nu.restrict U).withDensity r = (nu.restrict U).withDensity rho := by
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem hU] with y hy
    simp [r,hy]
  rw [hfirst]
  have hm := P038.BoundaryDensity.measurableEquiv_map_withDensity e
    (mu.restrict (e ⁻¹' U)) (nu.restrict U) (he.restrict_preimage hU)
    (r ∘ e) (hr.comp e.measurable)
  simpa only [Function.comp_apply,MeasurableEquiv.apply_symm_apply,hlast] using hm

variable {Y : Type u} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]
  (e : OpenPartialHomeomorph Y BoundaryCoord) (mu : Measure Y) [SFinite mu]
  (rho : BoundaryCoord → ℝ≥0∞) (hrho : ContinuousOn rho e.target)
  (hboundary : Measure.map e.symm
    ((volume.restrict e.target).withDensity rho) = mu.restrict e.source)

include hrho hboundary in
/-- A full real translated product chart retains the exact same boundary
measure and raw-time Lebesgue measure. It adds no cover divisor. -/
theorem raw_inverse_parameter_measure
    (a : ℝ) (rho4 : E4 → ℝ≥0∞)
    (hread : ∀ z, (originalProductCoordinates z).1 ∈ e.target →
      rho4 z = rho (originalProductCoordinates z).1) :
    Measure.map (P037OriginalProduct.rawInverseParameter e.symm a)
      ((volume.restrict {z : E4 | (originalProductCoordinates z).1 ∈ e.target}).withDensity rho4) =
        (mu.prod (volume : Measure ℝ)).restrict (e.source ×ˢ univ) := by
  let r : BoundaryCoord → ℝ≥0∞ := e.target.piecewise rho (fun _ => 0)
  have hr : Measurable r := hrho.measurable_piecewise continuous_const.continuousOn e.open_target.measurableSet
  let f : BoundaryCoord → Y := e.target.piecewise e.symm (fun _ => Classical.arbitrary Y)
  have hf : Measurable f := e.symm.continuousOn.measurable_piecewise
    continuous_const.continuousOn e.open_target.measurableSet
  let nuB : Measure BoundaryCoord := (volume.restrict e.target).withDensity r
  have hdB : nuB = (volume.restrict e.target).withDensity rho := by
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem e.open_target.measurableSet] with z hz
    simp [r,hz]
  have hmemB : ∀ᵐ z ∂nuB, z ∈ e.target :=
    (ae_restrict_mem e.open_target.measurableSet).filter_mono
      (Measure.ae_le_iff_absolutelyContinuous.mpr (withDensity_absolutelyContinuous _ _))
  have hfB : Measure.map f nuB = mu.restrict e.source := by
    calc
      _ = Measure.map e.symm nuB := Measure.map_congr (by
        filter_upwards [hmemB] with z hz
        simp [f,hz])
      _ = _ := by rw [hdB]; exact hboundary
  let coord : E4 ≃ᵐ Model := originalProductCoordinates.toHomeomorph.toMeasurableEquiv
  let U : Set Model := e.target ×ˢ univ
  let nu4 := (volume.restrict {z : E4 | (originalProductCoordinates z).1 ∈ e.target}).withDensity rho4
  have hcoord : Measure.map coord nu4 = nuB.prod (volume : Measure ℝ) := by
    have ht := transport_density_on coord volume ((volume : Measure BoundaryCoord).prod (volume : Measure ℝ))
      originalProductCoordinates_measurePreserving U (e.open_target.measurableSet.prod MeasurableSet.univ)
      (fun z : Model => rho z.1) (hrho.comp continuous_fst.continuousOn (fun _ hz => hz.1))
      rho4 (fun z hz => hread z hz.1)
    have hd : (((volume : Measure BoundaryCoord).prod (volume : Measure ℝ)).restrict U).withDensity
        (fun z => rho z.1) =
        (((volume : Measure BoundaryCoord).prod (volume : Measure ℝ)).restrict U).withDensity
        (fun z => r z.1) := by
      apply withDensity_congr_ae
      filter_upwards [ae_restrict_mem (e.open_target.measurableSet.prod MeasurableSet.univ)] with z hz
      simp [r,hz.1]
    have hdom : coord ⁻¹' U = {z : E4 | (originalProductCoordinates z).1 ∈ e.target} := by
      ext z
      change ((originalProductCoordinates z).1 ∈ e.target ∧ (originalProductCoordinates z).2 ∈ (univ : Set ℝ)) ↔
        (originalProductCoordinates z).1 ∈ e.target
      simp only [mem_univ,and_true]
    rw [hdom,hd] at ht
    rw [prod_withDensity_left hr,Measure.restrict_prod_eq_prod_univ]
    exact ht
  let T : Model → Y × ℝ := fun z => (f z.1,z.2-a)
  have hT : Measurable T := (hf.comp measurable_fst).prodMk (measurable_snd.sub_const a)
  have hmapT : Measure.map T (nuB.prod (volume : Measure ℝ)) =
      (mu.restrict e.source).prod (volume : Measure ℝ) := by
    have hp := Measure.map_prod_map nuB (volume : Measure ℝ) hf
      (measurable_id.sub_const a)
    have htime : Measure.map (fun t : ℝ => t-a) volume = (volume : Measure ℝ) :=
      by simpa only [sub_eq_add_neg] using (measurePreserving_add_right volume (-a)).map_eq
    have hfun : T = Prod.map f (fun t : ℝ => t-a) := by funext z; rfl
    rw [hfun]
    simpa only [id_eq,hfB,htime] using hp.symm
  have hsame : P037OriginalProduct.rawInverseParameter e.symm a =ᵐ[nu4] T ∘ coord := by
    have hm : ∀ᵐ z ∂nu4, (originalProductCoordinates z).1 ∈ e.target :=
      (ae_restrict_mem (e.open_target.measurableSet.preimage
        (continuous_fst.comp originalProductCoordinates.continuous).measurable)).filter_mono
          (Measure.ae_le_iff_absolutelyContinuous.mpr (withDensity_absolutelyContinuous _ _))
    filter_upwards [hm] with z hz
    apply Prod.ext
    · change e.symm (originalProductCoordinates z).1 = f (originalProductCoordinates z).1
      simp [f,hz]
    · rfl
  rw [Measure.map_congr hsame,← Measure.map_map hT coord.measurable,hcoord,hmapT]
  exact Measure.restrict_prod_eq_prod_univ e.source

#print axioms transport_density_on
#print axioms raw_inverse_parameter_measure
end P053.ProductChartMeasure
end
