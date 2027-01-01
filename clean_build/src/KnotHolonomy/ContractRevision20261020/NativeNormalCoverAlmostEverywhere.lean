import KnotHolonomy.ContractRevision20261020.NativeOriginalConeCoverMetric
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The literal normal axis is a proper linear subspace of the original
four-dimensional model and is null for its actual Lebesgue measure.
Consequently the original off-axis cover occupies almost all of its
full, open uniformizing source, including every normal sheet. -/
noncomputable section
open Set Function MeasureTheory
open scoped Topology ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeNormalCoverAlmostEverywhere
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open PositiveWeightSupply NativeNormalCoverMetricCoordinates

theorem actualNormalAxis_measure_zero :
    volume {z : Model 4 | ASDGeometry.normalProjection z = 0} = 0 := by
  let L := ASDGeometry.normalProjection.toLinearMap
  have hL : L ≠ 0 := by
    intro h
    have hz := congrArg (fun A : Model 4 →ₗ[ℝ] Model 2 =>
      A (ASDGeometry.normalInclusion (EuclideanSpace.basisFun (Fin 2) ℝ 0))) h
    have hv : EuclideanSpace.basisFun (Fin 2) ℝ 0 = 0 := by
      simpa only [L,ContinuousLinearMap.coe_coe,actualNormalProjection_normalInclusion,
        LinearMap.zero_apply] using hz
    exact (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ne_zero 0 hv
  have hk : LinearMap.ker L ≠ ⊤ := fun h => hL (LinearMap.ker_eq_top.mp h)
  exact Measure.addHaar_submodule volume (LinearMap.ker L) hk

theorem actualNormalProjection_ne_zero_ae :
    ∀ᵐ z : Model 4, ASDGeometry.normalProjection z ≠ 0 := by
  apply ae_iff.mpr
  simpa only [not_not] using actualNormalAxis_measure_zero

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

theorem actualOffAxisSource_mem_of_normalProjection_ne_zero (nu : ℕ)
    (C : ASDGeometry.AdaptedNormalChart G) (z : Model 4)
    (hz : z ∈ ASDGeometry.uniformizingSource G nu C)
    (hn : ASDGeometry.normalProjection z ≠ 0) :
    z ∈ ASDAdjoint.OffAxisSource (G := G) nu C := by
  refine ⟨hz,?_⟩
  intro hs
  have hc := (C.surface_iff (ASDGeometry.normalUniformizingCoordinates nu z) hz).mp hs
  have hzero : ASDGeometry.normalProjection
      (ASDGeometry.normalUniformizingCoordinates nu z) = 0 := by
    rw [actualNormalProjection_coordinates]
    ext i
    fin_cases i <;> simp [hc.1,hc.2]
  rw [actualNormalProjection_uniformizing] at hzero
  exact coverMap_ne_zero nu hn hzero

theorem actualOffAxisSource_ae (nu : ℕ) (C : ASDGeometry.AdaptedNormalChart G) :
    ∀ᵐ z ∂volume.restrict (ASDGeometry.uniformizingSource G nu C),
      z ∈ ASDAdjoint.OffAxisSource (G := G) nu C := by
  filter_upwards [ae_restrict_mem (ASDGeometry.uniformizingSource_isOpen G nu C).measurableSet,
    ae_restrict_of_ae actualNormalProjection_ne_zero_ae] with z hz hn
  exact actualOffAxisSource_mem_of_normalProjection_ne_zero G nu C z hz hn

/-- A continuous scalar quantity which is nonnegative on the actual
off-axis source remains nonnegative at the axis of this SAME cover. -/
theorem actualCover_continuous_nonneg_of_offAxis (nu : ℕ)
    (C : ASDGeometry.AdaptedNormalChart G) (f : Model 4 → ℝ)
    (hf : ContinuousOn f (ASDGeometry.uniformizingSource G nu C))
    (hn : ∀ z : ASDAdjoint.OffAxisSource (G := G) nu C, 0 ≤ f z.val) :
    ∀ z ∈ ASDGeometry.uniformizingSource G nu C, 0 ≤ f z := by
  have he : (fun z => max 0 (f z)) =ᵐ[
      volume.restrict (ASDGeometry.uniformizingSource G nu C)] f := by
    filter_upwards [actualOffAxisSource_ae G nu C] with z hz
    exact max_eq_right (hn ⟨z,hz⟩)
  have hm : ContinuousOn (fun z => max 0 (f z)) (ASDGeometry.uniformizingSource G nu C) :=
    continuous_max.comp_continuousOn (continuousOn_const.prodMk hf)
  have hp := Measure.eqOn_open_of_ae_eq he (ASDGeometry.uniformizingSource_isOpen G nu C) hm hf
  intro z hz
  exact (max_eq_right_iff.mp (hp hz))

#print axioms actualNormalAxis_measure_zero
#print axioms actualOffAxisSource_ae
#print axioms actualCover_continuous_nonneg_of_offAxis

end KnotHolonomy.ContractRevision20261020.NativeNormalCoverAlmostEverywhere
