import P053PartialChartMeasure
import KnotHolonomy.P002I02.OriginalNativeMetric

/-! The SAME original full physical measure on each regular native chart,
derived from hS.volume through its original preferred chart and inclusion. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 100000
open Set Function MeasureTheory Manifold
open scoped Topology ENNReal Manifold
namespace P053.RetainedMeasure
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
attribute [local instance] originalAmbientMeasurableSpace originalAmbientBorelSpace
  originalComplementMeasurableSpace originalComplementBorelSpace
include hS

theorem regular_full_map (a : ASDGeometry.Complement S.completion) :
    Measure.map (originalRegularProjection S a)
      (((volume : Measure (Model 4)).withDensity
        (fun z => ENNReal.ofReal (originalChartDensity S a z))).restrict (originalRegularDomain S a)) =
      (originalFullMeasure S).restrict
        (originalRegularProjection S a '' originalRegularDomain S a) := by
  let e : OpenPartialHomeomorph (ASDGeometry.Complement S.completion) (Model 4) :=
    chartAt (Model 4) a
  let U := originalRegularDomain S a
  have hU : IsOpen U := originalRegularDomain_open S a
  have hsub : U ⊆ e.target := by
    intro z hz
    exact hz.1
  have hvol :
      (((volume : Measure (Model 4)).withDensity
        (fun z => ENNReal.ofReal (originalChartDensity S a z))).restrict U) =
      (Measure.map e (S.measure.restrict e.source)).restrict U := by
    have hv := hS.volume a
    have hext : (extChartAt (𝓡 4) a).target = e.target := by
      simp [extChartAt_target,e]
    have hv' : Measure.map e (S.measure.restrict e.source) =
        ((volume : Measure (Model 4)).withDensity
          (fun z => ENNReal.ofReal (originalChartDensity S a z))).restrict e.target := by
      simpa only [extChartAt_coe,extChartAt_source,modelWithCornersSelf_coe,
        Function.id_comp,hext,e,originalChartDensity] using hv
    rw [hv',Measure.restrict_restrict_of_subset hsub]
  have hInv : AEMeasurable e.symm
      (((volume : Measure (Model 4)).withDensity
        (fun z => ENNReal.ofReal (originalChartDensity S a z))).restrict U) :=
    (e.continuousOn_symm.mono hsub).aemeasurable hU.measurableSet
  have hi := originalInclusion_measurableEmbedding S
  have hPr : originalRegularProjection S a = (originalInclusion S) ∘ e.symm := by
    funext z
    rfl
  have hImage : originalRegularProjection S a '' U =
      originalInclusion S '' (e.symm '' U) := by
    exact (congrArg (fun f : Model 4 → Completion.Ambient d => f '' U) hPr).trans
      (Set.image_image (originalInclusion S) e.symm U).symm
  have hinverse : Measure.map e.symm
      (((volume : Measure (Model 4)).withDensity
        (fun z => ENNReal.ofReal (originalChartDensity S a z))).restrict U) =
        S.measure.restrict (e.symm '' U) :=
    (congrArg (Measure.map e.symm) hvol).trans
      (P053.PartialChartMeasure.inverse_map_restrict e S.measure U hU hsub)
  calc
    _ = Measure.map (originalInclusion S)
        (Measure.map e.symm (((volume : Measure (Model 4)).withDensity
          (fun z => ENNReal.ofReal (originalChartDensity S a z))).restrict U)) := by
      rw [hPr]
      exact (AEMeasurable.map_map_of_aemeasurable hi.measurable.aemeasurable hInv).symm
    _ = Measure.map (originalInclusion S) (S.measure.restrict (e.symm '' U)) :=
      congrArg (Measure.map (originalInclusion S)) hinverse
    _ = (originalFullMeasure S).restrict (originalInclusion S '' (e.symm '' U)) := by
      have ht := hi.restrict_map S.measure (originalInclusion S '' (e.symm '' U))
      simpa only [originalFullMeasure,Set.preimage_image_eq _ hi.injective] using ht.symm
    _ = _ := congrArg (fun T => (originalFullMeasure S).restrict T) hImage.symm

end P053.RetainedMeasure
#print axioms P053.RetainedMeasure.regular_full_map
