import P044ReferenceRecovery
import P044ReferenceScalarOffAxis
import P044CompensatedReference
import P044TangentialFields
import P044NativeScalar
import P044ProjectedCurvatureRegularity

/-! Existence before uniqueness: the actual off-axis represented curvature
is continuously read on every original normal axis.  Both genuine physical
summands are carried through the SAME local tangential fields, and their
compensated sum is restricted only after the limit. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096
open Set Function Bundle Manifold Filter
open scoped Topology Manifold ContDiff Bundle

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044AxisLimit
open KnotHolonomy.FullContracts20261013 ASDSectors ASDGeometry ASDAdjoint
open EndpointIndexContracts ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020 NativeAxisCurvatureUniqueness
open NativeSurfaceEndRegularity
open KnotHolonomy.ContractRevision20261025 NativeNormalCurvatureGluing
open KnotHolonomy.ContractRevision20261025Resume NativeNormalThomGlobalRaw NativeNormalThomSmoothOnUnion
open KnotHolonomy.ContractRevision20261029 ActualProjectedCurvatureThomForm
open ActualReferenceChernWeilCoefficients ActualNormalReferenceThomCurvature
open ActualThomSignedDensity ActualTangentialNormalCover
open P044Recovery P044OffAxis P044Compensated P044Tangential P044NativeScalar P044ProjectedRegularity

universe u

theorem map_pair {A B : Type*} (f : A → B) (v w : A) :
    (fun i : Fin 2 => f (![v,w] i)) = ![f v,f w] := by
  ext i
  fin_cases i <;> rfl

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

local instance originalAmbientFiberCharts :
    ChartedSpace (ModelProd (Model 4) SU2Model) (TotalSpace SU2Model S.bundle.AmbientFiber) := by
  letI := S.completion.ambientCharts
  exact FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
    (F := SU2Model) (E := S.bundle.AmbientFiber)

variable (e : letI := S.completion.ambientCharts;
  Trivialization SU2Model
    (TotalSpace.proj : TotalSpace SU2Model S.bundle.AmbientFiber → Completion.Ambient d))
  [e.IsLinear ℂ] [MemTrivializationAtlas e]

theorem cover_scalar_tangential_offaxis
    (F : ASDClosedGraph.TwoForm S.bundle)
    (hF : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F)
    (s : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (he : (coverPoint nu (S.atlas.charts s).chart z).val ∈ e.baseSet)
    (hq : (coverPoint nu (S.atlas.charts s).chart z).val ∈ S.normalReduction.neighborhood)
    (v w : Model 4) (hv : normalProjection v = 0) (hw : normalProjection w = 0) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let C := (S.atlas.charts s).chart
    let X := adaptedConstantField S.completion C v
    let Y := adaptedConstantField S.completion C w
    let q := uniformizingMap S.completion nu C z.val
    (modelMatrix (coverTensor S hS s z.val ![v,w]) 0 0).im =
      projectedContraction S.completion S.bundle S.normalReduction S.ambientReference
        hS.ambient_smooth X Y q +
      2 * Real.pi * omega * rawGlobalThom S q ![X q,Y q] := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  dsimp only
  rw [coverTensor_readback S hS F hF s z ![v,w]]
  have hpair : (fun i : Fin 2 => coverTangent nu (S.atlas.charts s).chart z (![v,w] i)) =
      ![coverTangent nu (S.atlas.charts s).chart z v,
        coverTangent nu (S.atlas.charts s).chart z w] := by
    ext i
    fin_cases i <;> rfl
  rw [hpair, represented_reference_model_entry_im S hS e F hF s z he hq v w]
  have hvpush := adaptedConstantField_cover S.completion nu (S.atlas.charts s).chart z v hv
  have hwpush := adaptedConstantField_cover S.completion nu (S.atlas.charts s).chart z w hw
  have hq' : uniformizingMap S.completion nu (S.atlas.charts s).chart z.val ∈
      S.normalReduction.neighborhood := hq
  unfold projectedContraction
  rw [dif_pos hq']
  simp only [actualComplementProjectedCurvatureTwoForm,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def, map_pair,
    actualThomCoefficient]
  rw [hvpush, hwpush]
  rfl

theorem continuousAt_eq_of_offaxis_near
    (s : Completion.Surface d) (z : Model 4)
    (hz : z ∈ uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (f g : Model 4 → ℝ) (hf : ContinuousAt f z) (hg : ContinuousAt g z)
    (heq : f =ᶠ[𝓝[OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart] z] g) :
    f z = g z := by
  have hzClosure := actualUniformizingSource_subset_closure_offAxis S.completion nu
    (S.atlas.charts s).chart hz
  haveI : NeBot (𝓝[OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart] z) :=
    mem_closure_iff_nhdsWithin_neBot.mp hzClosure
  exact tendsto_nhds_unique hf.continuousWithinAt (hg.continuousWithinAt.congr' heq.symm)

omit e in
/-- All-chart genuine physical readback in the original tangential pair. -/
theorem coverTensor_axis_im_readback
    (F : ASDClosedGraph.TwoForm S.bundle)
    (hF : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F)
    (s p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ (S.atlas.charts s).chart.chart.target) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.surfaceCharts
    letI := S.completion.surfaceManifold
    let C := (S.atlas.charts s).chart
    let coord := fun r : Completion.Surface d => C.chart.symm (Completion.surfaceMap d r)
    ∀ (v w : TangentSpace (𝓡 2) p),
      (modelMatrix (coverTensor S hS s (coord p)
        ![mfderiv (𝓡 2) 𝓘(ℝ, Model 4) coord p v,
          mfderiv (𝓡 2) 𝓘(ℝ, Model 4) coord p w]) 0 0).im =
        physicalSurfaceProjectedCurvature S hS p ![v,w] -
          omega * actualNormalCurvature S p ![v,w] := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  dsimp only
  intro v w
  let C := (S.atlas.charts s).chart
  let q0 := Completion.surfaceMap d p
  let coord := fun r : Completion.Surface d => C.chart.symm (Completion.surfaceMap d r)
  let z0 := coord p
  let v0 := mfderiv (𝓡 2) 𝓘(ℝ, Model 4) coord p v
  let w0 := mfderiv (𝓡 2) 𝓘(ℝ, Model 4) coord p w
  let X := adaptedConstantField S.completion C v0
  let Y := adaptedConstantField S.completion C w0
  let Q := uniformizingMap S.completion nu C
  let f := fun z => (modelMatrix (coverTensor S hS s z ![v0,w0]) 0 0).im
  let H := fun q => projectedContraction S.completion S.bundle S.normalReduction
      S.ambientReference hS.ambient_smooth X Y q +
    2 * Real.pi * omega * rawGlobalThom S q ![X q,Y q]
  have hz : z0 ∈ uniformizingSource S.completion nu C :=
    actualSurfaceCoordinates_mem_uniformizingSource S.completion nu C p hp
  have hQeq : Q z0 = q0 := surface_coordinates_readback S s p hp
  have hQ : ContinuousAt Q z0 := uniformizingMap_continuousAt S.completion nu C z0 hz
  have hQT : Tendsto Q (𝓝 z0) (𝓝 q0) := by simpa only [ContinuousAt,hQeq] using hQ
  have hX := adaptedConstantField_contMDiffAt S.completion C q0 hp v0
  have hY := adaptedConstantField_contMDiffAt S.completion C q0 hp w0
  have hH : ContinuousAt H q0 :=
    (originalProjected_continuousAt_surface S hS p X Y hX hY).add
      (continuousAt_const.mul
        (rawGlobalThom_evaluation_contMDiffAt_surface S hS p X Y hX hY).continuousAt)
  have hf : ContinuousAt f z0 :=
    modelMatrix_zero_zero_im_continuous.continuousAt.comp
      (((coverTensor_continuous S hS s).continuousAt
        ((uniformizingSource_isOpen S.completion nu C).mem_nhds hz)).eval_const ![v0,w0])
  have hg : ContinuousAt (H ∘ Q) z0 := by
    have ht := hH.tendsto.comp hQT
    simpa only [ContinuousAt,Function.comp_apply,hQeq] using ht
  let e0 := trivializationAt SU2Model S.bundle.AmbientFiber q0
  have he0 : q0 ∈ e0.baseSet := mem_baseSet_trivializationAt SU2Model S.bundle.AmbientFiber q0
  have hR0 : q0 ∈ S.normalReduction.neighborhood :=
    S.normalReduction.contains_surface (mem_range_self p)
  have hnear : ∀ᶠ z in 𝓝 z0, Q z ∈ e0.baseSet ∧ Q z ∈ S.normalReduction.neighborhood :=
    hQT.eventually (inter_mem (e0.open_baseSet.mem_nhds he0)
      (S.normalReduction.neighborhood.isOpen.mem_nhds hR0))
  have heq : f =ᶠ[𝓝[OffAxisSource (G := S.completion) nu C] z0] (H ∘ Q) := by
    filter_upwards [hnear.filter_mono inf_le_left, self_mem_nhdsWithin] with z hn hzo
    exact cover_scalar_tangential_offaxis S hS e0 F hF s ⟨z,hzo⟩ hn.1 hn.2 v0 w0
      (surface_normal_coordinates_tangent S.completion C p hp v)
      (surface_normal_coordinates_tangent S.completion C p hp w)
  have hlim := continuousAt_eq_of_offaxis_near S s z0 hz f (H ∘ Q) hf hg heq
  change f z0 = _
  rw [hlim]
  change H (Q z0) = _
  rw [hQeq]
  dsimp only [H]
  unfold projectedContraction
  rw [dif_pos hR0]
  have hX0 := adaptedConstantField_surface S.completion C p hp v
  have hY0 := adaptedConstantField_surface S.completion C p hp w
  change X q0 = _ at hX0
  change Y q0 = _ at hY0
  rw [hX0, hY0]
  have hThom := rawGlobalThom_surface_compensation S hS p ![v,w]
  simp only [map_pair] at hThom
  rw [hThom]
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044AxisLimit
