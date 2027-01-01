import P044ProjectionTrace
import P026GG28RetainedFibre
import P026GG28RetainedExact
import P044NativeColour

/-! Actual original Cartan-frame compatibility. Off the axis it follows
from the one physical normal-reduction projector; continuity supplies the
axis value. No separation of isotropy eigenvalues is used. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044CartanFrame
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020.NativeAxisCurvatureUniqueness
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)

private theorem projected_trace_cast
    (q r : Complement S.completion) (h : r = q)
    (hq : q.val ∈ S.normalReduction.neighborhood)
    (hr : r.val ∈ S.normalReduction.neighborhood)
    (T : Fiber S.bundle q) :
    LinearMap.trace ℂ (S.bundle.Fiber r)
      ((AdjointFiber.toEnd _ (h.symm ▸ T)).toLinearMap.comp
        (S.normalReduction.projection ⟨r.val,hr⟩).toLinearMap) =
    LinearMap.trace ℂ (S.bundle.Fiber q)
      ((AdjointFiber.toEnd _ T).toLinearMap.comp
        (S.normalReduction.projection ⟨q.val,hq⟩).toLinearMap) := by
  cases h
  rfl

include hS in
theorem original_transition_Cartan_offAxis
    (p q : Completion.Surface d.disk)
    (F : OrbifoldTransition S.bundle (S.atlas.charts p) (S.atlas.charts q))
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart)
    (hz : z.val ∈ F.change.source)
    (hq : (coverPoint n (S.atlas.charts p).chart z).val ∈ S.normalReduction.neighborhood)
    (T : AdjointModel) :
    modelMatrix (F.linear z.val T) 0 0 = modelMatrix T 0 0 := by
  let w : OffAxisSource (G := S.completion) n (S.atlas.charts q).chart :=
    ⟨F.change z.val, P026GG28RetainedFibre.transition_off_axis x d n S p q F z hz⟩
  have hb : coverPoint n (S.atlas.charts q).chart w = coverPoint n (S.atlas.charts p).chart z :=
    Subtype.ext (F.base_agreement z.val hz)
  have hw : (coverPoint n (S.atlas.charts q).chart w).val ∈ S.normalReduction.neighborhood := by
    rw [hb]
    exact hq
  let A : Fiber S.bundle (coverPoint n (S.atlas.charts p).chart z) :=
    ((S.atlas.charts p).fiberIsometry z).symm T
  have hf := F.actual_transition z w hz rfl hb A
  have hf' : F.linear z.val T = (S.atlas.charts q).fiberIsometry w (hb.symm ▸ A) := by
    simpa only [A, LinearIsometryEquiv.apply_symm_apply] using hf
  rw [hf', P044Projection.atlas_model_entry_eq_projected_trace S hS q w hw]
  rw [projected_trace_cast x d n S _ _ hb hq hw A]
  have hs := P044Projection.atlas_model_entry_eq_projected_trace S hS p z hq A
  simpa only [A, LinearIsometryEquiv.apply_symm_apply] using hs.symm

private theorem model_entry_continuous :
    Continuous (fun T : AdjointModel => modelMatrix T 0 0) := by
  change Continuous (fun T : AdjointModel => Geometry.GG21ModelDerivative.modelMatrixCLM T 0 0)
  fun_prop

include hS in
theorem original_transition_Cartan_on_reduction
    (p q : Completion.Surface d.disk)
    (F : OrbifoldTransition S.bundle (S.atlas.charts p) (S.atlas.charts q))
    (z : Model 4) (hz : z ∈ F.change.source)
    (hq : uniformizingMap S.completion n (S.atlas.charts p).chart z ∈ S.normalReduction.neighborhood)
    (T : AdjointModel) :
    modelMatrix (F.linear z T) 0 0 = modelMatrix T 0 0 := by
  have hc : ContinuousOn (uniformizingMap S.completion n (S.atlas.charts p).chart)
      (uniformizingSource S.completion n (S.atlas.charts p).chart) := by
    exact (S.atlas.charts p).chart.chart.continuousOn.comp
      (normalUniformizingCoordinates_continuous n).continuousOn (fun _ h => h)
  have hca := hc.continuousAt ((S.atlas.charts p).uniformizing_open.mem_nhds (F.source_subset hz))
  have hred : {w | uniformizingMap S.completion n (S.atlas.charts p).chart w ∈ S.normalReduction.neighborhood} ∈ 𝓝 z :=
    hca.preimage_mem_nhds (S.normalReduction.neighborhood.isOpen.mem_nhds hq)
  have hneigh : F.change.source ∩
      {w | uniformizingMap S.completion n (S.atlas.charts p).chart w ∈ S.normalReduction.neighborhood} ∈ 𝓝 z :=
    inter_mem (F.change.open_source.mem_nhds hz) hred
  obtain ⟨U, hUsub, hUopen, hzU⟩ := mem_nhds_iff.mp hneigh
  have hf : ContinuousOn (fun w => modelMatrix (F.linear w T) 0 0) U :=
    model_entry_continuous.comp_continuousOn
      ((F.linear_smooth.continuousOn.mono (fun w hw => (hUsub hw).1)).clm_apply continuousOn_const)
  have heq : EqOn (fun w => modelMatrix (F.linear w T) 0 0)
      (fun _ => modelMatrix T 0 0) (U ∩ {w : Model 4 | normalProjection w ≠ 0}) := by
    intro w hw
    have hoff : w ∈ OffAxisSource (G := S.completion) n (S.atlas.charts p).chart := by
      rw [actualOffAxisSource_eq]
      exact ⟨F.source_subset (hUsub hw.1).1, hw.2⟩
    exact original_transition_Cartan_offAxis x d n S hS p q F ⟨w,hoff⟩
      (hUsub hw.1).1 (hUsub hw.1).2 T
  exact (heq.of_subset_closure hf continuousOn_const (fun _ h => h.1)
    (actualNormalComplement_dense.open_subset_closure_inter hUopen)) hzU

include hS in
/-- Full-axis original Cartan compatibility, derived from the actual
physical reduction and the actual smooth original transition. -/
theorem original_transition_Cartan_axis
    (p q : Completion.Surface d.disk)
    (F : OrbifoldTransition S.bundle (S.atlas.charts p) (S.atlas.charts q))
    (z : Model 4) (hz : z ∈ F.change.source) (haxis : normalProjection z = 0)
    (T : AdjointModel) :
    modelMatrix (F.linear z T) 0 0 = modelMatrix T 0 0 := by
  apply original_transition_Cartan_on_reduction x d n S hS p q F z hz
  exact S.normalReduction.contains_surface
    ((actualUniformizingMap_surface_iff S.completion n (S.atlas.charts p).chart z
      (F.source_subset hz)).mpr haxis)

include hS in
/-- The exact glued normalized retained-arrow fibre map also preserves
the Cartan scalar at every actual axis point. -/
theorem normalized_retained_transition_Cartan
    (hn : 0 < n) (beta : ℝ) (p q : Completion.Surface d.disk)
    (bp : Geometry.GG06.Rescue809.retained949Domain x d n S p)
    (bq : Geometry.GG06.Rescue809.retained949Domain x d n S q)
    (A : P026GG28RetainedGlue.FixedArrow x d n S hn beta p q bp bq)
    (z : Model 4) (hz : z ∈ A.base.source)
    (haxis : normalProjection (A.sourceGauge.symm z) = 0) (T : AdjointModel) :
    modelMatrix (A.transition z T) 0 0 = modelMatrix T 0 0 := by
  obtain ⟨F,k,U,hU,hzU,hsub,hsrc,hbase,hf⟩ := P026GG28RetainedExact.locally_original A z hz
  rw [hf z hzU]
  change modelMatrix ((S.atlas.charts q).isotropy (k.val : ℤ)
    (F.linear (A.sourceGauge.symm z) T)) 0 0 = _
  rw [P044NativeColour.original_isotropy_Cartan_coefficient]
  exact original_transition_Cartan_axis x d n S hS p q F
    (A.sourceGauge.symm z) (hsrc z hzU) haxis T

#print axioms normalized_retained_transition_Cartan

#print axioms original_transition_Cartan_offAxis
#print axioms original_transition_Cartan_axis
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044CartanFrame
