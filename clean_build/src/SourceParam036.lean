import CoreSign036
import PlaneWithin036
import HalfOpenEnds036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set
open Filter
open Topology
open MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open ASDCharacteristicNumbers
open Manifold
open scoped Manifold

variable {K : Representative} {d : ImmersedDisk K}


open EndpointIndexContracts
open P044IntegrationGeometry

theorem source_measurable (d : ImmersedDisk K) : MeasurableSet (PuncturedSource d) := by
  have h : Set.range (Subtype.val : PuncturedSource d → Axis2) = PuncturedSource d := by
    ext z
    constructor
    · rintro ⟨p,rfl⟩
      exact p.property
    · intro hz
      exact ⟨⟨z,hz⟩,rfl⟩
  exact (congrArg MeasurableSet h).mp (properSourceInclusion_measurableEmbedding d).measurableSet_range

theorem measured_jacobian (J : Axis2 →L[ℝ] Axis2) (e : Axis2 ≃L[ℝ] Axis2)
    (r t v w g : ℝ) (he : r = e.toContinuousLinearMap.det) (hr : r ≠ 0)
    (hs : t / |r| = 1/r) (hw : |J.det| * g = t * (w^2*v)) :
    |(J.comp e.symm.toContinuousLinearMap).det| * g = w^2 * (v/r) := by
  let L := J.comp e.symm.toContinuousLinearMap
  have ha : L.comp e.toContinuousLinearMap = J := by
    ext p
    simp only [L,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
  have hb : L.det * r = J.det := by
    rw [he]
    exact (LinearMap.det_comp L.toLinearMap e.toContinuousLinearMap.toLinearMap).symm.trans
      (congrArg ContinuousLinearMap.det ha)
  have hc : |L.det| = |J.det| / |r| := by
    rw [eq_div_iff (abs_ne_zero.mpr hr),← abs_mul,hb]
  change |L.det| * g = _
  rw [hc,div_mul_eq_mul_div,hw,mul_comm t,mul_div_assoc,hs]
  ring

theorem core_plane_formula (G : Completion.Geometry d) (p : PuncturedSource d)
    (J : Axis2 →L[ℝ] Axis2) (v w g : ℝ) :
    letI := G.surfaceCharts
    let t := if 0 < G.surfaceOrientation.topForm (Completion.surfaceCore d p)
      (fun j => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p (sourceBasis p j))
      then (1:ℝ) else -1
    |J.det| * g = t * (w^2*v) →
    |(J.comp (source_iso d p).symm.toContinuousLinearMap).det| * g =
      w^2 * (v / properSourceReferenceArea d p (sourceBasis p)) := by
  letI := G.surfaceCharts
  intro t h
  obtain ⟨ha,hb,hc⟩ := core_sign G p
  exact measured_jacobian J (source_iso d p) _ t _ _ _ ha hb hc h

theorem time_open : IsOpen {z : Axis2 | 0 < z 1} :=
  isOpen_lt continuous_const (by fun_prop)

theorem end_param_smooth (G : Completion.Geometry d) (b : Bool)
    (z : Axis2) (hz : 0 < z 1) :
    letI := G.surfaceCharts
    MDifferentiableAt (𝓡 2) (𝓡 2) (surfaceEndParam d b) z := by
  letI := G.surfaceCharts
  have h := KnotHolonomy.ContractRevision20261020.NativeSurfaceEndRegularity.surfaceEndParam_contMDiffOn G b
  exact (h.contMDiffAt (time_open.mem_nhds hz)).mdifferentiableAt (by simp)

theorem end_region_measurable (G : Completion.Geometry d) (b : Bool)
    {U : Set (Completion.Surface d)} (hU : IsOpen U) :
    MeasurableSet (endFundamentalDomain ∩ (surfaceEndParam d b ⁻¹' U)) := by
  letI := G.surfaceCharts
  let V := {z : Axis2 | 0 < z 1}
  have h : IsOpen (V ∩ (surfaceEndParam d b ⁻¹' U)) := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    exact inter_mem (time_open.mem_nhds hz.1)
      ((end_param_smooth G b z hz.1).continuousAt (hU.mem_nhds hz.2))
  rw [show endFundamentalDomain ∩ (surfaceEndParam d b ⁻¹' U) =
      endFundamentalDomain ∩ (V ∩ (surfaceEndParam d b ⁻¹' U)) by
    ext z
    exact ⟨fun h => ⟨h.1,h.1.2.2,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩]
  exact half_end_measurable.inter h.measurableSet

#print axioms source_measurable
#print axioms measured_jacobian
#print axioms core_plane_formula
#print axioms time_open
#print axioms end_param_smooth
#print axioms end_region_measurable
end Knot036.Chart
end
