import KnotHolonomy.ContractRevision20261125.P003.BoundaryConeRadialSegments
import Mathlib.Topology.Compactness.Compact

/-!
Uniform shrinking for both radial paths near an actual axis point. Compactness
of the parameter interval gives one open neighbourhood for all path parameters.
No geodesic or radius-preservation theorem is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryConeRadialNeighborhood
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open BoundaryConeRadialSegments

theorem axisPoint_continuous : Continuous axisPoint := by
  unfold axisPoint
  fun_prop

theorem normalVector_continuous : Continuous normalVector := by
  unfold normalVector
  fun_prop

theorem radialSegment_joint_continuous :
    Continuous (fun p : Model 4 × ℝ => radialSegment p.1 p.2) :=
  (axisPoint_continuous.comp continuous_fst).add
    (continuous_snd.smul (normalVector_continuous.comp continuous_fst))

theorem radialSegment_at_axis {z : Model 4} (hz : z 2 = 0 ∧ z 3 = 0) (t : ℝ) :
    radialSegment z t = z := by
  ext i
  fin_cases i <;> simp [radialSegment, axisPoint, normalVector, hz.1, hz.2]

/-- One target neighbourhood works for every t in the entire closed segment. -/
theorem eventually_radialSegment_mem {V : Set (Model 4)} (hV : IsOpen V)
    {z : Model 4} (hz : z 2 = 0 ∧ z 3 = 0) (hzV : z ∈ V) :
    ∀ᶠ y in 𝓝 z, ∀ t ∈ Icc (0 : ℝ) 1, radialSegment y t ∈ V := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t ht
  have hm : radialSegment z t ∈ V := by
    simpa only [radialSegment_at_axis hz t] using hzV
  exact (radialSegment_joint_continuous.tendsto (z,t)).eventually (hV.mem_nhds hm)

theorem eventually_normalSegment_mem {U : Set (Model 2)} (hU : IsOpen U)
    (hzero : (0 : Model 2) ∈ U) :
    ∀ᶠ z in 𝓝 (0 : Model 2), ∀ t ∈ Icc (0 : ℝ) 1, t • z ∈ U := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t ht
  have hcont : Continuous (fun p : Model 2 × ℝ => p.2 • p.1) :=
    continuous_snd.smul continuous_fst
  have hm : t • (0 : Model 2) ∈ U := by simpa only [smul_zero] using hzero
  exact (hcont.tendsto (0,t)).eventually (hU.mem_nhds hm)

/-- Forward and reverse radial paths both remain in their actual domains
after one local shrinking around the original normal origin. -/
theorem two_sided_segments_eventually_mem
    (f : Model 2 → Model 4) (hf : ContinuousAt f 0)
    (U : Set (Model 2)) (hU : IsOpen U) (hU0 : (0 : Model 2) ∈ U)
    (V : Set (Model 4)) (hV : IsOpen V) (hV0 : f 0 ∈ V)
    (haxis : f 0 2 = 0 ∧ f 0 3 = 0) :
    ∀ᶠ z in 𝓝 (0 : Model 2),
      (∀ t ∈ Icc (0 : ℝ) 1, t • z ∈ U) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, radialSegment (f z) t ∈ V) := by
  exact (eventually_normalSegment_mem hU hU0).and
    (hf.eventually (eventually_radialSegment_mem hV haxis hV0))

theorem exists_ball_two_sided_segments
    (f : Model 2 → Model 4) (hf : ContinuousAt f 0)
    (U : Set (Model 2)) (hU : IsOpen U) (hU0 : (0 : Model 2) ∈ U)
    (V : Set (Model 4)) (hV : IsOpen V) (hV0 : f 0 ∈ V)
    (haxis : f 0 2 = 0 ∧ f 0 3 = 0) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ z : Model 2, ‖z‖ < epsilon →
      (∀ t ∈ Icc (0 : ℝ) 1, t • z ∈ U) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, radialSegment (f z) t ∈ V) := by
  obtain ⟨epsilon, hepsilon, hsub⟩ := Metric.mem_nhds_iff.mp
    (two_sided_segments_eventually_mem f hf U hU hU0 V hV hV0 haxis)
  refine ⟨epsilon, hepsilon, ?_⟩
  intro z hz
  apply hsub
  simpa only [Metric.mem_ball, dist_zero_right] using hz

section NativeProduct
variable {B T : Type*} [TopologicalSpace B] [TopologicalSpace T]

/-- The exact product order used by the native source: ((longitude,normal),time). -/
def nativeRadialSegment (p : (B × Model 2) × T) (r : ℝ) : (B × Model 2) × T :=
  ((p.1.1,r • p.1.2),p.2)

theorem nativeRadialSegment_joint_continuous :
    Continuous (fun p : ((B × Model 2) × T) × ℝ => nativeRadialSegment p.1 p.2) :=
  (continuous_fst.fst.fst.prodMk
    (continuous_snd.smul continuous_fst.fst.snd)).prodMk continuous_fst.snd

@[simp] theorem nativeRadialSegment_at_axis (b : B) (t : T) (r : ℝ) :
    nativeRadialSegment ((b,(0 : Model 2)),t) r = ((b,0),t) := by
  simp only [nativeRadialSegment, smul_zero]

theorem eventually_nativeRadialSegment_mem
    {U : Set ((B × Model 2) × T)} (hU : IsOpen U) (b : B) (t : T)
    (hzero : ((b,(0 : Model 2)),t) ∈ U) :
    ∀ᶠ p in 𝓝 ((b,(0 : Model 2)),t),
      ∀ r ∈ Icc (0 : ℝ) 1, nativeRadialSegment p r ∈ U := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro r hr
  have hm : nativeRadialSegment ((b,(0 : Model 2)),t) r ∈ U := by
    simpa only [nativeRadialSegment_at_axis] using hzero
  exact (nativeRadialSegment_joint_continuous.tendsto (((b,0),t),r)).eventually
    (hU.mem_nhds hm)

theorem two_sided_native_segments_eventually_mem
    (f : (B × Model 2) × T → Model 4) (b : B) (t : T)
    (hf : ContinuousAt f ((b,0),t))
    (U : Set ((B × Model 2) × T)) (hU : IsOpen U) (hU0 : ((b,0),t) ∈ U)
    (V : Set (Model 4)) (hV : IsOpen V) (hV0 : f ((b,0),t) ∈ V)
    (haxis : f ((b,0),t) 2 = 0 ∧ f ((b,0),t) 3 = 0) :
    ∀ᶠ p in 𝓝 ((b,(0 : Model 2)),t),
      (∀ r ∈ Icc (0 : ℝ) 1, nativeRadialSegment p r ∈ U) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, radialSegment (f p) r ∈ V) :=
  (eventually_nativeRadialSegment_mem hU b t hU0).and
    (hf.eventually (eventually_radialSegment_mem hV haxis hV0))

/-- All nearby longitudes, times and normals share one open neighbourhood
where both closed radial segments stay in the prescribed actual domains. -/
theorem exists_open_two_sided_native_segments
    (f : (B × Model 2) × T → Model 4) (b : B) (t : T)
    (hf : ContinuousAt f ((b,0),t))
    (U : Set ((B × Model 2) × T)) (hU : IsOpen U) (hU0 : ((b,0),t) ∈ U)
    (V : Set (Model 4)) (hV : IsOpen V) (hV0 : f ((b,0),t) ∈ V)
    (haxis : f ((b,0),t) 2 = 0 ∧ f ((b,0),t) 3 = 0) :
    ∃ W : Set ((B × Model 2) × T), IsOpen W ∧ ((b,0),t) ∈ W ∧
      ∀ p ∈ W,
        (∀ r ∈ Icc (0 : ℝ) 1, nativeRadialSegment p r ∈ U) ∧
        (∀ r ∈ Icc (0 : ℝ) 1, radialSegment (f p) r ∈ V) := by
  obtain ⟨W,hsub,hW,hzero⟩ := mem_nhds_iff.mp
    (two_sided_native_segments_eventually_mem f b t hf U hU hU0 V hV hV0 haxis)
  exact ⟨W,hW,hzero,fun p hp => hsub hp⟩

end NativeProduct

end KnotHolonomy.ContractRevision20261125.P003.BoundaryConeRadialNeighborhood
