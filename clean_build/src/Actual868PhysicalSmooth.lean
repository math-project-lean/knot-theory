import Actual868PhysicalGCDistance
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeNormalCoverMetricRegularity
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open GC03 GC04 GC05 GC06 Geometry.GG02 Geometry.Native782
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (p : Completion.Surface d.disk)
local notation "g₈" => actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
variable (e : Coord 4 ≃L[ℝ] Model 4)
local notation "T₈" => fun q => tensorMatrix (originalTensor x d S p e q)



theorem source868_physical_real_minimum (O : Set (Coord 4)) (a b : Coord 4) (μ : ℝ)
    (hl : IsLeast {l | PiecewiseLength T₈ O a b l} μ) :
    (ambientIntrinsic 𝓘(ℝ,Model 4) g₈ (e '' O) (e a) (e b)).toReal = intrinsicBoxDistance T₈ O a b := by
  rw [source868_ofReal_actual_distance_of_least x d S p e O a b μ hl]
  apply ENNReal.toReal_ofReal
  change 0 ≤ sInf {j | PiecewiseLength T₈ O a b j}
  rw [hl.csInf_eq]
  exact ambientPathLength_nonneg 𝓘(ℝ,Model 4) ((source868_GC_native_iff x d S p e O a b μ).1 hl.1)

theorem source868_actual_relative_squared_smooth (hS : S.GeometryConditions) (K O : Set (Coord 4))
    (hK : IsCompact K) (hKO : K ⊆ O) (ho : IsOpen O) :
    ∃ r > 0, ∀ c ∈ K, ∀ y : Coord 4, dist y c < r →
      let f := fun w : Coord 4 => (ambientIntrinsic 𝓘(ℝ,Model 4) g₈ (e '' O) (e c) (e w)).toReal^2
      ContDiffAt ℝ ∞ f y ∧ ∀ v : Coord 4, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) y v v := by
  obtain ⟨r,hr,hm⟩ := original868_native_squared_minimizer x d S p hS e K O hK hKO ho
  obtain ⟨s,hs,hy⟩ := original864_native_squared_distance_hessian x d S p hS e K O hK hKO ho
  refine ⟨min r s,lt_min hr hs,?_⟩
  intro c hc y box
  have bys := hy c hc y (lt_min_iff.mp box).2
  let f := fun w : Coord 4 => (ambientIntrinsic 𝓘(ℝ,Model 4) g₈ (e '' O) (e c) (e w)).toReal^2
  let q := fun w : Coord 4 => (intrinsicBoxDistance T₈ O c w)^2
  have ag : f =ᶠ[𝓝 y] q := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show y∈Metric.ball c r from (lt_min_iff.mp box).1)] with w hw
    obtain ⟨m,hmw⟩ := hm c hc w hw
    exact congrArg (fun t : ℝ => t^2) (source868_physical_real_minimum x d S p e O c w m hmw)
  refine ⟨bys.1.congr_of_eventuallyEq ag,?_⟩
  intro v hv
  change 0 < fderiv ℝ (fderiv ℝ f) y v v
  rw [ag.fderiv.fderiv_eq]
  exact bys.2 v hv
#print axioms source868_actual_relative_squared_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306
