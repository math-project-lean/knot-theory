import Joint860QualifiedV2
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC03MatrixFromTensor
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC05OriginalNativeChart
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeNormalCoverMetricRegularity
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open GC03 GC04
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (p : Completion.Surface d.disk)

theorem original868_tensor_smooth (hS : S.GeometryConditions) (e : Coord 4 ≃L[ℝ] Model 4) :
    ContDiff ℝ ∞ (originalTensor x d S p e) := by
  have H := (actualCoverMetricTensor_contDiff n (S.metricData.surfaceMetrics p)
    (S.metricData.normalConnections p) (hS.metric.2.1.2.1 p)).comp e.contDiff
  let L := e.toContinuousLinearMap
  have c : ContDiff ℝ ∞ (fun _ : Coord 4 => L) := contDiff_const
  have cc : ContDiff ℝ ∞ (fun _ : Coord 4 =>
    (L.precomp ℝ : (Model 4 →L[ℝ] ℝ) →L[ℝ] (Coord 4 →L[ℝ] ℝ))) := contDiff_const
  exact cc.clm_comp (H.clm_comp c)

theorem original868_coeff_pos (e : Coord 4 ≃L[ℝ] Model 4) (z : Coord 4) :
    (tensorMatrix (originalTensor x d S p e z)).PosDef := by
  apply tensorMatrix_posDef
  · intro a b
    exact actualCoverMetricTensor_symmetric n _ _ (e z) (e a) (e b)
  · intro a ha
    exact actualCoverMetricTensor_positive n _ _ (e z) (e a) (fun h => ha (e.injective (h.trans e.map_zero.symm)))


open GC06
theorem original868_native_squared_minimizer (hS : S.GeometryConditions)
    (e : Coord 4 ≃L[ℝ] Model 4) (K O : Set (Coord 4)) (hK : IsCompact K)
    (hKO : K ⊆ O) (ho : IsOpen O) :
    let T := fun z => tensorMatrix (originalTensor x d S p e z)
    ∃ r > 0, ∀ c ∈ K, ∀ y : Coord 4, dist y c < r →
      ∃ μ : ℝ, IsLeast {l | PiecewiseLength T O c y l} μ := by
  let T := fun z => tensorMatrix (originalTensor x d S p e z)
  let hs := tensorMatrix_contDiffOn _ O (original868_tensor_smooth x d S p hS e).contDiffOn
  let hp := fun q (_ : q ∈ O) => original868_coeff_pos x d S p e q
  let D := buildGC03 T K O O hK hKO ho (Subset.rfl) ho hs hp
  let sm := fun q (hq : q ∈ O) i j => ((hs i j) q hq).contDiffAt (ho.mem_nhds hq)
  let nd := fun q (hq : q ∈ O) => (hp q hq).det_pos.ne'
  let A := buildGC04 D hKO ho (Subset.rfl) sm nd
  let B := buildGC05 D A hK hKO ho (Subset.rfl) sm nd
  let C := buildGC06 D A B hK hKO ho (Subset.rfl) ho hs hp
  obtain ⟨r,hr,_,actual⟩ := C.distance_smooth_minimum
  exact ⟨r,hr,fun c hc y hy => ⟨_, (actual c hc y hy).2.1⟩⟩

#print axioms original868_native_squared_minimizer
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
