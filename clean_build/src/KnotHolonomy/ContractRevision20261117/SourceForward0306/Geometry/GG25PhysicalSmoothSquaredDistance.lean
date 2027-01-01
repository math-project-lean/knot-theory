import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06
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

private theorem physicalSqTensor_smooth (hS : S.GeometryConditions) (e : Coord 4 ≃L[ℝ] Model 4) :
    ContDiff ℝ ∞ (originalTensor x d S p e) := by
  have H := (actualCoverMetricTensor_contDiff n (S.metricData.surfaceMetrics p)
    (S.metricData.normalConnections p) (hS.metric.2.1.2.1 p)).comp e.contDiff
  let L := e.toContinuousLinearMap
  have c : ContDiff ℝ ∞ (fun _ : Coord 4 => L) := contDiff_const
  have cc : ContDiff ℝ ∞ (fun _ : Coord 4 =>
    (L.precomp ℝ : (Model 4 →L[ℝ] ℝ) →L[ℝ] (Coord 4 →L[ℝ] ℝ))) := contDiff_const
  exact cc.clm_comp (H.clm_comp c)

private theorem physicalSqTensor_pos (e : Coord 4 ≃L[ℝ] Model 4) (z : Coord 4) :
    (tensorMatrix (originalTensor x d S p e z)).PosDef := by
  apply tensorMatrix_posDef
  · intro a b
    exact actualCoverMetricTensor_symmetric n _ _ (e z) (e a) (e b)
  · intro a ha
    exact actualCoverMetricTensor_positive n _ _ (e z) (e a) (fun h => ha (e.injective (h.trans e.map_zero.symm)))

open GC06
theorem physical_distance_square_nearby (hS : S.GeometryConditions) (e : Coord 4 ≃L[ℝ] Model 4)
    (U : Set (Model 4)) (oU : IsOpen U) (K : Set (Coord 4)) (kK : IsCompact K) (inside : K ⊆ e ⁻¹' U) :
    ∃ δ > 0, ContDiffOn ℝ ∞ (fun z : Phase 4 =>
      (intrinsicBoxDistance (fun y => tensorMatrix (originalTensor x d S p e y)) (e ⁻¹' U) z.1 z.2)^2)
      {z | z.1 ∈ K ∧ dist z.2 z.1 < δ} := by
  let O := e ⁻¹' U
  have ho : IsOpen O := oU.preimage e.continuous
  let g := fun z => tensorMatrix (originalTensor x d S p e z)
  have hs := tensorMatrix_contDiffOn _ O (physicalSqTensor_smooth x d S p hS e).contDiffOn
  have hp := fun (z : Coord 4) (_ : z∈O) => physicalSqTensor_pos x d S p e z
  let D := buildGC03 g K O O kK inside ho Subset.rfl ho hs hp
  let sm := fun q (hq : q∈O) i j => ((hs i j) q hq).contDiffAt (ho.mem_nhds hq)
  let nd := fun q (hq : q∈O) => (hp q hq).det_pos.ne'
  let A := buildGC04 D inside ho Subset.rfl sm nd
  let B := buildGC05 D A kK inside ho Subset.rfl sm nd
  obtain ⟨δ,hδ,smooth,_⟩ := (buildGC06 D A B kK inside ho Subset.rfl ho hs hp).distance_smooth_minimum
  exact ⟨δ,hδ,smooth⟩
#print axioms physical_distance_square_nearby
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
