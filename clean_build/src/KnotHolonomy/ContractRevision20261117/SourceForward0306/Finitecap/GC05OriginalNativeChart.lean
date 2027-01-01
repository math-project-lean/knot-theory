import Joint860QualifiedV2

import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06ActualNormalBox
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC03MatrixFromTensor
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

def originalTensor (e : Coord 4 ≃L[ℝ] Model 4) (z : Coord 4) :=
  let L := e.toContinuousLinearMap
  let T := actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p) (e z)
  (L.precomp ℝ).comp (T.comp L)

private theorem originalTensor_smooth (hS : S.GeometryConditions) (e : Coord 4 ≃L[ℝ] Model 4) :
    ContDiff ℝ ∞ (originalTensor x d S p e) := by
  have H := (actualCoverMetricTensor_contDiff n (S.metricData.surfaceMetrics p)
    (S.metricData.normalConnections p) (hS.metric.2.1.2.1 p)).comp e.contDiff
  let L := e.toContinuousLinearMap
  have c : ContDiff ℝ ∞ (fun _ : Coord 4 => L) := contDiff_const
  have cc : ContDiff ℝ ∞ (fun _ : Coord 4 =>
    (L.precomp ℝ : (Model 4 →L[ℝ] ℝ) →L[ℝ] (Coord 4 →L[ℝ] ℝ))) := contDiff_const
  exact cc.clm_comp (H.clm_comp c)

private theorem originalPos (e : Coord 4 ≃L[ℝ] Model 4) (z : Coord 4) :
    (tensorMatrix (originalTensor x d S p e z)).PosDef := by
  apply tensorMatrix_posDef
  · intro a b
    exact actualCoverMetricTensor_symmetric n _ _ (e z) (e a) (e b)
  · intro a ha
    exact actualCoverMetricTensor_positive n _ _ (e z) (e a) (fun h => ha (e.injective (h.trans e.map_zero.symm)))

/-- The positive-radius smooth inverse really exists on original native
coefficient boxes, including axial basepoints. No smoothness of g_theta
in the ordinary physical divisor chart is asserted or used. -/
def originalNativeNormalChart (hS : S.GeometryConditions) (e : Coord 4 ≃L[ℝ] Model 4)
    (K I O : Set (Coord 4)) (hK : IsCompact K) (hKI : K ⊆ I) (hi : IsOpen I)
    (hio : I ⊆ O) (ho : IsOpen O) :=
  let g := fun z => tensorMatrix (originalTensor x d S p e z)
  let hs := tensorMatrix_contDiffOn _ O (originalTensor_smooth x d S p hS e).contDiffOn
  let hp := fun q (_ : q ∈ O) => originalPos x d S p e q
  let D := buildGC03 g K I O hK hKI hi hio ho hs hp
  let sm := fun q (hq : q ∈ I) i j => ((hs i j) q (hio hq)).contDiffAt (ho.mem_nhds (hio hq))
  let nd := fun q (hq : q ∈ I) => (hp q (hio hq)).det_pos.ne'
  buildGC05 D (buildGC04 D hKI hi hio sm nd) hK hKI hi hio sm nd

open GC06
/-- On the literal original native tensor in the chosen linear source coordinates, the squared
actual GC path-infimum distance is smooth near the diagonal and has positive full Hessian. -/
theorem original864_native_squared_distance_hessian (hS : S.GeometryConditions)
    (e : Coord 4 ≃L[ℝ] Model 4) (K O : Set (Coord 4)) (hK : IsCompact K)
    (hKO : K ⊆ O) (ho : IsOpen O) :
    let T := fun z => tensorMatrix (originalTensor x d S p e z)
    ∃ r > 0, ∀ c ∈ K, ∀ y : Coord 4, dist y c < r →
      let f := fun w => (intrinsicBoxDistance T O c w)^2
      ContDiffAt ℝ ∞ f y ∧ ∀ v : Coord 4, v ≠ 0 →
        0 < fderiv ℝ (fderiv ℝ f) y v v := by
  let T := fun z => tensorMatrix (originalTensor x d S p e z)
  let hs := tensorMatrix_contDiffOn _ O (originalTensor_smooth x d S p hS e).contDiffOn
  let hp := fun q (_ : q ∈ O) => originalPos x d S p e q
  let D := buildGC03 T K O O hK hKO ho (Subset.rfl) ho hs hp
  let sm := fun q (hq : q ∈ O) i j => ((hs i j) q hq).contDiffAt (ho.mem_nhds hq)
  let nd := fun q (hq : q ∈ O) => (hp q hq).det_pos.ne'
  let A := buildGC04 D hKO ho (Subset.rfl) sm nd
  let B := buildGC05 D A hK hKO ho (Subset.rfl) sm nd
  let C := buildGC06 D A B hK hKO ho (Subset.rfl) ho hs hp
  exact actual_anchor_hessian B C ho sm
#print axioms original864_native_squared_distance_hessian
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
