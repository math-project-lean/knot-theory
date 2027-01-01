import P015SameWitness
import P012OutgoingNativeAccessors

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceActualCapInteriorModel
open KnotHolonomy.Dots.SharedGeometry
open GG02 GC03

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
variable (B : GG41OriginalSelection x d n S hn anchor)

def outgoingSameCapMetricCoeff (r : capInteriorOpen x d n hn) : MetricCoeff 4 :=
  letI := capFilledChartedSpace x d n hn
  fun y => tensorMatrix (chart872Tensor (modelWithCornersEuclideanHalfSpace 4) B.g
    (outgoing877CoordinateChart x d n hn r original891TargetFrame) y)

def outgoingCapIsometryCoordinates (r₀ r₁ : capInteriorOpen x d n hn)
    (f : OpenPartialHomeomorph (CapFilledCarrier x d n) (CapFilledCarrier x d n)) :
    OpenPartialHomeomorph (Coord 4) (Coord 4) :=
  (outgoing877CoordinateChart x d n hn r₀ original891TargetFrame).trans
    (f.trans (outgoing877CoordinateChart x d n hn r₁ original891TargetFrame).symm)

/-- The unchanged original cap metric supplies the smooth positive coordinate
coefficients required by GC05 at every interior native point, including the axis. -/
theorem outgoingSameCapMetricCoeff_regular (r : capInteriorOpen x d n hn) :
    let j := outgoing877CoordinateChart x d n hn r original891TargetFrame
    (∀ i m, ContDiffOn ℝ ∞ (fun y => outgoingSameCapMetricCoeff x d n S hn anchor B r y i m) j.source) ∧
      ∀ y ∈ j.source, (outgoingSameCapMetricCoeff x d n S hn anchor B r y).PosDef := by
  letI := capFilledChartedSpace x d n hn
  exact outgoing882_actual_coefficients x d n S hn anchor B.g B.sigma B.nu B.W B.V
    B.physical r original891TargetFrame

/-- A proved local intrinsic isometry for the same cap metric is smooth in
the same original native atlas. This is the actual GC05 theorem, transported
through the two genuine original interior cap coordinate charts. -/
theorem outgoingCap_local_isometry_native_smoothAt
    (r₀ r₁ : capInteriorOpen x d n hn)
    (f : OpenPartialHomeomorph (CapFilledCarrier x d n) (CapFilledCarrier x d n))
    (U O A : Set (Coord 4)) (oU : IsOpen U) (oO : IsOpen O) (oA : IsOpen A)
    (sU : U ⊆ (outgoing877CoordinateChart x d n hn r₀ original891TargetFrame).source)
    (sO : O ⊆ (outgoing877CoordinateChart x d n hn r₁ original891TargetFrame).source)
    (sA : A ⊆ (outgoingCapIsometryCoordinates x d n hn r₀ r₁ f).source)
    (sAU : A ⊆ U)
    (mA : MapsTo (outgoingCapIsometryCoordinates x d n hn r₀ r₁ f) A O)
    (law : ∀ a ∈ A, ∀ w ∈ A,
      GC06.intrinsicBoxDistance (outgoingSameCapMetricCoeff x d n S hn anchor B r₁) O
        (outgoingCapIsometryCoordinates x d n hn r₀ r₁ f a)
        (outgoingCapIsometryCoordinates x d n hn r₀ r₁ f w) =
      GC06.intrinsicBoxDistance (outgoingSameCapMetricCoeff x d n S hn anchor B r₀) U a w)
    (z : CapFilledCarrier x d n)
    (hz : z ∈ (outgoing877CoordinateChart x d n hn r₀ original891TargetFrame).target)
    (hza : (outgoing877CoordinateChart x d n hn r₀ original891TargetFrame).symm z ∈ A) :
    letI := capFilledChartedSpace x d n hn
    ContMDiffAt (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) ∞ f z := by
  letI := capFilledChartedSpace x d n hn
  let j₀ := outgoing877CoordinateChart x d n hn r₀ original891TargetFrame
  let j₁ := outgoing877CoordinateChart x d n hn r₁ original891TargetFrame
  let E := outgoingCapIsometryCoordinates x d n hn r₀ r₁ f
  let a := j₀.symm z
  have hp := outgoingSameCapMetricCoeff_regular x d n S hn anchor B r₀
  have ht := outgoingSameCapMetricCoeff_regular x d n S hn anchor B r₁
  have hs := GC05.map883_GC_isometry_smooth_on
    (outgoingSameCapMetricCoeff x d n S hn anchor B r₀)
    (outgoingSameCapMetricCoeff x d n S hn anchor B r₁) U O oU oO
    (fun i m => (hp.1 i m).mono sU) (fun y hy => hp.2 y (sU hy))
    (fun i m => (ht.1 i m).mono sO) (fun y hy => ht.2 y (sO hy)) E A oA sA sAU mA law
  have heA : a ∈ E.source := sA hza
  have hja : f (j₀ a) ∈ j₁.target := heA.2.2
  have hjEa : E a ∈ j₁.source := j₁.map_target hja
  have hj₀ : ContMDiffAt (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersSelf ℝ (Coord 4)) ∞ j₀.symm z :=
    ((outgoing877_coordinate_smooth_infty x d n hn r₀ original891TargetFrame).2 z hz).contMDiffAt
      (j₀.open_target.mem_nhds hz)
  have hj₁ : ContMDiffAt (modelWithCornersSelf ℝ (Coord 4)) (modelWithCornersEuclideanHalfSpace 4) ∞ j₁ (E a) :=
    ((outgoing877_coordinate_smooth_infty x d n hn r₁ original891TargetFrame).1 (E a) hjEa).contMDiffAt
      (j₁.open_source.mem_nhds hjEa)
  have he : ContMDiffAt (modelWithCornersSelf ℝ (Coord 4)) (modelWithCornersSelf ℝ (Coord 4)) ∞ E a :=
    ((hs.1 a hza).contDiffAt (oA.mem_nhds hza)).contMDiffAt
  have hcomp := (hj₁.comp a he).comp z hj₀
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [j₀.open_target.mem_nhds hz,
    hj₀.continuousAt.preimage_mem_nhds (E.open_source.mem_nhds heA)] with w hw hwe
  have hf : f (j₀ (j₀.symm w)) ∈ j₁.target := hwe.2.2
  change f w = j₁ (j₁.symm (f (j₀ (j₀.symm w))))
  rw [j₀.right_inv hw] at hf ⊢
  exact (j₁.right_inv hf).symm

#print axioms outgoingCap_local_isometry_native_smoothAt
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
