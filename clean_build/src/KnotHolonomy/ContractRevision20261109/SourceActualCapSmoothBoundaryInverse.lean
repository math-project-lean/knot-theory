import KnotHolonomy.ContractRevision20261109.SourceActualCapBoundaryRelativeTube
import KnotHolonomy.ContractRevision20261109.SourceActualBallSmoothInclusion

/-!
The inverse of the actual prescribed relative boundary tube is smooth for
the SAME original ball atlas. The interval projection is used only on its
proved interval image; no globally smooth clamp is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapSmoothBoundaryInverse
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Geometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open SurfaceLocalGeometry
open SeifertRadialPushIn (ClosedBall4)
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapBoundaryTube SourceActualCapIntrinsicCollar
open SourceActualCapBoundaryNormalTrivialization SourceActualCapInteriorLocalDiffeomorph
open SourceActualCapBoundaryRelativeTube SourceActualCapNativeBoundaryGerm
open SourceActualBallSmoothAtlas SourceActualBallSmoothInclusion

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capBoundaryNativeInverse_smoothOn :
    ContMDiffOn (𝓡∂ 4) BoundaryTubeModel ∞
      (fun y : ClosedBall4 => (capBoundaryTube x d).symm y.val)
      (capBoundaryRelativeRange x d) :=
  (capBoundaryTube x d).contMDiffOn_invFun.comp
    actualBallSubtype_contMDiff.contMDiffOn (fun _ h => h.1)

theorem capBoundaryInverseCollar_smoothOn :
    ContMDiffOn (𝓡∂ 4) CollarNormalModel ∞
      (capBoundaryInverseCollar x d) (capBoundaryRelativeRange x d) := by
  have hb := capBoundaryNativeInverse_smoothOn x d
  have ht : ContMDiffOn 𝓘(ℝ,ℝ) (𝓡∂ 1) ∞
      (Set.projIcc 0 (capCollarWidth x d) (capCollarWidth_pos x d).le)
      (Icc 0 (capCollarWidth x d)) := contMDiffOn_projIcc
  have hk : ContMDiffOn (𝓡∂ 4) (𝓡 1) ∞
      (fun y : ClosedBall4 => ((capBoundaryTube x d).symm y.val).1.1)
      (capBoundaryRelativeRange x d) := fun y hy => (hb y hy).fst.fst
  have hh : ContMDiffOn (𝓡∂ 4) 𝓘(ℝ,ℝ) ∞
      (fun y : ClosedBall4 => ((capBoundaryTube x d).symm y.val).2)
      (capBoundaryRelativeRange x d) := fun y hy => (hb y hy).snd
  have hv : ContMDiffOn (𝓡∂ 4) 𝓘(ℝ,SourceActualCapBoundaryNormal.NormalE2) ∞
      (fun y : ClosedBall4 => ((capBoundaryTube x d).symm y.val).1.2)
      (capBoundaryRelativeRange x d) := fun y hy => (hb y hy).fst.snd
  exact (hk.prodMk (ht.comp hh (fun y hy =>
    ⟨capBoundaryInverse_time x d y hy,(hy.2.trans (capNativeCollarWidth_lt x d)).le⟩))).prodMk
      hv

theorem capBoundaryTubeInverse_smoothOn :
    ContMDiffOn (𝓡∂ 4) CapNormalModel ∞
      (capBoundaryTubeInverse x d) (capBoundaryRelativeRange x d) :=
  (capBoundaryNormalChartInverse_smooth x d).comp_contMDiffOn
    (capBoundaryInverseCollar_smoothOn x d)

theorem capBoundaryTubeInverse_smoothAt (y : ClosedBall4)
    (hy : y∈capBoundaryRelativeRange x d) :
    ContMDiffAt (𝓡∂ 4) CapNormalModel ∞ (capBoundaryTubeInverse x d) y :=
  (capBoundaryTubeInverse_smoothOn x d y hy).contMDiffAt
    ((capBoundaryRelativeRange_isOpen x d).mem_nhds hy)

#print axioms capBoundaryInverseCollar_smoothOn
#print axioms capBoundaryTubeInverse_smoothAt
end KnotHolonomy.ContractRevision20261109.SourceActualCapSmoothBoundaryInverse
