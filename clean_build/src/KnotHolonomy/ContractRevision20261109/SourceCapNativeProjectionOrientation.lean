import KnotHolonomy.ContractRevision20261109.SourceCapNativeTubeVolume

/-!
The actual off-axis ball projection in a full native chart has the
positive multiplier n times the SAME tube Jacobian.  This is the missing
comparison between the axis reference form and the physical ball
orientation; it does not differentiate the radius-preserving q_n at zero.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapNativeProjectionOrientation
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SurfaceLocalGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.ImmersedCobordism
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapLocalNativeTube SourceCapHalfspaceModel SourceCapNativeTubeDiffeomorph
open SourceCapNativeReferenceOrientation SourceCapNativeTubeVolume SourceNativeProductOrientation
open SourceCapBranchedCarrier

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capNativeProjectionAmbient (n : ℕ) (a : CapSurface x × E2) : E4 :=
  capNativeAmbientFunction x d (capNativeProductProjection x n a)

theorem capNativeProductProjection_smoothAt (n : ℕ) (a : CapSurface x × E2)
    (ha : a.2 ≠ 0) :
    ContMDiffAt NativeCapProductModel NativeCapProductModel ∞
      (capNativeProductProjection x n) a := by
  exact contMDiffAt_fst.prodMk
    ((coverMap_contDiffAt n ha).contMDiffAt.comp a contMDiffAt_snd)

theorem capNativeProjectionAmbient_smoothAt (n : ℕ) (a : CapSurface x × E2)
    (ha : a.2 ≠ 0) :
    ContMDiffAt NativeCapProductModel 𝓘(ℝ,E4) ∞
      (capNativeProjectionAmbient x d n) a :=
  (capNativeAmbientFunction_smooth x d).contMDiffAt.comp a
    (capNativeProductProjection_smoothAt x n a ha)

theorem capNativeProjectionAmbient_mfderiv (n : ℕ) (a : CapSurface x × E2)
    (ha : a.2 ≠ 0) :
    mfderiv NativeCapProductModel 𝓘(ℝ,E4) (capNativeProjectionAmbient x d n) a =
      (mfderiv NativeCapProductModel 𝓘(ℝ,E4) (capNativeAmbientFunction x d)
        (capNativeProductProjection x n a)).comp
        (mfderiv NativeCapProductModel NativeCapProductModel
          (capNativeProductProjection x n) a) := by
  exact mfderiv_comp a
    ((capNativeAmbientFunction_smooth x d).mdifferentiableAt (by simp))
    ((capNativeProductProjection_smoothAt x n a ha).mdifferentiableAt (by simp))

theorem capNativeProjectionAmbient_volume (n : ℕ) (a : CapSurface x × E2)
    (ha : a.2 ≠ 0) (b : Fin 4 → (TangentSpace boundaryModel a.1 × E2)) :
    ambientFrameDet ((mfderiv NativeCapProductModel 𝓘(ℝ,E4)
      (capNativeProjectionAmbient x d n) a) ∘ b) =
      ((n : ℝ) * capNativeTubeVolume x d a.1 (coverMap n a.2)) *
        capNativeReferenceForm x d a.1 b := by
  rw [capNativeProjectionAmbient_mfderiv x d n a ha]
  change ambientFrameDet
    ((mfderiv NativeCapProductModel 𝓘(ℝ,E4) (capNativeAmbientFunction x d)
      (a.1,coverMap n a.2)) ∘
      ((mfderiv NativeCapProductModel NativeCapProductModel
        (capNativeProductProjection x n) a) ∘ b)) = _
  rw [capNativeAmbientFunction_volume_readback,
    capNativeReferenceForm_projection x d n a ha]
  ring

theorem capNativeProjectionAmbient_positive_factor (n : ℕ) (hn : 0 < n)
    (a : CapSurface x × E2) (hr : ‖a.2‖ < capLocalNativeRadius x d) :
    0 < (n : ℝ) * capNativeTubeVolume x d a.1 (coverMap n a.2) := by
  apply mul_pos (by exact_mod_cast hn)
  apply capNativeTubeVolume_pos x d
  simpa only [coverMap_norm] using hr

theorem capNativeProjectionAmbient_orientation_iff (n : ℕ) (hn : 0 < n)
    (a : CapSurface x × E2) (ha : a.2 ≠ 0)
    (hr : ‖a.2‖ < capLocalNativeRadius x d)
    (b : Fin 4 → (TangentSpace boundaryModel a.1 × E2)) :
    (0 < ambientFrameDet ((mfderiv NativeCapProductModel 𝓘(ℝ,E4)
      (capNativeProjectionAmbient x d n) a) ∘ b)) ↔
      0 < capNativeReferenceForm x d a.1 b := by
  rw [capNativeProjectionAmbient_volume x d n a ha]
  exact mul_pos_iff_of_pos_left
    (capNativeProjectionAmbient_positive_factor x d n hn a hr)

theorem capFullChart_projection_ambient (n : ℕ) (p : CapSurface x)
    (a : CapFullChartDomain x d p) :
    (capBranchedProjection x d n (capFullChartMap x d n p a)).val =
      capNativeProjectionAmbient x d n (a.1.val,a.2.val) := by
  rw [capBranchedProjection_chart]
  rfl

#print axioms capNativeProjectionAmbient_orientation_iff
#print axioms capFullChart_projection_ambient
end KnotHolonomy.ContractRevision20261109.SourceCapNativeProjectionOrientation
