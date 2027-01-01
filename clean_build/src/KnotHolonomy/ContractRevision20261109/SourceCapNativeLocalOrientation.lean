import KnotHolonomy.ContractRevision20261109.SourceTangentOrientationPullback
import KnotHolonomy.ContractRevision20261109.SourceCapLocalProjectionOrientation
import KnotHolonomy.ContractRevision20261109.SourceCapFilledTubeDiffeomorph

/-!
Actual orientations on the SAME open native-chart images.  They are
pulled back from the fixed positive ambient E4 orientation through the
previously constructed unbranched normal tube and actual chart inverse.
No choice of an orientation of the cap is added as a hypothesis.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapNativeLocalOrientation
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SurfaceLocalGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceCapHalfspaceModel SourceCapNativeTubeDiffeomorph SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceCapFilledTubeDiffeomorph
open SourceCapLocalProjectionOrientation SourceCapBranchedCarrier

def ambientPositiveOrientation : TauCeti.Manifold.Orientation 𝓘(ℝ,E4) E4 (Fin 4) :=
  TauCeti.Manifold.Orientation.model (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation
    (by simp)

theorem ambientPositiveOrientation_at (v : E4) :
    ambientPositiveOrientation.orientationAt v =
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation :=
  TauCeti.Manifold.Orientation.orientationAt_model _ _ v

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def capTubeAmbientCoordinate (p : CapSurface x)
    (y : capFilledSmoothTubeImage x d n hn p) : E4 :=
  capFullDomainAmbient x d p ((capFilledSmoothTubeHomeomorph x d n hn p).symm y)

theorem capTubeAmbientCoordinate_smooth (p : CapSurface x) :
    letI := capFilledChartedSpace x d n hn
    ContMDiff (𝓡∂ 4) 𝓘(ℝ,E4) ∞ (capTubeAmbientCoordinate x d n hn p) := by
  letI := capFilledChartedSpace x d n hn
  exact (capFullDomainAmbient_smooth x d p).comp
    (capFilledSmoothTube_inverse_smooth x d n hn p)

theorem capTubeAmbientCoordinate_derivative_invertible (p : CapSurface x)
    (y : capFilledSmoothTubeImage x d n hn p) :
    letI := capFilledChartedSpace x d n hn
    (mfderiv (𝓡∂ 4) 𝓘(ℝ,E4) (capTubeAmbientCoordinate x d n hn p) y).IsInvertible := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let Φ := (capFilledTubeDiffeomorph x d n hn p).symm
  have hΦ : (mfderiv (𝓡∂ 4) NativeCapProductModel Φ y).IsInvertible :=
    ⟨Φ.mfderivToContinuousLinearEquiv (by simp) y,
      Diffeomorph.mfderivToContinuousLinearEquiv_coe Φ (by simp)⟩
  have hF : (mfderiv NativeCapProductModel 𝓘(ℝ,E4)
      (capFullDomainAmbient x d p) (Φ y)).IsInvertible :=
    ⟨(LinearEquiv.ofBijective
      (mfderiv NativeCapProductModel 𝓘(ℝ,E4) (capFullDomainAmbient x d p) (Φ y)).toLinearMap
      (capFullDomainAmbient_mfderiv_bijective x d p (Φ y))).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ => rfl⟩
  exact TauCeti.isInvertible_mfderiv_comp hF hΦ

def capTubeLocalOrientation (p : CapSurface x) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    TauCeti.Manifold.Orientation (𝓡∂ 4) (capFilledSmoothTubeImage x d n hn p) (Fin 4) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact SourceTangentOrientationPullback.pullback ambientPositiveOrientation
    ((capTubeAmbientCoordinate_smooth x d n hn p).of_le (by simp))
    (capTubeAmbientCoordinate_derivative_invertible x d n hn p) (by simp)

theorem capTubeLocalOrientation_actual (p : CapSurface x)
    (y : capFilledSmoothTubeImage x d n hn p) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      (capTubeLocalOrientation x d n hn p) ambientPositiveOrientation
      (capTubeAmbientCoordinate x d n hn p) y := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact SourceTangentOrientationPullback.isOrientationPreservingAt_pullback
    ambientPositiveOrientation _ _ _ y

theorem capTubeLocalOrientation_basis_iff (p : CapSurface x)
    (y : capFilledSmoothTubeImage x d n hn p) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ∀ b : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) y),
      b.orientation = (capTubeLocalOrientation x d n hn p).orientationAt y ↔
        0 < ambientFrameDet ((mfderiv (𝓡∂ 4) 𝓘(ℝ,E4)
          (capTubeAmbientCoordinate x d n hn p) y) ∘ b) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro b
  obtain ⟨D,hD,hO⟩ := capTubeLocalOrientation_actual x d n hn p y
  rw [ambientPositiveOrientation_at] at hO
  have hm : b.orientation = (capTubeLocalOrientation x d n hn p).orientationAt y ↔
      (b.map D.toLinearEquiv).orientation =
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation := by
    rw [Module.Basis.orientation_map,←hO]
    exact (Equiv.apply_eq_iff_eq (_root_.Orientation.map (Fin 4) D.toLinearEquiv)).symm
  rw [hm,eq_comm]
  rw [(EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation_eq_iff_det_pos]
  rw [←hD]
  rfl

#print axioms capTubeLocalOrientation
#print axioms capTubeLocalOrientation_basis_iff
end KnotHolonomy.ContractRevision20261109.SourceCapNativeLocalOrientation
