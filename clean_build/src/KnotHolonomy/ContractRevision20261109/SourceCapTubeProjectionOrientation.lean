import KnotHolonomy.ContractRevision20261109.SourceCapNativeLocalOrientation
import KnotHolonomy.ContractRevision20261109.SourceOpenOrientationDescent
import KnotHolonomy.ContractRevision20261109.SourceCapPuncturedProjection

/-! On the puncture of each actual full tube, its generated orientation
is carried by the literal cap projection to the fixed positive ambient
orientation.  No branch-axis derivative of q_n is asserted. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapTubeProjectionOrientation
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SurfaceLocalGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceCapHalfspaceModel SourceCapNativeTubeDiffeomorph SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceCapFilledTubeDiffeomorph
open SourceCapLocalProjectionOrientation SourceCapBranchedCarrier SourceCapNativeLocalOrientation
open SourceCapNativeProjectionOrientation SourceCapNativeReferenceOrientation
open SourceCapPuncturedProjection SourceActualBallSmoothInclusion
open SourceOpenOrientationDescent TauCeti.Manifold.Orientation

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def capAmbientProjection (z : CapFilledCarrier x d n) : E4 :=
  (capBranchedProjection x d n z).val

theorem capAmbientProjection_smoothAt (z : CapFilledCarrier x d n)
    (hz : z ∈ range (capCoverInclusion x d n)) :
    letI := capFilledChartedSpace x d n hn
    ContMDiffAt (𝓡∂ 4) 𝓘(ℝ,E4) ∞ (capAmbientProjection x d n) z := by
  letI := capFilledChartedSpace x d n hn
  obtain ⟨e,rfl⟩ := hz
  exact capBranchedProjection_ambient_smoothAt_cover x d n hn e

theorem capAmbientProjection_derivative_invertible (z : CapFilledCarrier x d n)
    (hz : z ∈ range (capCoverInclusion x d n)) :
    letI := capFilledChartedSpace x d n hn
    (mfderiv (𝓡∂ 4) 𝓘(ℝ,E4) (capAmbientProjection x d n) z).IsInvertible := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  obtain ⟨e,rfl⟩ := hz
  have hP : (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capBranchedProjection x d n)
      (capCoverInclusion x d n e)).IsInvertible :=
    ⟨(LinearEquiv.ofBijective _ (capBranchedProjection_derivative_bijective_cover x d n hn e)).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ => rfl⟩
  have hk (a : ClosedBall4) : (mfderiv (𝓡∂ 4) 𝓘(ℝ,E4) (Subtype.val : ClosedBall4 → E4) a).IsInvertible := by
    have hi := actualBallSubtype_isImmersionOfComplement.mfderiv_injective (by simp) a
    exact ⟨(LinearEquiv.ofBijective _ ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ => rfl⟩
  exact TauCeti.isInvertible_mfderiv_comp (hk _) hP

def capTubeProjectedAmbient (p : CapSurface x)
    (y : capFilledSmoothTubeImage x d n hn p) : E4 := capAmbientProjection x d n y.val

theorem capTubeProjectedAmbient_inverse_chart (p : CapSurface x) :
    capTubeProjectedAmbient x d n hn p = capFullDomainProjectionAmbient x d n p ∘
      (capFilledSmoothTubeHomeomorph x d n hn p).symm := by
  funext y
  change capAmbientProjection x d n y.val = capAmbientProjection x d n
    (capFullChartMap x d n p ((capFilledSmoothTubeHomeomorph x d n hn p).symm y))
  exact congrArg (capAmbientProjection x d n)
    (congrArg Subtype.val ((capFilledSmoothTubeHomeomorph x d n hn p).apply_symm_apply y)).symm

theorem capTubeInverse_normal_ne_zero (p : CapSurface x)
    (y : capFilledSmoothTubeImage x d n hn p)
    (hy : y.val ∈ range (capCoverInclusion x d n)) :
    ((capFilledSmoothTubeHomeomorph x d n hn p).symm y).2.val ≠ 0 := by
  let a := (capFilledSmoothTubeHomeomorph x d n hn p).symm y
  have he : capFullChartMap x d n p a = y.val :=
    congrArg Subtype.val ((capFilledSmoothTubeHomeomorph x d n hn p).apply_symm_apply y)
  obtain ⟨e,he'⟩ := hy
  intro hz
  change a.2.val = 0 at hz
  have ha : capFullChartMap x d n p a = capBranchInclusion x d n a.1.val := by
    simp only [capFullChartMap,dif_pos hz]
  have heq := ha.symm.trans (he.trans he'.symm)
  exact capCoverInclusion_ne_branch x d n e a.1.val heq.symm

theorem capTubeProjectedAmbient_orientation_iff (p : CapSurface x)
    (y : capFilledSmoothTubeImage x d n hn p)
    (hy : y.val ∈ range (capCoverInclusion x d n)) :
    letI := capFilledChartedSpace x d n hn
    ∀ b : Fin 4 → TangentSpace (𝓡∂ 4) y,
      (0 < ambientFrameDet ((mfderiv (𝓡∂ 4) 𝓘(ℝ,E4)
        (capTubeProjectedAmbient x d n hn p) y) ∘ b)) ↔
      (0 < ambientFrameDet ((mfderiv (𝓡∂ 4) 𝓘(ℝ,E4)
        (capTubeAmbientCoordinate x d n hn p) y) ∘ b)) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro b
  let Φ := (capFilledSmoothTubeHomeomorph x d n hn p).symm
  let a := Φ y
  have ha : a.2.val ≠ 0 := capTubeInverse_normal_ne_zero x d n hn p y hy
  have hΦ := (capFilledSmoothTube_inverse_smooth x d n hn p).mdifferentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0) (x := y)
  have hP : MDifferentiableAt NativeCapProductModel 𝓘(ℝ,E4)
      (capFullDomainProjectionAmbient x d n p) a := by
    rw [capFullDomainProjectionAmbient_actual]
    exact (capNativeProjectionAmbient_smoothAt x d n
      (capFullDomainUnderlying x d p a) ha).mdifferentiableAt (by simp) |>.comp a
        ((capFullDomainUnderlying_smooth x d p).mdifferentiableAt (by simp))
  have hF := (capFullDomainAmbient_smooth x d p).mdifferentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0) (x := a)
  rw [capTubeProjectedAmbient_inverse_chart]
  change (0 < ambientFrameDet ((mfderiv (𝓡∂ 4) 𝓘(ℝ,E4)
      (capFullDomainProjectionAmbient x d n p ∘ Φ) y) ∘ b)) ↔
    (0 < ambientFrameDet ((mfderiv (𝓡∂ 4) 𝓘(ℝ,E4)
      (capFullDomainAmbient x d p ∘ Φ) y) ∘ b))
  rw [mfderiv_comp y hP hΦ,mfderiv_comp y hF hΦ]
  exact capFullDomainProjectionAmbient_orientation_iff x d n hn p a ha
    ((mfderiv (𝓡∂ 4) NativeCapProductModel Φ y) ∘ b)

theorem capTubeLocalOrientation_projection (p : CapSurface x)
    (y : capFilledSmoothTubeImage x d n hn p)
    (hy : y.val ∈ range (capCoverInclusion x d n)) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    IsOrientationPreservingAt (capTubeLocalOrientation x d n hn p) ambientPositiveOrientation
      (capTubeProjectedAmbient x d n hn p) y := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  have hq : (mfderiv (𝓡∂ 4) 𝓘(ℝ,E4) (capTubeProjectedAmbient x d n hn p) y).IsInvertible :=
    TauCeti.isInvertible_mfderiv_comp (capAmbientProjection_derivative_invertible x d n hn y.val hy)
      ⟨openInclusionDerivative (𝓡∂ 4) (capFilledSmoothTubeImage x d n hn p) y,rfl⟩
  let D := hq.choose
  have hD := hq.choose_spec
  let b : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) y) :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let b' := b.map D.toLinearEquiv
  apply (isOrientationPreservingAt_iff_of_basis b b' (fun i => by rw [←hD]; rfl)).mpr
  rw [capTubeLocalOrientation_basis_iff,ambientPositiveOrientation_at]
  have hb' : b'.orientation = (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation ↔
      0 < ambientFrameDet ((mfderiv (𝓡∂ 4) 𝓘(ℝ,E4)
        (capTubeProjectedAmbient x d n hn p) y) ∘ b) := by
    rw [eq_comm,(EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation_eq_iff_det_pos]
    rw [←hD]
    rfl
  exact (capTubeProjectedAmbient_orientation_iff x d n hn p y hy b).symm.trans hb'.symm

theorem capTubeCarriedOrientation_projection (p : CapSurface x)
    (y : capFilledSmoothTubeImage x d n hn p)
    (hy : y.val ∈ range (capCoverInclusion x d n)) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ∀ (D : TangentSpace (𝓡∂ 4) y.val ≃L[ℝ]
        TangentSpace 𝓘(ℝ,E4) (capAmbientProjection x d n y.val)),
      (D : TangentSpace (𝓡∂ 4) y.val →L[ℝ]
        TangentSpace 𝓘(ℝ,E4) (capAmbientProjection x d n y.val)) =
        mfderiv (𝓡∂ 4) 𝓘(ℝ,E4) (capAmbientProjection x d n) y.val →
      _root_.Orientation.map (Fin 4) D.toLinearEquiv
        (openCarry (𝓡∂ 4) (capFilledSmoothTubeImage x d n hn p)
          (capTubeLocalOrientation x d n hn p) y) =
        ambientPositiveOrientation.orientationAt (capAmbientProjection x d n y.val) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro D hD
  let L := openInclusionDerivative (𝓡∂ 4) (capFilledSmoothTubeImage x d n hn p) y
  have hcomp : ((L.trans D) : TangentSpace (𝓡∂ 4) y →L[ℝ]
      TangentSpace 𝓘(ℝ,E4) (capAmbientProjection x d n y.val)) =
      mfderiv (𝓡∂ 4) 𝓘(ℝ,E4) (capTubeProjectedAmbient x d n hn p) y := by
    change D.toContinuousLinearMap.comp L.toContinuousLinearMap = _
    rw [hD,openInclusionDerivative_coe]
    exact (mfderiv_comp y
      ((capAmbientProjection_smoothAt x d n hn y.val hy).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (I := (𝓡∂ 4)) (n := ∞)).mdifferentiableAt (by simp))).symm
  have hmap := (isOrientationPreservingAt_iff_of_coe_eq _ _ _ y (L.trans D) hcomp).mp
    (capTubeLocalOrientation_projection x d n hn p y hy)
  simpa only [openCarry,L,capTubeProjectedAmbient,ContinuousLinearEquiv.trans_toLinearEquiv,
    _root_.Orientation.map_trans] using hmap

#print axioms capTubeLocalOrientation_projection
#print axioms capTubeCarriedOrientation_projection
end KnotHolonomy.ContractRevision20261109.SourceCapTubeProjectionOrientation
