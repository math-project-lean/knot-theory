import KnotHolonomy.ContractRevision20261109.SourceCapNativeProjectionOrientation
import KnotHolonomy.ContractRevision20261109.SourceCapAxisCoverCompatibility

/-! The positive projection/reference comparison on the actual open
full-chart domain, with its original inherited tangent spaces. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapLocalProjectionOrientation
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SurfaceLocalGeometry
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapLocalNativeTube SourceCapHalfspaceModel SourceCapNativeTubeDiffeomorph
open SourceCapNativeReferenceOrientation SourceCapNativeTubeVolume SourceNativeProductOrientation
open SourceCapNativeProjectionOrientation SourceCapBranchedCarrier
open SourceActualBallSmoothAtlas SourceActualBallSmoothInclusion SourceActualCapSmoothNormalTube

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capFullDomainUnderlying (p : CapSurface x) (a : CapSmoothFullDomain x d p) :
    CapSurface x × E2 := (a.1.val,a.2.val)

theorem capFullDomainUnderlying_smooth (p : CapSurface x) :
    ContMDiff NativeCapProductModel NativeCapProductModel ∞ (capFullDomainUnderlying x d p) :=
  ((contMDiff_subtype_val (U := capSmoothSurfaceOpen x d p)).comp contMDiff_fst).prodMk
    ((contMDiff_subtype_val (U := capSmoothNormalDisk x d)).comp contMDiff_snd)

def capFullDomainAmbient (p : CapSurface x) (a : CapSmoothFullDomain x d p) : E4 :=
  (capLocalNativeTube x d p a).val

theorem capFullDomainAmbient_actual (p : CapSurface x) :
    capFullDomainAmbient x d p = capNativeAmbientFunction x d ∘ capFullDomainUnderlying x d p := rfl

theorem capFullDomainAmbient_smooth (p : CapSurface x) :
    ContMDiff NativeCapProductModel 𝓘(ℝ,E4) ∞ (capFullDomainAmbient x d p) :=
  actualBallSubtype_contMDiff.comp (capLocalNativeTube_smooth x d p)

theorem capFullDomainAmbient_mfderiv_bijective (p : CapSurface x)
    (a : CapSmoothFullDomain x d p) :
    Bijective (mfderiv NativeCapProductModel 𝓘(ℝ,E4) (capFullDomainAmbient x d p) a) := by
  let Φ := capLocalNativeTubeDiffeomorph x d p
  let j : capSmoothLocalTubeImage x d p → ClosedBall4 := Subtype.val
  let k : ClosedBall4 → E4 := Subtype.val
  have hΦ : Bijective (mfderiv NativeCapProductModel (𝓡∂ 4) Φ a) := by
    rw [←Diffeomorph.mfderivToContinuousLinearEquiv_coe Φ (by simp)]
    exact (Φ.mfderivToContinuousLinearEquiv (by simp) a).bijective
  have hj : Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) j (Φ a)) :=
    (IsImmersionOfComplement.of_opens.{0,0,0,0,0} (I := (𝓡∂ 4))
      (n := ∞) (capSmoothLocalTubeImage x d p)).mfderiv_injective (by simp) (Φ a)
  have hk : Injective (mfderiv (𝓡∂ 4) 𝓘(ℝ,E4) k (j (Φ a))) :=
    actualBallSubtype_isImmersionOfComplement.mfderiv_injective (by simp) (j (Φ a))
  have hjb : Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) j (Φ a)) :=
    ⟨hj,LinearMap.injective_iff_surjective.mp hj⟩
  have hkb : Bijective (mfderiv (𝓡∂ 4) 𝓘(ℝ,E4) k (j (Φ a))) :=
    ⟨hk,LinearMap.injective_iff_surjective.mp hk⟩
  have hdΦ : MDifferentiableAt NativeCapProductModel (𝓡∂ 4) Φ a :=
    Φ.contMDiff.mdifferentiableAt (by simp)
  have hdj : MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) j (Φ a) :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have hdk : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ,E4) k (j (Φ a)) :=
    actualBallSubtype_contMDiff.mdifferentiableAt (by simp)
  have he : capFullDomainAmbient x d p = k ∘ (j ∘ Φ) := rfl
  rw [he,mfderiv_comp a hdk (hdj.comp a hdΦ),mfderiv_comp a hdj hdΦ]
  exact hkb.comp (hjb.comp hΦ)

def capFullDomainProjectionAmbient (n : ℕ) (p : CapSurface x)
    (a : CapSmoothFullDomain x d p) : E4 :=
  (capBranchedProjection x d n (capFullChartMap x d n p a)).val

theorem capFullDomainProjectionAmbient_actual (n : ℕ) (p : CapSurface x) :
    capFullDomainProjectionAmbient x d n p =
      capNativeProjectionAmbient x d n ∘ capFullDomainUnderlying x d p :=
  funext (capFullChart_projection_ambient x d n p)

theorem capFullDomainProjectionAmbient_orientation_iff (n : ℕ) (hn : 0 < n)
    (p : CapSurface x) (a : CapSmoothFullDomain x d p) (ha : a.2.val ≠ 0)
    (b : Fin 4 → TangentSpace NativeCapProductModel a) :
    (0 < ambientFrameDet ((mfderiv NativeCapProductModel 𝓘(ℝ,E4)
      (capFullDomainProjectionAmbient x d n p) a) ∘ b)) ↔
    (0 < ambientFrameDet ((mfderiv NativeCapProductModel 𝓘(ℝ,E4)
      (capFullDomainAmbient x d p) a) ∘ b)) := by
  have hi := (capFullDomainUnderlying_smooth x d p).mdifferentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0) (x := a)
  have hF := (capNativeAmbientFunction_smooth x d).mdifferentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0) (x := capFullDomainUnderlying x d p a)
  have hP := (capNativeProjectionAmbient_smoothAt x d n
    (capFullDomainUnderlying x d p a) ha).mdifferentiableAt (by simp)
  rw [capFullDomainProjectionAmbient_actual,capFullDomainAmbient_actual,
    mfderiv_comp a hP hi,mfderiv_comp a hF hi]
  let b' := (mfderiv NativeCapProductModel NativeCapProductModel
    (capFullDomainUnderlying x d p) a) ∘ b
  have hr : ‖a.2.val‖ < capLocalNativeRadius x d := by
    have hm : a.2.val ∈ Metric.ball (0:E2) (capLocalNativeRadius x d) := a.2.property
    simpa only [Metric.mem_ball,dist_zero_right] using hm
  exact (capNativeProjectionAmbient_orientation_iff x d n hn
    (a.1.val,a.2.val) ha hr b').trans
      (capNativeAmbientFunction_orientation_iff x d a.1.val a.2.val hr b').symm

#print axioms capFullDomainAmbient_mfderiv_bijective
#print axioms capFullDomainProjectionAmbient_orientation_iff
end KnotHolonomy.ContractRevision20261109.SourceCapLocalProjectionOrientation
