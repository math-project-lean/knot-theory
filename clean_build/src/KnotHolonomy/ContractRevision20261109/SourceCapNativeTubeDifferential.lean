import KnotHolonomy.ContractRevision20261109.SourceCapNativeReferenceOrientation

/-!
The differential of the SAME ambient normal tube is invertible throughout
its original open native source, including points on the cap boundary.
The proof uses the actual tube diffeomorphism and the actual closed-ball
inclusion immersion. No nonzero Jacobian is added as an input.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapNativeTubeDifferential
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SurfaceLocalGeometry
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts SourceActualBallSmoothAtlas
open SourceActualBallSmoothInclusion SourceActualCapSmoothNormalTube
open SourceActualCapLocalNativeTube SourceCapHalfspaceModel SourceCapNativeTubeDiffeomorph
open SourceCapNativeReferenceOrientation

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capNativeAmbientFunction_mfderiv_bijective (a : CapSurface x × E2)
    (ha : a∈capNativeNormalDomain x d) :
    Function.Bijective (mfderiv NativeCapProductModel 𝓘(ℝ,E4)
      (capNativeAmbientFunction x d) a) := by
  let q : capSmoothNativeSource x d := ⟨a,ha⟩
  let g : capSmoothNativeSource x d → CapSurface x × E2 := Subtype.val
  let Φ := capNativeTubeDiffeomorph x d
  let j : capSmoothNormalImage x d → ClosedBall4 := Subtype.val
  let k : ClosedBall4 → E4 := Subtype.val
  have hg : Injective (mfderiv NativeCapProductModel NativeCapProductModel g q) :=
    (IsImmersionOfComplement.of_opens.{0,0,0,0,0} (I := NativeCapProductModel)
      (n := ∞) (capSmoothNativeSource x d)).mfderiv_injective (by simp) q
  have hgs : Surjective (mfderiv NativeCapProductModel NativeCapProductModel g q) :=
    LinearMap.injective_iff_surjective.mp hg
  have hΦ : Injective (mfderiv NativeCapProductModel (𝓡∂ 4) Φ q) := by
    rw [←Diffeomorph.mfderivToContinuousLinearEquiv_coe Φ (by simp)]
    exact (Φ.mfderivToContinuousLinearEquiv (by simp) q).injective
  have hj : Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) j (Φ q)) :=
    (IsImmersionOfComplement.of_opens.{0,0,0,0,0} (I := (𝓡∂ 4))
      (n := ∞) (capSmoothNormalImage x d)).mfderiv_injective (by simp) (Φ q)
  have hk : Injective (mfderiv (𝓡∂ 4) 𝓘(ℝ,E4) k (j (Φ q))) :=
    actualBallSubtype_isImmersionOfComplement.mfderiv_injective (by simp) (j (Φ q))
  have he : (capNativeAmbientFunction x d)∘g=k∘(j∘Φ) := rfl
  have hdg : MDifferentiableAt NativeCapProductModel NativeCapProductModel g q :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have hdj : MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) j (Φ q) :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have hdΦ : MDifferentiableAt NativeCapProductModel (𝓡∂ 4) Φ q :=
    Φ.contMDiff.mdifferentiableAt (by simp)
  have hdk : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ,E4) k (j (Φ q)) :=
    actualBallSubtype_contMDiff.mdifferentiableAt (by simp)
  have hc : (mfderiv NativeCapProductModel 𝓘(ℝ,E4) (capNativeAmbientFunction x d) a).comp
      (mfderiv NativeCapProductModel NativeCapProductModel g q)=
      (mfderiv (𝓡∂ 4) 𝓘(ℝ,E4) k (j (Φ q))).comp
        ((mfderiv (𝓡∂ 4) (𝓡∂ 4) j (Φ q)).comp
          (mfderiv NativeCapProductModel (𝓡∂ 4) Φ q)) := by
    rw [←mfderiv_comp q ((capNativeAmbientFunction_smooth x d).mdifferentiableAt (by simp)) hdg,
      he,mfderiv_comp q hdk (hdj.comp q hdΦ),mfderiv_comp q hdj hdΦ]
    rfl
  have hi : Injective (mfderiv NativeCapProductModel 𝓘(ℝ,E4) (capNativeAmbientFunction x d) a) := by
    intro u v huv
    obtain ⟨u',rfl⟩ := hgs u
    obtain ⟨v',rfl⟩ := hgs v
    have h := congrArg (fun L => L u') hc
    have h' := congrArg (fun L => L v') hc
    have heq := h.symm.trans (huv.trans h')
    exact congrArg _ (hΦ (hj (hk heq)))
  have hdim : Module.finrank ℝ (TangentSpace NativeCapProductModel a)=
      Module.finrank ℝ (TangentSpace 𝓘(ℝ,E4) (capNativeAmbientFunction x d a)) := by
    exact (capNativeReferenceEquiv x d a.1).toLinearEquiv.finrank_eq
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi⟩

def capNativeRelativeDifferential (p : CapSurface x) (v : E2) : E4→L[ℝ]E4 :=
  (mfderiv NativeCapProductModel 𝓘(ℝ,E4) (capNativeAmbientFunction x d) (p,v)).comp
    (capNativeReferenceEquiv x d p).symm.toContinuousLinearMap

theorem capNativeRelativeDifferential_zero (p : CapSurface x) :
    capNativeRelativeDifferential x d p 0=ContinuousLinearMap.id ℝ E4 := by
  rw [capNativeRelativeDifferential,capNativeAmbientFunction_mfderiv_axis]
  ext u
  exact (capNativeReferenceEquiv x d p).apply_symm_apply u

theorem capNativeRelativeDifferential_bijective (p : CapSurface x) (v : E2)
    (hv : (p,v)∈capNativeNormalDomain x d) :
    Function.Bijective (capNativeRelativeDifferential x d p v) :=
  (capNativeAmbientFunction_mfderiv_bijective x d (p,v) hv).comp
    (capNativeReferenceEquiv x d p).symm.bijective

#print axioms capNativeAmbientFunction_mfderiv_bijective
#print axioms capNativeRelativeDifferential_bijective
end KnotHolonomy.ContractRevision20261109.SourceCapNativeTubeDifferential
