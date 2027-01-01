import KnotHolonomy.ContractRevision20261109.SourceCapNativeTubeDifferential
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
The actual normal tube preserves its zero-section reference orientation
on every point of the SAME common native disk, including boundary base
points. The determinant sign is supplied by continuity and actual full
rank along the connected disk; it is not assumed as a tube contract.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapNativeTubeVolume
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SurfaceLocalGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapLocalNativeTube SourceCapHalfspaceModel SourceCapNativeTubeDiffeomorph
open SourceCapNativeReferenceOrientation SourceCapNativeTubeDifferential

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capNativeAmbientDerivative_apply_continuous (p : CapSurface x)
    (w : TangentSpace boundaryModel p × E2) :
    Continuous (fun v : E2 =>
      (mfderiv NativeCapProductModel 𝓘(ℝ,E4) (capNativeAmbientFunction x d) (p,v)) w) := by
  have h2 : Continuous (fun v : E2 => (⟨v,w.2⟩ : TangentBundle 𝓘(ℝ,E2) E2)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,E2)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hprod : Continuous (fun v : E2 =>
      ((⟨p,w.1⟩ : TangentBundle boundaryModel (CapSurface x)),
        (⟨v,w.2⟩ : TangentBundle 𝓘(ℝ,E2) E2))) := continuous_const.prodMk h2
  have hξ : Continuous (fun v : E2 =>
      (⟨(p,v),w⟩ : TangentBundle NativeCapProductModel (CapSurface x × E2))) :=
    (contMDiff_equivTangentBundleProd_symm (I := boundaryModel) (I' := 𝓘(ℝ,E2))
      (M := CapSurface x) (M' := E2) (n := 0)).continuous.comp hprod
  have hT := (capNativeAmbientFunction_smooth x d).continuous_tangentMap (by simp)
  have hout : Continuous (fun q : TangentBundle 𝓘(ℝ,E4) E4 => q.2) :=
    continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,E4)).continuous
  exact hout.comp (hT.comp hξ)

def capNativeTubeVolume (p : CapSurface x) (v : E2) : ℝ :=
  ambientFrameDet ((mfderiv NativeCapProductModel 𝓘(ℝ,E4)
    (capNativeAmbientFunction x d) (p,v))∘capNativeReferenceBasis x d p)

theorem capNativeTubeVolume_continuous (p : CapSurface x) :
    Continuous (capNativeTubeVolume x d p) := by
  change Continuous (fun v : E2 => Matrix.det (fun i j =>
    (show E4 from (mfderiv NativeCapProductModel 𝓘(ℝ,E4) (capNativeAmbientFunction x d) (p,v))
      (capNativeReferenceBasis x d p j)) i))
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (EuclideanSpace.proj i).continuous.comp
    (capNativeAmbientDerivative_apply_continuous x d p (capNativeReferenceBasis x d p j))

theorem capNativeTubeVolume_eq_det (p : CapSurface x) (v : E2) :
    capNativeTubeVolume x d p v=(capNativeRelativeDifferential x d p v).det := by
  have he : (mfderiv NativeCapProductModel 𝓘(ℝ,E4) (capNativeAmbientFunction x d) (p,v))∘
      capNativeReferenceBasis x d p =
      (capNativeRelativeDifferential x d p v)∘(EuclideanSpace.basisFun (Fin 4) ℝ).toBasis := rfl
  rw [capNativeTubeVolume,he,ambientFrameDet_map]
  rw [show ambientFrameDet (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis=1 from
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det_self,mul_one]

theorem capNativeTubeVolume_zero (p : CapSurface x) : capNativeTubeVolume x d p 0=1 := by
  rw [capNativeTubeVolume_eq_det,capNativeRelativeDifferential_zero]
  exact LinearMap.det_id

theorem capNativeTubeVolume_ne_zero (p : CapSurface x) (v : E2)
    (hv : ‖v‖<capLocalNativeRadius x d) : capNativeTubeVolume x d p v≠0 := by
  rw [capNativeTubeVolume_eq_det]
  exact (LinearEquiv.ofBijective (capNativeRelativeDifferential x d p v).toLinearMap
    (capNativeRelativeDifferential_bijective x d p v
      (capNativeNormalDomain_small x d p v hv))).isUnit_det'.ne_zero

theorem capNativeTubeVolume_pos (p : CapSurface x) (v : E2)
    (hv : ‖v‖<capLocalNativeRadius x d) : 0<capNativeTubeVolume x d p v := by
  apply (convex_ball (0:E2) (capLocalNativeRadius x d)).isPreconnected.lt_of_ne
    (capNativeTubeVolume_continuous x d p).continuousOn
    (fun u hu => capNativeTubeVolume_ne_zero x d p u (by simpa only [Metric.mem_ball,dist_zero_right] using hu))
    ⟨0,Metric.mem_ball_self (capLocalNativeRadius_pos x d),?_⟩
    (by simpa only [Metric.mem_ball,dist_zero_right] using hv)
  rw [capNativeTubeVolume_zero]
  exact zero_lt_one

theorem capNativeAmbientFunction_volume_readback (p : CapSurface x) (v : E2)
    (b : Fin 4→(TangentSpace boundaryModel p × E2)) :
    ambientFrameDet ((mfderiv NativeCapProductModel 𝓘(ℝ,E4)
      (capNativeAmbientFunction x d) (p,v))∘b)=
      capNativeTubeVolume x d p v*capNativeReferenceForm x d p b := by
  have he : (mfderiv NativeCapProductModel 𝓘(ℝ,E4) (capNativeAmbientFunction x d) (p,v))∘b =
      (capNativeRelativeDifferential x d p v)∘((capNativeReferenceEquiv x d p)∘b) := by
    funext i
    exact congrArg (mfderiv NativeCapProductModel 𝓘(ℝ,E4) (capNativeAmbientFunction x d) (p,v))
      ((capNativeReferenceEquiv x d p).symm_apply_apply (b i)).symm
  rw [he,ambientFrameDet_map]
  change (capNativeRelativeDifferential x d p v).det*
    ambientFrameDet ((capNativeReferenceEquiv x d p)∘b)=_
  rw [←capNativeTubeVolume_eq_det,←capNativeReferenceForm_actual]

theorem capNativeAmbientFunction_orientation_iff (p : CapSurface x) (v : E2)
    (hv : ‖v‖<capLocalNativeRadius x d) (b : Fin 4→(TangentSpace boundaryModel p × E2)) :
    (0<ambientFrameDet ((mfderiv NativeCapProductModel 𝓘(ℝ,E4)
      (capNativeAmbientFunction x d) (p,v))∘b)) ↔
      0<capNativeReferenceForm x d p b := by
  rw [capNativeAmbientFunction_volume_readback]
  exact mul_pos_iff_of_pos_left (capNativeTubeVolume_pos x d p v hv)

#print axioms capNativeTubeVolume_pos
#print axioms capNativeAmbientFunction_orientation_iff
end KnotHolonomy.ContractRevision20261109.SourceCapNativeTubeVolume
