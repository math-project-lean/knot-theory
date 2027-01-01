import P037IncomingCalibration
import P037OriginalProductCalibration

/-! Literal radial inverse-chart Jacobian for the incoming auxiliary tail.
The boundary orientation is the original normal-first sphere orientation;
putting the positive outward time last reverses its sign exactly once. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingTailCalibration
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG41 Geometry.GG41Original Geometry.GG41Product Geometry.GG41ProductMeasure Geometry.GG41CollarMeasure
open GC01 P037NativeAtlas
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity SourceActualCapSphereCoordinates
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261029.ActualCollarFrameVolume

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def radius (ia : IncomingChartIndex × ℝ) (z : E4) : ℝ :=
  1 + ((originalProductCoordinates z).2-ia.2)/(2*capAttachmentWidth x d)

def parameter (ia : IncomingChartIndex × ℝ) (z : E4) : E4 :=
  radius x d ia z • incomingFixedAmbientParameter ia.1 (originalProductCoordinates z).1

theorem parameter_derivative (ia : IncomingChartIndex × ℝ) (z v : E4)
    (hz : (originalProductCoordinates z).1 ∈ (incomingFixedBoundaryChart ia.1).target) :
    fderiv ℝ (parameter x d ia) z v =
      radius x d ia z • fderiv ℝ (incomingFixedAmbientParameter ia.1)
        (originalProductCoordinates z).1 (originalProductCoordinates v).1 +
      ((originalProductCoordinates v).2/(2*capAttachmentWidth x d)) •
        incomingFixedAmbientParameter ia.1 (originalProductCoordinates z).1 := by
  let A : E4 →L[ℝ] BoundaryCoord := (ContinuousLinearMap.fst ℝ BoundaryCoord ℝ).comp
    originalProductCoordinates.toContinuousLinearMap
  let C : E4 →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ BoundaryCoord ℝ).comp
    originalProductCoordinates.toContinuousLinearMap
  have hY := ((incomingFixedAmbientParameter_smoothAt ia.1 _ hz).differentiableAt (by simp)).hasFDerivAt
  have hr := (hasFDerivAt_const (1:ℝ) z).add
    (((C.hasFDerivAt (x:=z)).sub_const ia.2).const_smul (1/(2*capAttachmentWidth x d)))
  have hy := hY.comp z (A.hasFDerivAt (x:=z))
  have h := congrArg (fun L : E4 →L[ℝ] E4 => L v) (hr.smul hy).fderiv
  have he : parameter x d ia =
      (((fun _ : E4 => (1:ℝ)) + (1/(2*capAttachmentWidth x d)) •
        (fun y => C y-ia.2)) • (incomingFixedAmbientParameter ia.1 ∘ A)) := by
    funext y
    change (1+((originalProductCoordinates y).2-ia.2)/(2*capAttachmentWidth x d)) •
      incomingFixedAmbientParameter ia.1 (originalProductCoordinates y).1 =
      (1+(1/(2*capAttachmentWidth x d))*((originalProductCoordinates y).2-ia.2)) •
        incomingFixedAmbientParameter ia.1 (originalProductCoordinates y).1
    congr 1
    rw [div_eq_mul_inv,one_div]
    ring
  rw [he]
  convert h using 1 <;>
    simp [radius,A,C,div_eq_mul_inv,mul_comm]

theorem parameter_volume (ia : IncomingChartIndex × ℝ) (z : E4)
    (hz : (originalProductCoordinates z).1 ∈ (incomingFixedBoundaryChart ia.1).target) :
    physicalFourVolume (fun j => fderiv ℝ (parameter x d ia) z
      (EuclideanSpace.basisFun (Fin 4) ℝ j)) =
      -(1/(2*capAttachmentWidth x d)) * (radius x d ia z)^3 *
        incomingFixedOrientationCoefficient ia.1 (originalProductCoordinates z).1 := by
  let Y := incomingFixedAmbientParameter ia.1 (originalProductCoordinates z).1
  let V : Fin 3 → E4 := fun j => fderiv ℝ (incomingFixedAmbientParameter ia.1)
    (originalProductCoordinates z).1 ((Pi.basisFun ℝ (Fin 3)) j)
  have hframe : (fun j => fderiv ℝ (parameter x d ia) z
      (EuclideanSpace.basisFun (Fin 4) ℝ j)) =
    (Fin.cons ((1/(2*capAttachmentWidth x d)) • Y)
      (fun j => radius x d ia z • V j)) ∘ finRotate 4 := by
    funext j
    rw [parameter_derivative x d ia z _ hz]
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [show (Fin.last 3 : Fin 4)=3 by decide]
      have hb := originalProductCoordinates_basis (Sum.inr (0:Fin 1))
      change originalProductCoordinates (EuclideanSpace.basisFun (Fin 4) ℝ 3)=(0,1) at hb
      rw [hb]
      simp only [Prod.fst,Prod.snd,map_zero,smul_zero,zero_add]
      rfl
    · have hb := originalProductCoordinates_basis (Sum.inl k)
      change originalProductCoordinates (EuclideanSpace.basisFun (Fin 4) ℝ k.castSucc)=(Pi.single k 1,0) at hb
      rw [hb]
      simp only [Prod.fst,Prod.snd,zero_div,zero_smul,add_zero]
      have hp : Pi.single k (1:ℝ)=(Pi.basisFun ℝ (Fin 3)) k := by
        ext a
        simp [Pi.basisFun_apply,Pi.single_apply]
      rw [hp]
      fin_cases k <;> rfl
  rw [hframe,GG41Original.physicalFourVolume_timeLast,physicalFourVolume_radial_spatial_smul]
  rw [incomingFixedOrientationCoefficient_ambient ia.1 _ hz]
  dsimp only [Y,V]
  ring

theorem parameter_det (ia : IncomingChartIndex × ℝ) (z : E4)
    (hz : (originalProductCoordinates z).1 ∈ (incomingFixedBoundaryChart ia.1).target) :
    (fderiv ℝ (parameter x d ia) z).det =
      -(1/(2*capAttachmentWidth x d)) * (radius x d ia z)^3 *
        incomingFixedOrientationCoefficient ia.1 (originalProductCoordinates z).1 := by
  exact (physicalFourVolume_det (fderiv ℝ (parameter x d ia) z)).symm.trans
    (parameter_volume x d ia z hz)

#print axioms parameter_derivative
#print axioms parameter_det
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingTailCalibration
