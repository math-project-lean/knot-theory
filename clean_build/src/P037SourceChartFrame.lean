import P037OriginalProductTangent
import P037CylinderInverseDerivative
import P037ProductOrientationAlgebra

/-! Exact actual SOURCE end frame of each native cylinder chart. The last
coordinate is the original raw time, with derivative one. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 900000
open Set Function Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalProduct
open Geometry.GG41IncomingMeasure Geometry.GG41CollarMeasure
open Geometry.GG41 Geometry.GG41Original Geometry.GG41Product Geometry.GG41ProductMeasure
open P037MetricGluing P037ActualNative
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingBoundaryNative001

theorem productCoordinates_basis_timeLast (K : BoundaryCoord →L[ℝ] Spatial) :
    (fun j => (K (originalProductCoordinates (EuclideanSpace.basisFun (Fin 4) ℝ j)).1,
      (originalProductCoordinates (EuclideanSpace.basisFun (Fin 4) ℝ j)).2)) =
    incomingBoundaryTimeFrame (fun j => K (Pi.basisFun ℝ (Fin 3) j)) := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [show (Fin.last 3 : Fin 4)=3 by decide]
    have hb := originalProductCoordinates_basis (Sum.inr (0:Fin 1))
    change originalProductCoordinates (EuclideanSpace.basisFun (Fin 4) ℝ 3)=(0,1) at hb
    rw [hb]
    simp only [Prod.fst,Prod.snd,map_zero]
    rfl
  · have hb := originalProductCoordinates_basis (Sum.inl k)
    change originalProductCoordinates (EuclideanSpace.basisFun (Fin 4) ℝ k.castSucc)=(Pi.single k 1,0) at hb
    rw [hb,incomingBoundaryTimeFrame_boundary]
    congr 2
    ext a
    simp [Pi.basisFun_apply,Pi.single_apply]

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
local notation "JO" => OutgoingNativeProductModel
local notation "JI" => SphereTimeModel
local notation "JF" => Completion.ambientEndModel
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ (OutgoingBoundary x d n) := outgoingBoundary_smoothAtlas x d n (NeZero.pos n)

def incomingPhysicalChartSpatial (y : Complement unknotRepresentative) (ia : IncomingChartIndex × ℝ) (z : E4) :
    BoundaryCoord →L[ℝ] Spatial :=
  (mfderiv (𝓡 3) (𝓡 3) (incomingNativeBoundaryMap n) y).comp
    (incomingFixedBoundaryTangent ia.1 (originalProductCoordinates z).1)

def outgoingPhysicalChartSpatial (y : outgoingRegularBoundaryOpen x d n)
    (ia : OutgoingChartIndex x d n hn × ℝ) (z : E4) : BoundaryCoord →L[ℝ] Spatial :=
  (mfderiv 𝓘(ℝ,BoundaryCoord) (𝓡 3) (outgoingRegularBoundarySphere x d n) y).comp
    (mfderiv 𝓘(ℝ,BoundaryCoord) 𝓘(ℝ,BoundaryCoord)
      (outgoingFixedBoundaryChart x d n hn ia.1).symm (originalProductCoordinates z).1)

theorem incomingChartTangent_actual_frame
    (p : Complement unknotRepresentative × Completion.PositiveTime)
    (ia : IncomingChartIndex × ℝ) (z : E4) (hz : z∈(incomingCylinderChartE4 ia).target) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (fun j => incomingChartTangent x d n S p ia z (EuclideanSpace.basisFun (Fin 4) ℝ j)) =
      (fun j => mfderiv JF (𝓡 4) (nativeProductEndPoint S.completion false) (incomingPhysicalParameter n p)
        (incomingBoundaryTimeFrame (fun k => incomingPhysicalChartSpatial n p.1 ia z (Pi.basisFun ℝ (Fin 3) k)) j)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hd (v : E4) : incomingChartTangent x d n S p ia z v =
      mfderiv JF (𝓡 4) (nativeProductEndPoint S.completion false) (incomingPhysicalParameter n p)
        (incomingPhysicalChartSpatial n p.1 ia z (originalProductCoordinates v).1,(originalProductCoordinates v).2) := by
    change mfderiv JI (𝓡 4) (incomingSourcePoint x d n S) p
      (mfderiv (𝓡 4) JI (incomingCylinderChartE4 ia).symm z v) = _
    rw [incomingCylinder_inverse_derivative ia z v hz]
    have h := mfderiv_comp_apply p
      ((nativeProductEndPoint_contMDiff S.completion false).mdifferentiableAt (by simp))
      ((incomingPhysicalParameter_smooth n).mdifferentiableAt (by simp))
      (incomingFixedBoundaryTangent ia.1 (originalProductCoordinates z).1 (originalProductCoordinates v).1,
        (originalProductCoordinates v).2)
    rw [incomingPhysicalParameter_derivative] at h
    exact h
  funext j
  rw [hd]
  exact congrArg _ (congrFun (productCoordinates_basis_timeLast (incomingPhysicalChartSpatial n p.1 ia z)) j)

theorem outgoingChartTangent_actual_frame
    (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime)
    (ia : OutgoingChartIndex x d n hn × ℝ) (z : E4) (hz : z∈(outgoingCylinderChartE4 x d n hn ia).target) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (fun j => outgoingChartTangent x d n hn S p ia z (EuclideanSpace.basisFun (Fin 4) ℝ j)) =
      (fun j => mfderiv JF (𝓡 4) (nativeProductEndPoint S.completion true) (outgoingPhysicalParameter x d n p)
        (incomingBoundaryTimeFrame (fun k => outgoingPhysicalChartSpatial x d n hn p.1 ia z (Pi.basisFun ℝ (Fin 3) k)) j)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hd (v : E4) : outgoingChartTangent x d n hn S p ia z v =
      mfderiv JF (𝓡 4) (nativeProductEndPoint S.completion true) (outgoingPhysicalParameter x d n p)
        (outgoingPhysicalChartSpatial x d n hn p.1 ia z (originalProductCoordinates v).1,(originalProductCoordinates v).2) := by
    change mfderiv JO (𝓡 4) (outgoingSourcePoint x d n S) p
      (mfderiv (𝓡 4) JO (outgoingCylinderChartE4 x d n hn ia).symm z v) = _
    rw [outgoingCylinder_inverse_derivative x d n hn ia z v hz]
    have h := mfderiv_comp_apply p
      ((nativeProductEndPoint_contMDiff S.completion true).mdifferentiableAt (by simp))
      ((outgoingPhysicalParameter_smooth x d n hn).mdifferentiableAt (by simp))
      (mfderiv 𝓘(ℝ,BoundaryCoord) 𝓘(ℝ,BoundaryCoord) (outgoingFixedBoundaryChart x d n hn ia.1).symm
        (originalProductCoordinates z).1 (originalProductCoordinates v).1,(originalProductCoordinates v).2)
    rw [outgoingPhysicalParameter_derivative x d n hn] at h
    exact h
  funext j
  rw [hd]
  exact congrArg _ (congrFun (productCoordinates_basis_timeLast (outgoingPhysicalChartSpatial x d n hn p.1 ia z)) j)

#print axioms incomingChartTangent_actual_frame
#print axioms outgoingChartTangent_actual_frame
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalProduct
