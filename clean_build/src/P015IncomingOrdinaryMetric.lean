import P015IncomingNativeMetric
import P012IncomingFrame

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option quotPrecheck false
open Set Function Filter Topology Manifold Metric
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceActualCapSphereRegularity SourceActualCollarIdentification SourceActualCapSphereCoordinates
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingAttachmentSmooth001 SourceActualIncomingBallNative001
open SourceActualIncomingMetricWindows001 SourceActualIncomingGlobalMetric001
open SourceActualIncomingMetricPhysical001 SourceActualIncomingOriginalMeasure001
open SourceActualIncomingRadialProjection001 SourceActualIncomingBoundaryNative001 SourceActualTwoCapComplement
open SourceNativeIncomingProductMetric001
open KnotHolonomy.ContractRevision20261020 NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open GG01 GP01 P012IncomingFrame

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
local notation "Ip" => (𝓡 3).prod 𝓘(ℝ,ℝ)

def incomingPuncturedCapPoint (p : IncomingPuncturedCollarParameters x d) : incomingCapBall :=
  incomingAttachmentCapPoint x d (p.1.val,p.2)

theorem incomingPuncturedCapPoint_smooth :
    ContMDiff Ip (𝓡 4) ∞ (incomingPuncturedCapPoint x d) :=
  (incomingAttachmentCapPoint_smooth x d).comp
    ((contMDiff_subtype_val (U := complementOpen unknotRepresentative)).prodMap contMDiff_id)

theorem incomingPuncturedCapPoint_mem (p : IncomingPuncturedCollarParameters x d) :
    incomingPuncturedCapPoint x d p ∈ incomingOriginalMeasureCollarOpen x d := by
  refine ⟨⟨(p.1.val,p.2),rfl⟩,?_⟩
  change incomingAttachmentCapPoint x d (p.1.val,p.2) ∈ incomingComplementOpen
  rw [←incomingAttachmentComplementPoint_readback x d p]
  exact (incomingAttachmentComplementPoint x d p).property

def incomingPuncturedPhysicalProduct (n : ℕ) (p : IncomingPuncturedCollarParameters x d) :
    Complement unknotRepresentative × Completion.PositiveTime :=
  (incomingNativeBoundaryMap n p.1,capAttachmentShift x d p.2)

theorem incomingPuncturedPhysicalProduct_smooth (n : ℕ) :
    ContMDiff Ip Completion.ambientEndModel ∞ (incomingPuncturedPhysicalProduct x d n) :=
  (incomingNativeBoundaryMap_smooth n).prodMap (actualAttachmentShift_smooth x d)

theorem incomingPuncturedPhysicalProduct_derivative (n : ℕ)
    (p : IncomingPuncturedCollarParameters x d) (v : TangentSpace Ip p) :
    mfderiv Ip Completion.ambientEndModel (incomingPuncturedPhysicalProduct x d n) p v =
      (mfderiv (𝓡 3) (𝓡 3) (incomingNativeBoundaryMap n) p.1 v.1,v.2) := by
  change mfderiv Ip Completion.ambientEndModel
    (Prod.map (incomingNativeBoundaryMap n) (capAttachmentShift x d)) p v = _
  rw [mfderiv_prodMap ((incomingNativeBoundaryMap_smooth n p.1).mdifferentiableAt (by simp))
    ((actualAttachmentShift_smooth x d p.2).mdifferentiableAt (by simp))]
  change (_,mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (capAttachmentShift x d) p.2 v.2) = _
  rw [actualAttachmentShift_mfderiv]
  rfl

variable {n : ℕ} (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))

theorem incomingPuncturedPhysicalTotal_original :
    incomingMetricPhysicalTotal x d S ∘ incomingPuncturedCapPoint x d =
      nativeProductEndPoint S.completion false ∘ incomingPuncturedPhysicalProduct x d n := by
  funext p
  apply Subtype.ext
  change (incomingMetricPhysicalTotal x d S (incomingPuncturedCapPoint x d p)).val =
    (nativeProductEndPoint S.completion false (incomingPuncturedPhysicalProduct x d n p)).val
  rw [incomingMetricPhysicalTotal_readback x d S _ (incomingPuncturedCapPoint_mem x d p)]
  have hc : incomingNativeBallMap n (incomingPuncturedCapPoint x d p) =
      incomingAttachmentCapPoint x d ((incomingNativeBoundaryMap n p.1).val,p.2) := by
    apply Subtype.ext
    exact incomingProductCap_projection x d n (p.1.val,p.2)
  rw [hc,actualIncomingOverlap_on]
  rfl

theorem incomingPuncturedGlobalMetric_product (hS : S.GeometryConditions) (hn : 0<n)
    (p : IncomingPuncturedCollarParameters x d)
    (ht : p.2.val < incomingMetricUniformWidth x d)
    (u v : TangentSpace Ip p) :
    incomingGlobalTensor x d S hn (incomingPuncturedCapPoint x d p)
      (mfderiv Ip (𝓡 4) (incomingPuncturedCapPoint x d) p u)
      (mfderiv Ip (𝓡 4) (incomingPuncturedCapPoint x d) p v) =
      u.2*v.2 + patchedConeInner unknotRepresentative (n:ℝ) (incomingNativeBoundaryMap n p.1)
        (mfderiv (𝓡 3) (𝓡 3) (incomingNativeBoundaryMap n) p.1 u.1)
        (mfderiv (𝓡 3) (𝓡 3) (incomingNativeBoundaryMap n) p.1 v.1) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hp := incomingPuncturedCapPoint_mem x d p
  have hnorm : (3/4 : ℝ) ≤ ‖(incomingPuncturedCapPoint x d p).val‖ :=
    (incomingProductCap_outer x d (p.1.val,p.2) ht).le
  have hm := incomingGlobalTensor_original_metric x d S hS hn
    (incomingPuncturedCapPoint x d p) hnorm hp.2
    (mfderiv Ip (𝓡 4) (incomingPuncturedCapPoint x d) p u)
    (mfderiv Ip (𝓡 4) (incomingPuncturedCapPoint x d) p v)
  have hF := ((incomingMetricPhysicalTotal_smoothOn x d S hn).contMDiffAt
    ((incomingOriginalMeasureCollarOpen x d).isOpen.mem_nhds hp)).mdifferentiableAt (by simp)
  have hcap := ((incomingPuncturedCapPoint_smooth x d) p).mdifferentiableAt (by simp)
  have hprod := ((incomingPuncturedPhysicalProduct_smooth x d n) p).mdifferentiableAt (by simp)
  have hphysical := ((nativeProductEndPoint_contMDiff S.completion false)
    (incomingPuncturedPhysicalProduct x d n p)).mdifferentiableAt (by simp)
  have hs (w : TangentSpace Ip p) :
      mfderiv (𝓡 4) (𝓡 4) (incomingMetricPhysicalTotal x d S) (incomingPuncturedCapPoint x d p)
        (mfderiv Ip (𝓡 4) (incomingPuncturedCapPoint x d) p w) =
      mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint S.completion false)
        (incomingPuncturedPhysicalProduct x d n p)
        (mfderiv Ip Completion.ambientEndModel (incomingPuncturedPhysicalProduct x d n) p w) := by
    rw [←mfderiv_comp_apply p hF hcap w,incomingPuncturedPhysicalTotal_original,
      mfderiv_comp_apply p hphysical hprod w]
  rw [hs u,hs v] at hm
  have htime : (1:ℝ) < (incomingPuncturedPhysicalProduct x d n p).2.val := by
    change 1 < 2+p.2.val
    linarith [p.2.property.1]
  have hh := originalIncomingProduct_metric x d S hS
    (incomingPuncturedPhysicalProduct x d n p) htime
    (mfderiv Ip Completion.ambientEndModel (incomingPuncturedPhysicalProduct x d n) p u)
    (mfderiv Ip Completion.ambientEndModel (incomingPuncturedPhysicalProduct x d n) p v)
  rw [incomingPuncturedPhysicalProduct_derivative,incomingPuncturedPhysicalProduct_derivative] at hh
  have hpoint := congrFun (incomingPuncturedPhysicalTotal_original x d S) p
  dsimp only [Function.comp_apply] at hpoint
  rw [hpoint] at hm
  rw [incomingPuncturedPhysicalProduct_derivative,incomingPuncturedPhysicalProduct_derivative] at hm
  exact hm.trans hh

#print axioms incomingPuncturedPhysicalTotal_original
#print axioms incomingPuncturedGlobalMetric_product

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41
