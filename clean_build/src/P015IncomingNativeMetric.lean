import P015IncomingCollarSaturation

import P015IncomingNativeCompatibility

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold Metric
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceActualCapSphereRegularity SourceSmoothTensorPullback SourceActualCapNativeFullMetric
open SourceActualCapCoveredCollar
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingAttachmentSmooth001 SourceActualIncomingBallNative001
open SourceActualIncomingRootTube001 SourceActualIncomingRootCollar001 SourceActualIncomingRootMetric001
open SourceActualIncomingMetricWindows001 SourceActualIncomingGlobalMetric001
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open GG01

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

/-- The original full native collar tensor restricted to the boundary slot.
This definition uses the original root domain and the original full tensor. -/
def incomingRootBoundaryTensor (s₀ : Circle) (q : incomingRootTubeDomain s₀) :
    TangentSpace sourceModel q →L[ℝ] TangentSpace sourceModel q →L[ℝ] ℝ :=
  let D := mfderiv sourceModel sourceModel
    (Subtype.val : incomingRootTubeDomain s₀ → Source) q
  let J := D.prod (0 : TangentSpace sourceModel q →L[ℝ] ℝ)
  (ContinuousLinearMap.precomp ℝ J).comp
    ((nativeFullCollarTensor unknotRepresentative (q.val,0)).comp J)

theorem incomingRootSourceTensor_product (s₀ : Circle)
    (q : IncomingRootCollarSource x d s₀)
    (u v : TangentSpace IncomingRootCollarModel q) :
    incomingRootSourceTensor x d s₀ q u v =
      incomingRootBoundaryTensor s₀ q.1 u.1 v.1 + u.2 * v.2 := by
  change nativeFullCollarTensor unknotRepresentative (incomingRootFullInclusion x d s₀ q)
    (mfderiv IncomingRootCollarModel CoveredCollarModel (incomingRootFullInclusion x d s₀) q u)
    (mfderiv IncomingRootCollarModel CoveredCollarModel (incomingRootFullInclusion x d s₀) q v) = _
  rw [incomingRootFullInclusion_derivative,incomingRootFullInclusion_derivative]
  rw [actualOpenTime_mfderiv_val,actualOpenTime_mfderiv_val]
  rw [nativeFullCollarTensor_apply]
  change u.2*v.2 + _ + _ =
    nativeFullCollarTensor unknotRepresentative (q.1.val,0)
      ((mfderiv sourceModel sourceModel (Subtype.val : incomingRootTubeDomain s₀ → Source) q.1) u.1,0)
      ((mfderiv sourceModel sourceModel (Subtype.val : incomingRootTubeDomain s₀ → Source) q.1) v.1,0) + u.2*v.2
  rw [nativeFullCollarTensor_apply]
  dsimp [incomingRootFullInclusion]
  ring

/-- The actual native root cap parametrization is exactly our graph lift, with the same time. -/
theorem incomingRootCollarPoint_graph (n : ℕ) (hn : 0<n) (s₀ : Circle)
    (q : IncomingRootCollarSource x d s₀) :
    incomingRootCollarPoint x d n hn s₀ q =
      incoming773LiftPoint x d n
        (incomingProductToSeam x d n (incomingRootCollarSphereTime x d n hn s₀ q)) := by
  rw [incomingProductToSeam_lift]
  rfl

theorem incomingRootCollarSphereTime_clock (n : ℕ) (hn : 0<n) (s₀ : Circle)
    (q : IncomingRootCollarSource x d s₀) :
    (incomingRootCollarSphereTime x d n hn s₀ q).2 = q.2 := rfl

/-- Two actual tangent slots of the original native global cap metric, including axis points. -/
theorem incomingGlobalTensor_root_product {n : ℕ}
    (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)) (hS : S.GeometryConditions) (hn : 0<n)
    (s₀ : Circle) (q : IncomingRootCollarSource x d s₀)
    (ho : incomingRootCollarPoint x d n hn s₀ q ∈ incomingMetricOuterCollar)
    (hi : incomingRootCollarPoint x d n hn s₀ q ∈ incomingRootMetricFullOpen x d n hn s₀)
    (u v : TangentSpace IncomingRootCollarModel q) :
    incomingGlobalTensor x d S hn (incomingRootCollarPoint x d n hn s₀ q)
      (mfderiv IncomingRootCollarModel (𝓡 4) (incomingRootCollarPoint x d n hn s₀) q u)
      (mfderiv IncomingRootCollarModel (𝓡 4) (incomingRootCollarPoint x d n hn s₀) q v) =
        incomingRootBoundaryTensor s₀ q.1 u.1 v.1 + u.2*v.2 := by
  let F := incomingRootCollarDiffeomorph x d n hn s₀
  have hd (w : TangentSpace IncomingRootCollarModel q) :
      mfderiv IncomingRootCollarModel (𝓡 4) (incomingRootCollarPoint x d n hn s₀) q w =
        mfderiv (𝓡 4) (𝓡 4)
          (Subtype.val : incomingRootCollarImage x d n hn s₀ → incomingCapBall) (F q)
          (mfderiv IncomingRootCollarModel (𝓡 4) F q w) := by
    exact mfderiv_comp_apply q
      ((contMDiff_subtype_val (n:=∞) (U := incomingRootCollarImage x d n hn s₀) _).mdifferentiableAt (by simp))
      ((F.contMDiff_toFun q).mdifferentiableAt (by simp)) w
  rw [hd u,hd v]
  change incomingGlobalTensor x d S hn (F q).val
    (mfderiv (𝓡 4) (𝓡 4)
      (Subtype.val : incomingRootCollarImage x d n hn s₀ → incomingCapBall) (F q)
      (mfderiv IncomingRootCollarModel (𝓡 4) F q u))
    (mfderiv (𝓡 4) (𝓡 4)
      (Subtype.val : incomingRootCollarImage x d n hn s₀ → incomingCapBall) (F q)
      (mfderiv IncomingRootCollarModel (𝓡 4) F q v)) = _
  rw [incomingGlobalTensor_root_readback x d S hS hn s₀ (F q) ho hi]
  have h := congrArg
    (fun g => g q u v) (incomingRootBallTensor_pullback x d s₀ n hn)
  change incomingRootBallTensor x d s₀ n hn (F q)
    (mfderiv IncomingRootCollarModel (𝓡 4) F q u)
    (mfderiv IncomingRootCollarModel (𝓡 4) F q v) = incomingRootSourceTensor x d s₀ q u v at h
  exact h.trans (incomingRootSourceTensor_product x d s₀ q u v)

theorem incomingProductCap_outer (p : IncomingNativeProduct x d)
    (hp : p.2.val < incomingMetricUniformWidth x d) :
    incomingAttachmentCapPoint x d p ∈ incomingMetricOuterCollar := by
  change (3/4 : ℝ) < ‖(incomingAttachmentCapPoint x d p).val‖
  rw [incomingProductCap_norm]
  change (3/4 : ℝ) < 1-p.2.val/(2*capAttachmentWidth x d)
  have hb := capAttachmentWidth_pos x d
  have hc : 0 < 2*capAttachmentWidth x d := by positivity
  have hh : p.2.val / (2*capAttachmentWidth x d) < (1/8 : ℝ) := by
    apply (div_lt_iff₀ hc).mpr
    change p.2.val < capAttachmentWidth x d / 4 at hp
    nlinarith
  linarith

theorem incomingRootCollarPoint_inner (n : ℕ) (hn : 0<n) (s₀ : Circle)
    (q : IncomingRootCollarSource x d s₀)
    (hq : ‖q.1.val.2‖ < KnotHolonomy.Dots.Development.ReferenceConnection.innerRadius unknotRepresentative) :
    incomingRootCollarPoint x d n hn s₀ q ∈ incomingRootMetricFullOpen x d n hn s₀ := by
  refine ⟨incomingRootCollarDiffeomorph x d n hn s₀ q,?_,rfl⟩
  change ‖((incomingRootCollarDiffeomorph x d n hn s₀).symm
    (incomingRootCollarDiffeomorph x d n hn s₀ q)).1.val.2‖ < _
  rw [Diffeomorph.symm_apply_apply]
  exact hq

/-- The original accepted small-time and root-radius bounds discharge the actual windows. -/
theorem incomingGlobalTensor_root_smallTime_product {n : ℕ}
    (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)) (hS : S.GeometryConditions) (hn : 0<n)
    (s₀ : Circle) (q : IncomingRootCollarSource x d s₀)
    (ht : q.2.val < incomingMetricUniformWidth x d)
    (hr : ‖q.1.val.2‖ < KnotHolonomy.Dots.Development.ReferenceConnection.innerRadius unknotRepresentative)
    (u v : TangentSpace IncomingRootCollarModel q) :
    incomingGlobalTensor x d S hn (incomingRootCollarPoint x d n hn s₀ q)
      (mfderiv IncomingRootCollarModel (𝓡 4) (incomingRootCollarPoint x d n hn s₀) q u)
      (mfderiv IncomingRootCollarModel (𝓡 4) (incomingRootCollarPoint x d n hn s₀) q v) =
        incomingRootBoundaryTensor s₀ q.1 u.1 v.1 + u.2*v.2 :=
  incomingGlobalTensor_root_product x d S hS hn s₀ q
    (incomingProductCap_outer x d (incomingRootCollarSphereTime x d n hn s₀ q) ht)
    (incomingRootCollarPoint_inner x d n hn s₀ q hr) u v

#print axioms incomingRootSourceTensor_product
#print axioms incomingRootCollarPoint_graph
#print axioms incomingGlobalTensor_root_product
#print axioms incomingGlobalTensor_root_smallTime_product

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41
