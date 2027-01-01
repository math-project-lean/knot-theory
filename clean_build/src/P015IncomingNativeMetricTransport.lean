import P015IncomingNativeMetric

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
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open SourceSmoothTensorPullback
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingAttachmentSmooth001 SourceActualIncomingBallNative001
open SourceActualIncomingRootTube001 SourceActualIncomingRootCollar001 SourceActualIncomingRootMetric001
open SourceActualIncomingMetricWindows001 SourceActualIncomingGlobalMetric001

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def incomingRootBoundaryMap (n : ℕ) (hn : 0<n) (s₀ : Circle)
    (q : incomingRootTubeDomain s₀) : UnitS3 :=
  (incomingRootSphereDiffeomorph n hn s₀ q).val

theorem incomingRootBoundaryMap_smooth (n : ℕ) (hn : 0<n) (s₀ : Circle) :
    ContMDiff sourceModel (𝓡 3) ∞ (incomingRootBoundaryMap n hn s₀) :=
  (contMDiff_subtype_val (U := incomingRootSphereImage s₀)).comp
    (incomingRootSphereDiffeomorph n hn s₀).contMDiff_toFun

theorem incomingRootBoundaryMap_derivative (n : ℕ) (hn : 0<n) (s₀ : Circle)
    (q : incomingRootTubeDomain s₀) :
    mfderiv sourceModel (𝓡 3) (incomingRootBoundaryMap n hn s₀) q =
      mfderiv sourceModel (𝓡 3) (incomingRootSphereDiffeomorph n hn s₀) q := by
  change mfderiv sourceModel (𝓡 3)
    ((Subtype.val : incomingRootSphereImage s₀ → UnitS3) ∘ incomingRootSphereDiffeomorph n hn s₀) q = _
  have h := mfderiv_comp q
    ((contMDiff_subtype_val (n:=∞) (U := incomingRootSphereImage s₀) _).mdifferentiableAt (by simp))
    (((incomingRootSphereDiffeomorph n hn s₀).contMDiff_toFun q).mdifferentiableAt (by simp))
  rw [GC01.openSubtype_mfderiv_identity] at h
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg (fun L : TangentSpace sourceModel q →L[ℝ] EuclideanSpace ℝ (Fin 3) => L v) h

/-- Derivative surjectivity of a smooth chart, stated with an abstract diffeomorphism
so the original root chart implementation is kept opaque during elaboration. -/
private theorem incomingRootDiffeomorph_derivative_surjective (s₀ : Circle)
    (F : incomingRootTubeDomain s₀ ≃ₘ⟮sourceModel, (𝓡 3)⟯ incomingRootSphereImage s₀)
    (q : incomingRootTubeDomain s₀) :
    Surjective (mfderiv sourceModel (𝓡 3) F q) := by
  let e := F.toHomeomorph.toOpenPartialHomeomorph
  have he : e.MDifferentiable sourceModel (𝓡 3) :=
    ⟨(F.mdifferentiable (by simp)).mdifferentiableOn,
      (F.symm.mdifferentiable (by simp)).mdifferentiableOn⟩
  exact he.mfderiv_surjective (x := q) (by trivial)

theorem incomingRootBoundaryMap_derivative_surjective (n : ℕ) (hn : 0<n) (s₀ : Circle)
    (q : incomingRootTubeDomain s₀) :
    Surjective (mfderiv sourceModel (𝓡 3) (incomingRootBoundaryMap n hn s₀) q) := by
  rw [incomingRootBoundaryMap_derivative]
  exact incomingRootDiffeomorph_derivative_surjective s₀
    (incomingRootSphereDiffeomorph n hn s₀) q

theorem incomingRootCollarSphereTime_smooth (n : ℕ) (hn : 0<n) (s₀ : Circle) :
    ContMDiff IncomingRootCollarModel SphereTimeModel ∞ (incomingRootCollarSphereTime x d n hn s₀) :=
  (incomingRootBoundaryMap_smooth n hn s₀).prodMap contMDiff_id

theorem incomingRootCollarSphereTime_derivative (n : ℕ) (hn : 0<n) (s₀ : Circle)
    (q : IncomingRootCollarSource x d s₀) (v : TangentSpace IncomingRootCollarModel q) :
    mfderiv IncomingRootCollarModel SphereTimeModel (incomingRootCollarSphereTime x d n hn s₀) q v =
      (mfderiv sourceModel (𝓡 3) (incomingRootBoundaryMap n hn s₀) q.1 v.1,v.2) := by
  change mfderiv IncomingRootCollarModel SphereTimeModel
    (Prod.map (incomingRootBoundaryMap n hn s₀) id) q v = _
  rw [mfderiv_prodMap ((incomingRootBoundaryMap_smooth n hn s₀ q.1).mdifferentiableAt (by simp))
    mdifferentiableAt_id,mfderiv_id]
  rfl

/-- The actual original cap tensor pulled back to the full native upstairs product. -/
def incomingNativeProductTensor {n : ℕ} (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)) (hn : 0<n)
    (p : IncomingNativeProduct x d) :
    TangentSpace SphereTimeModel p →L[ℝ] TangentSpace SphereTimeModel p →L[ℝ] ℝ :=
  smoothTensorPullback SphereTimeModel (𝓡 4) (incomingAttachmentCapPoint x d)
    (incomingGlobalTensor x d S hn) p

theorem incomingNativeProductTensor_root {n : ℕ}
    (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)) (hS : S.GeometryConditions) (hn : 0<n)
    (s₀ : Circle) (q : IncomingRootCollarSource x d s₀)
    (ht : q.2.val < incomingMetricUniformWidth x d)
    (hr : ‖q.1.val.2‖ < KnotHolonomy.Dots.Development.ReferenceConnection.innerRadius unknotRepresentative)
    (u v : TangentSpace IncomingRootCollarModel q) :
    incomingNativeProductTensor x d S hn (incomingRootCollarSphereTime x d n hn s₀ q)
      (mfderiv sourceModel (𝓡 3) (incomingRootBoundaryMap n hn s₀) q.1 u.1,u.2)
      (mfderiv sourceModel (𝓡 3) (incomingRootBoundaryMap n hn s₀) q.1 v.1,v.2) =
        incomingRootBoundaryTensor s₀ q.1 u.1 v.1 + u.2*v.2 := by
  have h := incomingGlobalTensor_root_smallTime_product x d S hS hn s₀ q ht hr u v
  have hd (w : TangentSpace IncomingRootCollarModel q) :
      mfderiv IncomingRootCollarModel (𝓡 4) (incomingRootCollarPoint x d n hn s₀) q w =
        mfderiv SphereTimeModel (𝓡 4) (incomingAttachmentCapPoint x d)
          (incomingRootCollarSphereTime x d n hn s₀ q)
          (mfderiv sourceModel (𝓡 3) (incomingRootBoundaryMap n hn s₀) q.1 w.1,w.2) := by
    have hd := mfderiv_comp_apply q
      (((incomingAttachmentCapPoint_smooth x d) _).mdifferentiableAt (by simp))
      (((incomingRootCollarSphereTime_smooth x d n hn s₀) q).mdifferentiableAt (by simp)) w
    rw [incomingRootCollarSphereTime_derivative] at hd
    exact hd
  rw [hd u,hd v] at h
  exact h

/-- Exact raw-time independence in an original full-axis root chart. -/
theorem incomingNativeProductTensor_root_time_transport {n : ℕ}
    (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)) (hS : S.GeometryConditions) (hn : 0<n)
    (s₀ : Circle) (q : incomingRootTubeDomain s₀)
    (t t' : capAttachmentTimeOpen x d)
    (ht : t.val < incomingMetricUniformWidth x d)
    (ht' : t'.val < incomingMetricUniformWidth x d)
    (hr : ‖q.val.2‖ < KnotHolonomy.Dots.Development.ReferenceConnection.innerRadius unknotRepresentative)
    (u v : EuclideanSpace ℝ (Fin 3)) (a b : ℝ) :
    incomingNativeProductTensor x d S hn (incomingRootBoundaryMap n hn s₀ q,t) (u,a) (v,b) =
      incomingNativeProductTensor x d S hn (incomingRootBoundaryMap n hn s₀ q,t') (u,0) (v,0) + a*b := by
  obtain ⟨u',hu⟩ := incomingRootBoundaryMap_derivative_surjective n hn s₀ q u
  obtain ⟨v',hv⟩ := incomingRootBoundaryMap_derivative_surjective n hn s₀ q v
  have h := incomingNativeProductTensor_root x d S hS hn s₀ (q,t) ht hr (u',a) (v',b)
  have h' := incomingNativeProductTensor_root x d S hS hn s₀ (q,t') ht' hr (u',0) (v',0)
  change incomingNativeProductTensor x d S hn (incomingRootBoundaryMap n hn s₀ q,t)
    (mfderiv sourceModel (𝓡 3) (incomingRootBoundaryMap n hn s₀) q u',a)
    (mfderiv sourceModel (𝓡 3) (incomingRootBoundaryMap n hn s₀) q v',b) = _ at h
  change incomingNativeProductTensor x d S hn (incomingRootBoundaryMap n hn s₀ q,t')
    (mfderiv sourceModel (𝓡 3) (incomingRootBoundaryMap n hn s₀) q u',0)
    (mfderiv sourceModel (𝓡 3) (incomingRootBoundaryMap n hn s₀) q v',0) = _ at h'
  rw [hu,hv] at h h'
  rw [h,h']
  ring

#print axioms incomingNativeProductTensor_root
#print axioms incomingNativeProductTensor_root_time_transport

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41
