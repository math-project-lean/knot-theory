import P015IncomingGlobalProductMetric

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
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open SourceSmoothTensorPullback
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingAttachmentSmooth001 SourceActualIncomingGlobalMetric001

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem incomingAttachmentCapPoint_derivative_eq_collar (p : IncomingNativeProduct x d) :
    (mfderiv SphereTimeModel (𝓡 4) (incomingAttachmentCapPoint x d) p :
      (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] E4) =
    mfderiv SphereTimeModel (𝓡 4)
      (incomingCollarHomeomorph (capAttachmentWidth x d) (capAttachmentWidth_pos x d)) p := by
  have h1 := mfderiv_comp p
    ((contMDiff_subtype_val (n:=∞) (U:=incomingAnnulus) _).mdifferentiableAt (by simp))
    (((incomingOriginalCollar_forward_smooth x d) p).mdifferentiableAt (by simp))
  have h2 := mfderiv_comp p
    ((contMDiff_subtype_val (n:=∞) (U:=incomingCapBall) _).mdifferentiableAt (by simp))
    (((incomingAttachmentCapPoint_smooth x d) p).mdifferentiableAt (by simp))
  rw [GC01.openSubtype_mfderiv_identity] at h1 h2
  apply ContinuousLinearMap.ext
  intro v
  exact (congrArg (fun L : (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] E4 => L v) h2).symm.trans
    (congrArg (fun L : (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] E4 => L v) h1)

private theorem incomingAnnulusHomeomorph_tangent_leftInverse
    (F : IncomingNativeProduct x d ≃ₜ incomingAnnulus)
    (hF : ContMDiff SphereTimeModel (𝓡 4) ∞ F)
    (hFi : ContMDiff (𝓡 4) SphereTimeModel ∞ F.symm)
    (p : IncomingNativeProduct x d) (v : EuclideanSpace ℝ (Fin 3) × ℝ) :
    mfderiv (𝓡 4) SphereTimeModel F.symm (F p)
      (mfderiv SphereTimeModel (𝓡 4) F p v) = v := by
  let e := F.toOpenPartialHomeomorph
  have he : e.MDifferentiable SphereTimeModel (𝓡 4) :=
    ⟨(hF.mdifferentiable (by simp)).mdifferentiableOn,
      (hFi.mdifferentiable (by simp)).mdifferentiableOn⟩
  have h := he.symm_comp_deriv (x := p) (by trivial)
  exact congrArg (fun L : (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ]
    (EuclideanSpace ℝ (Fin 3) × ℝ) => L v) h

theorem incomingAttachmentCapPoint_tangent_leftInverse (p : IncomingNativeProduct x d)
    (v : EuclideanSpace ℝ (Fin 3) × ℝ) :
    mfderiv (𝓡 4) SphereTimeModel
      (incomingCollarHomeomorph (capAttachmentWidth x d) (capAttachmentWidth_pos x d)).symm
      (incomingCollarHomeomorph (capAttachmentWidth x d) (capAttachmentWidth_pos x d) p)
      (mfderiv SphereTimeModel (𝓡 4) (incomingAttachmentCapPoint x d) p v) = v := by
  have h := incomingAnnulusHomeomorph_tangent_leftInverse x d
    (incomingCollarHomeomorph (capAttachmentWidth x d) (capAttachmentWidth_pos x d))
    (incomingOriginalCollar_forward_smooth x d) (incomingOriginalCollar_inverse_smooth x d) p v
  have he := congrArg (fun L : (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] E4 => L v)
    (incomingAttachmentCapPoint_derivative_eq_collar x d p)
  exact (congrArg (mfderiv (𝓡 4) SphereTimeModel
    (incomingCollarHomeomorph (capAttachmentWidth x d) (capAttachmentWidth_pos x d)).symm
    (incomingCollarHomeomorph (capAttachmentWidth x d) (capAttachmentWidth_pos x d) p)) he).trans h

theorem incomingAttachmentCapPoint_derivative_injective (p : IncomingNativeProduct x d) :
    Injective (mfderiv SphereTimeModel (𝓡 4) (incomingAttachmentCapPoint x d) p) := by
  intro u v h
  have hh := congrArg
    (mfderiv (𝓡 4) SphereTimeModel
      (incomingCollarHomeomorph (capAttachmentWidth x d) (capAttachmentWidth_pos x d)).symm
      (incomingCollarHomeomorph (capAttachmentWidth x d) (capAttachmentWidth_pos x d) p)) h
  rw [incomingAttachmentCapPoint_tangent_leftInverse,incomingAttachmentCapPoint_tangent_leftInverse] at hh
  exact hh

def incomingBoundarySlice (y : UnitS3) : incomingCapBall :=
  incomingAttachmentCapPoint x d (y,incomingBoundaryReferenceTime x d)

theorem incomingBoundarySlice_smooth : ContMDiff (𝓡 3) (𝓡 4) ∞ (incomingBoundarySlice x d) :=
  (incomingAttachmentCapPoint_smooth x d).comp (contMDiff_id.prodMk contMDiff_const)

theorem incomingBoundarySlice_derivative (y : UnitS3) (v : TangentSpace (𝓡 3) y) :
    mfderiv (𝓡 3) (𝓡 4) (incomingBoundarySlice x d) y v =
      mfderiv SphereTimeModel (𝓡 4) (incomingAttachmentCapPoint x d)
        (y,incomingBoundaryReferenceTime x d) (v,0) := by
  have hs : ContMDiff (𝓡 3) SphereTimeModel ∞
      (fun y : UnitS3 => (y,incomingBoundaryReferenceTime x d)) := contMDiff_id.prodMk contMDiff_const
  have h := mfderiv_comp_apply y
    (((incomingAttachmentCapPoint_smooth x d) _).mdifferentiableAt (by simp))
    ((hs y).mdifferentiableAt (by simp)) v
  have hid : MDifferentiableAt (𝓡 3) (𝓡 3) (id : UnitS3 → UnitS3) y := mdifferentiableAt_id
  have hconst : MDifferentiableAt (𝓡 3) 𝓘(ℝ,ℝ)
      (fun _ : UnitS3 => incomingBoundaryReferenceTime x d) y := mdifferentiableAt_const
  have hd := mfderiv_prodMk hid hconst
  rw [mfderiv_id,mfderiv_const] at hd
  have hdv := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ]
      (EuclideanSpace ℝ (Fin 3) × ℝ) => L v) hd
  change mfderiv (𝓡 3) SphereTimeModel (fun y : UnitS3 => (y,incomingBoundaryReferenceTime x d)) y v = (v,0) at hdv
  rw [hdv] at h
  exact h

theorem incomingBoundarySlice_derivative_injective (y : UnitS3) :
    Injective (mfderiv (𝓡 3) (𝓡 4) (incomingBoundarySlice x d) y) := by
  intro u v h
  rw [incomingBoundarySlice_derivative,incomingBoundarySlice_derivative] at h
  exact congrArg Prod.fst (incomingAttachmentCapPoint_derivative_injective x d _ h)

variable {n : ℕ} (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)) (hn : 0<n)

theorem incomingNativeBoundaryTensor_eq_pullback :
    incomingNativeBoundaryTensor x d S hn =
      smoothTensorPullback (𝓡 3) (𝓡 4) (incomingBoundarySlice x d) (incomingGlobalTensor x d S hn) := by
  funext y
  ext v w
  change incomingGlobalTensor x d S hn (incomingAttachmentCapPoint x d (y,incomingBoundaryReferenceTime x d))
    (mfderiv SphereTimeModel (𝓡 4) (incomingAttachmentCapPoint x d) (y,incomingBoundaryReferenceTime x d) (v,0))
    (mfderiv SphereTimeModel (𝓡 4) (incomingAttachmentCapPoint x d) (y,incomingBoundaryReferenceTime x d) (w,0)) =
      incomingGlobalTensor x d S hn (incomingBoundarySlice x d y)
        (mfderiv (𝓡 3) (𝓡 4) (incomingBoundarySlice x d) y v)
        (mfderiv (𝓡 3) (𝓡 4) (incomingBoundarySlice x d) y w)
  rw [incomingBoundarySlice_derivative,incomingBoundarySlice_derivative]
  rfl

theorem incomingNativeBoundaryTensor_symmetric (y : UnitS3) (u v : TangentSpace (𝓡 3) y) :
    incomingNativeBoundaryTensor x d S hn y u v = incomingNativeBoundaryTensor x d S hn y v u := by
  rw [incomingNativeBoundaryTensor_eq_pullback]
  exact incomingGlobalTensor_symmetric x d S hn _ _ _

theorem incomingNativeBoundaryTensor_positive (y : UnitS3) (u : TangentSpace (𝓡 3) y) (hu : u≠0) :
    0 < incomingNativeBoundaryTensor x d S hn y u u := by
  rw [incomingNativeBoundaryTensor_eq_pullback]
  apply incomingGlobalTensor_positive x d S hn
  intro h
  apply hu
  exact (incomingBoundarySlice_derivative_injective x d y)
    (h.trans (map_zero _).symm)

theorem incomingNativeBoundaryTensor_quadratic_smooth (hS : S.GeometryConditions) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 3) UnitS3 => incomingNativeBoundaryTensor x d S hn z.proj z.snd z.snd) := by
  rw [incomingNativeBoundaryTensor_eq_pullback]
  exact smoothTensorPullback_quadratic_smooth (𝓡 3) (𝓡 4) (incomingBoundarySlice x d)
    (incomingBoundarySlice_smooth x d) (incomingGlobalTensor x d S hn)
    (incomingGlobalTensor_quadratic_smooth x d S hS hn)

#print axioms incomingNativeBoundaryTensor_positive
#print axioms incomingNativeBoundaryTensor_quadratic_smooth

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41
