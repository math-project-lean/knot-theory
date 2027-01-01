import P015OutgoingFixedParameter

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.Dots.SharedGeometry
open GG41Product GG41ProductMeasure
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (β : ℝ) (hβ : 0<β) (hβb : β ≤ capAttachmentWidth x d)
variable (i : OutgoingChartIndex x d n hn)

/-- The fixed product parameter differentiates the genuine inverse boundary
chart and has literal raw-time derivative one. -/
theorem outgoingFixedParameterProduct_derivative
    (w : outgoingFixedParameterSource x d n hn β i) (v : E4) :
    letI := outgoingBoundaryChartedSpace x d n hn
    mfderiv (𝓡 4) OutgoingNativeProductModel
      (outgoingFixedParameterProduct x d n hn β i) w v =
      (mfderiv (modelWithCornersSelf ℝ BoundaryCoord) (modelWithCornersSelf ℝ BoundaryCoord)
        (outgoingFixedBoundaryChart x d n hn i).symm (originalProductCoordinates w.val).1
          (originalProductCoordinates v).1,
        (originalProductCoordinates v).2) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  let U := outgoingFixedParameterSource x d n hn β i
  let A : E4 →L[ℝ] BoundaryCoord := (ContinuousLinearMap.fst ℝ BoundaryCoord ℝ).comp
    originalProductCoordinates.toContinuousLinearMap
  let C : E4 →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ BoundaryCoord ℝ).comp
    originalProductCoordinates.toContinuousLinearMap
  have hi := ((contMDiff_subtype_val (I := 𝓡 4) (U := U) (n := ∞)) w).mdifferentiableAt (by simp)
  have hA := mfderiv_comp w (A.hasMFDerivAt (x:=w.val)).mdifferentiableAt hi
  rw [(A.hasMFDerivAt (x:=w.val)).mfderiv,GC01.openSubtype_mfderiv_identity] at hA
  have hC := mfderiv_comp w (C.hasMFDerivAt (x:=w.val)).mdifferentiableAt hi
  rw [(C.hasMFDerivAt (x:=w.val)).mfderiv,GC01.openSubtype_mfderiv_identity] at hC
  have he := (outgoingFixedBoundaryChart_native_inverse_smoothAt x d n hn i
    (originalProductCoordinates w.val).1
    (outgoingFixedParameterSource_mem x d n hn β i w).1).mdifferentiableAt (by simp)
  have hb := mfderiv_comp_apply w he
    ((A.hasMFDerivAt (x:=w.val)).mdifferentiableAt.comp w hi) v
  rw [hA] at hb
  have hbs : MDifferentiableAt (𝓡 4) (modelWithCornersSelf ℝ BoundaryCoord)
      (fun z : U => (outgoingFixedBoundaryChart x d n hn i).symm (originalProductCoordinates z.val).1) w :=
    he.comp w ((A.hasMFDerivAt (x:=w.val)).mdifferentiableAt.comp w hi)
  have ht := ((outgoingFixedParameterProduct_smooth x d n hn β i).snd w).mdifferentiableAt (by simp)
  have hti := ((contMDiff_subtype_val (I := modelWithCornersSelf ℝ ℝ)
    (U := outgoingSmallTime β) (n := ∞))
      (outgoingFixedParameterProduct x d n hn β i w).2).mdifferentiableAt (by simp)
  have htime := mfderiv_comp_apply w hti ht v
  rw [GC01.openSubtype_mfderiv_identity] at htime
  change mfderiv (𝓡 4) (modelWithCornersSelf ℝ ℝ) (C ∘ (Subtype.val : U → E4)) w v =
    mfderiv (𝓡 4) (modelWithCornersSelf ℝ ℝ)
      (fun z : U => (outgoingFixedParameterProduct x d n hn β i z).2) w v at htime
  rw [hC] at htime
  have hp := congrArg (fun L : E4 →L[ℝ] Model => L v) (mfderiv_prodMk hbs ht)
  change mfderiv (𝓡 4) OutgoingNativeProductModel (outgoingFixedParameterProduct x d n hn β i) w v =
    (mfderiv (𝓡 4) (modelWithCornersSelf ℝ BoundaryCoord)
      (fun z : U => (outgoingFixedBoundaryChart x d n hn i).symm (originalProductCoordinates z.val).1) w v,
      mfderiv (𝓡 4) (modelWithCornersSelf ℝ ℝ)
        (fun z : U => (outgoingFixedParameterProduct x d n hn β i z).2) w v) at hp
  exact hp.trans (Prod.ext hb htime.symm)

/-- Ambient derivative of the genuine fixed cap partial chart equals the full
accepted native derivative applied to the genuine fixed product derivative. -/
theorem outgoingFixedCapParameter_derivative
    (w : outgoingFixedParameterSource x d n hn β i) (v : E4) :
    letI := capFilledChartedSpace x d n hn
    letI := outgoingBoundaryChartedSpace x d n hn
    ContMDiff OutgoingNativeProductModel (modelWithCornersEuclideanHalfSpace 4) ∞
      (outgoingAcceptedProductCap x d n β hβb) →
    mfderiv (𝓡 4) (modelWithCornersEuclideanHalfSpace 4)
      (outgoingFixedCapParameter x d n hn β hβ hβb i) w.val v =
      mfderiv OutgoingNativeProductModel (modelWithCornersEuclideanHalfSpace 4)
        (outgoingAcceptedProductCap x d n β hβb)
        (outgoingFixedParameterProduct x d n hn β i w)
        (mfderiv (modelWithCornersSelf ℝ BoundaryCoord) (modelWithCornersSelf ℝ BoundaryCoord)
          (outgoingFixedBoundaryChart x d n hn i).symm (originalProductCoordinates w.val).1
            (originalProductCoordinates v).1,
          (originalProductCoordinates v).2) := by
  letI := capFilledChartedSpace x d n hn
  letI := outgoingBoundaryChartedSpace x d n hn
  intro hF
  let U := outgoingFixedParameterSource x d n hn β i
  let e := outgoingFixedCapParameter x d n hn β hβ hβb i
  have heq : (e ∘ (Subtype.val : U → E4)) =
      outgoingAcceptedProductCap x d n β hβb ∘ outgoingFixedParameterProduct x d n hn β i :=
    funext (fun a => outgoingFixedCapParameter_apply x d n hn β hβ hβb i a)
  have he : ContMDiffAt (𝓡 4) (modelWithCornersEuclideanHalfSpace 4) ∞ e w.val :=
    (outgoingFixedCapParameter_smoothOn x d n hn β hβ hβb i hF).contMDiffAt
      (e.open_source.mem_nhds (by rw [outgoingFixedCapParameter_source]; exact w.property))
  have hi := ((contMDiff_subtype_val (I:=𝓡 4) (U:=U) (n:=∞)) w).mdifferentiableAt (by simp)
  have hE := mfderiv_comp_apply w (he.mdifferentiableAt (by simp)) hi v
  rw [GC01.openSubtype_mfderiv_identity] at hE
  have hP := mfderiv_comp_apply w
    ((hF (outgoingFixedParameterProduct x d n hn β i w)).mdifferentiableAt (by simp))
    (((outgoingFixedParameterProduct_smooth x d n hn β i) w).mdifferentiableAt (by simp)) v
  rw [outgoingFixedParameterProduct_derivative] at hP
  change mfderiv (𝓡 4) (modelWithCornersEuclideanHalfSpace 4)
      (e ∘ (Subtype.val : U → E4)) w v =
    mfderiv (𝓡 4) (modelWithCornersEuclideanHalfSpace 4) e w.val v at hE
  rw [heq] at hE
  exact hE.symm.trans hP

#print axioms outgoingFixedParameterProduct_derivative
#print axioms outgoingFixedCapParameter_derivative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
