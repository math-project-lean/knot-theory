import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01ActualTwoSidedOrdinaryDiffeomorph
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01OutgoingFullOrdinaryOrientation
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01IncomingAmbientFullOrientation
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01IncomingOrdinaryRadialOrientation
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
local instance : Fact (Module.finrank ℝ V4 = 3+1) := ⟨by simp [KnotHolonomy.Dots.SharedGeometry.E4]⟩
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem actualAttachmentShift_mfderiv (t : capAttachmentTimeOpen x d) (v : ℝ) :
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (capAttachmentShift x d) t v = v := by
  let f := capAttachmentShift x d
  let A : Completion.PositiveTime → ℝ := Subtype.val
  let B : capAttachmentTimeOpen x d → ℝ := Subtype.val
  let j : ℝ → ℝ := fun u => u + 2
  have hA : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ A := contMDiff_subtype_val
  have hB : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ B := contMDiff_subtype_val
  have hj : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ j := contMDiff_id.add contMDiff_const
  have h₁ : mvfderiv 𝓘(ℝ,ℝ) (A ∘ f) t v = mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) f t v := by
    rw [mvfderiv_comp t ((hA (f t)).mdifferentiableAt (by simp))
      (((actualAttachmentShift_smooth x d) t).mdifferentiableAt (by simp))]
    change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (Subtype.val : Completion.PositiveTime → ℝ) (f t)
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) f t v) = _
    exact actualOpenTime_mfderiv_val Completion.positiveTimeOpen _ _
  have h₂ : mvfderiv 𝓘(ℝ,ℝ) (j ∘ B) t v = v := by
    rw [mvfderiv_comp t ((hj (B t)).mdifferentiableAt (by simp))
      ((hB t).mdifferentiableAt (by simp)),mvfderiv_eq_fderiv]
    change fderiv ℝ j t.val (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (Subtype.val : capAttachmentTimeOpen x d → ℝ) t v) = v
    rw [actualOpenTime_mfderiv_val,show fderiv ℝ j t.val = ContinuousLinearMap.id ℝ ℝ from
      ((hasFDerivAt_id t.val).add_const (2 : ℝ)).fderiv]
    rfl
  have hₑ : A ∘ f = j ∘ B := by
    funext u
    change 2 + u.val = u.val + 2
    ring
  exact h₁.symm.trans ((congrArg (fun g : capAttachmentTimeOpen x d → ℝ => mvfderiv 𝓘(ℝ,ℝ) g t v) hₑ).trans h₂)

theorem actualShiftedAttachmentParameter_mfderiv (p : UnitS3 × capAttachmentTimeOpen x d) (v : V3 × ℝ) :
    mfderiv ambientEndModel ambientEndModel (actualShiftedAttachmentParameter x d) p v = v := by
  change mfderiv ambientEndModel ambientEndModel (Prod.map id (capAttachmentShift x d)) p v = v
  rw [mfderiv_prodMap mdifferentiableAt_id
    (((actualAttachmentShift_smooth x d) p.2).mdifferentiableAt (by simp)),mfderiv_id]
  change (v.1,mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (capAttachmentShift x d) p.2 v.2) = v
  rw [actualAttachmentShift_mfderiv]
  rfl

def actualUnshiftedAttachmentParameter (p : UnitS3 × capAttachmentTimeOpen x d) : S3 × ℝ :=
  (p.1,p.2.val)

theorem actualUnshiftedAttachmentParameter_mfderiv (p : UnitS3 × capAttachmentTimeOpen x d) (v : V3 × ℝ) :
    mfderiv ambientEndModel EndModel (actualUnshiftedAttachmentParameter x d) p v = v := by
  change mfderiv ambientEndModel EndModel (Prod.map id (Subtype.val : capAttachmentTimeOpen x d → ℝ)) p v = v
  rw [mfderiv_prodMap mdifferentiableAt_id
    (((contMDiff_subtype_val (U := capAttachmentTimeOpen x d) (n := ∞)) p.2).mdifferentiableAt (by simp)),mfderiv_id]
  change (v.1,mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (Subtype.val : capAttachmentTimeOpen x d → ℝ) p.2 v.2) = v
  rw [actualOpenTime_mfderiv_val]
  rfl

theorem originalAttachmentOutgoingCapFrame_negative
    (p : UnitS3 × capAttachmentTimeOpen x d) (v : Fin 3 → V3)
    (hv : 0 < physicalFourVolume (Fin.cons (p.1 : V4) (fun i => sphereAmbientTangent p.1 (v i)))) :
    physicalFourVolume (fun i => mvfderiv ambientEndModel (fun q => (capAttachmentCapPoint x d q).val)
      p (originalSphereTimeFrame v i)) < 0 := by
  let j := actualUnshiftedAttachmentParameter x d
  have hj : ContMDiff ambientEndModel EndModel ∞ j :=
    contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)
  have he : (fun q => (capAttachmentCapPoint x d q).val) = capSphereTimeMap x d ∘ j := rfl
  have h (w : V3 × ℝ) : mvfderiv ambientEndModel (fun q => (capAttachmentCapPoint x d q).val) p w =
      mvfderiv EndModel (capSphereTimeMap x d) (j p) w := by
    rw [he, mvfderiv_comp p (((capSphereTimeMap_contMDiff x d) (j p)).mdifferentiableAt (by simp))
      ((hj p).mdifferentiableAt (by simp))]
    change mvfderiv EndModel (capSphereTimeMap x d) (j p)
      (mfderiv ambientEndModel EndModel j p w) = _
    rw [actualUnshiftedAttachmentParameter_mfderiv]
  simp only [h]
  exact actualOutgoingOrdinary_timeFirst_frame_negative x d p.1 p.2.val v hv

theorem originalAttachmentIncomingCapFrame_negative
    (p : UnitS3 × capAttachmentTimeOpen x d) (v : Fin 3 → V3)
    (hv : 0 < physicalFourVolume (Fin.cons (p.1 : V4) (fun i => sphereAmbientTangent p.1 (v i)))) :
    physicalFourVolume (fun i => mvfderiv ambientEndModel (fun q => (incomingAttachmentCapPoint x d q).val)
      p (originalSphereTimeFrame v i)) < 0 :=
  actualIncomingOrdinary_radial_frame_negative (capAttachmentWidth x d) (capAttachmentWidth_pos x d) p v hv

variable (G : Completion.Geometry d.disk)

theorem originalAttachmentAmbientFrame_mfderiv (side : Bool)
    (p : UnitS3 × capAttachmentTimeOpen x d) (v : V3 × ℝ) :
    letI := G.ambientCharts; letI := G.ambientManifold
    mfderiv ambientEndModel (𝓡 4) (fun q => (actualOriginalSidePoint x d G side q).val) p v =
      mfderiv ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := d.disk) side)
        (actualShiftedAttachmentParameter x d p) v := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let f := ASDGeometry.openEndMap (d := d.disk) side
  let j := actualShiftedAttachmentParameter x d
  have he : (fun q => (actualOriginalSidePoint x d G side q).val) = f ∘ j :=
    funext (fun q => actualOriginalSidePoint_value x d G side q)
  have hf : ContMDiff ambientEndModel (𝓡 4) ∞ f :=
    contMDiff_subtype_val.comp (actualEndDiffeomorph G side).contMDiff
  rw [he,mfderiv_comp p ((hf (j p)).mdifferentiableAt (by simp))
    (((actualShiftedAttachmentParameter_smooth x d) p).mdifferentiableAt (by simp))]
  change mfderiv ambientEndModel (𝓡 4) f (j p) (mfderiv ambientEndModel ambientEndModel j p v) = _
  rw [actualShiftedAttachmentParameter_mfderiv]

/-- The sign table in the literal attachment parametrizations, with unchanged
ambient orientation and the ordinary physical ball volume on each side.
Both statements include the fixed divisor. -/
theorem originalAttachmentAmbientFrame_sign (side : Bool)
    (p : UnitS3 × capAttachmentTimeOpen x d) (v : Fin 3 → V3)
    (hv : 0 < physicalFourVolume (Fin.cons (p.1 : V4) (fun i => sphereAmbientTangent p.1 (v i)))) :
    letI := G.ambientCharts; letI := G.ambientManifold
    0 < (if side then (1 : ℝ) else -1) *
      G.ambientOrientation.topForm (actualOriginalSidePoint x d G side p).val
        (fun i => mfderiv ambientEndModel (𝓡 4) (fun q => (actualOriginalSidePoint x d G side q).val)
          p (originalSphereTimeFrame v i)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  simp only [originalAttachmentAmbientFrame_mfderiv]
  rw [actualOriginalSidePoint_value]
  cases side
  · simp only [Bool.false_eq_true,if_false,neg_one_mul,neg_pos]
    exact originalIncomingAmbient_frame_negative d.disk G p.1 v hv (capAttachmentShift x d p.2)
  · simp only [if_true,one_mul]
    exact originalOutgoingAmbient_frame_positive d.disk G p.1 v hv (capAttachmentShift x d p.2)

#print axioms originalAttachmentOutgoingCapFrame_negative
#print axioms originalAttachmentIncomingCapFrame_negative
#print axioms originalAttachmentAmbientFrame_sign
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
