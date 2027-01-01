import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01OrientationFrameAlgebra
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

open KnotHolonomy.ContractRevision20261029.ActualCollarFrameVolume
variable (G : Completion.Geometry d.disk)

def physicalCalibratedVolume (side : Bool) : V4 [⋀^Fin 4]→L[ℝ] ℝ :=
  (if side then (-1 : ℝ) else 1) • physicalFourVolume

def physicalAttachmentPoint (side : Bool) (p : UnitS3 × capAttachmentTimeOpen x d) : V4 :=
  if side then (capAttachmentCapPoint x d p).val else (incomingAttachmentCapPoint x d p).val

/-- The literal calibrated cap and original completion forms are positively
proportional on their common ordinary parameter, on all frames everywhere. -/
theorem actualAttachment_allFrame_orientation (side : Bool)
    (p : UnitS3 × capAttachmentTimeOpen x d) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∃ c : ℝ, 0 < c ∧ ∀ w : Fin 4 → V3 × ℝ,
    physicalCalibratedVolume side (fun i => mvfderiv ambientEndModel
        (physicalAttachmentPoint x d side) p (w i)) =
      c * G.ambientOrientation.topForm (actualOriginalSidePoint x d G side p).val
        (fun i => mfderiv ambientEndModel (𝓡 4)
          (fun q => (actualOriginalSidePoint x d G side q).val) p (w i)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  obtain ⟨v,hv⟩ := physicalSphere_exists_positiveFrame p.1
  let A := (physicalCalibratedVolume side).compContinuousLinearMap
    (mvfderiv ambientEndModel (physicalAttachmentPoint x d side) p)
  let B := (G.ambientOrientation.topForm (actualOriginalSidePoint x d G side p).val).compContinuousLinearMap
    (mfderiv ambientEndModel (𝓡 4) (fun q => (actualOriginalSidePoint x d G side q).val) p)
  have h : 0 < A (originalSphereTimeFrame v) * B (originalSphereTimeFrame v) := by
    have hb := originalAttachmentAmbientFrame_sign x d G side p v hv
    cases side
    · have ha := originalAttachmentIncomingCapFrame_negative x d p v hv
      change 0 < ((physicalCalibratedVolume false)
        (fun i => mvfderiv ambientEndModel (physicalAttachmentPoint x d false) p (originalSphereTimeFrame v i))) * _
      apply mul_pos_of_neg_of_neg
      · rw [show physicalAttachmentPoint x d false = (fun q => (incomingAttachmentCapPoint x d q).val) from rfl]
        simpa only [physicalCalibratedVolume, Bool.false_eq_true, ite_false, one_smul] using ha
      · change B (originalSphereTimeFrame v) < 0
        change G.ambientOrientation.topForm _ _ < 0
        simp only [Bool.false_eq_true, if_false, neg_one_mul] at hb
        exact neg_pos.mp hb
    · have ha := originalAttachmentOutgoingCapFrame_negative x d p v hv
      change 0 < ((physicalCalibratedVolume true)
        (fun i => mvfderiv ambientEndModel (physicalAttachmentPoint x d true) p (originalSphereTimeFrame v i))) * _
      apply mul_pos
      · rw [show physicalAttachmentPoint x d true = (fun q => (capAttachmentCapPoint x d q).val) from rfl]
        simpa only [physicalCalibratedVolume, if_true,
          ContinuousAlternatingMap.smul_apply, smul_eq_mul, neg_one_mul, neg_pos] using ha
      · change 0 < G.ambientOrientation.topForm (actualOriginalSidePoint x d G true p).val
          (fun i => mfderiv ambientEndModel (𝓡 4) (fun q => (actualOriginalSidePoint x d G true q).val) p (originalSphereTimeFrame v i))
        simpa only [if_true, one_mul] using hb
  have hdim : Module.finrank ℝ (V3 × ℝ) = 4 := by simp [Module.finrank_prod]
  exact topForms_ratio_of_same_basis_sign hdim A B _ (originalSphereTimeFrame_independent d.disk p.1 v hv) h

#print axioms actualAttachment_allFrame_orientation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
