import GP031044ActualOrientedOverlap
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentOutwardFirstAmbientSigns
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualCapSphereCoordinates SourceActualCollarIdentification SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
open KnotHolonomy.ContractRevision20261029.ActualCollarFrameVolume
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)

def ct01_retained_outward_first (v : Fin 3 → V3) : Fin 4 → V3 × ℝ :=
  Fin.cons (0,1) (fun i => (v i,0))

def ct01_cap_outward_first (v : Fin 3 → V3) : Fin 4 → V3 × ℝ :=
  Fin.cons (0,-1) (fun i => (v i,0))

private theorem ct01_changed_outward_frame (v : Fin 3 → V3) :
    ct01_cap_outward_first v =
      Function.update (originalSphereTimeFrame v) 0 (-(originalSphereTimeFrame v 0)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [ct01_cap_outward_first,originalSphereTimeFrame]

/-- For the actual compact clock slice, the retained outward normal is
positive clock and the matching cap outward normal is negative clock.
With the very same raw sphere positive frame, the retained side sign is
incoming − / outgoing + and the actual cap sign is its opposite. -/
theorem ct01_actual_ambient_outward_first_signs (side : Bool)
    (p : UnitS3 × capAttachmentTimeOpen x d) (v : Fin 3 → V3)
    (hv : 0 < physicalFourVolume (Fin.cons (p.1 : V4)
      (fun i => sphereAmbientTangent p.1 (v i)))) :
    letI := G.ambientCharts; letI := G.ambientManifold
    let top := G.ambientOrientation.topForm (actualOriginalSidePoint x d G side p).val
    let L := mfderiv ambientEndModel (𝓡 4)
      (fun q => (actualOriginalSidePoint x d G side q).val) p
    let C := mvfderiv ambientEndModel (physicalAttachmentPoint x d side) p
    0 < (if side then (1 : ℝ) else -1) * top (fun i => L (ct01_retained_outward_first v i)) ∧
    0 < (if side then (-1 : ℝ) else 1) *
      physicalCalibratedVolume side (fun i => C (ct01_cap_outward_first v i)) := by
  let := G.ambientCharts; let := G.ambientManifold
  let top := G.ambientOrientation.topForm (actualOriginalSidePoint x d G side p).val
  let L := mfderiv ambientEndModel (𝓡 4)
    (fun q => (actualOriginalSidePoint x d G side q).val) p
  let C := mvfderiv ambientEndModel (physicalAttachmentPoint x d side) p
  let A := (physicalCalibratedVolume side).compContinuousLinearMap C
  have neg : physicalCalibratedVolume side (fun i => C (ct01_cap_outward_first v i)) =
      -physicalCalibratedVolume side (fun i => C (originalSphereTimeFrame v i)) := by
    change A (ct01_cap_outward_first v) = -A (originalSphereTimeFrame v)
    rw [ct01_changed_outward_frame]
    have h := A.toAlternatingMap.map_update_neg (originalSphereTimeFrame v) 0
      (originalSphereTimeFrame v 0)
    change A (Function.update (originalSphereTimeFrame v) 0 (-originalSphereTimeFrame v 0)) =
      -A (Function.update (originalSphereTimeFrame v) 0 (originalSphereTimeFrame v 0)) at h
    rwa [Function.update_eq_self] at h
  have orig : 0 < (if side then (1 : ℝ) else -1) *
    top (fun i => L (originalSphereTimeFrame v i)) :=
    originalAttachmentAmbientFrame_sign x d G side p v hv
  obtain ⟨c,hc,read⟩ := actualAttachment_allFrame_orientation x d G side p
  have cEq : physicalCalibratedVolume side (fun i => C (originalSphereTimeFrame v i)) =
      c * top (fun i => L (originalSphereTimeFrame v i)) := read _
  dsimp only
  constructor
  · exact orig
  · rw [neg,cEq]
    calc
      0 < c * ((if side then (1 : ℝ) else -1) * top (fun i => L (originalSphereTimeFrame v i))) :=
        mul_pos hc orig
      _ = (if side then (-1 : ℝ) else 1) *
            -(c * top (fun i => L (originalSphereTimeFrame v i))) := by
        cases side <;> simp

#print axioms ct01_actual_ambient_outward_first_signs
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentOutwardFirstAmbientSigns
