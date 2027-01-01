import P015OutgoingPhysicalCollarOrientation
import P015OriginalCollarMeasure

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration (sphereAmbientTangent)
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceActualCapSphereCoordinates SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
open GG41Product GG41ProductMeasure GG41CollarMeasure
local instance : Fact (Module.finrank ℝ E4 = 3+1) := ⟨by simp [E4]⟩
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def fixedSphereTimeParameter (q : BoundaryCoord → UnitS3) (w : E4) : E4 :=
  capSphereTimeMap x d (q (originalProductCoordinates w).1,(originalProductCoordinates w).2)

theorem fixedSphereTimeParameter_derivative (q : BoundaryCoord → UnitS3) (w v : E4)
    (hq : MDifferentiableAt (modelWithCornersSelf ℝ BoundaryCoord) (𝓡 3) q (originalProductCoordinates w).1) :
    fderiv ℝ (fixedSphereTimeParameter x d q) w v =
      mfderiv SphereTimeModel (𝓡 4) (capSphereTimeMap x d)
        (q (originalProductCoordinates w).1,(originalProductCoordinates w).2)
        (mfderiv (modelWithCornersSelf ℝ BoundaryCoord) (𝓡 3) q (originalProductCoordinates w).1
          (originalProductCoordinates v).1,(originalProductCoordinates v).2) := by
  let A : E4 →L[ℝ] BoundaryCoord := (ContinuousLinearMap.fst ℝ BoundaryCoord ℝ).comp
    originalProductCoordinates.toContinuousLinearMap
  let C : E4 →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ BoundaryCoord ℝ).comp
    originalProductCoordinates.toContinuousLinearMap
  let R : E4 → UnitS3 × ℝ := fun z => (q (A z),C z)
  have hA := (A.hasMFDerivAt (x:=w)).mdifferentiableAt
  have hC := (C.hasMFDerivAt (x:=w)).mdifferentiableAt
  have hqA := hq.comp w hA
  have hfirst := mfderiv_comp_apply w hq hA v
  rw [(A.hasMFDerivAt (x:=w)).mfderiv] at hfirst
  have hp := congrArg (fun L : E4 →L[ℝ] (EuclideanSpace ℝ (Fin 3) × ℝ) => L v)
    (mfderiv_prodMk hqA hC)
  change mfderiv (𝓡 4) SphereTimeModel R w v =
    (mfderiv (𝓡 4) (𝓡 3) (q ∘ A) w v,
      mfderiv (𝓡 4) (modelWithCornersSelf ℝ ℝ) C w v) at hp
  rw [hfirst,(C.hasMFDerivAt (x:=w)).mfderiv] at hp
  have h := mfderiv_comp_apply w
    ((capSphereTimeMap_contMDiff x d).mdifferentiableAt (x:=R w) (by simp))
    (hqA.prodMk hC) v
  rw [hp,mfderiv_eq_fderiv] at h
  exact h

theorem fixedSphereBoundary_ambient_derivative (q : BoundaryCoord → UnitS3)
    (u v : BoundaryCoord)
    (hq : MDifferentiableAt (modelWithCornersSelf ℝ BoundaryCoord) (𝓡 3) q u) :
    sphereAmbientTangent (q u) (mfderiv (modelWithCornersSelf ℝ BoundaryCoord) (𝓡 3) q u v) =
      fderiv ℝ (fun z => (q z).val) u v := by
  have hc : MDifferentiableAt (𝓡 3) (𝓡 4) (fun y : UnitS3 => y.val) (q u) :=
    (contMDiff_coe_sphere : ContMDiff (𝓡 3) (𝓡 4) ∞ (fun y : UnitS3 => y.val)).mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply u hc hq v
  rw [mfderiv_eq_fderiv] at h
  exact h.symm

theorem fixedSphereTimeParameter_volume (q : BoundaryCoord → UnitS3) (w : E4)
    (hq : MDifferentiableAt (modelWithCornersSelf ℝ BoundaryCoord) (𝓡 3) q (originalProductCoordinates w).1) :
    physicalFourVolume (fun j => fderiv ℝ (fixedSphereTimeParameter x d q) w
      (EuclideanSpace.basisFun (Fin 4) ℝ j)) =
      ((outgoingPhysicalFlowTangent x d (q (originalProductCoordinates w).1).val
        (originalProductCoordinates w).2).toLinearMap.det / 2) *
      physicalFourVolume (Fin.cons (q (originalProductCoordinates w).1).val
        (fun j => fderiv ℝ (fun z => (q z).val) (originalProductCoordinates w).1
          (Pi.basisFun ℝ (Fin 3) j))) := by
  let u := (originalProductCoordinates w).1
  let s := (originalProductCoordinates w).2
  let K : BoundaryCoord →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (modelWithCornersSelf ℝ BoundaryCoord) (𝓡 3) q u
  let V : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun j => K (Pi.basisFun ℝ (Fin 3) j)
  have hb3 (k : Fin 3) : Pi.basisFun ℝ (Fin 3) k = Pi.single k 1 := by
    ext a
    simp [Pi.basisFun_apply,Pi.single_apply]
  have hframe : (fun j => fderiv ℝ (fixedSphereTimeParameter x d q) w
      (EuclideanSpace.basisFun (Fin 4) ℝ j)) =
    (fun j => mfderiv SphereTimeModel (𝓡 4) (capSphereTimeMap x d) (q u,s)
      (GG41.incomingBoundaryTimeFrame V j)) := by
    funext j
    rw [fixedSphereTimeParameter_derivative x d q w _ hq]
    apply congrArg
    change (K (originalProductCoordinates (EuclideanSpace.basisFun (Fin 4) ℝ j)).1,
      (originalProductCoordinates (EuclideanSpace.basisFun (Fin 4) ℝ j)).2) = GG41.incomingBoundaryTimeFrame V j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [show (Fin.last 3 : Fin 4) = 3 by decide]
      have hb := originalProductCoordinates_basis (Sum.inr (0 : Fin 1))
      change originalProductCoordinates (EuclideanSpace.basisFun (Fin 4) ℝ 3) = (0,1) at hb
      have ht := GG41.incomingBoundaryTimeFrame_time V
      rw [show (Fin.last 3 : Fin 4) = 3 by decide] at ht
      rw [hb,ht]
      simp only [Prod.fst,Prod.snd,map_zero]
    · have hb := originalProductCoordinates_basis (Sum.inl k)
      change originalProductCoordinates (EuclideanSpace.basisFun (Fin 4) ℝ k.castSucc) = (Pi.single k 1,0) at hb
      rw [hb,GG41.incomingBoundaryTimeFrame_boundary]
      change (K (Pi.single k 1),0)=(K (Pi.basisFun ℝ (Fin 3) k),0)
      rw [hb3]
  rw [hframe,outgoingSphereTime_timeLast_volume]
  congr 2
  funext j
  refine Fin.cases rfl (fun k => ?_) j
  exact fixedSphereBoundary_ambient_derivative q u (Pi.basisFun ℝ (Fin 3) k) hq

#print axioms fixedSphereTimeParameter_derivative
#print axioms fixedSphereTimeParameter_volume
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
