import KnotHolonomy.ContractRevision20261109.SourceActualCapPositiveMeridian
import KnotHolonomy.ContractRevision20261109.SourceNativePositiveMeridianLift

/-!
The actual cap meridian uses the already proved POSITIVE circle generator.
Its exact native normal clock has an internally supplied q_n lift, whose
endpoint is the same positive deck rotation. No integral character or
global cyclic cap-cover existence is assumed or claimed.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Function Filter Topology
open scoped InnerProductSpace ContDiff

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapMeridianClock
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry KnotHolonomy.Family
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Topology.CircleFundamentalGroup
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalTubePair
open SourceActualCapPositiveMeridian SourceActualCapNativeCoverTransition
open SourceNativePositiveMeridianLift SourceFiniteFourier

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capPositiveMeridianPath (k : Circle) :
    Path (capPositiveMeridian x d k 1) (capPositiveMeridian x d k 1) :=
  positiveLoop.map (capPositiveMeridian x d k).continuous

theorem capPositiveMeridianPath_apply (k : Circle) (t : unitInterval) :
    capPositiveMeridianPath x d k t=capPositiveMeridian x d k (positiveLoop t) := rfl

def capPositiveMeridianClass : FundamentalGroup (SourceCapComplement x d) (capMeridianBasepoint x d) :=
  FundamentalGroup.map (capPositiveMeridian x d 1) 1 positiveClass

theorem capPositiveMeridianClass_path :
    capPositiveMeridianClass x d=FundamentalGroup.fromPath ⟦capPositiveMeridianPath x d 1⟧ := rfl

theorem capMeridianNormal_clock (k : Circle) (t : unitInterval) :
    capPositiveBoundaryNormal x d k (capMeridianCoordinates x d (positiveLoop t))=
      nativePositiveNormalLoop (capPositiveBoundaryNormal x d k (capMeridianCoordinates x d 1)) t := by
  apply Complex.orthonormalBasisOneI.repr.symm.injective
  change normalComplexCLM (capPositiveBoundaryNormal x d k
    (capMeridianCoordinates x d (positiveLoop t)))=
    normalComplexCLM (nativeNormalRotation (nativeAnglePhase (2*Real.pi*t.val))
      (capPositiveBoundaryNormal x d k (capMeridianCoordinates x d 1)))
  rw [capPositiveMeridian_normal_complex,nativeNormalRotation_complex,capPositiveMeridian_normal_complex]
  have hc : (positiveLoop t : ℂ)=nativeAnglePhase (2*Real.pi*t.val) := by
    rw [positiveLoop_apply,Circle.coe_exp]
    rfl
  rw [hc]
  change (capMeridianRadius x d : ℂ)*(capBoundaryUnitaryScalar x d k*nativeAnglePhase (2*Real.pi*t.val))=
    nativeAnglePhase (2*Real.pi*t.val)*((capMeridianRadius x d : ℂ)*(capBoundaryUnitaryScalar x d k*1))
  ring

theorem capPositiveMeridianPath_native (k : Circle) (t : unitInterval) :
    ((capPositiveMeridianPath x d k t).val : E4)=
      (KnotTubeMap.tubeMap d.representative (k,
        nativePositiveNormalLoop (capPositiveBoundaryNormal x d k (capMeridianCoordinates x d 1)) t) : E4) := by
  rw [capPositiveMeridianPath_apply,capPositiveMeridian_native_value,capMeridianNormal_clock]

def capMeridianLiftPoint (n : ℕ) (hn : 0<n) (k : Circle) : E2 :=
  (coverMap_surjective hn.ne' (capPositiveBoundaryNormal x d k (capMeridianCoordinates x d 1))).choose

theorem capMeridianLiftPoint_projection (n : ℕ) (hn : 0<n) (k : Circle) :
    coverMap n (capMeridianLiftPoint x d n hn k)=
      capPositiveBoundaryNormal x d k (capMeridianCoordinates x d 1) :=
  (coverMap_surjective hn.ne' (capPositiveBoundaryNormal x d k (capMeridianCoordinates x d 1))).choose_spec

theorem capMeridianLiftPoint_norm (n : ℕ) (hn : 0<n) (k : Circle) :
    ‖capMeridianLiftPoint x d n hn k‖=capMeridianRadius x d := by
  rw [←coverMap_norm n (capMeridianLiftPoint x d n hn k),capMeridianLiftPoint_projection,
    capPositiveMeridian_native_radius]

theorem capMeridianLiftPoint_ne_zero (n : ℕ) (hn : 0<n) (k : Circle) :
    capMeridianLiftPoint x d n hn k≠0 := by
  intro hz
  have h := capMeridianLiftPoint_norm x d n hn k
  rw [hz,norm_zero] at h
  exact (capMeridianRadius_pos x d).ne' h.symm

def capPositiveMeridianNativeLift (n : ℕ) (hn : 0<n) (k : Circle) :
    Path (capMeridianLiftPoint x d n hn k)
      (nativeNormalRotation (deckRoot n) (capMeridianLiftPoint x d n hn k)) :=
  nativePositiveMeridianLift n (capMeridianLiftPoint x d n hn k)

theorem capPositiveMeridianNativeLift_projects (n : ℕ) (hn : 0<n) (k : Circle) (t : unitInterval) :
    (KnotTubeMap.tubeMap d.representative
      (k,coverMap n (capPositiveMeridianNativeLift x d n hn k t)) : E4)=
      ((capPositiveMeridianPath x d k t).val : E4) := by
  have h := nativePositiveMeridianLift_projection n hn (capMeridianLiftPoint x d n hn k) t
  rw [capMeridianLiftPoint_projection] at h
  change coverMap n (capPositiveMeridianNativeLift x d n hn k t)=_ at h
  rw [h,capPositiveMeridianPath_native]

theorem capPositiveMeridianNativeLift_radius (n : ℕ) (hn : 0<n) (k : Circle) (t : unitInterval) :
    ‖capPositiveMeridianNativeLift x d n hn k t‖=capMeridianRadius x d := by
  change ‖nativePositiveLiftValue n (capMeridianLiftPoint x d n hn k) t.val‖=_
  rw [nativePositiveLiftValue_norm,capMeridianLiftPoint_norm]

theorem capPositiveMeridianNativeLift_in_native_radius
    (n : ℕ) (hn : 0<n) (k : Circle) (t : unitInterval) :
    ‖capPositiveMeridianNativeLift x d n hn k t‖<KnotTubularNeighborhood.tubeRadius d.representative := by
  rw [capPositiveMeridianNativeLift_radius]
  exact capMeridianRadius_lt_native x d

#print axioms capPositiveMeridianClass_path
#print axioms capPositiveMeridianPath_native
#print axioms capPositiveMeridianNativeLift_projects
#print axioms capPositiveMeridianNativeLift_in_native_radius
end KnotHolonomy.ContractRevision20261109.SourceActualCapMeridianClock
