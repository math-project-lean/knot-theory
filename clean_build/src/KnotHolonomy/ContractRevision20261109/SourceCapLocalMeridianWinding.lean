import KnotHolonomy.ContractRevision20261109.SourceActualCapLocalBaseRetraction
import KnotHolonomy.ContractRevision20261109.SourceNativeDiskWinding

/-!
The positive angular generator inside the ACTUAL common-radius local tube
is the already supplied literal capPointMeridian. Therefore the original
integral linking character on its normal-disk loops is their actual winding.
The chosen positive-real normal vector is fixed by every native q_n.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261109.SourceCapLocalMeridianWinding
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Topology.CircleFundamentalGroup
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapPositiveMeridian SourceActualCapOpenNormalTube
open SourceActualCapContractibleCharts SourceActualCapLocalNativeTube SourceActualCapLocalBaseRetraction
open SourceNativeAngleCovering SourceNativeAngleCoverTopology SourceActualCapNativeCoverTransition
open SourceNativeNormalWinding SourceNativeNormalRadial
open SourceNativeProductAngleCover SourceNativeDiskRadial SourceNativeDiskWinding
open SourceCapPointMeridian SourceCapPointMeridianCharacter

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capLocalMeridianVector : E2 :=
  Complex.orthonormalBasisOneI.repr (capMeridianRadius x d : ℂ)

theorem capLocalMeridianVector_complex :
    normalComplexCLM (capLocalMeridianVector x d)=(capMeridianRadius x d : ℂ) :=
  Complex.orthonormalBasisOneI.repr.symm_apply_apply _

theorem capLocalMeridianVector_norm : ‖capLocalMeridianVector x d‖=capMeridianRadius x d := by
  change ‖Complex.orthonormalBasisOneI.repr (capMeridianRadius x d : ℂ)‖=_
  rw [Complex.orthonormalBasisOneI.repr.norm_map,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (capMeridianRadius_pos x d)]

theorem capLocalMeridianVector_ne_zero : capLocalMeridianVector x d≠0 := by
  intro h
  have hn := capLocalMeridianVector_norm x d
  rw [h,norm_zero] at hn
  exact (capMeridianRadius_pos x d).ne' hn.symm

def capLocalMeridianNormal : puncturedNativeDisk (capLocalNativeRadius x d) :=
  ⟨capLocalMeridianVector x d,capLocalMeridianVector_ne_zero x d,by
    rw [capLocalMeridianVector_norm]
    change capMeridianRadius x d<2*capMeridianRadius x d
    linarith [capMeridianRadius_pos x d]⟩

theorem capLocalMeridianNormal_phase :
    nativePhase (nativeDiskInclude (capLocalNativeRadius x d) (capLocalMeridianNormal x d))=1 := by
  apply Subtype.ext
  rw [nativePhase_coe]
  change normalComplexCLM (capLocalMeridianVector x d) /
    (‖capLocalMeridianVector x d‖ : ℂ)=1
  rw [capLocalMeridianVector_complex,capLocalMeridianVector_norm]
  exact div_self (Complex.ofReal_ne_zero.mpr (capMeridianRadius_pos x d).ne')

theorem capLocalMeridianNormal_cover (n : ℕ) :
    nativeDiskCover n (capLocalNativeRadius x d) (capLocalMeridianNormal x d)=
      capLocalMeridianNormal x d := by
  apply Subtype.ext
  apply Complex.orthonormalBasisOneI.repr.symm.injective
  change normalComplexCLM (coverMap n (capLocalMeridianVector x d))=
    normalComplexCLM (capLocalMeridianVector x d)
  rw [actualAngleCover_complex,capLocalMeridianVector_complex,capLocalMeridianVector_norm]
  have hp : normalComplexCLM (radialUnit (capLocalMeridianVector x d))=1 := by
    exact (nativePhase_radialUnit (nativeDiskInclude (capLocalNativeRadius x d)
      (capLocalMeridianNormal x d))).trans
        (congrArg (fun c : Circle => (c : ℂ)) (capLocalMeridianNormal_phase x d))
  rw [hp,one_pow,mul_one]

theorem capLocalMeridian_section_pair (c : Circle) :
    nativeNormalPair (nativeDiskCircleSection (capLocalMeridianNormal x d) c).val=
      capMeridianCoordinates x d c := by
  have hc : normalComplexCLM
      (nativeDiskCircleSection (capLocalMeridianNormal x d) c).val=
        (capMeridianRadius x d : ℂ)*(c : ℂ) := by
    change normalComplexCLM (nativeNormalRotation (c : ℂ) (capLocalMeridianVector x d))=_
    rw [nativeNormalRotation_complex,capLocalMeridianVector_complex,mul_comm]
  apply Prod.ext
  · change (normalComplexCLM (nativeDiskCircleSection (capLocalMeridianNormal x d) c).val).re=
      capMeridianRadius x d*(c : ℂ).re
    rw [hc]
    simp
  · change (normalComplexCLM (nativeDiskCircleSection (capLocalMeridianNormal x d) c).val).im=
      capMeridianRadius x d*(c : ℂ).im
    rw [hc]
    simp

theorem capLocalFixedPointTube_section (p : CapSurface x) :
    (capLocalFixedPointTube x d p).comp (nativeDiskCircleSection (capLocalMeridianNormal x d))=
      capPointMeridian x d p := by
  apply ContinuousMap.ext
  intro c
  apply Subtype.ext
  rw [capPointMeridian_actual]
  change capPositiveOpenNormalTube x d
    ⟨(p,nativeNormalPair (nativeDiskCircleSection (capLocalMeridianNormal x d) c).val),_⟩=_
  congr 1
  apply Subtype.ext
  exact Prod.ext rfl (capLocalMeridian_section_pair x d c)

theorem capLocalFixedPointTube_basepoint (p : CapSurface x) :
    capLocalFixedPointTube x d p (capLocalMeridianNormal x d)=capPointMeridian x d p 1 := by
  have h := congrArg (fun f : C(Circle,SourceCapComplement x d) => f 1)
    (capLocalFixedPointTube_section x d p)
  simpa only [ContinuousMap.comp_apply,nativeDiskCircleSection_one] using h

theorem capLinkingCharacterAt_mapOfEq {A : Type*} [TopologicalSpace A]
    (f : C(A,SourceCapComplement x d)) (a : A) {b : SourceCapComplement x d}
    (h : f a=b) (g : FundamentalGroup A a) :
    capLinkingCharacterAt x d b (FundamentalGroup.mapOfEq f h g)=
      capLinkingCharacterAt x d (f a) (FundamentalGroup.map f a g) := by
  subst b
  rw [FundamentalGroup.mapOfEq_rfl]

theorem capLocalFixedPointTube_linking (p : CapSurface x)
    (g : FundamentalGroup (puncturedNativeDisk (capLocalNativeRadius x d))
      (capLocalMeridianNormal x d)) :
    capLinkingCharacterAt x d (capLocalFixedPointTube x d p (capLocalMeridianNormal x d))
      (FundamentalGroup.map (capLocalFixedPointTube x d p) (capLocalMeridianNormal x d) g)=
        nativeDiskWinding (capLocalMeridianNormal x d) g := by
  let L : FundamentalGroup (puncturedNativeDisk (capLocalNativeRadius x d))
      (capLocalMeridianNormal x d) →* Multiplicative ℤ :=
    (capLinkingCharacterAt x d (capPointMeridian x d p 1)).comp
      (FundamentalGroup.mapOfEq (capLocalFixedPointTube x d p)
        (capLocalFixedPointTube_basepoint x d p))
  have hL : L (nativeDiskPositiveClass (capLocalMeridianNormal x d))=
      Multiplicative.ofAdd (1 : ℤ) := by
    change capLinkingCharacterAt x d (capPointMeridian x d p 1)
      (FundamentalGroup.mapOfEq (capLocalFixedPointTube x d p)
        (capLocalFixedPointTube_basepoint x d p)
        (FundamentalGroup.mapOfEq (nativeDiskCircleSection (capLocalMeridianNormal x d))
          (nativeDiskCircleSection_one _) positiveClass))=_
    rw [FundamentalGroup.mapOfEq_comp]
    have hc := FundamentalGroup.mapOfEq_congr (capLocalFixedPointTube_section x d p)
      (show ((capLocalFixedPointTube x d p).comp
        (nativeDiskCircleSection (capLocalMeridianNormal x d))) 1=capPointMeridian x d p 1 by
          rw [capLocalFixedPointTube_section]) rfl positiveClass
    rw [hc,FundamentalGroup.mapOfEq_rfl]
    exact capLinkingCharacterAt_positive x d p
  have h := nativeDiskCharacter_eq_winding (capLocalMeridianNormal x d) L hL g
  change capLinkingCharacterAt x d (capPointMeridian x d p 1)
    (FundamentalGroup.mapOfEq (capLocalFixedPointTube x d p)
      (capLocalFixedPointTube_basepoint x d p) g)=_ at h
  rw [capLinkingCharacterAt_mapOfEq] at h
  exact h

#print axioms capLocalMeridianNormal_cover
#print axioms capLocalFixedPointTube_section
#print axioms capLocalFixedPointTube_linking
end KnotHolonomy.ContractRevision20261109.SourceCapLocalMeridianWinding
