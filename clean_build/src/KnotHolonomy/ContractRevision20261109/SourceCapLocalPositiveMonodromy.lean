import KnotHolonomy.ContractRevision20261109.SourceCapLocalNativeLift
import KnotHolonomy.ContractRevision20261109.SourceCapCyclicMonodromy

/-!
The literal local positive normal circle supplies every integral linking
value. Its mapped loops therefore reach every actual fibre point of the
original cap cover; the character surjectivity is proved, not assumed.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261109.SourceCapLocalPositiveMonodromy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Topology.CircleFundamentalGroup
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapContractibleCharts SourceActualCapLocalNativeTube SourceActualCapLocalBaseRetraction
open SourceNativeProductAngleCover SourceNativeDiskRadial SourceNativeDiskWinding
open SourceCapLocalMeridianWinding SourceCapLocalCoverCharacter SourceCapPointMeridianCharacter
open SourceActualCapCyclicCover SourceCapCyclicMonodromy

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capLocalCircleSection (p : CapSurface x) : C(Circle,CapLocalPuncturedParameters x d p) where
  toFun c := (capContractibleChartPoint x d p,nativeDiskCircleSection (capLocalMeridianNormal x d) c)
  continuous_toFun := continuous_const.prodMk (nativeDiskCircleSection (capLocalMeridianNormal x d)).continuous

theorem capLocalCircleSection_one (p : CapSurface x) :
    capLocalCircleSection x d p 1=capLocalNativeBasepoint x d p :=
  Prod.ext rfl (nativeDiskCircleSection_one (capLocalMeridianNormal x d))

def capLocalPositiveClass (p : CapSurface x) :
    FundamentalGroup (CapLocalPuncturedParameters x d p) (capLocalNativeBasepoint x d p) :=
  FundamentalGroup.mapOfEq (capLocalCircleSection x d p) (capLocalCircleSection_one x d p) positiveClass

theorem capLocalPositiveClass_normal (p : CapSurface x) :
    FundamentalGroup.map ContinuousMap.snd (capLocalNativeBasepoint x d p)
      (capLocalPositiveClass x d p)=nativeDiskPositiveClass (capLocalMeridianNormal x d) := by
  have h := FundamentalGroup.mapOfEq_comp (x := (1 : Circle))
    (y := capLocalNativeBasepoint x d p) (z := capLocalMeridianNormal x d)
    (ContinuousMap.snd : C(CapLocalPuncturedParameters x d p,puncturedNativeDisk (capLocalNativeRadius x d)))
    (capLocalCircleSection x d p) (capLocalCircleSection_one x d p) rfl positiveClass
  rw [FundamentalGroup.mapOfEq_rfl] at h
  exact h

def capLocalLinkingCharacter (p : CapSurface x) :
    FundamentalGroup (CapLocalPuncturedParameters x d p) (capLocalNativeBasepoint x d p) →*
      Multiplicative ℤ :=
  (capLinkingCharacterAt x d
    (capLocalNativePuncturedTube x d p (capLocalNativeBasepoint x d p))).comp
      (FundamentalGroup.map (capLocalNativePuncturedTube x d p) (capLocalNativeBasepoint x d p))

theorem capLocalLinkingCharacter_positive (p : CapSurface x) :
    capLocalLinkingCharacter x d p (capLocalPositiveClass x d p)=Multiplicative.ofAdd (1 : ℤ) := by
  change capLinkingCharacterAt x d
    (capLocalNativePuncturedTube x d p (capLocalNativeBasepoint x d p))
    (FundamentalGroup.map (capLocalNativePuncturedTube x d p) (capLocalNativeBasepoint x d p)
      (capLocalPositiveClass x d p))=_
  rw [capLocalTube_linking_winding,capLocalPositiveClass_normal,nativeDiskWinding_positive]

theorem capLocalLinkingCharacter_surjective (p : CapSurface x) :
    Surjective (capLocalLinkingCharacter x d p) := by
  intro z
  refine ⟨capLocalPositiveClass x d p ^ Multiplicative.toAdd z,?_⟩
  rw [map_zpow,capLocalLinkingCharacter_positive]
  change Multiplicative.ofAdd (Multiplicative.toAdd z • (1 : ℤ))=z
  simp

theorem capLocal_mapped_monodromy_surjective (n : ℕ) (p : CapSurface x)
    (e : capCyclicCoverProjection x d n ⁻¹'
      {capLocalNativePuncturedTube x d p (capLocalNativeBasepoint x d p)}) :
    Surjective (fun g : FundamentalGroup (CapLocalPuncturedParameters x d p)
      (capLocalNativeBasepoint x d p) =>
        (capCyclicCoverProjection_isCovering x d n).monodromy
          (FundamentalGroup.map (capLocalNativePuncturedTube x d p)
            (capLocalNativeBasepoint x d p) g).toPath e) :=
  capCyclic_mapped_monodromy_surjective x d n (capLocalNativePuncturedTube x d p)
    (capLocalNativeBasepoint x d p) (capLocalLinkingCharacter_surjective x d p) e

#print axioms capLocalLinkingCharacter_positive
#print axioms capLocalLinkingCharacter_surjective
#print axioms capLocal_mapped_monodromy_surjective
end KnotHolonomy.ContractRevision20261109.SourceCapLocalPositiveMonodromy
