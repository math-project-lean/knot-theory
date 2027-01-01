import KnotHolonomy.ContractRevision20261109.SourceCapLocalNativeEquivalence

/-!
Actual overlaps of the same cap's local native covering charts. The tube
is the previously constructed SAME global positive relative tube. Thus
overlap comparison preserves the literal cap point and the literal q_n
normal projection. No new transition function is an input.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261109.SourceCapLocalChartOverlap
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapContractibleCharts SourceActualCapLocalNativeTube SourceActualCapLocalBaseRetraction
open SourceNativeProductAngleCover SourceCapLocalCoverCharacter SourceCapLocalNativeLift
open SourceCapLocalNativeEquivalence SourceActualCapCyclicCover

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capLocalChartOverlap (p q : CapSurface x) : Set (CapSurface x) :=
  capContractibleChart x d p ∩ capContractibleChart x d q

theorem capLocalChartOverlap_isOpen (p q : CapSurface x) :
    IsOpen (capLocalChartOverlap x d p q) :=
  (capContractibleChart_isOpen x d p).inter (capContractibleChart_isOpen x d q)

def capLocalOverlapLeft (p q : CapSurface x) :
    C(capLocalChartOverlap x d p q,capContractibleChart x d p) where
  toFun u := ⟨u.val,u.property.1⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

def capLocalOverlapRight (p q : CapSurface x) :
    C(capLocalChartOverlap x d p q,capContractibleChart x d q) where
  toFun u := ⟨u.val,u.property.2⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

def capLocalOverlapPuncturedLeft (p q : CapSurface x) :
    C(capLocalChartOverlap x d p q × puncturedNativeDisk (capLocalNativeRadius x d),
      CapLocalPuncturedParameters x d p) where
  toFun a := (capLocalOverlapLeft x d p q a.1,a.2)
  continuous_toFun := ((capLocalOverlapLeft x d p q).continuous.comp continuous_fst).prodMk continuous_snd

def capLocalOverlapPuncturedRight (p q : CapSurface x) :
    C(capLocalChartOverlap x d p q × puncturedNativeDisk (capLocalNativeRadius x d),
      CapLocalPuncturedParameters x d q) where
  toFun a := (capLocalOverlapRight x d p q a.1,a.2)
  continuous_toFun := ((capLocalOverlapRight x d p q).continuous.comp continuous_fst).prodMk continuous_snd

theorem capLocalNativePuncturedTube_eq_iff (p q : CapSurface x)
    (a : CapLocalPuncturedParameters x d p) (b : CapLocalPuncturedParameters x d q) :
    capLocalNativePuncturedTube x d p a=capLocalNativePuncturedTube x d q b ↔
      a.1.val=b.1.val ∧ a.2=b.2 := by
  constructor
  · intro h
    have h₀ := congrArg (fun z : SourceCapComplement x d => z.val) h
    have h₁ := (capNativeNormalForward_isOpenEmbedding x d).injective h₀
    have h₂ := congrArg (fun z : capNativeNormalDomain x d => z.val) h₁
    exact ⟨congrArg Prod.fst h₂,Subtype.ext (congrArg Prod.snd h₂)⟩
  · rintro ⟨h₁,h₂⟩
    apply Subtype.ext
    apply congrArg (capNativeNormalForward x d)
    apply Subtype.ext
    exact Prod.ext h₁ (congrArg (fun v : puncturedNativeDisk (capLocalNativeRadius x d) => v.val) h₂)

theorem capLocalNativeTube_overlap (p q : CapSurface x)
    (a : capLocalChartOverlap x d p q × puncturedNativeDisk (capLocalNativeRadius x d)) :
    capLocalNativePuncturedTube x d p (capLocalOverlapPuncturedLeft x d p q a)=
      capLocalNativePuncturedTube x d q (capLocalOverlapPuncturedRight x d p q a) :=
  (capLocalNativePuncturedTube_eq_iff x d p q _ _).mpr ⟨rfl,rfl⟩

theorem capLocalNativeLift_overlap_mem (n : ℕ) (p q : CapSurface x)
    (a : capLocalChartOverlap x d p q × puncturedNativeDisk (capLocalNativeRadius x d)) :
    capLocalNativeLift x d n p (capLocalOverlapPuncturedLeft x d p q a)∈
      capLocalGlobalTubePreimage x d n q := by
  refine ⟨(capLocalOverlapRight x d p q a.1,nativeDiskCover n (capLocalNativeRadius x d) a.2),?_⟩
  have he := (capLocalNativePuncturedTube_eq_iff x d p q
    (capLocalProductCover x d n p (capLocalOverlapPuncturedLeft x d p q a))
    (capLocalOverlapRight x d p q a.1,nativeDiskCover n (capLocalNativeRadius x d) a.2)).mpr ⟨rfl,rfl⟩
  exact he.symm.trans
    (capLocalNativeLift_projection x d n p (capLocalOverlapPuncturedLeft x d p q a)).symm

def capLocalLiftToOverlapImage (n : ℕ) (p q : CapSurface x) :
    C(capLocalChartOverlap x d p q × puncturedNativeDisk (capLocalNativeRadius x d),
      capLocalGlobalTubePreimage x d n q) where
  toFun a := ⟨capLocalNativeLift x d n p (capLocalOverlapPuncturedLeft x d p q a),
    capLocalNativeLift_overlap_mem x d n p q a⟩
  continuous_toFun := ((capLocalNativeLift x d n p).continuous.comp
    (capLocalOverlapPuncturedLeft x d p q).continuous).subtype_mk _

def capLocalPuncturedTransition (n : ℕ) (hn : 0<n) (p q : CapSurface x) :
    C(capLocalChartOverlap x d p q × puncturedNativeDisk (capLocalNativeRadius x d),
      CapLocalPuncturedParameters x d q) :=
  ⟨fun a => (capLocalNativeCoverHomeomorph x d n hn q).symm
      (capLocalLiftToOverlapImage x d n p q a),
    (capLocalNativeCoverHomeomorph x d n hn q).symm.continuous.comp
      (capLocalLiftToOverlapImage x d n p q).continuous⟩

theorem capLocalPuncturedTransition_lift (n : ℕ) (hn : 0<n) (p q : CapSurface x)
    (a : capLocalChartOverlap x d p q × puncturedNativeDisk (capLocalNativeRadius x d)) :
    capLocalNativeLift x d n q (capLocalPuncturedTransition x d n hn p q a)=
      capLocalNativeLift x d n p (capLocalOverlapPuncturedLeft x d p q a) := by
  have h := congrArg (fun e : capLocalGlobalTubePreimage x d n q => e.val)
    ((capLocalNativeCoverHomeomorph x d n hn q).apply_symm_apply
      (capLocalLiftToOverlapImage x d n p q a))
  rw [capLocalNativeCoverHomeomorph_value] at h
  exact h

theorem capLocalPuncturedTransition_projection (n : ℕ) (hn : 0<n) (p q : CapSurface x)
    (a : capLocalChartOverlap x d p q × puncturedNativeDisk (capLocalNativeRadius x d)) :
    (capLocalPuncturedTransition x d n hn p q a).1.val=a.1.val ∧
      nativeDiskCover n (capLocalNativeRadius x d) (capLocalPuncturedTransition x d n hn p q a).2=
        nativeDiskCover n (capLocalNativeRadius x d) a.2 := by
  have h := congrArg (capCyclicCoverProjection x d n)
    (capLocalPuncturedTransition_lift x d n hn p q a)
  rw [capLocalNativeLift_projection,capLocalNativeLift_projection] at h
  exact (capLocalNativePuncturedTube_eq_iff x d q p _ _).mp h

def capLocalNormalTransition (n : ℕ) (hn : 0<n) (p q : CapSurface x) :
    C(capLocalChartOverlap x d p q × puncturedNativeDisk (capLocalNativeRadius x d),
      puncturedNativeDisk (capLocalNativeRadius x d)) :=
  ⟨fun a => (capLocalPuncturedTransition x d n hn p q a).2,
    continuous_snd.comp (capLocalPuncturedTransition x d n hn p q).continuous⟩

theorem capLocalNormalTransition_lift (n : ℕ) (hn : 0<n) (p q : CapSurface x)
    (a : capLocalChartOverlap x d p q × puncturedNativeDisk (capLocalNativeRadius x d)) :
    capLocalNativeLift x d n q
        (capLocalOverlapRight x d p q a.1,capLocalNormalTransition x d n hn p q a)=
      capLocalNativeLift x d n p (capLocalOverlapPuncturedLeft x d p q a) := by
  have he : (capLocalOverlapRight x d p q a.1,capLocalNormalTransition x d n hn p q a)=
      capLocalPuncturedTransition x d n hn p q a :=
    Prod.ext (Subtype.ext (capLocalPuncturedTransition_projection x d n hn p q a).1.symm) rfl
  rw [he]
  exact capLocalPuncturedTransition_lift x d n hn p q a

#print axioms capLocalNativePuncturedTube_eq_iff
#print axioms capLocalPuncturedTransition_projection
#print axioms capLocalNormalTransition_lift
end KnotHolonomy.ContractRevision20261109.SourceCapLocalChartOverlap
