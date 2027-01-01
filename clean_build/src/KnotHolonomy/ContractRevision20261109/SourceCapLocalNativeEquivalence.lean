import KnotHolonomy.ContractRevision20261109.SourceCapLocalLiftFibers

/-!
The actual original global cap covering over a small common-radius normal
chart is homeomorphic to the ENTIRE same U × punctured disk with its
literal radius-preserving q_n projection. This identifies the full local
cover, not merely its based fibre or a local homeomorphism germ.
Axis filling and smooth gluing remain separate subsequent constructions.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261109.SourceCapLocalNativeEquivalence
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapLocalNativeTube SourceActualCapLocalBaseRetraction
open SourceCapLocalCoverCharacter SourceCapLocalNativeLift SourceCapLocalLiftFibers
open SourceActualCapCyclicCover

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capLocalNativeLift_injective (n : ℕ) (hn : 0<n) (p : CapSurface x) :
    Injective (capLocalNativeLift x d n p) := by
  intro a b h
  have hp := congrArg (capCyclicCoverProjection x d n) h
  rw [capLocalNativeLift_projection,capLocalNativeLift_projection] at hp
  have hq : capLocalProductCover x d n p a=capLocalProductCover x d n p b :=
    (capLocalNativePuncturedTube_isOpenEmbedding x d p).injective hp
  let ua : capLocalProductCover x d n p ⁻¹' {capLocalProductCover x d n p a} := ⟨a,rfl⟩
  let ub : capLocalProductCover x d n p ⁻¹' {capLocalProductCover x d n p a} := ⟨b,hq.symm⟩
  have hf : capLocalLiftFiberMap x d n p (capLocalProductCover x d n p a) ua=
      capLocalLiftFiberMap x d n p (capLocalProductCover x d n p a) ub := Subtype.ext h
  exact congrArg Subtype.val ((capLocalLiftFiberMap_bijective x d n hn p
    (capLocalProductCover x d n p a)).1 hf)

def capLocalGlobalTubePreimage (n : ℕ) (p : CapSurface x) : Set (CapCyclicComplementCover x d n) :=
  capCyclicCoverProjection x d n ⁻¹' capLocalNativePuncturedImage x d p

theorem capLocalGlobalTubePreimage_isOpen (n : ℕ) (p : CapSurface x) :
    IsOpen (capLocalGlobalTubePreimage x d n p) :=
  (capLocalNativePuncturedImage_isOpen x d p).preimage (capCyclicCoverProjection_continuous x d n)

theorem capLocalNativeLift_mem (n : ℕ) (p : CapSurface x) (q : CapLocalPuncturedParameters x d p) :
    capLocalNativeLift x d n p q∈capLocalGlobalTubePreimage x d n p :=
  ⟨capLocalProductCover x d n p q,(capLocalNativeLift_projection x d n p q).symm⟩

def capLocalNativeLiftCodRestrict (n : ℕ) (p : CapSurface x) :
    C(CapLocalPuncturedParameters x d p,capLocalGlobalTubePreimage x d n p) where
  toFun q := ⟨capLocalNativeLift x d n p q,capLocalNativeLift_mem x d n p q⟩
  continuous_toFun := (capLocalNativeLift x d n p).continuous.subtype_mk _

theorem capLocalNativeLiftCodRestrict_injective (n : ℕ) (hn : 0<n) (p : CapSurface x) :
    Injective (capLocalNativeLiftCodRestrict x d n p) := by
  intro a b h
  exact capLocalNativeLift_injective x d n hn p (congrArg Subtype.val h)

theorem capLocalNativeLiftCodRestrict_surjective (n : ℕ) (hn : 0<n) (p : CapSurface x) :
    Surjective (capLocalNativeLiftCodRestrict x d n p) := by
  intro e
  obtain ⟨b,hb⟩ := e.property
  let z : capCyclicCoverProjection x d n ⁻¹' {capLocalNativePuncturedTube x d p b} := ⟨e.val,hb.symm⟩
  obtain ⟨a,ha⟩ := capLocalLiftFiberMap_surjective x d n hn p b z
  refine ⟨a.val,?_⟩
  apply Subtype.ext
  exact congrArg (fun q : capCyclicCoverProjection x d n ⁻¹'
    {capLocalNativePuncturedTube x d p b} => q.val) ha

def capLocalNativeCoverHomeomorph (n : ℕ) (hn : 0<n) (p : CapSurface x) :
    CapLocalPuncturedParameters x d p ≃ₜ capLocalGlobalTubePreimage x d n p :=
  (Equiv.ofBijective (capLocalNativeLiftCodRestrict x d n p)
    ⟨capLocalNativeLiftCodRestrict_injective x d n hn p,
      capLocalNativeLiftCodRestrict_surjective x d n hn p⟩).toHomeomorphOfContinuousOpen
    (capLocalNativeLiftCodRestrict x d n p).continuous
    ((capLocalNativeLift_isLocalHomeomorph x d n hn p).isOpenMap.codRestrict
      (capLocalNativeLift_mem x d n p))

theorem capLocalNativeCoverHomeomorph_value (n : ℕ) (hn : 0<n) (p : CapSurface x)
    (q : CapLocalPuncturedParameters x d p) :
    (capLocalNativeCoverHomeomorph x d n hn p q).val=capLocalNativeLift x d n p q := rfl

theorem capLocalNativeCoverHomeomorph_projection (n : ℕ) (hn : 0<n) (p : CapSurface x)
    (q : CapLocalPuncturedParameters x d p) :
    capCyclicCoverProjection x d n (capLocalNativeCoverHomeomorph x d n hn p q).val=
      capLocalNativePuncturedTube x d p (capLocalProductCover x d n p q) :=
  capLocalNativeLift_projection x d n p q

#print axioms capLocalNativeLift_injective
#print axioms capLocalNativeLiftCodRestrict_surjective
#print axioms capLocalNativeCoverHomeomorph
#print axioms capLocalNativeCoverHomeomorph_projection
end KnotHolonomy.ContractRevision20261109.SourceCapLocalNativeEquivalence
