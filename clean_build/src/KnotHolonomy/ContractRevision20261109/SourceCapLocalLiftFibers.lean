import KnotHolonomy.ContractRevision20261109.SourceCapLocalPositiveMonodromy
import KnotHolonomy.ContractRevision20261109.SourceCoveringFiberPropagation
import KnotHolonomy.ContractRevision20261109.SourceNativeDiskFibers

/-!
The literal fibre map of the actual local lift is bijective at EVERY point
of the actual bounded product chart. The local positive meridian supplies
surjectivity; actual path lifting propagates it; both actual fibres have
exactly n elements. No fibre surjectivity or chart equivalence is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261109.SourceCapLocalLiftFibers
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapContractibleCharts SourceActualCapLocalNativeTube SourceActualCapLocalBaseRetraction
open SourceNativeProductAngleCover SourceNativeDiskFibers
open SourceCapLocalCoverCharacter SourceCapLocalNativeLift SourceCapLocalPositiveMonodromy
open SourceActualCapCyclicCover SourceActualCapCyclicFibers
open SourceCoveringActualMonodromy SourceCoveringFiberPropagation

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capLocalProductCover_isCovering (n : ℕ) (hn : 0<n) (p : CapSurface x) :
    IsCoveringMap (capLocalProductCover x d n p) :=
  nativeProductDiskCover_isCoveringMap (capContractibleChart x d p) n hn (capLocalNativeRadius x d)

theorem capLocalNativeLift_commutes (n : ℕ) (p : CapSurface x) :
    capCyclicCoverProjection x d n ∘ capLocalNativeLift x d n p=
      capLocalNativePuncturedTube x d p ∘ capLocalProductCover x d n p :=
  (capLocalNativeLift_spec x d n p).2

def capLocalLiftFiberMap (n : ℕ) (p : CapSurface x) (b : CapLocalPuncturedParameters x d p) :
    capLocalProductCover x d n p ⁻¹' {b} →
      capCyclicCoverProjection x d n ⁻¹' {capLocalNativePuncturedTube x d p b} :=
  actualCoverFiberMap (capLocalNativeLift x d n p) (capLocalNativePuncturedTube x d p)
    (capLocalNativeLift_commutes x d n p) b

def capLocalProductBaseFiber (n : ℕ) (p : CapSurface x) :
    capLocalProductCover x d n p ⁻¹' {capLocalNativeBasepoint x d p} :=
  ⟨capLocalNativeBasepoint x d p,capLocalProductCover_basepoint x d n p⟩

theorem capLocalLiftFiberMap_base_surjective (n : ℕ) (hn : 0<n) (p : CapSurface x) :
    Surjective (capLocalLiftFiberMap x d n p (capLocalNativeBasepoint x d p)) := by
  let hp := capCyclicCoverProjection_isCovering x d n
  let hq := capLocalProductCover_isCovering x d n hn p
  let a := capLocalProductBaseFiber x d n p
  let e := capLocalLiftFiberMap x d n p (capLocalNativeBasepoint x d p) a
  intro z
  obtain ⟨g,hg⟩ := capLocal_mapped_monodromy_surjective x d n p e z
  refine ⟨hq.monodromy g.toPath a,?_⟩
  have ht := actualCoverFiberMap_monodromy hp hq (capLocalNativeLift x d n p)
    (capLocalNativePuncturedTube x d p) (capLocalNativeLift_commutes x d n p) g.toPath a
  have hm : hp.monodromy (g.toPath.map (capLocalNativePuncturedTube x d p)) e=z := by
    simpa only [FundamentalGroup.map_apply] using hg
  exact ht.symm.trans hm

theorem capLocalLiftFiberMap_surjective (n : ℕ) (hn : 0<n) (p : CapSurface x)
    (b : CapLocalPuncturedParameters x d p) : Surjective (capLocalLiftFiberMap x d n p b) := by
  letI := capLocalParameters_pathConnected x d p
  exact actualCoverFiberMap_surjective_of_base (capCyclicCoverProjection_isCovering x d n)
    (capLocalProductCover_isCovering x d n hn p) (capLocalNativeLift x d n p)
    (capLocalNativePuncturedTube x d p) (capLocalNativeLift_commutes x d n p)
    (capLocalNativeBasepoint x d p) (capLocalLiftFiberMap_base_surjective x d n hn p) b

def capLocalProductFiberFinEquiv (n : ℕ) (hn : 0<n) (p : CapSurface x)
    (b : CapLocalPuncturedParameters x d p) : Fin n ≃ capLocalProductCover x d n p ⁻¹' {b} :=
  nativeProductDiskFiberEquiv (capContractibleChart x d p) n hn (capLocalNativeRadius x d) b

def capLocalGlobalFiberFinEquiv (n : ℕ) (hn : 0<n) (p : CapSurface x)
    (b : CapLocalPuncturedParameters x d p) :
    Fin n ≃ capCyclicCoverProjection x d n ⁻¹' {capLocalNativePuncturedTube x d p b} :=
  letI : NeZero n := ⟨hn.ne'⟩
  (ZMod.finEquiv n).toEquiv.trans
    (Multiplicative.ofAdd.trans (capCyclicFiberEquiv x d n (capLocalNativePuncturedTube x d p b)))

theorem capLocalLiftFiberMap_bijective (n : ℕ) (hn : 0<n) (p : CapSurface x)
    (b : CapLocalPuncturedParameters x d p) : Bijective (capLocalLiftFiberMap x d n p b) := by
  let es := capLocalProductFiberFinEquiv x d n hn p b
  let et := capLocalGlobalFiberFinEquiv x d n hn p b
  let f : Fin n → Fin n := fun i => et.symm (capLocalLiftFiberMap x d n p b (es i))
  have hs : Surjective f := et.symm.surjective.comp
    ((capLocalLiftFiberMap_surjective x d n hn p b).comp es.surjective)
  have hi : Injective f := (Finite.injective_iff_surjective).mpr hs
  refine ⟨?_,capLocalLiftFiberMap_surjective x d n hn p b⟩
  intro a c h
  apply es.symm.injective
  apply hi
  change et.symm (capLocalLiftFiberMap x d n p b (es (es.symm a)))=
    et.symm (capLocalLiftFiberMap x d n p b (es (es.symm c)))
  simpa only [Equiv.apply_symm_apply] using congrArg et.symm h

#print axioms capLocalLiftFiberMap_base_surjective
#print axioms capLocalLiftFiberMap_surjective
#print axioms capLocalLiftFiberMap_bijective
end KnotHolonomy.ContractRevision20261109.SourceCapLocalLiftFibers
