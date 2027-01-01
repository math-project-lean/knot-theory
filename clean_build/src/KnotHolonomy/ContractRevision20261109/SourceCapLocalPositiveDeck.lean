import KnotHolonomy.ContractRevision20261109.SourceCapLocalNativeEquivalence
import KnotHolonomy.ContractRevision20261109.SourceCapPositiveDeckMonodromy
import KnotHolonomy.ContractRevision20261109.SourceNativeDiskPositiveLift

/-!
The actual entire local native-cover homeomorphism intertwines the SAME
positive global deck with the literal normal rotation exp(+2*pi*i/n).
This follows from the actual lifted positive path and uniqueness of lifts;
it is not a postulated orientation choice or a fibre-label convention.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceCapLocalPositiveDeck
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Topology.CircleFundamentalGroup
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapContractibleCharts SourceActualCapLocalNativeTube SourceActualCapLocalBaseRetraction
open SourceNativeProductAngleCover SourceNativeDiskRadial SourceNativeDiskPositiveLift
open SourceCapLocalMeridianWinding SourceCapLocalCoverCharacter SourceCapLocalNativeLift
open SourceCapLocalPositiveMonodromy SourceCapLocalLiftFibers SourceCapLocalNativeEquivalence
open SourceActualCapCyclicCover SourceActualCapPositiveDeck SourceCapPositiveDeckMonodromy
open SourceCoveringActualMonodromy

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capLocalPositiveDeckMap (n : ℕ) (p : CapSurface x) :
    C(CapLocalPuncturedParameters x d p,CapLocalPuncturedParameters x d p) where
  toFun q := (q.1,nativeDiskPositiveDeck n (capLocalNativeRadius x d) q.2)
  continuous_toFun := continuous_fst.prodMk
    ((nativeDiskPositiveDeck n (capLocalNativeRadius x d)).continuous.comp continuous_snd)

theorem capLocalPositiveDeck_cover (n : ℕ) (hn : 0<n) (p : CapSurface x)
    (q : CapLocalPuncturedParameters x d p) :
    capLocalProductCover x d n p (capLocalPositiveDeckMap x d n p q)=capLocalProductCover x d n p q :=
  Prod.ext rfl (nativeDiskPositiveDeck_cover n hn (capLocalNativeRadius x d) q.2)

def capLocalPositiveLiftPath (n : ℕ) (p : CapSurface x) :
    Path (capLocalNativeBasepoint x d p)
      (capLocalPositiveDeckMap x d n p (capLocalNativeBasepoint x d p)) where
  toFun t := (capContractibleChartPoint x d p,nativeDiskPositiveLiftPath n (capLocalMeridianNormal x d) t)
  continuous_toFun := continuous_const.prodMk (nativeDiskPositiveLiftPath n (capLocalMeridianNormal x d)).continuous
  source' := Prod.ext rfl (nativeDiskPositiveLiftPath n (capLocalMeridianNormal x d)).source
  target' := Prod.ext rfl (nativeDiskPositiveLiftPath n (capLocalMeridianNormal x d)).target

theorem capLocalPositiveLiftPath_projection (n : ℕ) (hn : 0<n) (p : CapSurface x)
    (t : unitInterval) :
    capLocalProductCover x d n p (capLocalPositiveLiftPath x d n p t)=
      capLocalCircleSection x d p (positiveLoop t) := by
  refine Prod.ext ?_ ?_
  · rfl
  have h := nativeDiskPositiveLiftPath_projection n hn (capLocalMeridianNormal x d) t
  rw [capLocalMeridianNormal_cover] at h
  exact h

def capLocalPositiveEndFiber (n : ℕ) (hn : 0<n) (p : CapSurface x) :
    capLocalProductCover x d n p ⁻¹' {capLocalNativeBasepoint x d p} :=
  ⟨capLocalPositiveDeckMap x d n p (capLocalNativeBasepoint x d p),
    (capLocalPositiveDeck_cover x d n hn p _).trans (capLocalProductCover_basepoint x d n p)⟩

theorem capLocalPositive_monodromy (n : ℕ) (hn : 0<n) (p : CapSurface x) :
    (capLocalProductCover_isCovering x d n hn p).monodromy (capLocalPositiveClass x d p).toPath
      (capLocalProductBaseFiber x d n p)=capLocalPositiveEndFiber x d n hn p := by
  apply (capLocalProductCover_isCovering x d n hn p).monodromy_eq_of_map_eq
    (Path.Homotopic.Quotient.mk (capLocalPositiveLiftPath x d n p))
  simp only [capLocalPositiveClass,FundamentalGroup.mapOfEq_apply,positiveClass]
  rw [Path.Homotopic.Quotient.cast_cast]
  change Path.Homotopic.Quotient.mk
      ((capLocalPositiveLiftPath x d n p).map (capLocalProductCover x d n p).continuous)=
    Path.Homotopic.Quotient.mk ((positiveLoop.map (capLocalCircleSection x d p).continuous).cast _ _)
  apply congrArg Path.Homotopic.Quotient.mk
  apply Path.ext
  funext t
  exact capLocalPositiveLiftPath_projection x d n hn p t

theorem capLocalNativeLift_positiveDeck_basepoint (n : ℕ) (hn : 0<n) (p : CapSurface x) :
    capLocalNativeLift x d n p (capLocalPositiveDeckMap x d n p (capLocalNativeBasepoint x d p))=
      capPositiveDeck x d n (capLocalNativeLift x d n p (capLocalNativeBasepoint x d p)) := by
  let hp := capCyclicCoverProjection_isCovering x d n
  let hq := capLocalProductCover_isCovering x d n hn p
  let a := capLocalProductBaseFiber x d n p
  let e := capLocalLiftFiberMap x d n p (capLocalNativeBasepoint x d p) a
  have ht := actualCoverFiberMap_monodromy hp hq (capLocalNativeLift x d n p)
    (capLocalNativePuncturedTube x d p) (capLocalNativeLift_commutes x d n p)
    (capLocalPositiveClass x d p).toPath a
  rw [capLocalPositive_monodromy x d n hn p] at ht
  have hd := capPositiveDeck_monodromy_of_linking_one x d n e
    (FundamentalGroup.map (capLocalNativePuncturedTube x d p) (capLocalNativeBasepoint x d p)
      (capLocalPositiveClass x d p)) (capLocalLinkingCharacter_positive x d p)
  have hd' : hp.monodromy ((capLocalPositiveClass x d p).toPath.map
      (capLocalNativePuncturedTube x d p)) e=
      capPositiveDeckOnFiber x d n
        (capLocalNativePuncturedTube x d p (capLocalNativeBasepoint x d p)) e := by
    simpa only [FundamentalGroup.map_apply] using hd
  exact congrArg (fun z : capCyclicCoverProjection x d n ⁻¹'
    {capLocalNativePuncturedTube x d p (capLocalNativeBasepoint x d p)} => z.val) (ht.symm.trans hd')

theorem capLocalNativeLift_positiveDeck (n : ℕ) (hn : 0<n) (p : CapSurface x)
    (q : CapLocalPuncturedParameters x d p) :
    capLocalNativeLift x d n p (capLocalPositiveDeckMap x d n p q)=
      capPositiveDeck x d n (capLocalNativeLift x d n p q) := by
  letI := capLocalParameters_pathConnected x d p
  let F := (capLocalNativeLift x d n p).comp (capLocalPositiveDeckMap x d n p)
  let G := (capPositiveDeckContinuous x d n).comp (capLocalNativeLift x d n p)
  have hproj : capCyclicCoverProjection x d n ∘ F=capCyclicCoverProjection x d n ∘ G := by
    funext a
    change capCyclicCoverProjection x d n
      (capLocalNativeLift x d n p (capLocalPositiveDeckMap x d n p a))=
        capCyclicCoverProjection x d n (capPositiveDeck x d n (capLocalNativeLift x d n p a))
    rw [capPositiveDeck_projection,capLocalNativeLift_projection,capLocalNativeLift_projection]
    change capLocalNativePuncturedTube x d p
      (capLocalProductCover x d n p (capLocalPositiveDeckMap x d n p a))=
        capLocalNativePuncturedTube x d p (capLocalProductCover x d n p a)
    rw [capLocalPositiveDeck_cover x d n hn p]
  have he := (capCyclicCoverProjection_isCovering x d n).eq_of_comp_eq F.continuous G.continuous
    hproj (capLocalNativeBasepoint x d p) (capLocalNativeLift_positiveDeck_basepoint x d n hn p)
  exact congrFun he q

theorem capLocalNativeCoverHomeomorph_positiveDeck (n : ℕ) (hn : 0<n) (p : CapSurface x)
    (q : CapLocalPuncturedParameters x d p) :
    (capLocalNativeCoverHomeomorph x d n hn p (capLocalPositiveDeckMap x d n p q)).val=
      capPositiveDeck x d n (capLocalNativeCoverHomeomorph x d n hn p q).val :=
  capLocalNativeLift_positiveDeck x d n hn p q

#print axioms capLocalPositive_monodromy
#print axioms capLocalNativeLift_positiveDeck
#print axioms capLocalNativeCoverHomeomorph_positiveDeck
end KnotHolonomy.ContractRevision20261109.SourceCapLocalPositiveDeck
