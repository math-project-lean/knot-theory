import KnotHolonomy.ContractRevision20261109.SourceCapLocalCoverCharacter
import KnotHolonomy.ContractRevision20261109.SourceActualCapCoverLoopKernel

/-!
An ACTUAL unique continuous lift of the SAME local U × q_n normal chart to
the internally constructed original cap covering. All loop obstructions
are discharged by the exact original linking calculation. The original
chart, radius and positive-real basepoint are fixed before n and all loops.
This is not yet the whole-neighborhood homeomorphism or the axis filling.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261109.SourceCapLocalNativeLift
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapPositiveMeridian SourceActualCapMeridianClock
open SourceActualCapComplementConnected SourceActualCapContractibleCharts
open SourceActualCapLocalNativeTube SourceActualCapLocalBaseRetraction
open SourceNativeProductAngleCover SourceNativeDiskRadial SourceCapLocalMeridianWinding
open SourceCapLocalCoverCharacter SourceActualCapCyclicCover SourceActualCapPositiveDeck
open SourceActualCapCoverLoopKernel SourceCoveringLoopCriterion

/-- An explicit path stays inside the same bounded punctured disk. -/
def nativeDiskPath {r : ℝ} (v u : puncturedNativeDisk r) : Path v u :=
  (((PathConnectedSpace.somePath (1 : Circle) (nativeDiskRelativePhase v u)).map
    (nativeDiskCircleSection v).continuous).cast (nativeDiskCircleSection_one v).symm rfl).trans
      ((nativeDiskRadialHomotopy v).evalAt u)

theorem nativeDisk_pathConnected {r : ℝ} (v : puncturedNativeDisk r) :
    PathConnectedSpace (puncturedNativeDisk r) where
  nonempty := ⟨v⟩
  joined a b := ⟨nativeDiskPath a b⟩

theorem nativeDisk_locallyPathConnected (r : ℝ) : LocallyPathConnectedSpace (puncturedNativeDisk r) :=
  (puncturedNativeDisk_isOpen r).locallyPathConnectedSpace

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capLocalParameters_pathConnected (p : CapSurface x) :
    PathConnectedSpace (CapLocalPuncturedParameters x d p) := by
  letI := capContractibleChart_contractible x d p
  letI := nativeDisk_pathConnected (capLocalMeridianNormal x d)
  infer_instance

theorem capLocalParameters_locallyPathConnected (p : CapSurface x) :
    LocallyPathConnectedSpace (CapLocalPuncturedParameters x d p) := by
  letI := capContractibleChart_locallyPathConnected x d p
  letI := nativeDisk_locallyPathConnected (capLocalNativeRadius x d)
  infer_instance

def capLocalLiftBasePath (n : ℕ) (p : CapSurface x) :
    Path (capMeridianBasepoint x d) (capLocalCoveredTube x d n p (capLocalNativeBasepoint x d p)) :=
  letI := sourceCapComplement_pathConnected x d
  PathConnectedSpace.somePath _ _

def capLocalLiftBase (n : ℕ) (p : CapSurface x) :
    capCyclicCoverProjection x d n ⁻¹'
      {capLocalCoveredTube x d n p (capLocalNativeBasepoint x d p)} :=
  (capCyclicCoverProjection_isCovering x d n).monodromy
    (Path.Homotopic.Quotient.mk (capLocalLiftBasePath x d n p)) (capCyclicBasepointFiber x d n)

theorem capLocalMappedLoops_close (n : ℕ) (p : CapSurface x)
    (g : FundamentalGroup (CapLocalPuncturedParameters x d p) (capLocalNativeBasepoint x d p)) :
    (capCyclicCoverProjection_isCovering x d n).monodromy
      (FundamentalGroup.map (capLocalCoveredTube x d n p) (capLocalNativeBasepoint x d p) g).toPath
      (capLocalLiftBase x d n p)=capLocalLiftBase x d n p :=
  (capCyclic_transported_monodromy_fixed_iff x d n (capLocalLiftBasePath x d n p) _).mpr
    (capLocalCoveredTube_linking_modulo x d n p g)

theorem capLocalNativeLift_existsUnique (n : ℕ) (p : CapSurface x) :
    ∃! F : C(CapLocalPuncturedParameters x d p,CapCyclicComplementCover x d n),
      F (capLocalNativeBasepoint x d p)=(capLocalLiftBase x d n p).val ∧
      capCyclicCoverProjection x d n ∘ F=capLocalCoveredTube x d n p := by
  letI := capLocalParameters_pathConnected x d p
  letI := capLocalParameters_locallyPathConnected x d p
  apply existsUnique_lift_of_mapped_loops_close (capCyclicCoverProjection_isCovering x d n)
    (capLocalCoveredTube x d n p) (capLocalNativeBasepoint x d p)
    (capLocalLiftBase x d n p).val (capLocalLiftBase x d n p).property
  exact capLocalMappedLoops_close x d n p

def capLocalNativeLift (n : ℕ) (p : CapSurface x) :
    C(CapLocalPuncturedParameters x d p,CapCyclicComplementCover x d n) :=
  Classical.choose (capLocalNativeLift_existsUnique x d n p)

theorem capLocalNativeLift_spec (n : ℕ) (p : CapSurface x) :
    capLocalNativeLift x d n p (capLocalNativeBasepoint x d p)=(capLocalLiftBase x d n p).val ∧
    capCyclicCoverProjection x d n ∘ capLocalNativeLift x d n p=capLocalCoveredTube x d n p :=
  (Classical.choose_spec (capLocalNativeLift_existsUnique x d n p)).1

theorem capLocalNativeLift_basepoint (n : ℕ) (p : CapSurface x) :
    capLocalNativeLift x d n p (capLocalNativeBasepoint x d p)=(capLocalLiftBase x d n p).val :=
  (capLocalNativeLift_spec x d n p).1

theorem capLocalNativeLift_projection (n : ℕ) (p : CapSurface x)
    (q : CapLocalPuncturedParameters x d p) :
    capCyclicCoverProjection x d n (capLocalNativeLift x d n p q)=capLocalCoveredTube x d n p q :=
  congrFun (capLocalNativeLift_spec x d n p).2 q

theorem capLocalNativeLift_unique (n : ℕ) (p : CapSurface x)
    (F : C(CapLocalPuncturedParameters x d p,CapCyclicComplementCover x d n))
    (hb : F (capLocalNativeBasepoint x d p)=(capLocalLiftBase x d n p).val)
    (hp : capCyclicCoverProjection x d n ∘ F=capLocalCoveredTube x d n p) :
    F=capLocalNativeLift x d n p :=
  (Classical.choose_spec (capLocalNativeLift_existsUnique x d n p)).2 F ⟨hb,hp⟩

theorem capLocalNativeLift_isLocalHomeomorph (n : ℕ) (hn : 0<n) (p : CapSurface x) :
    IsLocalHomeomorph (capLocalNativeLift x d n p) := by
  have hq : IsLocalHomeomorph (capLocalProductCover x d n p) :=
    (nativeProductDiskCover_isCoveringMap (capContractibleChart x d p) n hn
      (capLocalNativeRadius x d)).isLocalHomeomorph
  have ht := (capLocalNativePuncturedTube_isOpenEmbedding x d p).isLocalHomeomorph.comp hq
  have hc : IsLocalHomeomorph (capCyclicCoverProjection x d n ∘ capLocalNativeLift x d n p) := by
    rw [(capLocalNativeLift_spec x d n p).2]
    exact ht
  exact hc.of_comp (capCyclicCoverProjection_isCovering x d n).isLocalHomeomorph
    (capLocalNativeLift x d n p).continuous

#print axioms capLocalMappedLoops_close
#print axioms capLocalNativeLift_existsUnique
#print axioms capLocalNativeLift_projection
#print axioms capLocalNativeLift_isLocalHomeomorph
end KnotHolonomy.ContractRevision20261109.SourceCapLocalNativeLift
