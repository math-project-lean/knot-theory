import KnotHolonomy.ContractRevision20261109.SourceCapLocalChartOverlap

/-!
The transition between ACTUAL local cap-cover charts is a rotation by a
locally constant Fin n-valued function of the cap point, on the ENTIRE
punctured disk. The index is read from an actual fixed-radius fibre;
normal connectedness and actual covering-lift uniqueness supply its
independence of the normal vector. There is no global phase-root choice.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Filter Topology
namespace KnotHolonomy.ContractRevision20261109.SourceCapLocalTransitionIndex
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapContractibleCharts SourceActualCapLocalNativeTube SourceActualCapLocalBaseRetraction
open SourceNativeProductAngleCover SourceCapLocalCoverCharacter SourceCapLocalNativeLift
open SourceCapLocalNativeEquivalence SourceActualCapCyclicCover SourceCapLocalChartOverlap
open SourceNativeDiskFibers SourceNativeAngleCoverDeck SourceFiniteFourier
open SourceCapLocalMeridianWinding SourceActualCapNativeCoverTransition

def nativeDiskDeckPowerMap (n : ℕ) (i : Fin n) (r : ℝ) :
    C(puncturedNativeDisk r,puncturedNativeDisk r) where
  toFun v := nativeDiskDeckPoint n i v
  continuous_toFun := (Complex.orthonormalBasisOneI.repr.continuous.comp
    (continuous_const.mul (Complex.orthonormalBasisOneI.repr.symm.continuous.comp
      continuous_subtype_val))).subtype_mk _

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capLocalTransitionReferenceFiber (n : ℕ) (hn : 0<n) (p q : CapSurface x) :
    C(capLocalChartOverlap x d p q,
      nativeDiskCover n (capLocalNativeRadius x d) ⁻¹'
        {nativeDiskCover n (capLocalNativeRadius x d) (capLocalMeridianNormal x d)}) where
  toFun u := ⟨capLocalNormalTransition x d n hn p q (u,capLocalMeridianNormal x d),
    (capLocalPuncturedTransition_projection x d n hn p q (u,capLocalMeridianNormal x d)).2⟩
  continuous_toFun := ((capLocalNormalTransition x d n hn p q).continuous.comp
    (continuous_id.prodMk continuous_const)).subtype_mk _

def capLocalTransitionIndex (n : ℕ) (hn : 0<n) (p q : CapSurface x)
    (u : capLocalChartOverlap x d p q) : Fin n :=
  (nativeDiskFiberOverCoverEquiv n hn (capLocalNativeRadius x d) (capLocalMeridianNormal x d)).symm
    (capLocalTransitionReferenceFiber x d n hn p q u)

theorem capLocalTransitionIndex_continuous (n : ℕ) (hn : 0<n) (p q : CapSurface x) :
    Continuous (capLocalTransitionIndex x d n hn p q) := by
  let e := nativeDiskFiberOverCoverEquiv n hn (capLocalNativeRadius x d) (capLocalMeridianNormal x d)
  letI : Finite (nativeDiskCover n (capLocalNativeRadius x d) ⁻¹'
      {nativeDiskCover n (capLocalNativeRadius x d) (capLocalMeridianNormal x d)}) :=
    Finite.of_equiv (Fin n) e
  have hc : Continuous e.symm := continuous_of_discreteTopology
  exact hc.comp (capLocalTransitionReferenceFiber x d n hn p q).continuous

theorem capLocalTransitionIndex_eventually_eq (n : ℕ) (hn : 0<n) (p q : CapSurface x)
    (u : capLocalChartOverlap x d p q) :
    ∀ᶠ v in 𝓝 u, capLocalTransitionIndex x d n hn p q v=capLocalTransitionIndex x d n hn p q u := by
  have h : {capLocalTransitionIndex x d n hn p q u}∈𝓝 (capLocalTransitionIndex x d n hn p q u) :=
    (isOpen_discrete _).mem_nhds (by simp)
  exact (capLocalTransitionIndex_continuous x d n hn p q).continuousAt h

theorem capLocalTransitionIndex_reference (n : ℕ) (hn : 0<n) (p q : CapSurface x)
    (u : capLocalChartOverlap x d p q) :
    capLocalNormalTransition x d n hn p q (u,capLocalMeridianNormal x d)=
      nativeDiskDeckPoint n (capLocalTransitionIndex x d n hn p q u) (capLocalMeridianNormal x d) := by
  have h := (nativeDiskFiberOverCoverEquiv n hn (capLocalNativeRadius x d)
    (capLocalMeridianNormal x d)).apply_symm_apply (capLocalTransitionReferenceFiber x d n hn p q u)
  exact (congrArg (fun v : nativeDiskCover n (capLocalNativeRadius x d) ⁻¹'
    {nativeDiskCover n (capLocalNativeRadius x d) (capLocalMeridianNormal x d)} => v.val) h).symm

theorem capLocalTransitionIndex_all_normal (n : ℕ) (hn : 0<n) (p q : CapSurface x)
    (u : capLocalChartOverlap x d p q) (v : puncturedNativeDisk (capLocalNativeRadius x d)) :
    capLocalNormalTransition x d n hn p q (u,v)=
      nativeDiskDeckPoint n (capLocalTransitionIndex x d n hn p q u) v := by
  letI := nativeDisk_pathConnected (capLocalMeridianNormal x d)
  let i := capLocalTransitionIndex x d n hn p q u
  let F : C(puncturedNativeDisk (capLocalNativeRadius x d),CapCyclicComplementCover x d n) :=
    (capLocalNativeLift x d n p).comp
      ⟨fun w => (capLocalOverlapLeft x d p q u,w),continuous_const.prodMk continuous_id⟩
  let G : C(puncturedNativeDisk (capLocalNativeRadius x d),CapCyclicComplementCover x d n) :=
    (capLocalNativeLift x d n q).comp
      ⟨fun w => (capLocalOverlapRight x d p q u,nativeDiskDeckPowerMap n i (capLocalNativeRadius x d) w),
        continuous_const.prodMk (nativeDiskDeckPowerMap n i (capLocalNativeRadius x d)).continuous⟩
  have hproj : capCyclicCoverProjection x d n ∘ F=capCyclicCoverProjection x d n ∘ G := by
    funext w
    change capCyclicCoverProjection x d n
        (capLocalNativeLift x d n p (capLocalOverlapLeft x d p q u,w))=
      capCyclicCoverProjection x d n
        (capLocalNativeLift x d n q (capLocalOverlapRight x d p q u,nativeDiskDeckPoint n i w))
    rw [capLocalNativeLift_projection,capLocalNativeLift_projection]
    apply (capLocalNativePuncturedTube_eq_iff x d p q _ _).mpr
    refine ⟨rfl,?_⟩
    exact Subtype.ext (nativeDeckPower_cover n hn i w.val).symm
  have hbase : F (capLocalMeridianNormal x d)=G (capLocalMeridianNormal x d) := by
    have h := capLocalNormalTransition_lift x d n hn p q (u,capLocalMeridianNormal x d)
    rw [capLocalTransitionIndex_reference x d n hn p q u] at h
    exact h.symm
  have he := (capCyclicCoverProjection_isCovering x d n).eq_of_comp_eq
    F.continuous G.continuous hproj (capLocalMeridianNormal x d) hbase
  have hl := (capLocalNormalTransition_lift x d n hn p q (u,v)).trans (congrFun he v)
  exact congrArg Prod.snd (capLocalNativeLift_injective x d n hn q hl)

#print axioms capLocalTransitionIndex_continuous
#print axioms capLocalTransitionIndex_eventually_eq
#print axioms capLocalTransitionIndex_all_normal
end KnotHolonomy.ContractRevision20261109.SourceCapLocalTransitionIndex
