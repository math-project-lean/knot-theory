import KnotHolonomy.ContractRevision20261109.SourceCapBranchedTopology
import KnotHolonomy.ContractRevision20261109.SourceCapFullDiskTransition

/-!
Every ACTUAL full native disk chart is an open embedding into the SAME
filled carrier with its constructed final topology. The proof uses the
actual cross-chart transition and the existing unbranched-cover open
embedding, rather than assuming a gluing or chart conclusion.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology Metric
namespace KnotHolonomy.ContractRevision20261109.SourceCapFilledChartEmbedding
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapContractibleCharts SourceActualCapLocalNativeTube SourceActualCapLocalBaseRetraction
open SourceCapLocalNativeLift SourceActualCapCyclicCover SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceCapLocalChartOverlap SourceCapFullDiskTransition

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capLocalNativeTube_eq_iff (p q : CapSurface x)
    (a : CapFullChartDomain x d p) (b : CapFullChartDomain x d q) :
    capLocalNativeTube x d p a=capLocalNativeTube x d q b ↔ a.1.val=b.1.val ∧ a.2=b.2 := by
  constructor
  · intro h
    have h₁ := (capNativeNormalForward_isOpenEmbedding x d).injective h
    have h₂ := congrArg (fun z : capNativeNormalDomain x d => z.val) h₁
    exact ⟨congrArg Prod.fst h₂,Subtype.ext (congrArg Prod.snd h₂)⟩
  · rintro ⟨h₁,h₂⟩
    apply congrArg (capNativeNormalForward x d)
    apply Subtype.ext
    exact Prod.ext h₁ (congrArg (fun v : ball (0 : E2) (capLocalNativeRadius x d) => v.val) h₂)

theorem capFullChartMap_eq_base (n : ℕ) (p q : CapSurface x)
    (a : CapFullChartDomain x d p) (b : CapFullChartDomain x d q)
    (h : capFullChartMap x d n p a=capFullChartMap x d n q b) : a.1.val=b.1.val := by
  have he := congrArg (capBranchedProjection x d n) h
  rw [capBranchedProjection_chart,capBranchedProjection_chart] at he
  exact ((capLocalNativeTube_eq_iff x d p q _ _).mp he).1

def capFullOverlapLeft (p q : CapSurface x) :
    C(capLocalChartOverlap x d p q × ball (0 : E2) (capLocalNativeRadius x d),CapFullChartDomain x d p) where
  toFun a := (capLocalOverlapLeft x d p q a.1,a.2)
  continuous_toFun := ((capLocalOverlapLeft x d p q).continuous.comp continuous_fst).prodMk continuous_snd

theorem capFullOverlapLeft_isOpenEmbedding (p q : CapSurface x) :
    IsOpenEmbedding (capFullOverlapLeft x d p q) := by
  have h : IsOpenEmbedding (fun u : capLocalChartOverlap x d p q => u.val) :=
    (capLocalChartOverlap_isOpen x d p q).isOpenEmbedding_subtypeVal
  have hl : IsOpenEmbedding (capLocalOverlapLeft x d p q) := by
    apply IsOpenEmbedding.of_continuous_injective_isOpenMap (capLocalOverlapLeft x d p q).continuous
    · intro a b he
      exact Subtype.ext (congrArg (fun u : capContractibleChart x d p => u.val) he)
    · exact h.isOpenMap.codRestrict _
  exact hl.prodMap (Homeomorph.refl (ball (0 : E2) (capLocalNativeRadius x d))).isOpenEmbedding

def capFullTransitionToRight (n : ℕ) (hn : 0<n) (p q : CapSurface x) :
    C(capLocalChartOverlap x d p q × ball (0 : E2) (capLocalNativeRadius x d),CapFullChartDomain x d q) where
  toFun a := (capLocalOverlapRight x d p q a.1,(capFullDiskTransition x d n hn p q a).2)
  continuous_toFun := ((capLocalOverlapRight x d p q).continuous.comp continuous_fst).prodMk
    (continuous_snd.comp (capFullDiskTransition x d n hn p q).continuous)

theorem capFullTransitionToRight_chart (n : ℕ) (hn : 0<n) (p q : CapSurface x)
    (a : capLocalChartOverlap x d p q × ball (0 : E2) (capLocalNativeRadius x d)) :
    capFullChartMap x d n q (capFullTransitionToRight x d n hn p q a)=
      capFullChartMap x d n p (capFullOverlapLeft x d p q a) :=
  capFullDiskTransition_chart x d n hn p q a.1 a.2

theorem capCover_preimage_fullChart_image (n : ℕ) (p : CapSurface x)
    (V : Set (CapFullChartDomain x d p)) :
    capCoverInclusion x d n ⁻¹' (capFullChartMap x d n p '' V)=
      capLocalNativeLift x d n p '' (capLocalNativePunctureInclude x d p ⁻¹' V) := by
  ext e
  constructor
  · rintro ⟨a,ha,h⟩
    by_cases hz : a.2.val=0
    · have hφ : capFullChartMap x d n p a=capBranchInclusion x d n a.1.val := by
        unfold capFullChartMap
        rw [dif_pos hz]
      exact False.elim (capCoverInclusion_ne_branch x d n e a.1.val (h.symm.trans hφ))
    · let w : CapLocalPuncturedParameters x d p :=
        (a.1,⟨a.2.val,hz,by simpa only [mem_ball,dist_zero_right] using a.2.property⟩)
      have hw : capLocalNativePunctureInclude x d p w=a := Prod.ext rfl (Subtype.ext rfl)
      have he : capLocalNativeLift x d n p w=e :=
        capCoverInclusion_injective x d n ((capFullChartMap_puncture x d n p w).symm.trans
          ((congrArg (capFullChartMap x d n p) hw).trans h))
      refine ⟨w,?_,he⟩
      change capLocalNativePunctureInclude x d p w∈V
      rw [hw]
      exact ha
  · rintro ⟨w,hw,he⟩
    exact ⟨capLocalNativePunctureInclude x d p w,hw,
      (capFullChartMap_puncture x d n p w).trans (congrArg (capCoverInclusion x d n) he)⟩

theorem capFullChart_cross_preimage_image (n : ℕ) (hn : 0<n) (p q : CapSurface x)
    (V : Set (CapFullChartDomain x d p)) :
    capFullChartMap x d n q ⁻¹' (capFullChartMap x d n p '' V)=
      capFullOverlapLeft x d q p '' (capFullTransitionToRight x d n hn q p ⁻¹' V) := by
  ext a
  constructor
  · rintro ⟨b,hb,he⟩
    have hu : a.1.val∈capContractibleChart x d p :=
      (capFullChartMap_eq_base x d n p q b a he) ▸ b.1.property
    let u : capLocalChartOverlap x d q p := ⟨a.1.val,a.1.property,hu⟩
    let z : capLocalChartOverlap x d q p × ball (0 : E2) (capLocalNativeRadius x d) := (u,a.2)
    have hz : capFullOverlapLeft x d q p z=a := Prod.ext (Subtype.ext rfl) rfl
    have ht : capFullTransitionToRight x d n hn q p z=b :=
      capFullChartMap_injective x d n hn p ((capFullTransitionToRight_chart x d n hn q p z).trans
        ((congrArg (capFullChartMap x d n q) hz).trans he.symm))
    refine ⟨z,?_,hz⟩
    change capFullTransitionToRight x d n hn q p z∈V
    rw [ht]
    exact hb
  · rintro ⟨z,hz,rfl⟩
    exact ⟨capFullTransitionToRight x d n hn q p z,hz,capFullTransitionToRight_chart x d n hn q p z⟩

theorem capFullChartMap_isOpenMap (n : ℕ) (hn : 0<n) (p : CapSurface x) :
    IsOpenMap (capFullChartMap x d n p) := by
  intro V hV
  apply (capFilled_isOpen_iff x d n _).mpr
  constructor
  · rw [capCover_preimage_fullChart_image]
    exact (capLocalNativeLift_isLocalHomeomorph x d n hn p).isOpenMap _
      (hV.preimage (capLocalNativePunctureInclude x d p).continuous)
  · intro q
    rw [capFullChart_cross_preimage_image x d n hn p q V]
    exact (capFullOverlapLeft_isOpenEmbedding x d q p).isOpenMap _
      (hV.preimage (capFullTransitionToRight x d n hn q p).continuous)

theorem capFullChartMap_isOpenEmbedding (n : ℕ) (hn : 0<n) (p : CapSurface x) :
    IsOpenEmbedding (capFullChartMap x d n p) :=
  .of_continuous_injective_isOpenMap (capFullChartMap_continuous x d n p)
    (capFullChartMap_injective x d n hn p) (capFullChartMap_isOpenMap x d n hn p)

def capFullChartHomeomorph (n : ℕ) (hn : 0<n) (p : CapSurface x) :
    CapFullChartDomain x d p ≃ₜ range (capFullChartMap x d n p) :=
  (capFullChartMap_isOpenEmbedding x d n hn p).isEmbedding.toHomeomorph

theorem capFullChartImage_isOpen (n : ℕ) (hn : 0<n) (p : CapSurface x) :
    IsOpen (range (capFullChartMap x d n p)) :=
  (capFullChartMap_isOpenEmbedding x d n hn p).isOpen_range

theorem capBranchPoint_mem_fullChart (n : ℕ) (p : CapSurface x) :
    capBranchInclusion x d n p∈range (capFullChartMap x d n p) :=
  ⟨(capContractibleChartPoint x d p,⟨0,mem_ball_self (capLocalNativeRadius_pos x d)⟩),
    capFullChartMap_axis x d n p (capContractibleChartPoint x d p)⟩

#print axioms capFullChart_cross_preimage_image
#print axioms capFullChartMap_isOpenEmbedding
#print axioms capFullChartHomeomorph
end KnotHolonomy.ContractRevision20261109.SourceCapFilledChartEmbedding
