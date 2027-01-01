import KnotHolonomy.ContractRevision20261109.SourceCapLocalTransitionIndex
import KnotHolonomy.ContractRevision20261109.SourceCapBranchedCarrier
import KnotHolonomy.ContractRevision20261109.SourceCapLocalPositiveDeck

/-!
Actual local cap-cover transitions extend across the ENTIRE normal disk,
including its zero. The extension is the internally supplied locally
constant unit deck rotation, with its literal inverse. The filled chart
maps agree, and the original positive deck acts on every filled chart by
the same positive native rotation. Smoothness/atlas topology are separate.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Filter Topology Metric
namespace KnotHolonomy.ContractRevision20261109.SourceCapFullDiskTransition
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapContractibleCharts SourceActualCapLocalNativeTube SourceActualCapLocalBaseRetraction
open SourceNativeProductAngleCover SourceCapLocalNativeLift SourceCapLocalNativeEquivalence
open SourceCapLocalChartOverlap SourceCapLocalTransitionIndex SourceCapBranchedCarrier
open SourceNativeDiskFibers SourceNativeAngleCoverDeck SourceFiniteFourier
open SourceActualCapNativeCoverTransition SourceActualCapCyclicCover SourceActualCapPositiveDeck
open SourceNativeDiskPositiveLift SourceCapLocalPositiveDeck

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capTransitionPhase (n : ℕ) (hn : 0<n) (p q : CapSurface x) :
    C(capLocalChartOverlap x d p q,ℂ) where
  toFun u := (deckRoot n)^(capLocalTransitionIndex x d n hn p q u).val
  continuous_toFun := (continuous_of_discreteTopology :
    Continuous (fun i : Fin n => (deckRoot n)^i.val)).comp
      (capLocalTransitionIndex_continuous x d n hn p q)

theorem capTransitionPhase_norm (n : ℕ) (hn : 0<n) (p q : CapSurface x)
    (u : capLocalChartOverlap x d p q) : ‖capTransitionPhase x d n hn p q u‖=1 := by
  change ‖(deckRoot n)^(capLocalTransitionIndex x d n hn p q u).val‖=1
  rw [norm_pow,positiveDeckRoot_norm,one_pow]

theorem capTransitionPhase_ne_zero (n : ℕ) (hn : 0<n) (p q : CapSurface x)
    (u : capLocalChartOverlap x d p q) : capTransitionPhase x d n hn p q u≠0 := by
  intro h
  have he := capTransitionPhase_norm x d n hn p q u
  rw [h,norm_zero] at he
  exact zero_ne_one he

def nativeFullDiskRotation (a : ℂ) (ha : ‖a‖=1) (r : ℝ) (v : ball (0 : E2) r) :
    ball (0 : E2) r :=
  ⟨nativeNormalRotation a v.val,by
    rw [mem_ball,dist_zero_right,nativeNormalRotation_norm a ha]
    simpa only [mem_ball,dist_zero_right] using v.property⟩

theorem capTransitionPhase_inv_norm (n : ℕ) (hn : 0<n) (p q : CapSurface x)
    (u : capLocalChartOverlap x d p q) : ‖(capTransitionPhase x d n hn p q u)⁻¹‖=1 := by
  rw [norm_inv,capTransitionPhase_norm x d n hn p q u,inv_one]

def capFullDiskTransition (n : ℕ) (hn : 0<n) (p q : CapSurface x) :
    (capLocalChartOverlap x d p q × ball (0 : E2) (capLocalNativeRadius x d)) ≃ₜ
      (capLocalChartOverlap x d p q × ball (0 : E2) (capLocalNativeRadius x d)) where
  toFun a := (a.1,nativeFullDiskRotation (capTransitionPhase x d n hn p q a.1)
    (capTransitionPhase_norm x d n hn p q a.1) (capLocalNativeRadius x d) a.2)
  invFun a := (a.1,nativeFullDiskRotation (capTransitionPhase x d n hn p q a.1)⁻¹
    (capTransitionPhase_inv_norm x d n hn p q a.1) (capLocalNativeRadius x d) a.2)
  left_inv a := Prod.ext rfl (Subtype.ext (nativeNormalRotation_inverse_left _
    (capTransitionPhase_ne_zero x d n hn p q a.1) a.2.val))
  right_inv a := Prod.ext rfl (Subtype.ext (nativeNormalRotation_inverse_right _
    (capTransitionPhase_ne_zero x d n hn p q a.1) a.2.val))
  continuous_toFun := continuous_fst.prodMk ((Complex.orthonormalBasisOneI.repr.continuous.comp
    (((capTransitionPhase x d n hn p q).continuous.comp continuous_fst).mul
      (Complex.orthonormalBasisOneI.repr.symm.continuous.comp
        (continuous_subtype_val.comp continuous_snd)))).subtype_mk _)
  continuous_invFun := continuous_fst.prodMk ((Complex.orthonormalBasisOneI.repr.continuous.comp
    ((((capTransitionPhase x d n hn p q).continuous.comp continuous_fst).inv₀
      (fun a => capTransitionPhase_ne_zero x d n hn p q a.1)).mul
      (Complex.orthonormalBasisOneI.repr.symm.continuous.comp
        (continuous_subtype_val.comp continuous_snd)))).subtype_mk _)

theorem capFullDiskTransition_base (n : ℕ) (hn : 0<n) (p q : CapSurface x)
    (a : capLocalChartOverlap x d p q × ball (0 : E2) (capLocalNativeRadius x d)) :
    (capFullDiskTransition x d n hn p q a).1=a.1 := rfl

theorem capFullDiskTransition_axis (n : ℕ) (hn : 0<n) (p q : CapSurface x)
    (u : capLocalChartOverlap x d p q) :
    capFullDiskTransition x d n hn p q (u,⟨0,mem_ball_self (capLocalNativeRadius_pos x d)⟩)=
      (u,⟨0,mem_ball_self (capLocalNativeRadius_pos x d)⟩) :=
  Prod.ext rfl (Subtype.ext (map_zero _))

theorem capFullDiskTransition_puncture (n : ℕ) (hn : 0<n) (p q : CapSurface x)
    (u : capLocalChartOverlap x d p q) (v : puncturedNativeDisk (capLocalNativeRadius x d)) :
    (capFullDiskTransition x d n hn p q (u,nativePuncturedDiskInclude _ v)).2=
      nativePuncturedDiskInclude _ (nativeDiskDeckPoint n (capLocalTransitionIndex x d n hn p q u) v) := rfl

theorem capFullDiskTransition_chart (n : ℕ) (hn : 0<n) (p q : CapSurface x)
    (u : capLocalChartOverlap x d p q) (v : ball (0 : E2) (capLocalNativeRadius x d)) :
    capFullChartMap x d n q
        (capLocalOverlapRight x d p q u,(capFullDiskTransition x d n hn p q (u,v)).2)=
      capFullChartMap x d n p (capLocalOverlapLeft x d p q u,v) := by
  by_cases hv : v.val=0
  · have he : v=⟨0,mem_ball_self (capLocalNativeRadius_pos x d)⟩ := Subtype.ext hv
    rw [he,capFullDiskTransition_axis x d n hn p q u]
    simp only [capFullChartMap_axis]
    rfl
  · let w : puncturedNativeDisk (capLocalNativeRadius x d) :=
      ⟨v.val,hv,by simpa only [mem_ball,dist_zero_right] using v.property⟩
    have hw : nativePuncturedDiskInclude (capLocalNativeRadius x d) w=v := Subtype.ext rfl
    rw [←hw,capFullDiskTransition_puncture x d n hn p q u w]
    have h := capLocalNormalTransition_lift x d n hn p q (u,w)
    rw [capLocalTransitionIndex_all_normal x d n hn p q u w] at h
    calc
      _=capCoverInclusion x d n (capLocalNativeLift x d n q
          (capLocalOverlapRight x d p q u,nativeDiskDeckPoint n (capLocalTransitionIndex x d n hn p q u) w)) :=
        capFullChartMap_puncture x d n q _
      _=capCoverInclusion x d n (capLocalNativeLift x d n p (capLocalOverlapLeft x d p q u,w)) :=
        congrArg (capCoverInclusion x d n) h
      _=_ := (capFullChartMap_puncture x d n p _).symm

def capFilledPositiveDeck (n : ℕ) : CapFilledCarrier x d n → CapFilledCarrier x d n :=
  Sum.map (capPositiveDeck x d n) id

theorem capFilledPositiveDeck_axis (n : ℕ) (p : CapSurface x) :
    capFilledPositiveDeck x d n (capBranchInclusion x d n p)=capBranchInclusion x d n p := rfl

def nativeFullDiskPositiveDeck (n : ℕ) (r : ℝ) (v : ball (0 : E2) r) : ball (0 : E2) r :=
  ⟨nativeNormalRotation (deckRoot n) v.val,by
    simpa only [mem_ball,dist_zero_right,nativeNormalRotation_norm _ (positiveDeckRoot_norm n)] using v.property⟩

theorem nativeFullDiskPositiveDeck_axis (n : ℕ) (r : ℝ) (hr : 0<r) :
    nativeFullDiskPositiveDeck n r ⟨0,mem_ball_self hr⟩=⟨0,mem_ball_self hr⟩ :=
  Subtype.ext (map_zero _)

theorem capFilledPositiveDeck_chart (n : ℕ) (hn : 0<n) (p : CapSurface x)
    (u : capContractibleChart x d p) (v : ball (0 : E2) (capLocalNativeRadius x d)) :
    capFilledPositiveDeck x d n (capFullChartMap x d n p (u,v))=
      capFullChartMap x d n p (u,nativeFullDiskPositiveDeck n (capLocalNativeRadius x d) v) := by
  by_cases hv : v.val=0
  · have he : v=⟨0,mem_ball_self (capLocalNativeRadius_pos x d)⟩ := Subtype.ext hv
    rw [he,nativeFullDiskPositiveDeck_axis n (capLocalNativeRadius x d) (capLocalNativeRadius_pos x d)]
    simp only [capFullChartMap_axis,capFilledPositiveDeck_axis]
  · let w : puncturedNativeDisk (capLocalNativeRadius x d) :=
      ⟨v.val,hv,by simpa only [mem_ball,dist_zero_right] using v.property⟩
    have hw : nativePuncturedDiskInclude (capLocalNativeRadius x d) w=v := Subtype.ext rfl
    rw [←hw]
    change capFilledPositiveDeck x d n
        (capFullChartMap x d n p (capLocalNativePunctureInclude x d p (u,w)))=
      capFullChartMap x d n p (capLocalNativePunctureInclude x d p
        (u,nativeDiskPositiveDeck n (capLocalNativeRadius x d) w))
    rw [capFullChartMap_puncture,capFullChartMap_puncture]
    apply congrArg (capCoverInclusion x d n)
    exact (capLocalNativeLift_positiveDeck x d n hn p (u,w)).symm

#print axioms capFullDiskTransition
#print axioms capFullDiskTransition_chart
#print axioms capFilledPositiveDeck_chart
end KnotHolonomy.ContractRevision20261109.SourceCapFullDiskTransition
