import KnotHolonomy.ContractRevision20261109.SourceCapLocalNativeEquivalence

/-!
The literal axis-filled carrier of the SAME actual SOURCE cap covering:
keep every existing unbranched-cover point and add one point for each
actual cap point. The local maps use the already proved whole punctured
covering homeomorphisms and send zero to that same cap point. This module
does not yet assert a topology, smooth atlas, compactness or an operator.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology Metric
namespace KnotHolonomy.ContractRevision20261109.SourceCapBranchedCarrier
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapContractibleCharts SourceActualCapLocalNativeTube SourceActualCapLocalBaseRetraction
open SourceNativeProductAngleCover SourceCapLocalCoverCharacter SourceCapLocalNativeLift
open SourceCapLocalNativeEquivalence SourceActualCapCyclicCover
open SourceNativeAngleCoverTopology
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def CapFilledCarrier (n : ℕ) := CapCyclicComplementCover x d n ⊕ CapSurface x

def capCoverInclusion (n : ℕ) (e : CapCyclicComplementCover x d n) : CapFilledCarrier x d n :=
  Sum.inl e

def capBranchInclusion (n : ℕ) (p : CapSurface x) : CapFilledCarrier x d n := Sum.inr p

theorem capCoverInclusion_injective (n : ℕ) : Injective (capCoverInclusion x d n) := Sum.inl_injective
theorem capBranchInclusion_injective (n : ℕ) : Injective (capBranchInclusion x d n) := Sum.inr_injective

theorem capCoverInclusion_ne_branch (n : ℕ) (e : CapCyclicComplementCover x d n) (p : CapSurface x) :
    capCoverInclusion x d n e≠capBranchInclusion x d n p := Sum.inl_ne_inr

abbrev CapFullChartDomain (p : CapSurface x) :=
  capContractibleChart x d p × ball (0 : E2) (capLocalNativeRadius x d)

def capFullChartMap (n : ℕ) (p : CapSurface x) (a : CapFullChartDomain x d p) : CapFilledCarrier x d n :=
  if h : a.2.val=0 then capBranchInclusion x d n a.1.val
  else capCoverInclusion x d n
    (capLocalNativeLift x d n p (a.1,⟨a.2.val,h,by simpa only [mem_ball,dist_zero_right] using a.2.property⟩))

theorem capFullChartMap_axis (n : ℕ) (p : CapSurface x) (u : capContractibleChart x d p) :
    capFullChartMap x d n p (u,⟨0,mem_ball_self (capLocalNativeRadius_pos x d)⟩)=
      capBranchInclusion x d n u.val := by
  unfold capFullChartMap
  rw [dif_pos rfl]

theorem capFullChartMap_puncture (n : ℕ) (p : CapSurface x) (a : CapLocalPuncturedParameters x d p) :
    capFullChartMap x d n p (capLocalNativePunctureInclude x d p a)=
      capCoverInclusion x d n (capLocalNativeLift x d n p a) := by
  unfold capFullChartMap
  rw [dif_neg (show (capLocalNativePunctureInclude x d p a).2.val≠0 from a.2.property.1)]
  apply congrArg (capCoverInclusion x d n)
  apply congrArg (capLocalNativeLift x d n p)
  exact Prod.ext rfl (Subtype.ext rfl)

theorem capFullChartMap_injective (n : ℕ) (hn : 0<n) (p : CapSurface x) :
    Injective (capFullChartMap x d n p) := by
  intro a b hab
  by_cases ha : a.2.val=0
  · by_cases hb : b.2.val=0
    · simp only [capFullChartMap,dif_pos ha,dif_pos hb] at hab
      exact Prod.ext (Subtype.ext (capBranchInclusion_injective x d n hab))
        (Subtype.ext (ha.trans hb.symm))
    · simp only [capFullChartMap,dif_pos ha,dif_neg hb] at hab
      exact False.elim (capCoverInclusion_ne_branch x d n _ _ hab.symm)
  · by_cases hb : b.2.val=0
    · simp only [capFullChartMap,dif_neg ha,dif_pos hb] at hab
      exact False.elim (capCoverInclusion_ne_branch x d n _ _ hab)
    · simp only [capFullChartMap,dif_neg ha,dif_neg hb] at hab
      have h := capLocalNativeLift_injective x d n hn p (capCoverInclusion_injective x d n hab)
      exact Prod.ext (congrArg (fun z : CapLocalPuncturedParameters x d p => z.1) h)
        (Subtype.ext (congrArg (fun z : CapLocalPuncturedParameters x d p => z.2.val) h))

def capAxisPointInBall (p : CapSurface x) : ClosedBall4 :=
  (sourceCap x d).ballMap p

theorem capAxisPointInBall_value (p : CapSurface x) :
    (capAxisPointInBall x d p).val=(sourceCap x d).map p := rfl

def capBranchedProjection (n : ℕ) : CapFilledCarrier x d n → ClosedBall4 :=
  Sum.elim (fun e => (capCyclicCoverProjection x d n e).val) (capAxisPointInBall x d)

theorem capBranchedProjection_cover (n : ℕ) (e : CapCyclicComplementCover x d n) :
    capBranchedProjection x d n (capCoverInclusion x d n e)=(capCyclicCoverProjection x d n e).val := rfl

theorem capBranchedProjection_axis (n : ℕ) (p : CapSurface x) :
    (capBranchedProjection x d n (capBranchInclusion x d n p)).val=(sourceCap x d).map p :=
  capAxisPointInBall_value x d p

def nativeFullDiskCover (n : ℕ) (r : ℝ) : C(ball (0 : E2) r,ball (0 : E2) r) where
  toFun v := ⟨coverMap n v.val,by simpa only [mem_ball,dist_zero_right,coverMap_norm] using v.property⟩
  continuous_toFun := ((actualAngleCover_continuous n).comp continuous_subtype_val).subtype_mk _

def capFullLocalProductCover (n : ℕ) (p : CapSurface x) :
    C(CapFullChartDomain x d p,CapFullChartDomain x d p) where
  toFun a := (a.1,nativeFullDiskCover n (capLocalNativeRadius x d) a.2)
  continuous_toFun := continuous_fst.prodMk
    ((nativeFullDiskCover n (capLocalNativeRadius x d)).continuous.comp continuous_snd)

theorem capBranchedProjection_chart (n : ℕ) (p : CapSurface x) (a : CapFullChartDomain x d p) :
    capBranchedProjection x d n (capFullChartMap x d n p a)=
      capLocalNativeTube x d p (capFullLocalProductCover x d n p a) := by
  by_cases ha : a.2.val=0
  · simp only [capFullChartMap,dif_pos ha]
    apply Subtype.ext
    rw [capBranchedProjection_axis]
    have hv : nativeFullDiskCover n (capLocalNativeRadius x d) a.2=
        ⟨0,mem_ball_self (capLocalNativeRadius_pos x d)⟩ := by
      apply Subtype.ext
      change coverMap n a.2.val=0
      rw [ha,actualAngleCover_zero]
    change (sourceCap x d).map a.1.val=
      (capLocalNativeTube x d p (a.1,nativeFullDiskCover n (capLocalNativeRadius x d) a.2)).val
    rw [hv,capLocalNativeTube_axis]
  · simp only [capFullChartMap,dif_neg ha,capBranchedProjection_cover]
    exact congrArg (fun z : SourceCapComplement x d => z.val)
      (capLocalNativeLift_projection x d n p
        (a.1,⟨a.2.val,ha,by simpa only [mem_ball,dist_zero_right] using a.2.property⟩))

theorem capBranchedProjection_divisor_iff (n : ℕ) (z : CapFilledCarrier x d n) :
    (capBranchedProjection x d n z).val∈sourceCapDivisor x d ↔ z∈range (capBranchInclusion x d n) := by
  cases z with
  | inl e =>
      constructor
      · intro h
        exact False.elim ((capCyclicCoverProjection x d n e).property h)
      · rintro ⟨p,hp⟩
        exact False.elim (capCoverInclusion_ne_branch x d n e p hp.symm)
  | inr p =>
      constructor
      · intro _;exact ⟨p,rfl⟩
      · intro _
        change (sourceCap x d).map p∈sourceCapDivisor x d
        exact mem_range_self p

#print axioms capFullChartMap_injective
#print axioms capBranchedProjection_chart
#print axioms capBranchedProjection_divisor_iff
end KnotHolonomy.ContractRevision20261109.SourceCapBranchedCarrier
