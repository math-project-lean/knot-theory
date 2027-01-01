import KnotHolonomy.ContractRevision20261109.SourceCapFilledChartEmbedding

/-!
Every actual full-disk chart is the ENTIRE inverse image of the same base
tube under the original branched projection. Its inverse coordinates keep
the same cap coordinate and the SAME native normal radius. No properness,
compactness, or extension of a lifted sheet is assumed here.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Filter Topology Metric
namespace KnotHolonomy.ContractRevision20261109.SourceCapFilledProjectionNeighborhood
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapContractibleCharts SourceActualCapLocalNativeTube SourceActualCapLocalBaseRetraction
open SourceCapLocalNativeLift SourceCapLocalNativeEquivalence SourceActualCapCyclicCover
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapFilledChartEmbedding
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capFullChartAnchor (p : CapSurface x) : CapFullChartDomain x d p :=
  (capContractibleChartPoint x d p,⟨0,mem_ball_self (capLocalNativeRadius_pos x d)⟩)

theorem capNativeTube_anchor (p : CapSurface x) :
    capLocalNativeTube x d p (capFullChartAnchor x d p)=capAxisPointInBall x d p := by
  apply Subtype.ext
  exact capLocalNativeTube_axis x d p (capContractibleChartPoint x d p)

theorem capFullChart_anchor (n : ℕ) (p : CapSurface x) :
    capFullChartMap x d n p (capFullChartAnchor x d p)=capBranchInclusion x d n p :=
  capFullChartMap_axis x d n p (capContractibleChartPoint x d p)

theorem capFullChart_range_eq_projection_preimage (n : ℕ) (hn : 0<n) (p : CapSurface x) :
    range (capFullChartMap x d n p)=
      capBranchedProjection x d n ⁻¹' range (capLocalNativeTube x d p) := by
  ext z
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨capFullLocalProductCover x d n p a,(capBranchedProjection_chart x d n p a).symm⟩
  · rintro ⟨a,ha⟩
    cases z with
    | inl e =>
      have hzero : a.2.val≠0 := by
        intro hz
        have hdiv := (capLocalNativeTube_divisor_iff x d p a).mpr hz
        rw [ha] at hdiv
        exact (capCyclicCoverProjection x d n e).property hdiv
      let b : CapLocalPuncturedParameters x d p :=
        (a.1,⟨a.2.val,hzero,by simpa only [mem_ball,dist_zero_right] using a.2.property⟩)
      have hinc : capLocalNativePunctureInclude x d p b=a := Prod.ext rfl (Subtype.ext rfl)
      have hb : capLocalNativePuncturedTube x d p b=capCyclicCoverProjection x d n e := by
        apply Subtype.ext
        change capLocalNativeTube x d p (capLocalNativePunctureInclude x d p b)=_
        rw [hinc]
        exact ha
      have he : e∈capLocalGlobalTubePreimage x d n p := ⟨b,hb⟩
      obtain ⟨w,hw⟩ := (capLocalNativeCoverHomeomorph x d n hn p).surjective ⟨e,he⟩
      refine ⟨capLocalNativePunctureInclude x d p w,?_⟩
      rw [capFullChartMap_puncture]
      apply congrArg (capCoverInclusion x d n)
      exact congrArg (fun q : capLocalGlobalTubePreimage x d n p => q.val) hw
    | inr r =>
      have habase : a.1.val=r := ((capLocalNativeTube_eq_iff x d p r a
        (capFullChartAnchor x d r)).mp (ha.trans (capNativeTube_anchor x d r).symm)).1
      have hz : a.2.val=0 := (capLocalNativeTube_divisor_iff x d p a).mp (by
        rw [ha]
        exact mem_range_self r)
      refine ⟨a,?_⟩
      unfold capFullChartMap
      rw [dif_pos hz]
      exact congrArg (capBranchInclusion x d n) habase

def capBaseTubeChart (p : CapSurface x) :
    OpenPartialHomeomorph (CapFullChartDomain x d p) ClosedBall4 := by
  letI : Nonempty (CapFullChartDomain x d p) := ⟨capFullChartAnchor x d p⟩
  exact (capLocalNativeTube_isOpenEmbedding x d p).toOpenPartialHomeomorph
    (capLocalNativeTube x d p)

def capFilledTubeChart (n : ℕ) (hn : 0<n) (p : CapSurface x) :
    OpenPartialHomeomorph (CapFullChartDomain x d p) (CapFilledCarrier x d n) := by
  letI : Nonempty (CapFullChartDomain x d p) := ⟨capFullChartAnchor x d p⟩
  exact (capFullChartMap_isOpenEmbedding x d n hn p).toOpenPartialHomeomorph
    (capFullChartMap x d n p)

theorem capBaseTubeChart_source (p : CapSurface x) :
    (capBaseTubeChart x d p).source=univ := rfl

theorem capBaseTubeChart_target (p : CapSurface x) :
    (capBaseTubeChart x d p).target=range (capLocalNativeTube x d p) := by
  simp only [capBaseTubeChart,IsOpenEmbedding.toOpenPartialHomeomorph_target]

theorem capFilledTubeChart_source (n : ℕ) (hn : 0<n) (p : CapSurface x) :
    (capFilledTubeChart x d n hn p).source=univ := rfl

theorem capFilledTubeChart_target (n : ℕ) (hn : 0<n) (p : CapSurface x) :
    (capFilledTubeChart x d n hn p).target=range (capFullChartMap x d n p) := by
  simp only [capFilledTubeChart,IsOpenEmbedding.toOpenPartialHomeomorph_target]

theorem capBaseTubeChart_inverse_anchor (p : CapSurface x) :
    (capBaseTubeChart x d p).symm (capAxisPointInBall x d p)=capFullChartAnchor x d p := by
  rw [←capNativeTube_anchor x d p]
  exact (capBaseTubeChart x d p).left_inv (mem_univ _)

theorem capFilledTubeChart_inverse_anchor (n : ℕ) (hn : 0<n) (p : CapSurface x) :
    (capFilledTubeChart x d n hn p).symm (capBranchInclusion x d n p)=capFullChartAnchor x d p := by
  rw [←capFullChart_anchor x d n p]
  exact (capFilledTubeChart x d n hn p).left_inv (mem_univ _)

theorem capFilledTubeChart_inverse_projection (n : ℕ) (hn : 0<n) (p : CapSurface x)
    (z : CapFilledCarrier x d n) (hz : z∈range (capFullChartMap x d n p)) :
    capFullLocalProductCover x d n p ((capFilledTubeChart x d n hn p).symm z)=
      (capBaseTubeChart x d p).symm (capBranchedProjection x d n z) := by
  have hright : capFullChartMap x d n p ((capFilledTubeChart x d n hn p).symm z)=z :=
    (capFilledTubeChart x d n hn p).right_inv (by rwa [capFilledTubeChart_target])
  have hproj := capBranchedProjection_chart x d n p ((capFilledTubeChart x d n hn p).symm z)
  rw [hright] at hproj
  rw [hproj]
  exact ((capBaseTubeChart x d p).left_inv (mem_univ _)).symm

theorem capFilledTubeChart_inverse_base (n : ℕ) (hn : 0<n) (p : CapSurface x)
    (z : CapFilledCarrier x d n) (hz : z∈range (capFullChartMap x d n p)) :
    ((capFilledTubeChart x d n hn p).symm z).1=
      ((capBaseTubeChart x d p).symm (capBranchedProjection x d n z)).1 := by
  have h := congrArg (fun a : CapFullChartDomain x d p => a.1)
    (capFilledTubeChart_inverse_projection x d n hn p z hz)
  exact h

theorem capFilledTubeChart_inverse_radius (n : ℕ) (hn : 0<n) (p : CapSurface x)
    (z : CapFilledCarrier x d n) (hz : z∈range (capFullChartMap x d n p)) :
    ‖((capFilledTubeChart x d n hn p).symm z).2.val‖=
      ‖((capBaseTubeChart x d p).symm (capBranchedProjection x d n z)).2.val‖ := by
  have h := congrArg (fun a : CapFullChartDomain x d p => ‖a.2.val‖)
    (capFilledTubeChart_inverse_projection x d n hn p z hz)
  change ‖coverMap n ((capFilledTubeChart x d n hn p).symm z).2.val‖=_ at h
  rw [coverMap_norm] at h
  exact h

#print axioms capFullChart_range_eq_projection_preimage
#print axioms capFilledTubeChart_inverse_projection
#print axioms capFilledTubeChart_inverse_radius
end KnotHolonomy.ContractRevision20261109.SourceCapFilledProjectionNeighborhood
