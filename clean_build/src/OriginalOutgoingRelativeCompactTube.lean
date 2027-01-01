import OriginalOutgoingCompactNativeBudget
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapBranchedCarrier SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel
open SourceCapFilledTubeDiffeomorph SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : CapSurface x)

def outgoingRelativeShiftDomain : TopologicalSpace.Opens (E2 × CapSmoothFullDomain x d p) :=
  ⟨{z | z.2.2.val+z.1∈Metric.ball (0:E2) (capLocalNativeRadius x d)},
    Metric.isOpen_ball.preimage ((continuous_subtype_val.comp continuous_snd.snd).add continuous_fst)⟩
def outgoingRelativeShiftNative : outgoingRelativeShiftDomain x d p → CapSmoothFullDomain x d p :=
  fun z=>(z.val.2.1,⟨z.val.2.2.val+z.val.1,z.property⟩)
theorem outgoingRelativeShiftNative_continuous : Continuous (outgoingRelativeShiftNative x d p) := by
  apply Continuous.prodMk
  · exact continuous_subtype_val.snd.fst
  · exact ((continuous_subtype_val.comp continuous_subtype_val.snd.snd).add continuous_subtype_val.fst).subtype_mk _

theorem originalOutgoingRelativeCompactTube (n : ℕ) (hn : 0<n)
    (K : Set (CapSmoothFullDomain x d p)) (hK : IsCompact K)
    (U : Set (CapFilledCarrier x d n)) (hU : IsOpen U)
    (inside : ∀ q∈K,capFullChartMap x d n p q∈U) :
    ∃ R : ℝ,0<R ∧ ∀ w : E2,‖w‖<R → ∀ q∈K,
      (q.2.val+w∈Metric.ball (0:E2) (capLocalNativeRadius x d)) ∧
      ∀ h : q.2.val+w∈Metric.ball (0:E2) (capLocalNativeRadius x d),
        capFullChartMap x d n p (q.1,⟨q.2.val+w,h⟩)∈U := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let D := outgoingRelativeShiftDomain x d p
  let f := capFullChartMap x d n p ∘ outgoingRelativeShiftNative x d p
  have cf : Continuous f := (capFullChartMap_smooth x d n hn p).continuous.comp
    (outgoingRelativeShiftNative_continuous x d p)
  let O : Set (E2 × CapSmoothFullDomain x d p) := Subtype.val '' (f ⁻¹' U)
  have oO : IsOpen O := D.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ (hU.preimage cf)
  have base : ({(0:E2)} ×ˢ K) ⊆ O := by
    rintro ⟨w,q⟩ ⟨hw,hq⟩
    have hw0 : w=0 := hw
    subst w
    have hd : q.2.val+(0:E2)∈Metric.ball (0:E2) (capLocalNativeRadius x d) := by
      have hh : q.2.val∈Metric.ball (0:E2) (capLocalNativeRadius x d) := q.2.property
      simpa only [add_zero] using hh
    refine ⟨⟨(0,q),hd⟩,?_,rfl⟩
    change capFullChartMap x d n p (q.1,⟨q.2.val+0,hd⟩)∈U
    have eq : ((q.1,⟨q.2.val+0,hd⟩) : CapSmoothFullDomain x d p)=q := by
      apply Prod.ext
      · rfl
      · apply Subtype.ext; exact add_zero _
    rw [eq]
    exact inside q hq
  obtain ⟨V,W,hV,hW,zV,kW,sub⟩ := generalized_tube_lemma isCompact_singleton hK oO base
  obtain ⟨R,hR,ball⟩ := Metric.isOpen_iff.mp hV 0 (zV (mem_singleton 0))
  refine ⟨R,hR,?_⟩
  intro w hw q hq
  have hwV : w∈V := ball (by simpa only [Metric.mem_ball,dist_zero_right] using hw)
  obtain ⟨z,hz,ze⟩ := sub (show (w,q)∈V ×ˢ W from ⟨hwV,kW hq⟩)
  have hd : q.2.val+w∈Metric.ball (0:E2) (capLocalNativeRadius x d) := by
    have zz := z.property
    change z.val.2.2.val+z.val.1∈Metric.ball (0:E2) (capLocalNativeRadius x d) at zz
    rwa [ze] at zz
  refine ⟨hd,?_⟩
  intro h
  have eq : z=(⟨(w,q),h⟩ : D) := Subtype.ext ze
  subst z
  exact hz
#print axioms originalOutgoingRelativeCompactTube
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
