import KnotHolonomy.ContractRevision20261109.SourceCapFilledSmoothManifold
import KnotHolonomy.ContractRevision20261109.SourceCornerChartMeasure
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverAlmostEverywhere

/-! The branch locus in the SAME actual default cap charts is the
literal normal axis. The statement retains the full half-space chart
and uses only the already constructed native-radius chart maps. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Filter Manifold MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
namespace KnotHolonomy.ContractRevision20261109.SourceCapBranchCoordinates
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricCoordinates
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapFilledProjectionNeighborhood
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapHalfspaceModel
open SourceCornerChartMeasure

theorem nativeCapModelCoordinates_normal (a : E2 × E2) :
    ASDGeometry.normalProjection (nativeCapModelCoordinates a)=a.2 := by
  rw [actualNormalProjection_coordinates]
  ext i
  fin_cases i <;> rfl

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

theorem capFullChartMap_branch_iff (p : CapSurface x) (a : CapFullChartDomain x d p) :
    capFullChartMap x d n p a∈range (capBranchInclusion x d n) ↔ a.2.val=0 := by
  by_cases ha : a.2.val=0
  · rw [capFullChartMap,dif_pos ha]
    exact ⟨fun _ => ha,fun _ => mem_range_self a.1.val⟩
  · rw [capFullChartMap,dif_neg ha]
    constructor
    · rintro ⟨q,hq⟩
      exact False.elim (capCoverInclusion_ne_branch x d n _ q hq.symm)
    · exact fun hz => False.elim (ha hz)

theorem capBranchRange_closed : IsClosed (range (capBranchInclusion x d n)) := by
  have he : range (capBranchInclusion x d n)=
      {z | (capBranchedProjection x d n z).val∈sourceCapDivisor x d} := by
    ext z
    exact (capBranchedProjection_divisor_iff x d n z).symm
  rw [he]
  exact (sourceCapDivisor_closed x d).preimage
    (continuous_subtype_val.comp (capBranchedProjection_continuous x d n))

theorem capCoverChartPoint_not_branch (e : SourceActualCapCyclicCover.CapCyclicComplementCover x d n) :
    letI := capFilledChartedSpace x d n hn
    ∀ w : E4,w∈cornerChartTarget (𝓡∂ 4) (capCoverInclusion x d n e)→
      cornerChartPoint (𝓡∂ 4) (capCoverInclusion x d n e) w∉range (capBranchInclusion x d n) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI : MeasurableSpace (CapFilledCarrier x d n) := borel _
  letI : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
  intro w hw hbr
  have hz := cornerChartPoint_mem_source (𝓡∂ 4) (capCoverInclusion x d n e) hw
  change cornerChartPoint (𝓡∂ 4) (capCoverInclusion x d n e) w∈
    (capFilledCoverChart x d n e).source at hz
  obtain ⟨u,hu,he⟩ := hz
  obtain ⟨p,hp⟩ := hbr
  exact capCoverInclusion_ne_branch x d n u p (he.trans hp.symm)

theorem capAxisChartPoint_normal_zero (p : CapSurface x) :
    letI := capFilledChartedSpace x d n hn
    ∀ w : E4,w∈cornerChartTarget (𝓡∂ 4) (capBranchInclusion x d n p)→
      cornerChartPoint (𝓡∂ 4) (capBranchInclusion x d n p) w∈range (capBranchInclusion x d n)→
      ASDGeometry.normalProjection w=0 := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro w hw hbr
  obtain ⟨z,hz,rfl⟩ := hw
  have hc : chartAt (EuclideanHalfSpace 4) (capBranchInclusion x d n p)=
      capFilledAxisChart x d n hn p := rfl
  have hb0 : (chartAt (EuclideanHalfSpace 4) (capBranchInclusion x d n p)).symm z∈
      range (capBranchInclusion x d n) := by
    simpa only [cornerChartPoint,ModelWithCorners.left_inv] using hbr
  have hb : (capFilledAxisChart x d n hn p).symm z∈range (capBranchInclusion x d n) := by
    rwa [hc] at hb0
  change z∈(capFilledAxisChart x d n hn p).target at hz
  have hsrc := (capFilledAxisChart x d n hn p).map_target hz
  rw [capFilledAxisChart_source] at hsrc
  obtain ⟨a,ha⟩ := hsrc
  have ha0 : a.2.val=0 := (capFullChartMap_branch_iff x d n p a).mp (by rw [ha];exact hb)
  have hcoord : capFullModelEmbedding x d p a=z := by
    rw [←capFilledAxisChart_actual x d n hn p a,ha]
    exact (capFilledAxisChart x d n hn p).right_inv hz
  rw [←hcoord]
  change ASDGeometry.normalProjection
    (nativeCapModelCoordinates ((capContractibleModelMap x d p a.1).val,a.2.val))=0
  rw [nativeCapModelCoordinates_normal,ha0]

#print axioms capCoverChartPoint_not_branch
#print axioms capAxisChartPoint_normal_zero
end KnotHolonomy.ContractRevision20261109.SourceCapBranchCoordinates
