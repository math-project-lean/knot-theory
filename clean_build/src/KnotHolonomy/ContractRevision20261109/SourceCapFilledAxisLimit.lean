import KnotHolonomy.ContractRevision20261109.SourceCapFilledProjectionNeighborhood

/-!
For the SAME filled cap, convergence of the actual branched projection to
an axis point forces convergence to that literal axis point. The proof
uses the entire original tube preimage, inverse coordinates, and native
normal-radius preservation. It assumes neither compactness nor properness.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Filter Topology Metric
namespace KnotHolonomy.ContractRevision20261109.SourceCapFilledAxisLimit
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapContractibleCharts SourceActualCapLocalNativeTube
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapFilledChartEmbedding
open SourceCapFilledProjectionNeighborhood
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capFullLocalProductCover_tendsto_anchor (n : ℕ) (p : CapSurface x)
    {ι : Type*} {l : Filter ι} (g : ι → CapFullChartDomain x d p)
    (h : Tendsto (fun i => capFullLocalProductCover x d n p (g i)) l
      (𝓝 (capFullChartAnchor x d p))) :
    Tendsto g l (𝓝 (capFullChartAnchor x d p)) := by
  have hbase : Tendsto (fun i => (g i).1) l (𝓝 (capFullChartAnchor x d p).1) := by
    have hb := continuous_fst.tendsto (capFullChartAnchor x d p) |>.comp h
    exact hb
  have hnorm : Tendsto (fun i => ‖(g i).2.val‖) l (𝓝 (0:ℝ)) := by
    have hn := (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)).tendsto
      (capFullChartAnchor x d p) |>.comp h
    change Tendsto (fun i => ‖coverMap n (g i).2.val‖) l (𝓝 ‖(0:E2)‖) at hn
    simpa only [coverMap_norm,norm_zero] using hn
  have hnormal : Tendsto (fun i => (g i).2) l (𝓝 (capFullChartAnchor x d p).2) :=
    tendsto_subtype_rng.mpr (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm)
  exact hbase.prodMk_nhds hnormal

theorem tendsto_axis_of_projection (n : ℕ) (hn : 0<n) (p : CapSurface x)
    {ι : Type*} {l : Filter ι} (f : ι → CapFilledCarrier x d n)
    (h : Tendsto (fun i => capBranchedProjection x d n (f i)) l
      (𝓝 (capAxisPointInBall x d p))) :
    Tendsto f l (𝓝 (capBranchInclusion x d n p)) := by
  have htarget : capAxisPointInBall x d p∈(capBaseTubeChart x d p).target := by
    rw [capBaseTubeChart_target]
    exact ⟨capFullChartAnchor x d p,capNativeTube_anchor x d p⟩
  have hbase : Tendsto (fun i => (capBaseTubeChart x d p).symm
      (capBranchedProjection x d n (f i))) l (𝓝 (capFullChartAnchor x d p)) := by
    have hb := ((capBaseTubeChart x d p).symm.continuousAt htarget).tendsto.comp h
    simpa only [Function.comp_def,capBaseTubeChart_inverse_anchor] using hb
  have hmem : ∀ᶠ i in l, f i∈range (capFullChartMap x d n p) := by
    have hm := h.eventually ((capBaseTubeChart x d p).open_target.mem_nhds htarget)
    filter_upwards [hm] with i hi
    rw [capFullChart_range_eq_projection_preimage x d n hn p]
    change capBranchedProjection x d n (f i)∈range (capLocalNativeTube x d p)
    rw [capBaseTubeChart_target] at hi
    obtain ⟨a,ha⟩ := hi
    exact ⟨a,ha⟩
  have hcoord : Tendsto (fun i => (capFilledTubeChart x d n hn p).symm (f i)) l
      (𝓝 (capFullChartAnchor x d p)) := by
    apply capFullLocalProductCover_tendsto_anchor x d n p
    apply hbase.congr'
    filter_upwards [hmem] with i hi
    exact (capFilledTubeChart_inverse_projection x d n hn p (f i) hi).symm
  have hf := (capFullChartMap_continuous x d n p).tendsto (capFullChartAnchor x d p) |>.comp hcoord
  rw [capFullChart_anchor] at hf
  apply hf.congr'
  filter_upwards [hmem] with i hi
  exact (capFilledTubeChart x d n hn p).right_inv (by rwa [capFilledTubeChart_target])

#print axioms capFullLocalProductCover_tendsto_anchor
#print axioms tendsto_axis_of_projection
end KnotHolonomy.ContractRevision20261109.SourceCapFilledAxisLimit
