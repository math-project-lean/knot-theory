import SC25SupportBoxPair

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set CategoryTheory Manifold
open scoped Simplicial Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def chartRegion (p : SC01.Filled x d n) (V : Set E4) : Set (SC01.Filled x d n) := by
  letI := capFilledChartedSpace x d n hn
  exact (extChartAt (𝓡∂4) p).source ∩ (extChartAt (𝓡∂4) p) ⁻¹' V

theorem chartRegion_open (p : SC01.Filled x d n) (V : Set E4) (hV : IsOpen V) :
    IsOpen (chartRegion x d n hn p V) := by
  letI := capFilledChartedSpace x d n hn
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  have hs := (isOpen_extChartAt_source (I:=𝓡∂4) p).mem_nhds hy.1
  have hc : ContinuousAt (extChartAt (𝓡∂4) p) y :=
    (continuousOn_extChartAt (I:=𝓡∂4) p y hy.1).continuousAt hs
  exact Filter.inter_mem hs (hc.preimage_mem_nhds (hV.mem_nhds hy.2))

def chartRegionCoordinates (p : SC01.Filled x d n) (V : Set E4)
    (hV : letI := capFilledChartedSpace x d n hn
      V ⊆ (extChartAt (𝓡∂4) p).target) : chartRegion x d n hn p V ≃ₜ V := by
  letI := capFilledChartedSpace x d n hn
  exact {
    toFun := fun y => ⟨extChartAt (𝓡∂4) p y.val,y.property.2⟩
    invFun := fun z => ⟨(extChartAt (𝓡∂4) p).symm z.val,
      (extChartAt (𝓡∂4) p).map_target (hV z.property),by
        change extChartAt (𝓡∂4) p ((extChartAt (𝓡∂4) p).symm z.val) ∈ V
        rw [(extChartAt (𝓡∂4) p).right_inv (hV z.property)]
        exact z.property⟩
    left_inv := fun y => Subtype.ext ((extChartAt (𝓡∂4) p).left_inv y.property.1)
    right_inv := fun z => Subtype.ext ((extChartAt (𝓡∂4) p).right_inv (hV z.property))
    continuous_toFun := ((continuousOn_extChartAt (I:=𝓡∂4) p).comp_continuous
      continuous_subtype_val (fun y => y.property.1)).subtype_mk _
    continuous_invFun := ((continuousOn_extChartAt_symm (I:=𝓡∂4) p).comp_continuous
      continuous_subtype_val (fun z => hV z.property)).subtype_mk _ }

def chartRegionInclusion (p : SC01.Filled x d n) (V : Set E4) :
    C(chartRegion x d n hn p V,SC01.Filled x d n) :=
  ⟨Subtype.val,continuous_subtype_val⟩

theorem chartRegionInclusion_readback (p : SC01.Filled x d n) (V : Set E4)
    (hV : letI := capFilledChartedSpace x d n hn
      V ⊆ (extChartAt (𝓡∂4) p).target) (y : chartRegion x d n hn p V) :
    chartRegionInclusion x d n hn p V y = chartDomainInclusion x d n hn p V hV
      (chartRegionCoordinates x d n hn p V hV y) := by
  letI := capFilledChartedSpace x d n hn
  exact ((extChartAt (𝓡∂4) p).left_inv y.property.1).symm

theorem chartRegion_quasiIso (p : SC01.Filled x d n) (V : Set E4)
    (hconv : Convex ℝ V) (v : V)
    (hV : letI := capFilledChartedSpace x d n hn
      V ⊆ (extChartAt (𝓡∂4) p).target) :
    QuasiIso (P013Local.absoluteInclusion x d n hn (chartRegionInclusion x d n hn p V)) :=
  convex_chart_model_quasiIso x d n hn (chartRegionInclusion x d n hn p V)
    p V hconv (chartRegionCoordinates x d n hn p V hV) v hV
    (chartRegionInclusion_readback x d n hn p V hV)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
