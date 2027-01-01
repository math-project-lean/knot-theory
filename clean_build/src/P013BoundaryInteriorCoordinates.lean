import AD04ActualInteriorFilledChartBridge

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open Set Filter Function Manifold Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
  SourceActualCapInteriorModel SourceCapFilledChartedSpace

namespace P013Boundary
local notation "LE" => EuclideanSpace ℝ (Fin 4)
local notation "DE" => (Fin 3 → ℝ) × ℝ
local notation "IF" => modelWithCornersEuclideanHalfSpace 4
local notation "ID" => modelWithCornersSelf ℝ DE
local notation "IL" => modelWithCornersSelf ℝ LE

private theorem actualInteriorAtlas_isManifold {x : TargetSpectralPoint}
    {d : SourceWorkingDisk x} {n : ℕ} {hn : 0<n} (W : GC01Data x d n hn) :
    letI := W.atlas
    IsManifold ID ∞ (ActualAuxiliaryDouble x d n hn) := by
  have h := W.certificate
  unfold ActualDoubleCertificate at h
  dsimp only at h
  obtain ⟨_,_,_,_,_,_,_,_,_,hm,_,_,_,_⟩ := h
  exact hm

theorem actualInterior_localAmbientCoordinates
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (p : CapFilledCarrier x d n) (hp : p ∉ actualBoundary x d n hn) :
    let W := actualGC01Data x d n hn
    letI := W.atlas
    letI := capFilledChartedSpace x d n hn
    let B := actualBoundary x d n hn
    let M := ActualAuxiliaryDouble x d n hn
    let e := extChartAt IF p
    ∃ (V : Set LE) (U : Set M) (L : LE → M) (R : M → LE),
      IsOpen V ∧ e p ∈ V ∧ IsOpen U ∧ inclusion B true p ∈ U ∧
      (∀ z ∈ V, ContMDiffAt IL ID ∞ L z) ∧
      (∀ q ∈ U, ContMDiffAt ID IL ∞ R q) ∧
      (∀ u : CapFilledCarrier x d n,
        u ∈ e.source → e u ∈ V → L (e u) = inclusion B true u) ∧
      (∀ u : CapFilledCarrier x d n, inclusion B true u ∈ U →
        u ∈ e.source ∧ R (inclusion B true u) = e u) := by
  dsimp only
  let W := actualGC01Data x d n hn
  letI := W.atlas
  letI := actualInteriorAtlas_isManifold W
  letI := capFilledChartedSpace x d n hn
  let B := actualBoundary x d n hn
  let M := ActualAuxiliaryDouble x d n hn
  let e := extChartAt IF p
  let c := actualDoubleInteriorChart x d n hn true p
  have hcmax : c ∈ IsManifold.maximalAtlas ID ∞ M :=
    IsManifold.subset_maximalAtlas (gc01Data_actualInteriorChart_mem_atlas W true p)
  have hpsrc : inclusion B true p ∈ c.source := by
    rw [actualDoubleInteriorChart_source]
    exact ⟨p,⟨mem_chart_source (EuclideanHalfSpace 4) p,hp⟩,rfl⟩
  have hforward (u : CapFilledCarrier x d n)
      (hu : u ∈ (chartAt (EuclideanHalfSpace 4) p).source ∩ Bᶜ) :
      c (inclusion B true u) = tangentNormalSplit4 (e u) :=
    actualDoubleInteriorChart_forward x d n hn true p u hu
  have hptarget : tangentNormalSplit4 (e p) ∈ c.target := by
    rw [← hforward p ⟨mem_chart_source (EuclideanHalfSpace 4) p,hp⟩]
    exact c.map_source hpsrc
  let Nv : Set LE := tangentNormalSplit4 ⁻¹' c.target ∩ e.symm ⁻¹' Bᶜ
  have hNv : Nv ∈ 𝓝 (e p) := by
    refine Filter.inter_mem ?_ ?_
    · exact (c.open_target.preimage tangentNormalSplit4.continuous).mem_nhds hptarget
    · apply continuousAt_extChartAt_symm p
      change Bᶜ ∈ 𝓝 (e.symm (e p))
      rw [e.left_inv (mem_extChartAt_source p)]
      exact (actualBoundary_closed x d n hn).isOpen_compl.mem_nhds hp
  let V := interior Nv
  let U := c.source
  let L : LE → M := fun z => c.symm (tangentNormalSplit4 z)
  let R : M → LE := fun q => tangentNormalSplit4.symm (c q)
  refine ⟨V,U,L,R,isOpen_interior,mem_interior_iff_mem_nhds.mpr hNv,c.open_source,hpsrc,?_,?_,?_,?_⟩
  · intro z hz
    have hinv := contMDiffAt_symm_of_mem_maximalAtlas hcmax (interior_subset hz).1
    exact hinv.comp z tangentNormalSplit4.toContinuousLinearMap.contDiff.contDiffAt.contMDiffAt
  · intro q hq
    have hcs := contMDiffAt_of_mem_maximalAtlas hcmax hq
    exact tangentNormalSplit4.symm.toContinuousLinearMap.contDiff.contDiffAt.contMDiffAt.comp q hcs
  · intro u hu huV
    have huB : u ∈ Bᶜ := by
      have h := (interior_subset huV).2
      change e.symm (e u) ∈ Bᶜ at h
      rwa [e.left_inv hu] at h
    have huSrc : u ∈ (chartAt (EuclideanHalfSpace 4) p).source := by
      simpa [e,extChartAt_source] using hu
    have hcu : inclusion B true u ∈ c.source := by
      rw [actualDoubleInteriorChart_source]
      exact ⟨u,⟨huSrc,huB⟩,rfl⟩
    change c.symm (tangentNormalSplit4 (e u)) = inclusion B true u
    rw [← hforward u ⟨huSrc,huB⟩,c.left_inv hcu]
  · intro u hu
    change inclusion B true u ∈ c.source at hu
    rw [actualDoubleInteriorChart_source] at hu
    obtain ⟨v,hv,hvu⟩ := hu
    have hEq : v = u := congrArg (projection B) hvu
    subst v
    refine ⟨?_,?_⟩
    · simpa [e,extChartAt_source] using hv.1
    · change tangentNormalSplit4.symm (c (inclusion B true u)) = e u
      rw [hforward u hv,tangentNormalSplit4.symm_apply_apply]

#print axioms actualInterior_localAmbientCoordinates
end P013Boundary
end KnotHolonomy.ContractRevision20261117.SourceForward0306
