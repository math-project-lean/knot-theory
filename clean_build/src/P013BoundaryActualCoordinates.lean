import P013BoundaryHalfSpace4Extension
import AD04ActualInteriorFilledChartBridge

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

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

private theorem actualAtlas_isManifold {x : TargetSpectralPoint}
    {d : SourceWorkingDisk x} {n : ℕ} {hn : 0<n} (W : GC01Data x d n hn) :
    letI := W.atlas
    IsManifold ID ∞ (ActualAuxiliaryDouble x d n hn) := by
  have h := W.certificate
  unfold ActualDoubleCertificate at h
  dsimp only at h
  obtain ⟨_,_,_,_,_,_,_,_,_,hm,_,_,_,_⟩ := h
  exact hm

/-- Local ambient coordinates at a literal point of the original cap boundary.
Both maps retain the actual positive-copy values; only their off-halfspace
extensions are new. -/
theorem actualBoundary_localAmbientCoordinates
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (p : actualBoundary x d n hn) :
    let W := actualGC01Data x d n hn
    letI := W.atlas
    letI := capFilledChartedSpace x d n hn
    let B := actualBoundary x d n hn
    let M := ActualAuxiliaryDouble x d n hn
    let e := extChartAt IF p.val
    ∃ (V : Set LE) (U : Set M) (L : LE → M) (R : M → LE),
      IsOpen V ∧ e p.val ∈ V ∧ IsOpen U ∧ inclusion B true p.val ∈ U ∧
      (∀ z ∈ V, ContMDiffAt IL ID ∞ L z) ∧
      (∀ q ∈ U, ContMDiffAt ID IL ∞ R q) ∧
      (∀ u : CapFilledCarrier x d n,
        u ∈ e.source → e u ∈ V → L (e u) = inclusion B true u) ∧
      (∀ u : CapFilledCarrier x d n, inclusion B true u ∈ U →
        u ∈ e.source ∧ R (inclusion B true u) = e u) := by
  dsimp only
  let W := actualGC01Data x d n hn
  letI := W.atlas
  letI := actualAtlas_isManifold W
  letI := capFilledChartedSpace x d n hn
  let B := actualBoundary x d n hn
  let M := ActualAuxiliaryDouble x d n hn
  let e := extChartAt IF p.val
  let q₀ : M := inclusion B true p.val
  let bc := actualBoundaryPartialChart x d n hn p
  obtain ⟨γ,c,K,hc,hp,hpos,hbct,hdom,hKtime,hread⟩ :=
    actualAD04_firstCopySeamClosedHalfspace x d n hn p
  have hcmax : c ∈ IsManifold.maximalAtlas ID ∞ M := IsManifold.subset_maximalAtlas hc
  let T : M → LE := fun q => tangentNormalSplit4.symm (c q)
  let base : M → CapFilledCarrier x d n := fun q => (bc.symm (c q).1).val
  have hbase₀ : base q₀ ∈ K.domain := by
    change (bc.symm (c (inclusion B true p.val)).1).val ∈ K.domain
    rw [hpos]
    exact hdom
  have htime₀ : (c q₀).2 < K.time := by
    change (c (inclusion B true p.val)).2 < K.time
    rw [hpos]
    exact hKtime
  have hr₀ := hread q₀ ⟨p.val,rfl⟩ hp hbase₀ htime₀
  have hz₀ : T q₀ ∈ K.chart.source ∩ positiveHalf4 := hr₀.2.2.1
  have he₀ : e p.val = K.chart (T q₀) := hr₀.2.2.2
  obtain ⟨Ur,Fr,hUr,hzUr,hUrSub,hFr,hFrEq⟩ :=
    K.toOrientedLocalBoundaryFlowChart.toLocalBoundaryFlowChart.ambient_chart_extension (T q₀) hz₀
  have he₀half : e p.val ∈ positiveHalf4 := by
    exact (chartAt (EuclideanHalfSpace 4) p.val p.val).property
  have he₀target : e p.val ∈ K.chart.target := by
    rw [he₀]
    exact K.chart.map_source hz₀.1
  obtain ⟨Ul,Fl,hUl,heUl,hUlSub,hFl,hFlEq⟩ :=
    K.toOrientedLocalBoundaryFlowChart.toLocalBoundaryFlowChart.ambient_inverse_extension
      (e p.val) ⟨he₀target,he₀half⟩
  have hFl₀ : Fl (e p.val) = T q₀ := by
    rw [hFlEq ⟨heUl,he₀half⟩,he₀,K.chart.left_inv hz₀.1]
  have hccont : ContinuousAt (c : M → DE) q₀ :=
    c.continuousOn_toFun.continuousAt (c.open_source.mem_nhds hp)
  have hTcont : ContinuousAt T q₀ :=
    tangentNormalSplit4.symm.continuous.continuousAt.comp hccont
  have hbInv : ContinuousAt (bc.symm : (Fin 3 → ℝ) → B) ((c q₀).1) := by
    change ContinuousAt (bc.symm : (Fin 3 → ℝ) → B) ((c (inclusion B true p.val)).1)
    rw [hpos]
    exact bc.continuousOn_invFun.continuousAt (bc.open_target.mem_nhds hbct)
  have hfstcont : ContinuousAt (fun q : M => (c q).1) q₀ := hccont.fst
  have hbcomp : ContinuousAt (fun q : M => bc.symm (c q).1) q₀ :=
    hbInv.comp (f := fun q : M => (c q).1) hfstcont
  have hbasecont : ContinuousAt base q₀ :=
    continuous_subtype_val.continuousAt.comp (f := fun q : M => bc.symm (c q).1) hbcomp
  have htimecont : ContinuousAt (fun q : M => (c q).2) q₀ :=
    continuous_snd.continuousAt.comp hccont
  let N : Set M := c.source ∩ T ⁻¹' Ur ∩ base ⁻¹' K.domain ∩
    (fun q : M => (c q).2) ⁻¹' Iio K.time ∩ (projection B) ⁻¹' e.source
  have hN : N ∈ 𝓝 q₀ := by
    refine Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem
      (c.open_source.mem_nhds hp) (hTcont (hUr.mem_nhds hzUr)))
      (hbasecont (K.domain_open.mem_nhds hbase₀)))
      (htimecont (isOpen_Iio.mem_nhds htime₀))) ?_
    exact (projection_continuous B).continuousAt
      ((isOpen_extChartAt_source (I := IF) p.val).mem_nhds (mem_extChartAt_source p.val))
  let U := interior N
  have hqU : q₀ ∈ U := mem_interior_iff_mem_nhds.mpr hN
  let R : M → LE := fun q => Fr (T q)
  have hR (q : M) (hq : q ∈ U) : ContMDiffAt ID IL ∞ R q := by
    have hqN := interior_subset hq
    have hcs : ContMDiffAt ID ID ∞ (c : M → DE) q :=
      contMDiffAt_of_mem_maximalAtlas hcmax hqN.1.1.1.1
    have hlin : ContMDiffAt ID IL ∞ (tangentNormalSplit4.symm : DE → LE) (c q) :=
      tangentNormalSplit4.symm.toContinuousLinearMap.contDiff.contDiffAt.contMDiffAt
    exact hFr.contDiffAt.contMDiffAt.comp q (hlin.comp q hcs)
  have hRread (u : CapFilledCarrier x d n) (hu : inclusion B true u ∈ U) :
      u ∈ e.source ∧ R (inclusion B true u) = e u := by
    have hqN := interior_subset hu
    have hv := hread (inclusion B true u) ⟨u,rfl⟩ hqN.1.1.1.1 hqN.1.1.2 hqN.1.2
    refine ⟨hqN.2,?_⟩
    change Fr (T (inclusion B true u)) = e u
    exact (hFrEq ⟨hqN.1.1.1.2,hv.2.2.1.2⟩).trans hv.2.2.2.symm
  let CInput : LE → M := fun z => inclusion B true (e.symm z)
  have hCInput₀ : CInput (e p.val) = q₀ := by
    change inclusion B true (e.symm (e p.val)) = inclusion B true p.val
    rw [e.left_inv (mem_extChartAt_source p.val)]
  have hCInputcont : ContinuousAt CInput (e p.val) :=
    (inclusion_continuous B true).continuousAt.comp (continuousAt_extChartAt_symm p.val)
  let J : LE → DE := fun z => tangentNormalSplit4 (Fl z)
  have hJcont : Continuous J := tangentNormalSplit4.continuous.comp hFl.continuous
  have hJ₀ : J (e p.val) = c q₀ := by
    change tangentNormalSplit4 (Fl (e p.val)) = c q₀
    rw [hFl₀]
    exact tangentNormalSplit4.apply_symm_apply _
  let Nv : Set LE := Ul ∩ J ⁻¹' c.target ∩ CInput ⁻¹' U
  have hNv : Nv ∈ 𝓝 (e p.val) := by
    refine Filter.inter_mem (Filter.inter_mem (hUl.mem_nhds heUl) ?_) ?_
    · apply hJcont.continuousAt
      rw [hJ₀]
      exact c.open_target.mem_nhds (c.map_source hp)
    · apply hCInputcont
      rw [hCInput₀]
      exact isOpen_interior.mem_nhds hqU
  let V := interior Nv
  have heV : e p.val ∈ V := mem_interior_iff_mem_nhds.mpr hNv
  let L : LE → M := fun z => c.symm (J z)
  have hL (z : LE) (hz : z ∈ V) : ContMDiffAt IL ID ∞ L z := by
    have hzN := interior_subset hz
    have hinv : ContMDiffAt ID ID ∞ (c.symm : DE → M) (J z) :=
      contMDiffAt_symm_of_mem_maximalAtlas hcmax hzN.1.2
    have hJ : ContMDiffAt IL ID ∞ J z :=
      (tangentNormalSplit4.toContinuousLinearMap.contDiff.comp hFl).contDiffAt.contMDiffAt
    exact hinv.comp z hJ
  have hLread (u : CapFilledCarrier x d n) (hu : u ∈ e.source) (huV : e u ∈ V) :
      L (e u) = inclusion B true u := by
    have hzN := interior_subset huV
    have hcu : CInput (e u) = inclusion B true u := by
      change inclusion B true (e.symm (e u)) = inclusion B true u
      rw [e.left_inv hu]
    have hqU : inclusion B true u ∈ U := by
      have h := hzN.2
      change CInput (e u) ∈ U at h
      rwa [hcu] at h
    have hqN := interior_subset hqU
    have hv := hread (inclusion B true u) ⟨u,rfl⟩ hqN.1.1.1.1 hqN.1.1.2 hqN.1.2
    have heHalf : e u ∈ positiveHalf4 :=
      (chartAt (EuclideanHalfSpace 4) p.val u).property
    have hve : e u = K.chart (T (inclusion B true u)) := hv.2.2.2
    have hFle : Fl (e u) = T (inclusion B true u) := by
      rw [hFlEq ⟨hzN.1.1,heHalf⟩,hve,K.chart.left_inv hv.2.2.1.1]
    change c.symm (tangentNormalSplit4 (Fl (e u))) = inclusion B true u
    rw [hFle,tangentNormalSplit4.apply_symm_apply]
    exact c.left_inv hqN.1.1.1.1
  exact ⟨V,U,L,R,isOpen_interior,heV,isOpen_interior,hqU,hL,hR,hLread,hRread⟩

#print axioms actualBoundary_localAmbientCoordinates
end P013Boundary
end KnotHolonomy.ContractRevision20261117.SourceForward0306
