import P015OutgoingAcceptedTensorExtension
import P015OutgoingAcceptedLocalIsometry
import P015FiniteNativeAtlasBridge

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.Dots.SharedGeometry
open GG41Product GG41ProductMeasure

/-- The identity partial chart on the literal accepted raw-time interval. -/
def outgoingRawTimeWindow (β : ℝ) : OpenPartialHomeomorph ℝ ℝ where
  toFun := id
  invFun := id
  source := Ioo 0 β
  target := Ioo 0 β
  map_source' := fun _ h => h
  map_target' := fun _ h => h
  left_inv' := fun _ _ => rfl
  right_inv' := fun _ _ => rfl
  open_source := isOpen_Ioo
  open_target := isOpen_Ioo
  continuousOn_toFun := continuous_id.continuousOn
  continuousOn_invFun := continuous_id.continuousOn

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (β : ℝ) (hβ : 0<β) (hβb : β ≤ capAttachmentWidth x d)
variable (i : OutgoingChartIndex x d n hn)

def outgoingFixedProductPartial : OpenPartialHomeomorph E4 (OutgoingBoundary x d n × ℝ) :=
  originalProductCoordinates.toHomeomorph.toOpenPartialHomeomorph.trans
    ((outgoingFixedBoundaryChart x d n hn i).symm.prod (outgoingRawTimeWindow β))

def outgoingFixedParameterSource : TopologicalSpace.Opens E4 :=
  ⟨(outgoingFixedProductPartial x d n hn β i).source,
    (outgoingFixedProductPartial x d n hn β i).open_source⟩

theorem outgoingFixedParameterSource_eq :
    (outgoingFixedParameterSource x d n hn β i : Set E4) =
      originalProductCoordinates ⁻¹' ((outgoingFixedBoundaryChart x d n hn i).target ×ˢ Ioo 0 β) := by
  ext w
  change (w∈univ ∧ (originalProductCoordinates w).1∈(outgoingFixedBoundaryChart x d n hn i).target ∧
    (originalProductCoordinates w).2∈Ioo 0 β) ↔ _
  simp only [mem_univ,true_and,mem_preimage,mem_prod]

theorem outgoingFixedParameterSource_mem (w : outgoingFixedParameterSource x d n hn β i) :
    (originalProductCoordinates w.val).1∈(outgoingFixedBoundaryChart x d n hn i).target ∧
    (originalProductCoordinates w.val).2∈Ioo 0 β := w.property.2

/-- Fixed original boundary inverse and unchanged raw clock. -/
def outgoingFixedParameterProduct (w : outgoingFixedParameterSource x d n hn β i) :
    OutgoingBoundary x d n × outgoingSmallTime β :=
  ((outgoingFixedBoundaryChart x d n hn i).symm (originalProductCoordinates w.val).1,
    ⟨(originalProductCoordinates w.val).2,(outgoingFixedParameterSource_mem x d n hn β i w).2⟩)

theorem outgoingFixedParameterProduct_isOpenEmbedding :
    Topology.IsOpenEmbedding (outgoingFixedParameterProduct x d n hn β i) := by
  have hj : Topology.IsOpenEmbedding
      (fun z : OutgoingBoundary x d n × outgoingSmallTime β => (z.1,z.2.val)) :=
    Topology.IsOpenEmbedding.id.prodMap (outgoingSmallTime β).isOpen.isOpenEmbedding_subtypeVal
  apply Topology.IsOpenEmbedding.of_comp _ hj
  let e := outgoingFixedProductPartial x d n hn β i
  exact e.open_target.isOpenEmbedding_subtypeVal.comp e.toHomeomorphSourceTarget.isOpenEmbedding

def outgoingFixedParameterOn (w : outgoingFixedParameterSource x d n hn β i) :
    CapFilledCarrier x d n :=
  outgoingAcceptedProductCap x d n β hβb (outgoingFixedParameterProduct x d n hn β i w)

theorem outgoingFixedParameterOn_isOpenEmbedding :
    Topology.IsOpenEmbedding (outgoingFixedParameterOn x d n hn β hβb i) :=
  (outgoingAcceptedProductCap_isOpenEmbedding x d n hn β hβb).comp
    (outgoingFixedParameterProduct_isOpenEmbedding x d n hn β i)

def outgoingFixedParameterRange : TopologicalSpace.Opens (CapFilledCarrier x d n) :=
  ⟨range (outgoingFixedParameterOn x d n hn β hβb i),
    (outgoingFixedParameterOn_isOpenEmbedding x d n hn β hβb i).isOpen_range⟩

def outgoingFixedParameterHomeomorph :
    outgoingFixedParameterSource x d n hn β i ≃ₜ outgoingFixedParameterRange x d n hn β hβb i :=
  (outgoingFixedParameterOn_isOpenEmbedding x d n hn β hβb i).isEmbedding.toHomeomorph

def outgoingFixedParameterAnchor : outgoingFixedParameterSource x d n hn β i := by
  let e := outgoingFixedBoundaryChart x d n hn i
  let y := outgoingBoundaryHomeomorph x d n hn i.val
  have hy : y∈e.source := by
    change y∈(outgoingBoundaryChart x d n hn i.val).source
    rw [outgoingBoundaryChart_source]
    change (outgoingBoundaryHomeomorph x d n hn).symm
      (outgoingBoundaryHomeomorph x d n hn i.val)∈(GC01.actualBoundaryPartialChart x d n hn i.val).source
    rw [Homeomorph.symm_apply_apply]
    exact GC01.actualBoundaryPartialChart_center x d n hn i.val
  refine ⟨originalProductCoordinates.symm (e y,β/2),?_⟩
  change _∈univ ∧ _
  refine ⟨mem_univ _,?_⟩
  change (originalProductCoordinates (originalProductCoordinates.symm (e y,β/2))).1∈e.target ∧
    (originalProductCoordinates (originalProductCoordinates.symm (e y,β/2))).2∈Ioo 0 β
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨e.map_source hy,by constructor <;> linarith⟩

/-- The genuine fixed E4-to-cap partial chart. Its source is the complete
original finite boundary target times the SAME accepted raw-time interval. -/
def outgoingFixedCapParameter : OpenPartialHomeomorph E4 (CapFilledCarrier x d n) :=
  ((outgoingFixedParameterSource x d n hn β i).openPartialHomeomorphSubtypeCoe
      ⟨outgoingFixedParameterAnchor x d n hn β hβ i⟩).symm.trans
    ((outgoingFixedParameterHomeomorph x d n hn β hβb i).toOpenPartialHomeomorph.trans
      ((outgoingFixedParameterRange x d n hn β hβb i).openPartialHomeomorphSubtypeCoe
        ⟨outgoingFixedParameterHomeomorph x d n hn β hβb i
          (outgoingFixedParameterAnchor x d n hn β hβ i)⟩))

@[simp] theorem outgoingFixedCapParameter_source :
    (outgoingFixedCapParameter x d n hn β hβ hβb i).source =
      outgoingFixedParameterSource x d n hn β i := by
  simp [outgoingFixedCapParameter,OpenPartialHomeomorph.trans_source]

@[simp] theorem outgoingFixedCapParameter_target :
    (outgoingFixedCapParameter x d n hn β hβ hβb i).target =
      outgoingFixedParameterRange x d n hn β hβb i := by
  simp [outgoingFixedCapParameter,OpenPartialHomeomorph.trans_target]

theorem outgoingFixedCapParameter_apply (w : outgoingFixedParameterSource x d n hn β i) :
    outgoingFixedCapParameter x d n hn β hβ hβb i w.val =
      outgoingFixedParameterOn x d n hn β hβb i w := by
  let j := (outgoingFixedParameterSource x d n hn β i).openPartialHomeomorphSubtypeCoe
    ⟨outgoingFixedParameterAnchor x d n hn β hβ i⟩
  have h : j.symm w.val = w := j.left_inv (by trivial)
  change (outgoingFixedParameterHomeomorph x d n hn β hβb i (j.symm w.val)).val = _
  rw [h]
  rfl

theorem outgoingFixedParameterProduct_smooth :
    letI := outgoingBoundaryChartedSpace x d n hn
    ContMDiff (𝓡 4) OutgoingNativeProductModel ∞ (outgoingFixedParameterProduct x d n hn β i) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  have hc : ContMDiff (𝓡 4) (modelWithCornersSelf ℝ BoundaryCoord) ∞
      (fun w : outgoingFixedParameterSource x d n hn β i => (originalProductCoordinates w.val).1) :=
    ((ContinuousLinearMap.fst ℝ BoundaryCoord ℝ).comp originalProductCoordinates.toContinuousLinearMap).contMDiff.comp
      contMDiff_subtype_val
  have hb := (outgoingFixedBoundaryChart_native_smooth x d n hn i).2.comp_contMDiff hc
    (fun w => (outgoingFixedParameterSource_mem x d n hn β i w).1)
  have ht : ContMDiff (𝓡 4) (modelWithCornersSelf ℝ ℝ) ∞
      (fun w : outgoingFixedParameterSource x d n hn β i =>
        (outgoingFixedParameterProduct x d n hn β i w).2) := by
    apply (ContMDiff.subtypeVal_comp_iff (outgoingSmallTime β) _).mp
    exact ((ContinuousLinearMap.snd ℝ BoundaryCoord ℝ).comp originalProductCoordinates.toContinuousLinearMap).contMDiff.comp
      contMDiff_subtype_val
  exact hb.prodMk ht

theorem outgoingFixedParameterOn_smooth :
    letI := capFilledChartedSpace x d n hn
    letI := outgoingBoundaryChartedSpace x d n hn
    ContMDiff OutgoingNativeProductModel (modelWithCornersEuclideanHalfSpace 4) ∞
      (outgoingAcceptedProductCap x d n β hβb) →
    ContMDiff (𝓡 4) (modelWithCornersEuclideanHalfSpace 4) ∞
      (outgoingFixedParameterOn x d n hn β hβb i) := by
  letI := capFilledChartedSpace x d n hn
  letI := outgoingBoundaryChartedSpace x d n hn
  intro hF
  exact hF.comp (outgoingFixedParameterProduct_smooth x d n hn β i)

theorem outgoingFixedCapParameter_smoothOn :
    letI := capFilledChartedSpace x d n hn
    letI := outgoingBoundaryChartedSpace x d n hn
    ContMDiff OutgoingNativeProductModel (modelWithCornersEuclideanHalfSpace 4) ∞
      (outgoingAcceptedProductCap x d n β hβb) →
    ContMDiffOn (𝓡 4) (modelWithCornersEuclideanHalfSpace 4) ∞
      (outgoingFixedCapParameter x d n hn β hβ hβb i)
      (outgoingFixedCapParameter x d n hn β hβ hβb i).source := by
  letI := capFilledChartedSpace x d n hn
  letI := outgoingBoundaryChartedSpace x d n hn
  intro hF
  have hs := outgoingFixedParameterOn_smooth x d n hn β hβb i hF
  have he : (fun w : outgoingFixedParameterSource x d n hn β i =>
      outgoingFixedCapParameter x d n hn β hβ hβb i w.val) =
      outgoingFixedParameterOn x d n hn β hβb i :=
    funext (fun w => outgoingFixedCapParameter_apply x d n hn β hβ hβb i w)
  have hrestricted : ContMDiff (𝓡 4) (modelWithCornersEuclideanHalfSpace 4) ∞
      (fun w : outgoingFixedParameterSource x d n hn β i =>
        outgoingFixedCapParameter x d n hn β hβ hβb i w.val) := he.symm ▸ hs
  intro w hw
  rw [outgoingFixedCapParameter_source] at hw
  exact (contMDiffAt_subtype_iff.mp (hrestricted ⟨w,hw⟩)).contMDiffWithinAt

#print axioms outgoingFixedCapParameter_smoothOn
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
