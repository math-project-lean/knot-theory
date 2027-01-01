import P015OutgoingProductGraph

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceActualSeifertCap SourceActualCapCyclicCover SourceCapBranchedCarrier SourceCapBranchedTopology
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Family.KnotComplement
open GG01

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)

abbrev OutgoingRegularBoundary :=
  {y : OutgoingBoundary x d n // y.val.2 ∉ range d.representative}

def outgoingRegularBoundaryFromCover (z : GG22.ActualBoundaryCover x d n) :
    OutgoingRegularBoundary x d n :=
  ⟨⟨(capCoverInclusion x d n z.val.1, z.val.2.val), by
    exact (congrArg (fun q : SourceCapComplement x d => q.val.val) z.property).trans
      (sourceCapBoundaryInclusion_value x d z.val.2)⟩, z.val.2.property⟩

theorem outgoingRegularBoundaryFromCover_bijective : Bijective (outgoingRegularBoundaryFromCover x d n) := by
  constructor
  · intro a b h
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · exact capCoverInclusion_injective x d n (congrArg (fun z : OutgoingRegularBoundary x d n => z.val.val.1) h)
    · apply Subtype.ext
      exact congrArg (fun z : OutgoingRegularBoundary x d n => z.val.val.2) h
  · rintro ⟨⟨⟨c,q⟩, hc⟩, hq⟩
    let b : Complement d.representative := ⟨q,hq⟩
    cases c with
    | inl e =>
      have he : capCyclicCoverProjection x d n e = sourceCapBoundaryInclusion x d b := by
        apply Subtype.ext
        apply Subtype.ext
        exact hc.trans (sourceCapBoundaryInclusion_value x d b).symm
      exact ⟨⟨(e,b),he⟩,rfl⟩
    | inr p =>
      have hd : (capBranchedProjection x d n (capBranchInclusion x d n p)).val ∈ sourceCapDivisor x d :=
        (capBranchedProjection_divisor_iff x d n _).2 ⟨p,rfl⟩
      change (capBranchedProjection x d n (capBranchInclusion x d n p)).val = q.val at hc
      rw [hc] at hd
      exact False.elim (hq ((sourceCap_boundary_iff x d q).1 hd))

def outgoingRegularBoundaryEquiv : GG22.ActualBoundaryCover x d n ≃ OutgoingRegularBoundary x d n :=
  Equiv.ofBijective (outgoingRegularBoundaryFromCover x d n) (outgoingRegularBoundaryFromCover_bijective x d n)

@[simp] theorem outgoingRegularBoundaryEquiv_symm_base (z : OutgoingRegularBoundary x d n) :
    ((outgoingRegularBoundaryEquiv x d n).symm z).val.2.val = z.val.val.2 :=
  congrArg (fun z : OutgoingRegularBoundary x d n => z.val.val.2)
    ((outgoingRegularBoundaryEquiv x d n).apply_symm_apply z)

theorem outgoingRegularBoundaryEquiv_symm_continuous : Continuous (outgoingRegularBoundaryEquiv x d n).symm := by
  let e := outgoingRegularBoundaryEquiv x d n
  have hb : Continuous (fun z : OutgoingRegularBoundary x d n => (e.symm z).val.2) := by
    apply continuous_induced_rng.mpr
    change Continuous (fun z : OutgoingRegularBoundary x d n => (e.symm z).val.2.val)
    simp only [e, outgoingRegularBoundaryEquiv_symm_base]
    fun_prop
  have hc : Continuous (fun z : OutgoingRegularBoundary x d n => (e.symm z).val.1) := by
    apply (capCoverInclusion_isOpenEmbedding x d n).isEmbedding.isInducing.continuous_iff.mpr
    have hv : (fun z : OutgoingRegularBoundary x d n => capCoverInclusion x d n (e.symm z).val.1) =
        (fun z => z.val.val.1) := by
      funext z
      exact congrArg (fun z : OutgoingRegularBoundary x d n => z.val.val.1) (e.apply_symm_apply z)
    change Continuous (fun z : OutgoingRegularBoundary x d n => capCoverInclusion x d n (e.symm z).val.1)
    rw [hv]
    fun_prop
  exact (hc.prodMk hb).subtype_mk _

def outgoingRegularBoundaryHomeomorph : GG22.ActualBoundaryCover x d n ≃ₜ OutgoingRegularBoundary x d n where
  toEquiv := outgoingRegularBoundaryEquiv x d n
  continuous_toFun := by
    have hc := (capCoverInclusion_continuous x d n).comp
      (continuous_fst.comp continuous_subtype_val : Continuous (fun z : GG22.ActualBoundaryCover x d n => z.val.1))
    exact ((hc.prodMk (by fun_prop : Continuous (fun z : GG22.ActualBoundaryCover x d n => z.val.2.val))).subtype_mk _).subtype_mk _
  continuous_invFun := outgoingRegularBoundaryEquiv_symm_continuous x d n

/-- Same regular product, now on the regular subset of the literal full original GG25 boundary. -/
def outgoingOriginalRegularProduct :
    OutgoingRegularBoundary x d n × capAttachmentTimeOpen x d ≃ₜ OutgoingRegularSeam x d n :=
  ((outgoingRegularBoundaryHomeomorph x d n).symm.prodCongr (Homeomorph.refl _)).trans
    (outgoingRegularBoundaryProduct x d n)

@[simp] theorem outgoingOriginalRegularProduct_parameter
    (z : OutgoingRegularBoundary x d n × capAttachmentTimeOpen x d) :
    (outgoingOriginalRegularProduct x d n z).val.val.1 = (z.1.val.val.2, z.2) := by
  change (((outgoingRegularBoundaryEquiv x d n).symm z.1).val.2.val,z.2) = _
  rw [outgoingRegularBoundaryEquiv_symm_base]

@[simp] theorem outgoingOriginalRegularProduct_inverse_parameter (z : OutgoingRegularSeam x d n) :
    (((outgoingOriginalRegularProduct x d n).symm z).1.val.val.2,
      ((outgoingOriginalRegularProduct x d n).symm z).2) = z.val.val.1 := by
  rw [← outgoingOriginalRegularProduct_parameter x d n]
  rw [Homeomorph.apply_symm_apply]

theorem capProjection_axis_fiber_unique (a b : CapFilledCarrier x d n)
    (ha : (capBranchedProjection x d n a).val ∈ sourceCapDivisor x d)
    (hab : (capBranchedProjection x d n a).val = (capBranchedProjection x d n b).val) : a = b := by
  obtain ⟨p,rfl⟩ := (capBranchedProjection_divisor_iff x d n a).1 ha
  obtain ⟨q,rfl⟩ := (capBranchedProjection_divisor_iff x d n b).1 (hab ▸ ha)
  apply congrArg (capBranchInclusion x d n)
  apply (sourceCap x d).isClosedEmbedding.injective
  simpa only [capBranchedProjection_axis] using hab

theorem outgoingCapPoint_axis (b : OutgoingParameter x d) (hb : b.1 ∈ range d.representative) :
    (capAttachmentCapPoint x d b).val ∈ sourceCapDivisor x d := by
  exact (SourceActualCapInteriorCollar.capInteriorCollar_divisor_iff x d (capAttachmentParameter x d b)).2 hb

def outgoingAxisCap (b : OutgoingParameter x d) (hb : b.1 ∈ range d.representative) : CapFilledCarrier x d n :=
  capBranchInclusion x d n (Classical.choose (outgoingCapPoint_axis x d b hb))

theorem outgoingAxisCap_projection (b : OutgoingParameter x d) (hb : b.1 ∈ range d.representative) :
    (capBranchedProjection x d n (outgoingAxisCap x d n b hb)).val =
      (capAttachmentCapPoint x d b).val := by
  rw [outgoingAxisCap, capBranchedProjection_axis]
  exact Classical.choose_spec (outgoingCapPoint_axis x d b hb)

def outgoingAxisSeam (b : OutgoingParameter x d) (hb : b.1 ∈ range d.representative) : ActualOutgoingFilledSeam x d n :=
  ⟨(b,outgoingAxisCap x d n b hb),outgoingAxisCap_projection x d n b hb⟩

def outgoingAxisBoundary (q : UnitS3) (hq : q ∈ range d.representative) : OutgoingBoundary x d n := by
  have h : ∃ p : SourceActualCapNormalCharts.CapSurface x, (sourceCap x d).map p = q.val :=
    (sourceCap_boundary_iff x d q).2 hq
  refine ⟨(capBranchInclusion x d n h.choose,q),?_⟩
  change (capBranchedProjection x d n (capBranchInclusion x d n h.choose)).val = q.val
  rw [capBranchedProjection_axis]
  exact h.choose_spec

abbrev OutgoingProductCollar := OutgoingBoundary x d n × capAttachmentTimeOpen x d

def outgoingFullProductMap (z : OutgoingProductCollar x d n) : ActualOutgoingFilledSeam x d n := by
  classical
  exact if h : z.1.val.2 ∈ range d.representative then outgoingAxisSeam x d n (z.1.val.2,z.2) h
  else (outgoingOriginalRegularProduct x d n (⟨z.1,h⟩,z.2)).val

theorem outgoingFullProductMap_parameter (z : OutgoingProductCollar x d n) :
    (outgoingFullProductMap x d n z).val.1 = (z.1.val.2,z.2) := by
  classical
  by_cases h : z.1.val.2 ∈ range d.representative
  · simp only [outgoingFullProductMap, dif_pos h, outgoingAxisSeam]
  · simp only [outgoingFullProductMap, dif_neg h]
    exact outgoingOriginalRegularProduct_parameter x d n _

theorem outgoingBoundary_eq_of_axis_base (a b : OutgoingBoundary x d n)
    (ha : a.val.2 ∈ range d.representative) (hab : a.val.2 = b.val.2) : a = b := by
  apply Subtype.ext
  refine Prod.ext ?_ hab
  apply capProjection_axis_fiber_unique x d n
  · rw [show (capBranchedProjection x d n a.val.1).val = a.val.2.val from a.property]
    exact (sourceCap_boundary_iff x d a.val.2).2 ha
  · exact a.property.trans ((congrArg Subtype.val hab).trans b.property.symm)

theorem outgoingSeam_eq_of_axis_parameter (a b : ActualOutgoingFilledSeam x d n)
    (ha : a.val.1.1 ∈ range d.representative) (hab : a.val.1 = b.val.1) : a = b := by
  apply Subtype.ext
  refine Prod.ext hab ?_
  apply capProjection_axis_fiber_unique x d n
  · rw [a.property]
    exact outgoingCapPoint_axis x d a.val.1 ha
  · exact a.property.trans ((congrArg (fun z => (capAttachmentCapPoint x d z).val) hab).trans b.property.symm)

theorem outgoingFullProductMap_bijective : Bijective (outgoingFullProductMap x d n) := by
  classical
  constructor
  · intro a b h
    have hp := congrArg (fun z : ActualOutgoingFilledSeam x d n => z.val.1) h
    rw [outgoingFullProductMap_parameter, outgoingFullProductMap_parameter] at hp
    have hq := congrArg Prod.fst hp
    have ht := congrArg Prod.snd hp
    change a.1.val.2 = b.1.val.2 at hq
    change a.2 = b.2 at ht
    by_cases ha : a.1.val.2 ∈ range d.representative
    · exact Prod.ext (outgoingBoundary_eq_of_axis_base x d n a.1 b.1 ha hq) ht
    · have hb : b.1.val.2 ∉ range d.representative := hq ▸ ha
      have hr : outgoingOriginalRegularProduct x d n (⟨a.1,ha⟩,a.2) =
          outgoingOriginalRegularProduct x d n (⟨b.1,hb⟩,b.2) := by
        apply Subtype.ext
        simpa only [outgoingFullProductMap, dif_neg ha, dif_neg hb] using h
      have he := (outgoingOriginalRegularProduct x d n).injective hr
      exact congrArg (fun z : OutgoingRegularBoundary x d n × capAttachmentTimeOpen x d => (z.1.val,z.2)) he
  · intro z
    by_cases hz : z.val.1.1 ∈ range d.representative
    · refine ⟨(outgoingAxisBoundary x d n z.val.1.1 hz,z.val.1.2),?_⟩
      apply outgoingSeam_eq_of_axis_parameter x d n
      · rw [outgoingFullProductMap_parameter]
        exact hz
      · rw [outgoingFullProductMap_parameter]
        rfl
    · let r := (outgoingOriginalRegularProduct x d n).symm ⟨z,hz⟩
      have hp : (r.1.val.val.2,r.2) = z.val.1 := outgoingOriginalRegularProduct_inverse_parameter x d n ⟨z,hz⟩
      have hq : r.1.val.val.2 = z.val.1.1 := congrArg Prod.fst hp
      have hr : r.1.val.val.2 ∉ range d.representative := hq.symm ▸ hz
      refine ⟨(r.1.val,r.2),?_⟩
      rw [outgoingFullProductMap, dif_neg hr]
      change (outgoingOriginalRegularProduct x d n r).val = z
      exact congrArg Subtype.val ((outgoingOriginalRegularProduct x d n).apply_symm_apply ⟨z,hz⟩)

def outgoingFullProductEquiv : OutgoingProductCollar x d n ≃ ActualOutgoingFilledSeam x d n :=
  Equiv.ofBijective (outgoingFullProductMap x d n) (outgoingFullProductMap_bijective x d n)

theorem outgoingFullProductEquiv_inverse_parameter (z : ActualOutgoingFilledSeam x d n) :
    (((outgoingFullProductEquiv x d n).symm z).1.val.2,
      ((outgoingFullProductEquiv x d n).symm z).2) = z.val.1 := by
  rw [← outgoingFullProductMap_parameter x d n]
  exact congrArg (fun z : ActualOutgoingFilledSeam x d n => z.val.1)
    ((outgoingFullProductEquiv x d n).apply_symm_apply z)

theorem outgoingFullProductEquiv_inverse_regular (z : ActualOutgoingFilledSeam x d n)
    (hz : z.val.1.1 ∉ range d.representative) :
    (outgoingFullProductEquiv x d n).symm z =
      (((outgoingOriginalRegularProduct x d n).symm ⟨z,hz⟩).1.val,
        ((outgoingOriginalRegularProduct x d n).symm ⟨z,hz⟩).2) := by
  classical
  let r := (outgoingOriginalRegularProduct x d n).symm ⟨z,hz⟩
  have hp : (r.1.val.val.2,r.2) = z.val.1 := outgoingOriginalRegularProduct_inverse_parameter x d n ⟨z,hz⟩
  have hq : r.1.val.val.2 = z.val.1.1 := congrArg Prod.fst hp
  have hr : r.1.val.val.2 ∉ range d.representative := hq.symm ▸ hz
  apply (outgoingFullProductEquiv x d n).injective
  rw [Equiv.apply_symm_apply]
  symm
  change outgoingFullProductMap x d n (r.1.val,r.2) = z
  rw [outgoingFullProductMap, dif_neg hr]
  exact congrArg Subtype.val ((outgoingOriginalRegularProduct x d n).apply_symm_apply ⟨z,hz⟩)

private theorem continuousAt_of_closed_singleton_fiber {A B E : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace E]
    (p : E → B) (hp : IsClosedMap p) (f : A → E) (a : A)
    (hf : ∀ e, p e = p (f a) → e = f a)
    (hc : ContinuousAt (p ∘ f) a) : ContinuousAt f a := by
  have he : p ⁻¹' {p (f a)} = {f a} := by
    ext e
    simp only [mem_preimage, mem_singleton_iff]
    exact ⟨hf e, fun h => congrArg p h⟩
  have hn : comap p (𝓝 (p (f a))) ≤ 𝓝 (f a) := by
    simpa only [he, nhdsSet_singleton] using (hp.comap_nhds_le (y := p (f a)))
  exact ((tendsto_comap_iff).2 hc).mono_right hn

private theorem outgoingProduct_regular_open :
    IsOpen {z : OutgoingProductCollar x d n | z.1.val.2 ∉ range d.representative} := by
  have hc : Continuous (fun z : OutgoingProductCollar x d n => z.1.val.2.val) := by fun_prop
  convert (sourceCapDivisor_closed x d).isOpen_compl.preimage hc using 1
  ext z
  exact not_congr (sourceCap_boundary_iff x d z.1.val.2).symm

private theorem outgoingSeam_regular_open :
    IsOpen {z : ActualOutgoingFilledSeam x d n | z.val.1.1 ∉ range d.representative} := by
  have hc : Continuous (fun z : ActualOutgoingFilledSeam x d n => z.val.1.1.val) := by fun_prop
  convert (sourceCapDivisor_closed x d).isOpen_compl.preimage hc using 1
  ext z
  exact not_congr (sourceCap_boundary_iff x d z.val.1.1).symm

theorem outgoingFullProductMap_continuous (hn : 0 < n) : Continuous (outgoingFullProductMap x d n) := by
  classical
  letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  let π : CapFilledCarrier x d n → KnotHolonomy.Dots.SharedGeometry.E4 :=
    fun c => (capBranchedProjection x d n c).val
  have cπ : Continuous π := continuous_subtype_val.comp (capBranchedProjection_continuous x d n)
  have cp : Continuous (fun z : OutgoingProductCollar x d n => (z.1.val.2,z.2)) := by fun_prop
  have cphysical : Continuous (fun z : OutgoingProductCollar x d n =>
      π (outgoingFullProductMap x d n z).val.2) := by
    have hval : (fun z : OutgoingProductCollar x d n => π (outgoingFullProductMap x d n z).val.2) =
        (fun z => (capAttachmentCapPoint x d (z.1.val.2,z.2)).val) := by
      funext z
      change (capBranchedProjection x d n (outgoingFullProductMap x d n z).val.2).val = _
      rw [(outgoingFullProductMap x d n z).property, outgoingFullProductMap_parameter]
    rw [hval]
    exact continuous_subtype_val.comp ((capAttachmentCapPoint_isOpenEmbedding x d).continuous.comp cp)
  have ccap : Continuous (fun z : OutgoingProductCollar x d n => (outgoingFullProductMap x d n z).val.2) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z.1.val.2 ∈ range d.representative
    · apply continuousAt_of_closed_singleton_fiber π cπ.isClosedMap _ z
      · intro c hc
        apply (capProjection_axis_fiber_unique x d n (outgoingFullProductMap x d n z).val.2 c ?_ hc.symm).symm
        rw [(outgoingFullProductMap x d n z).property, outgoingFullProductMap_parameter]
        exact outgoingCapPoint_axis x d _ hz
      · exact cphysical.continuousAt
    · let U : Set (OutgoingProductCollar x d n) := {z | z.1.val.2 ∉ range d.representative}
      apply ((outgoingProduct_regular_open x d n).continuousOn_iff.mp ?_ hz)
      rw [continuousOn_iff_continuous_restrict]
      have he : (fun u : U => (outgoingFullProductMap x d n u.val).val.2) =
          (fun u => (outgoingOriginalRegularProduct x d n (⟨u.val.1,u.property⟩,u.val.2)).val.val.2) := by
        funext u
        simp only [outgoingFullProductMap, dif_neg u.property]
      change Continuous (fun u : U => (outgoingFullProductMap x d n u.val).val.2)
      rw [he]
      fun_prop
  have cpar : Continuous (fun z : OutgoingProductCollar x d n => (outgoingFullProductMap x d n z).val.1) := by
    simpa only [outgoingFullProductMap_parameter] using cp
  exact (cpar.prodMk ccap).subtype_mk _

theorem outgoingFullProductEquiv_inverse_continuous (hn : 0 < n) :
    Continuous (outgoingFullProductEquiv x d n).symm := by
  classical
  letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  let e := outgoingFullProductEquiv x d n
  let π : CapFilledCarrier x d n → KnotHolonomy.Dots.SharedGeometry.E4 :=
    fun c => (capBranchedProjection x d n c).val
  have cπ : Continuous π := continuous_subtype_val.comp (capBranchedProjection_continuous x d n)
  have cpar : Continuous (fun z : ActualOutgoingFilledSeam x d n => ((e.symm z).1.val.2,(e.symm z).2)) := by
    have he : (fun z : ActualOutgoingFilledSeam x d n => ((e.symm z).1.val.2,(e.symm z).2)) =
        (fun z => z.val.1) := funext (outgoingFullProductEquiv_inverse_parameter x d n)
    rw [he]
    fun_prop
  have hphysical (z : ActualOutgoingFilledSeam x d n) : π (e.symm z).1.val.1 = z.val.1.1.val := by
    change (capBranchedProjection x d n (e.symm z).1.val.1).val = _
    rw [show (capBranchedProjection x d n (e.symm z).1.val.1).val = (e.symm z).1.val.2.val
      from (e.symm z).1.property]
    exact congrArg (fun q : OutgoingParameter x d => q.1.val) (outgoingFullProductEquiv_inverse_parameter x d n z)
  have cphysical : Continuous (fun z : ActualOutgoingFilledSeam x d n => π (e.symm z).1.val.1) := by
    simp only [hphysical]
    fun_prop
  have ccap : Continuous (fun z : ActualOutgoingFilledSeam x d n => (e.symm z).1.val.1) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z.val.1.1 ∈ range d.representative
    · apply continuousAt_of_closed_singleton_fiber π cπ.isClosedMap _ z
      · intro c hc
        apply (capProjection_axis_fiber_unique x d n (e.symm z).1.val.1 c ?_ hc.symm).symm
        rw [show (capBranchedProjection x d n (e.symm z).1.val.1).val = z.val.1.1.val from hphysical z]
        exact (sourceCap_boundary_iff x d z.val.1.1).2 hz
      · exact cphysical.continuousAt
    · let U : Set (ActualOutgoingFilledSeam x d n) := {z | z.val.1.1 ∉ range d.representative}
      apply ((outgoingSeam_regular_open x d n).continuousOn_iff.mp ?_ hz)
      rw [continuousOn_iff_continuous_restrict]
      have he : (fun u : U => (e.symm u.val).1.val.1) =
          (fun u => ((outgoingOriginalRegularProduct x d n).symm ⟨u.val,u.property⟩).1.val.val.1) := by
        funext u
        rw [show e.symm u.val = _ from outgoingFullProductEquiv_inverse_regular x d n u.val u.property]
      change Continuous (fun u : U => (e.symm u.val).1.val.1)
      rw [he]
      fun_prop
  exact ((ccap.prodMk cpar.fst).subtype_mk _).prodMk cpar.snd

/-- The literal original full outgoing boundary times its actual attachment interval.
The axis extension uses the unique original branch fibre, and continuity follows
from the original compact filled cap; no replacement covering or clock is assumed. -/
def outgoingFullProductHomeomorph (hn : 0 < n) :
    OutgoingProductCollar x d n ≃ₜ ActualOutgoingFilledSeam x d n where
  toEquiv := outgoingFullProductEquiv x d n
  continuous_toFun := outgoingFullProductMap_continuous x d n hn
  continuous_invFun := outgoingFullProductEquiv_inverse_continuous x d n hn

@[simp] theorem outgoingFullProductHomeomorph_parameter (hn : 0 < n) (z : OutgoingProductCollar x d n) :
    (outgoingFullProductHomeomorph x d n hn z).val.1 = (z.1.val.2,z.2) :=
  outgoingFullProductMap_parameter x d n z

@[simp] theorem outgoingFullProductHomeomorph_inverse_parameter (hn : 0 < n)
    (z : ActualOutgoingFilledSeam x d n) :
    (((outgoingFullProductHomeomorph x d n hn).symm z).1.val.2,
      ((outgoingFullProductHomeomorph x d n hn).symm z).2) = z.val.1 :=
  outgoingFullProductEquiv_inverse_parameter x d n z

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
