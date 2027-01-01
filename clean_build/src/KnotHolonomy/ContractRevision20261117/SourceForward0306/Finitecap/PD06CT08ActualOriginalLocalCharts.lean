import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08OriginalCoreInteriorOpen
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false
set_option backward.isDefEq.respectTransparency false
open Set Manifold Function Topology
open scoped Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GP02 PD06
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "P" => PuncturedSource d.disk
local notation "Y" => OriginalSigma x d G

abbrev ct08OriginalPlaneInterior : Set P := Subtype.val ⁻¹' interior (P : Set E2)

theorem ct08_original_plane_interior_iff (p : P) :
    p ∈ ct08OriginalPlaneInterior x d ↔ (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p :=
  (puncturedSource_isInteriorPoint_iff d.disk p).symm

private def ct08InteriorToAmbient : ct08OriginalPlaneInterior x d ≃ₜ interior (P : Set E2) where
  toFun p := ⟨p.val.val,p.property⟩
  invFun q := ⟨⟨q.val,interior_subset q.property⟩,q.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk (fun q => interior_subset q.property)).subtype_mk _

private def ct08AffineSourceHomeo (p : P) (r : ℝ) (hr : 0 < r) : E2 ≃ₜ E2 where
  toFun q := r⁻¹ • (q - p.val)
  invFun q := p.val + r • q
  left_inv q := by
    change p.val + r • (r⁻¹ • (q-p.val)) = q
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
    abel
  right_inv q := by
    change r⁻¹ • (p.val+r • q-p.val) = q
    rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  continuous_toFun := by
    have h : Continuous (fun q : E2 => q - p.val) := continuous_id.sub continuous_const
    exact h.const_smul (r⁻¹)
  continuous_invFun := by
    have h : Continuous (fun y : E2 => r • y) := continuous_id.const_smul r
    exact continuous_const.add h

/-- Two genuine local charts from the actual original source: the
literal source affine cube reading, and the literal source-to-Σ inclusion.
They agree with the corresponding original global maps on an open
neighborhood of the chosen source interior point. -/
theorem ct08_actual_source_local_charts (p : P) (hp : (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p)
    (r : ℝ) (hr : 0 < r) :
    ∃ e : OpenPartialHomeomorph P E2, ∃ c : OpenPartialHomeomorph P Y,
      let U := ct08OriginalPlaneInterior x d
      p ∈ U ∧ IsOpen U ∧ U ⊆ e.source ∧ U ⊆ c.source ∧
        EqOn e (sourceChartScale p r) U ∧ EqOn c (actual_CT08_whole_original_source_to_Sigma x d G) U := by
  let U := ct08OriginalPlaneInterior x d
  let a : U → P := Subtype.val
  let f := actual_CT08_whole_original_source_to_Sigma x d G
  let v : U → Y := f ∘ a
  let E := ct08AffineSourceHomeo x d p r hr
  let b : U → E2 := fun q => sourceChartScale p r q.val
  have pu : p ∈ U := (ct08_original_plane_interior_iff x d p).mpr hp
  have o : IsOpen U := isOpen_interior.preimage continuous_subtype_val
  have oa : IsOpenEmbedding a := o.isOpenEmbedding_subtypeVal
  have ob : IsOpenEmbedding b := by
    change IsOpenEmbedding (E ∘ Subtype.val ∘ ct08InteriorToAmbient x d)
    exact E.isOpenEmbedding.comp
      (isOpen_interior.isOpenEmbedding_subtypeVal.comp (ct08InteriorToAmbient x d).isOpenEmbedding)
  have vc : Continuous v := f.continuous.comp continuous_subtype_val
  have vi : Injective v := by
    intro k l h
    apply Subtype.ext
    exact ct08_original_core_lift_injective x d G
      ((retainedInDivisor_open x d G).injective h)
  have vo : IsOpenMap v := by
    intro A ha
    change IsOpen ((⇑f ∘ a) '' A)
    rw [image_comp]
    exact ct08_original_core_interior_image_open x d G _ (oa.isOpenMap A ha)
      (fun z hz => (ct08_original_plane_interior_iff x d z).mp (by rcases hz with ⟨q,_,rfl⟩; exact q.property))
  have ov := IsOpenEmbedding.of_continuous_injective_isOpenMap vc vi vo
  letI : Nonempty U := ⟨⟨p,pu⟩⟩
  let base := oa.toOpenPartialHomeomorph a
  let ec := ob.toOpenPartialHomeomorph b
  let cc := ov.toOpenPartialHomeomorph v
  let e := base.symm.trans ec
  let c := base.symm.trans cc
  have fa (q : U) : base.symm (a q) = q := oa.toOpenPartialHomeomorph_left_inv a (x:=q)
  have es : U ⊆ e.source := by
    intro z hz
    let q : U := ⟨z,hz⟩
    refine ⟨?_,?_⟩
    · change a q ∈ base.target
      rw [oa.toOpenPartialHomeomorph_target]
      exact mem_range_self q
    · rw [ob.toOpenPartialHomeomorph_source]
      trivial
  have cs : U ⊆ c.source := by
    intro z hz
    let q : U := ⟨z,hz⟩
    refine ⟨?_,?_⟩
    · change a q ∈ base.target
      rw [oa.toOpenPartialHomeomorph_target]
      exact mem_range_self q
    · rw [ov.toOpenPartialHomeomorph_source]
      trivial
  refine ⟨e,c,pu,o,es,cs,?_,?_⟩
  · intro z hz
    let q : U := ⟨z,hz⟩
    change b (base.symm (a q)) = sourceChartScale p r z
    rw [fa]
  · intro z hz
    let q : U := ⟨z,hz⟩
    change v (base.symm (a q)) = f z
    rw [fa] <;> rfl

#print axioms ct08_original_plane_interior_iff
#print axioms ct08_actual_source_local_charts
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
