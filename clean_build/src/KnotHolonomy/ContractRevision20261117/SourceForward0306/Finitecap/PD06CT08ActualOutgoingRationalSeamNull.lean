import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualMVLocalDetection
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualOverlapAngularDecomposition
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08OutgoingCapUnionProjection
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory CategoryTheory.Limits TauCeti
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GP02 PD06 PD05 DG01 DG01.RationalCap DG08.CurrentPositiveCircleClass
attribute [local instance] quotientTopology
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "Y" => OriginalSigma x d G
local notation "A" => ct01ActualRetained x d G
local notation "O" => ct01ActualOutgoing x d G
local notation "B" => (ct01ActualIncoming x d G ∪ O)
local notation "W" => (A ∩ B)
local notation "T" => capAttachmentTimeOpen x d

private abbrev ct08FunctorH (k : ℕ) :=
  TopCat.toSSet ⋙ QF ⋙ HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) k

private theorem ct08_linear_map_from_circle_eq_zero {Z : ModuleCat ℚ} (f : ct08RQH1 Circle ⟶ Z)
    (b : ct08RQH1 Circle) (hb : b ≠ 0) (hf : f.hom b = 0) : f = 0 := by
  let e := circleH1Coordinates
  have nz : e b ≠ 0 := fun h => hb (e.injective (h.trans (map_zero e).symm))
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  have eq : (e v / e b) • b = v := by
    apply e.injective
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ nz]
  change f.hom v = 0
  rw [←eq,map_smul,hf,smul_zero]

private theorem ct08_H1_constant_zero {X₀ Y₀ : Type} [TopologicalSpace X₀] [TopologicalSpace Y₀] (p : Y₀) :
    (ct08FunctorH 1).map (TopCat.ofHom (ContinuousMap.const X₀ p)) = 0 := by
  let H := ct08FunctorH 1
  let a := TopCat.ofHom (ContinuousMap.const X₀ PUnit.unit)
  let b := TopCat.ofHom (ContinuousMap.const PUnit p)
  have h : TopCat.ofHom (ContinuousMap.const X₀ p) = a ≫ b := rfl
  rw [h,H.map_comp]
  have zero : IsZero (H.obj (TopCat.of PUnit)) :=
    isZero_singularHomologyFunctor_of_contractibleSpace coeff (TopCat.of PUnit) (by decide)
  rw [zero.eq_of_tgt (H.map a) 0,zero_comp]

private def ct08_outgoingRangeAngular (t : T) : C(Circle,O) :=
  ⟨fun θ => ⟨sigmaCT08OutgoingMap x d G (ct08OutgoingAttachingCircle x d G t θ),mem_range_self _⟩,
    ((sigmaCT08OutgoingMap x d G).continuous.comp
      (ct08OutgoingAttachingCircle x d G t).continuous).subtype_mk _⟩

/-- Actual geometric outgoing cap projection after the literal overlap
inclusion is constant on the incoming angular image, and exactly the
true outgoing angular map on its outgoing image. -/
private theorem ct08_actual_cap_proj_composites (q : O) (ti tout : T) :
    ((ct08_actual_cap_union_project_outgoing x d G q).comp (ct08OverlapToCapUnion x d G)).comp
      (ct08ActualAngularToOverlap x d G false ti) = ContinuousMap.const Circle q ∧
    ((ct08_actual_cap_union_project_outgoing x d G q).comp (ct08OverlapToCapUnion x d G)).comp
      (ct08ActualAngularToOverlap x d G true tout) = ct08_outgoingRangeAngular x d G tout := by
  constructor
  · apply ContinuousMap.ext
    intro θ
    let z := (ct08_actual_angular_overlap_homotopy_equiv x d G false ti).toFun θ
    let p : ct01ActualIncoming x d G := ⟨z.val.val,z.property⟩
    exact ct08_cap_union_project_outgoing_in x d G q p
  · apply ContinuousMap.ext
    intro θ
    let z := (ct08_actual_angular_overlap_homotopy_equiv x d G true tout).toFun θ
    let p : O := ⟨z.val.val,z.property⟩
    have a := ct08_cap_union_project_outgoing_out x d G q p
    have b : p = ct08_outgoingRangeAngular x d G tout θ := by
      apply Subtype.ext
      exact (ct08_actual_overlap_angular_readback_in_Sigma x d G true tout θ).trans
        (actual_CT08_retained_clock_outgoing_attachment x d G θ tout)
    exact a.trans b

/-- The native outgoing physical Circle-to-trim map acts as zero on
actual rational H1, proved from the nonzero connecting value of the same
original Sigma class, not by choosing a null cap class. -/
theorem ct08_actual_outgoing_seam_H1Q_zero
    (n : ℕ) (setup : ASDSetup.Raw.{u} d.disk n x.omega)
    (t : capAttachmentTimeOpen x d) :
    (ct08FunctorH 1).map (TopCat.ofHom (ct08OutgoingAttachingCircle x d setup.completion t)) = 0 := by
  let g := setup.completion
  let H := ct08FunctorH 1
  obtain ⟨w,nz⟩ := ct08_exists_actual_nonzero_normalized_connecting x d n setup
  let c := (ct08SigmaActualRationalConnecting x d g).hom w
  obtain ⟨a,b,hc⟩ := ct08_actual_overlap_H1_angular_sum x d g t t c
  let li := TopCat.ofHom (ct08ActualAngularToOverlap x d g false t)
  let lo := TopCat.ofHom (ct08ActualAngularToOverlap x d g true t)
  let r := TopCat.ofHom (ct08OverlapToRetainedRange x d g)
  let s := TopCat.ofHom (ct08OverlapToCapUnion x d g)
  obtain ⟨zr,zs⟩ := ct08_actual_connecting_ordinary_inclusion_zeros x d g
  have hR := ConcreteCategory.congr_hom zr w
  have hS := ConcreteCategory.congr_hom zs w
  change (H.map r).hom c = 0 at hR
  change (H.map s).hom c = 0 at hS
  have hb : b ≠ 0 := by
    intro eb
    have ha : (H.map (li ≫ r)).hom a = 0 := by
      rw [H.map_comp]
      change (H.map r).hom ((H.map li).hom a) = 0
      rw [eb,map_zero,add_zero] at hc
      exact (congrArg (H.map r).hom hc.symm).trans hR
    have hm : IsIso (H.map (li ≫ r)) :=
      ct08_actual_angular_overlap_to_retained_range_H1_iso x d g false t
    letI := hm
    have ea : a = 0 := (ModuleCat.mono_iff_injective _).mp inferInstance (ha.trans (map_zero _).symm)
    exact nz (by simpa only [ea,eb,map_zero,add_zero] using hc)
  let q0 := ct08_outgoingRangeAngular x d g t 1
  let P := TopCat.ofHom (ct08_actual_cap_union_project_outgoing x d g q0)
  have hP : (H.map (s ≫ P)).hom c = 0 := by
    rw [H.map_comp]
    change (H.map P).hom ((H.map s).hom c) = 0
    rw [hS,map_zero]
  have summand : (H.map (li ≫ s ≫ P)).hom a + (H.map (lo ≫ s ≫ P)).hom b = 0 := by
    rw [H.map_comp li (s ≫ P),H.map_comp lo (s ≫ P)]
    change (H.map (s ≫ P)).hom ((H.map li).hom a) + (H.map (s ≫ P)).hom ((H.map lo).hom b) = _
    rw [←map_add]
    exact (congrArg (H.map (s ≫ P)).hom hc.symm).trans hP
  obtain ⟨hi,ho⟩ := ct08_actual_cap_proj_composites x d g q0 t t
  have hi' : li ≫ s ≫ P = TopCat.ofHom (ContinuousMap.const Circle q0) := congrArg TopCat.ofHom hi
  have ho' : lo ≫ s ≫ P = TopCat.ofHom (ct08_outgoingRangeAngular x d g t) := congrArg TopCat.ofHom ho
  rw [hi',ho',ct08_H1_constant_zero] at summand
  have hb0 : (H.map (TopCat.ofHom (ct08_outgoingRangeAngular x d g t))).hom b = 0 := by
    simpa using summand
  have hz := ct08_linear_map_from_circle_eq_zero
    (H.map (TopCat.ofHom (ct08_outgoingRangeAngular x d g t))) b hb hb0
  let e : outgoingParameterOpen x d ≃ₜ ct01ActualOutgoing x d g :=
    (pushedOutgoingToFull_isOpenEmbedding x d g).isEmbedding.toHomeomorph
  let ee : C(outgoingParameterOpen x d,ct01ActualOutgoing x d g) := ⟨e,e.continuous⟩
  letI : IsIso (H.map (TopCat.ofHom ee)) := absoluteSupportEquiv e.toHomotopyEquiv 1
  have ebound : ct08_outgoingRangeAngular x d g t = ee.comp (ct08OutgoingAttachingCircle x d g t) := by
    apply ContinuousMap.ext
    intro θ
    apply Subtype.ext
    rfl
  rw [ebound] at hz
  change H.map (TopCat.ofHom (ct08OutgoingAttachingCircle x d g t) ≫ TopCat.ofHom ee) = 0 at hz
  rw [H.map_comp] at hz
  apply (cancel_mono (H.map (TopCat.ofHom ee))).mp
  simpa only [zero_comp] using hz

#print axioms ct08_actual_outgoing_seam_H1Q_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
