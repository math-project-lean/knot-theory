import CT01SameAmbientClockSourceRetraction
import Mathlib.Topology.Constructions.SumProd
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold CategoryTheory DifferentialGeometry.Topology
open scoped ContDiff Manifold InnerProductSpace
open _root_.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03.FullActualSourceOverlapSDR
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open OriginalEulerCover GP031045V2 GP031046 GP031047 GP031048 GP031049 GP031050 GP031055 GP031058
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d


local notation "J" => Set.Icc (0:ℝ) 1


open SameAmbientClockSourceRetraction
open CT01CurrentLiteralSourceCircleHomeomorph

private def inclUnionLeft {X : Type} {A B : Set X} (a : A) : ↥(A ∪ B) := ⟨a.val,Or.inl a.property⟩
private def inclUnionRight {X : Type} {A B : Set X} (b : B) : ↥(A ∪ B) := ⟨b.val,Or.inr b.property⟩

def disjointOpenSumHomeo {X : Type} [TopologicalSpace X] (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) (h : Disjoint A B) : (↥A ⊕ ↥B) ≃ₜ ↥(A ∪ B) := by
  let f : (↥A ⊕ ↥B) → ↥(A ∪ B) := Sum.elim inclUnionLeft inclUnionRight
  have cf : Continuous f := (continuous_subtype_val.subtype_mk _).sumElim
    (continuous_subtype_val.subtype_mk _)
  have inj : Injective f := by
    intro p q eq
    rcases p with a|b <;> rcases q with aa|bb
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun p : ↥(A ∪ B) => p.val) eq))
    · exact (Set.disjoint_left.mp h a.property (show a.val ∈ B from
        (show a.val = bb.val from congrArg (fun p : ↥(A ∪ B) => p.val) eq).symm ▸ bb.property)).elim
    · exact (Set.disjoint_left.mp h aa.property (show aa.val ∈ B from
        (show b.val = aa.val from congrArg (fun p : ↥(A ∪ B) => p.val) eq) ▸ b.property)).elim
    · exact congrArg Sum.inr (Subtype.ext (congrArg (fun p : ↥(A ∪ B) => p.val) eq))
  have sur : Surjective f := by
    rintro ⟨p,hp⟩
    rcases hp with h|h
    · exact ⟨Sum.inl ⟨p,h⟩,rfl⟩
    · exact ⟨Sum.inr ⟨p,h⟩,rfl⟩
  let E := Equiv.ofBijective f ⟨inj,sur⟩
  apply E.toHomeomorphOfContinuousOpen cf
  intro U hU
  have openA := hA.isOpenMap_subtype_val (Sum.inl ⁻¹' U) (hU.preimage continuous_inl)
  have openB := hB.isOpenMap_subtype_val (Sum.inr ⁻¹' U) (hU.preimage continuous_inr)
  have eq : E '' U = (Subtype.val : ↥(A ∪ B) → X) ⁻¹'
      (((Subtype.val : A → X) '' (Sum.inl ⁻¹' U)) ∪ ((Subtype.val : B → X) '' (Sum.inr ⁻¹' U))) := by
    ext p
    constructor
    · rintro ⟨a,ha,rfl⟩
      rcases a with a|b
      · exact Or.inl ⟨a,ha,rfl⟩
      · exact Or.inr ⟨b,ha,rfl⟩
    · rintro (⟨a,ha,eq⟩|⟨b,hb,eq⟩)
      · exact ⟨Sum.inl a,ha,Subtype.ext eq⟩
      · exact ⟨Sum.inr b,hb,Subtype.ext eq⟩
  rw [eq]
  exact (openA.union openB).preimage continuous_subtype_val

local notation "Ret" => ct01ActualRetained x d G
local notation "In" => ct01ActualIncoming x d G
local notation "Out" => ct01ActualOutgoing x d G
local notation "Ov" => ↥((In ∪ Out) ∩ Ret)
local notation "Ang" => Circle ⊕ Circle

def literalActualSourceOverlapClockHomeomorph : (Ang × T) ≃ₜ Ov := by
  obtain ⟨hr,hi,ho,_,_⟩ := ct01_actual_sigma_open_cover x d G
  let split : (Ang × T) ≃ₜ ((Circle × T) ⊕ (Circle × T)) :=
    Homeomorph.sumProdDistrib
  exact split.trans ((Homeomorph.sumCongr (actual_CT01_incoming_sigma_intersection x d G)
    (actual_CT01_outgoing_sigma_intersection x d G)).trans
    ((disjointOpenSumHomeo _ _ (hi.inter hr) (ho.inter hr)
      (actual_CT01_sigma_collar_intersection_partition x d G).2).trans
      (Homeomorph.setCongr (actual_CT01_sigma_collar_intersection_partition x d G).1.symm)))

theorem literalActualSourceOverlapClock_compact_readback (t : T) (a : Ang) :
    (literalActualSourceOverlapClockHomeomorph x d G (a,t)).val =
      (ct01_current_literal_source_circle_homeomorph x d G t a).val := by
  rcases a with a|a
  · exact (actual_CT01_source_overlap_sections_are_compact_seam x d G t).1 a
  · exact (actual_CT01_source_overlap_sections_are_compact_seam x d G t).2 a

def sourceLabelSliceRetraction {V U : Type} [TopologicalSpace V] [TopologicalSpace U]
    (e : (V × T) ≃ₜ U) (t : T) : Prop :=
    let i := fun k : V => e (k,t)
    let r := fun u : U => (e.symm u).1
    (Continuous i ∧ Continuous r ∧ Function.LeftInverse r i) ∧
      ∃ H : C(J × U,U),
        (∀ u, H (⟨0,by simp⟩,u) = u) ∧
        (∀ u, H (⟨1,by simp⟩,u) = i (r u)) ∧
        (∀ a k,H (a,i k) = i k) ∧ (∀ a u,r (H (a,u)) = r u)

/-- The actual source collar retraction fixes the physical
angular coordinate throughout. This is used on both distinct seam overlaps. -/
theorem actual_source_label_slice_retraction {V U : Type} [TopologicalSpace V] [TopologicalSpace U]
    (e : (V × T) ≃ₜ U) (t : T) : sourceLabelSliceRetraction x d e t := by
  let i := fun k : V => e (k,t)
  let r := fun u : U => (e.symm u).1
  have ci : Continuous i := e.continuous.comp (continuous_id.prodMk continuous_const)
  have cr : Continuous r := continuous_fst.comp e.symm.continuous
  have lr : Function.LeftInverse r i := fun k => congrArg Prod.fst (e.symm_apply_apply (k,t))
  refine ⟨⟨ci,cr,lr⟩,?_⟩
  let v := fun s : J × U => (1-s.1.val) * (e.symm s.2).2.val + s.1.val * t.val
  have vt (s : J × U) : v s ∈ (T : Set ℝ) := by
    have cv : Convex ℝ (T : Set ℝ) := convex_Ioo _ _
    exact cv (e.symm s.2).2.property t.property (by linarith [s.1.property.2]) s.1.property.1 (by ring)
  have c₁ : Continuous (fun s : J × U => s.1.val) := continuous_subtype_val.comp continuous_fst
  have c₂ : Continuous (fun s : J × U => (e.symm s.2).2.val) :=
    (continuous_subtype_val.comp (continuous_snd.comp e.symm.continuous)).comp continuous_snd
  have cv : Continuous v := ((continuous_const.sub c₁).mul c₂).add (c₁.mul continuous_const)
  let h : C(J × U,U) := ⟨fun s => e (r s.2,⟨v s,vt s⟩),
    e.continuous.comp ((cr.comp continuous_snd).prodMk (cv.subtype_mk _))⟩
  refine ⟨h,?_,?_,?_,?_⟩
  · intro u
    change e (r u,⟨(1-0) * (e.symm u).2.val + 0 * t.val,_⟩) = u
    have E : (r u,⟨(1-0) * (e.symm u).2.val + 0 * t.val,vt (⟨0,by simp⟩,u)⟩) = e.symm u :=
      Prod.ext rfl (Subtype.ext (by simp))
    rw [E,e.apply_symm_apply]
  · intro u
    change e (r u,⟨(1-1) * (e.symm u).2.val + 1 * t.val,_⟩) = e (r u,t)
    congr 1
    exact Prod.ext rfl (Subtype.ext (by simp))
  · intro a k
    change e (r (i k),⟨(1-a.val) * (e.symm (i k)).2.val + a.val * t.val,_⟩) = i k
    congr 1
    apply Prod.ext (lr k)
    apply Subtype.ext
    have E : e.symm (i k) = (k,t) := e.symm_apply_apply _
    simp only [E]
    ring
  · intro a u
    change (e.symm (e (r u,⟨v (a,u),vt (a,u)⟩))).1 = r u
    rw [e.symm_apply_apply]



theorem actual_CT01_full_source_overlap_strong_retraction (t : T) :
    sourceLabelSliceRetraction x d (literalActualSourceOverlapClockHomeomorph x d G) t ∧
    (∀ a, (literalActualSourceOverlapClockHomeomorph x d G (a,t)).val =
      (ct01_current_literal_source_circle_homeomorph x d G t a).val) :=
  ⟨actual_source_label_slice_retraction x d _ t,literalActualSourceOverlapClock_compact_readback x d G t⟩

#print axioms literalActualSourceOverlapClock_compact_readback
#print axioms actual_CT01_full_source_overlap_strong_retraction
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03.FullActualSourceOverlapSDR
