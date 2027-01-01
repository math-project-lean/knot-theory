import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT01OutgoingSourceCollar
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT01IncomingSourceCollar
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open Geometry.GP01 Geometry.GP02
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)


open SourceActualCapAttachment

open KnotHolonomy.Geometry.SurfaceLocalGeometry
open Manifold
open scoped Manifold ContDiff
local notation "IP" => 𝓘(ℝ,Plane)

local notation "I4" => 𝓘(ℝ,V4)

local notation "I2" => 𝓡 2

local notation "T" => capAttachmentTimeOpen x d
local notation "J" => Set.Icc (0:ℝ) 1

def PhysicalCircleSliceRetraction {U : Type} [TopologicalSpace U]
    (e : (Circle × T) ≃ₜ U) (t : T) : Prop :=
    let i := fun k : Circle => e (k,t)
    let r := fun u : U => (e.symm u).1
    (Continuous i ∧ Continuous r ∧ Function.LeftInverse r i) ∧
      ∃ H : C(J × U,U),
        (∀ u, H (⟨0,by simp⟩,u) = u) ∧
        (∀ u, H (⟨1,by simp⟩,u) = i (r u)) ∧
        (∀ a k,H (a,i k) = i k) ∧ (∀ a u,r (H (a,u)) = r u)

/-- The actual uniform angular-time collar retraction fixes the physical
angular coordinate throughout. This is used on both distinct seam overlaps. -/
theorem physical_circle_slice_retraction {U : Type} [TopologicalSpace U]
    (e : (Circle × T) ≃ₜ U) (t : T) : PhysicalCircleSliceRetraction x d e t := by
  let i := fun k : Circle => e (k,t)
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
theorem actual_CT01_both_source_collar_retractions (t : T) :
    PhysicalCircleSliceRetraction x d (actual_CT01_incoming_source_collar x d G) t ∧
      PhysicalCircleSliceRetraction x d (actual_CT01_outgoing_source_collar x d G) t :=
  ⟨physical_circle_slice_retraction x d _ t,physical_circle_slice_retraction x d _ t⟩
#print axioms physical_circle_slice_retraction
#print axioms actual_CT01_both_source_collar_retractions
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
