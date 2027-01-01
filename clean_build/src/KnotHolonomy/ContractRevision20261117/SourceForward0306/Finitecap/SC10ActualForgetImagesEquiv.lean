import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08RegularizedForgetSquare
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC04
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 410000
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC10
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC01 SC07 SC08 SC04
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

local notation "Vc" => (fun k : ℕ => (OmegaC x d n hn k : Type))
local instance sc08RFcG : ∀ k, AddCommGroup (Vc k) := SC01.compactGroups x d n hn
local instance sc08RFcM : ∀ k, Module ℂ (Vc k) := SC01.compactModules x d n hn
local notation "Vr" => (fun k : ℕ => (Erel x d n hn k : Type))
local instance sc08RFrG : ∀ k, AddCommGroup (Vr k) := SC01.relativeGroups x d n hn
local instance sc08RFrM : ∀ k, Module ℂ (Vr k) := SC01.relativeMods x d n hn
local notation "Vo" => (fun k : ℕ => (OmegaO x d n hn k : Type))
local instance sc08RFoG : ∀ k, AddCommGroup (Vo k) := SC01.ordinaryGroups x d n hn
local instance sc08RFoM : ∀ k, Module ℂ (Vo k) := SC01.ordinaryModules x d n hn
local notation "Vf" => (fun k : ℕ => (OmegaF x d n hn k : Type))
local instance sc08RFfG : ∀ k, AddCommGroup (Vf k) := SC01.filledGroups x d n hn
local instance sc08RFfM : ∀ k, Module ℂ (Vf k) := SC01.filledMods x d n hn


local instance sc10CycleRG (k : ℕ) : AddCommGroup ↥(Cycles (V:=Vr) (dRel x d n hn) k) :=
  (Cycles (V:=Vr) (dRel x d n hn) k).addCommGroup
local instance sc10CycleRM (k : ℕ) : Module ℂ ↥(Cycles (V:=Vr) (dRel x d n hn) k) :=
  (Cycles (V:=Vr) (dRel x d n hn) k).module
local instance sc10HRG (k : ℕ) : AddCommGroup (HRel x d n hn k) := by
  change AddCommGroup (↥(Cycles (V:=Vr) (dRel x d n hn) k) ⧸ _)
  infer_instance
local instance sc10HRM (k : ℕ) : Module ℂ (HRel x d n hn k) := by
  change Module ℂ (↥(Cycles (V:=Vr) (dRel x d n hn) k) ⧸ _)
  infer_instance

/-- An ambient equivalence and actual preimages for both forget arrows restrict to an equivalence. -/
private def imageEquivalence {U V R S : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup R] [Module ℂ R] [AddCommGroup S] [Module ℂ S]
    (E : U ≃ₗ[ℂ] V) (f : R →ₗ[ℂ] U) (g : S →ₗ[ℂ] V) (u : R → S) (v : S → R)
    (hu : ∀ a, g (u a) = E (f a)) (hv : ∀ a, E (f (v a)) = g a) :
    LinearMap.range f ≃ₗ[ℂ] LinearMap.range g where
  toFun := fun b => ⟨E b.val, by obtain ⟨a,ha⟩ := b.property; exact ⟨u a,(hu a).trans (congrArg E ha)⟩⟩
  invFun := fun b => ⟨E.symm b.val, by
    obtain ⟨a,ha⟩ := b.property
    exact ⟨v a,E.injective ((hv a).trans (ha.trans (E.apply_symm_apply b.val).symm))⟩⟩
  left_inv := fun b => Subtype.ext (E.symm_apply_apply b.val)
  right_inv := fun b => Subtype.ext (E.apply_symm_apply b.val)
  map_add' := fun b c => Subtype.ext (E.map_add b.val c.val)
  map_smul' := fun t b => Subtype.ext (E.map_smul t b.val)

/-- Exact image of the original relative forget versus exact image of SC04's j. -/
def actualForgetImagesEquiv (k : ℕ) :
    LinearMap.range (forgetRelative x d n hn k) ≃ₗ[ℂ]
      LinearMap.range (compactForgetH x d n hn k) :=
  imageEquivalence ((sc07Data x d n hn).equivalence k) (forgetRelative x d n hn k)
    (compactForgetH x d n hn k) (regularizeH x d n hn k) (zeroExtendH x d n hn k)
    (regularizeH_forget_square_inverse x d n hn k) (LinearMap.congr_fun (zeroExtendH_forget_square x d n hn k))

theorem actualForgetImagesEquiv_val (k : ℕ) (v : LinearMap.range (forgetRelative x d n hn k)) :
    (actualForgetImagesEquiv x d n hn k v).val = ((sc07Data x d n hn).equivalence k) v.val := rfl

#print axioms actualForgetImagesEquiv
#print axioms actualForgetImagesEquiv_val
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC10
