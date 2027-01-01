import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC10OriginalForgetFormIsometry
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC10OriginalFilledCyclePair
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 410000
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC01 SC02 SC03 SC07 SC08 SC04 SC09 SC10
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

local notation "Vc" => (fun k : ℕ => (OmegaC x d n hn k : Type))
local instance sc10CancG : ∀ k, AddCommGroup (Vc k) := SC01.compactGroups x d n hn
local instance sc10CancM : ∀ k, Module ℂ (Vc k) := SC01.compactModules x d n hn
local notation "Vr" => (fun k : ℕ => (Erel x d n hn k : Type))
local instance sc10CanrG : ∀ k, AddCommGroup (Vr k) := SC01.relativeGroups x d n hn
local instance sc10CanrM : ∀ k, Module ℂ (Vr k) := SC01.relativeMods x d n hn
local notation "Vo" => (fun k : ℕ => (OmegaO x d n hn k : Type))
local instance sc10CanoG : ∀ k, AddCommGroup (Vo k) := SC01.ordinaryGroups x d n hn
local instance sc10CanoM : ∀ k, Module ℂ (Vo k) := SC01.ordinaryModules x d n hn
local notation "Vf" => (fun k : ℕ => (OmegaF x d n hn k : Type))
local instance sc10CanfG : ∀ k, AddCommGroup (Vf k) := SC01.filledGroups x d n hn
local instance sc10CanfM : ∀ k, Module ℂ (Vf k) := SC01.filledMods x d n hn


local instance sc10CanCyRG (k : ℕ) : AddCommGroup ↥(Cycles (V:=Vr) (dRel x d n hn) k) :=
  (Cycles (V:=Vr) (dRel x d n hn) k).addCommGroup
local instance sc10CanCyRM (k : ℕ) : Module ℂ ↥(Cycles (V:=Vr) (dRel x d n hn) k) :=
  (Cycles (V:=Vr) (dRel x d n hn) k).module
local instance sc10CanHRG (k : ℕ) : AddCommGroup (HRel x d n hn k) := by
  change AddCommGroup (↥(Cycles (V:=Vr) (dRel x d n hn) k) ⧸ _)
  infer_instance
local instance sc10CanHRM (k : ℕ) : Module ℂ (HRel x d n hn k) := by
  change Module ℂ (↥(Cycles (V:=Vr) (dRel x d n hn) k) ⧸ _)
  infer_instance



local notation "dr" => (dRel x d n hn)
local notation "df" => (dFilled x d n hn)
local notation "dc" => (dCompact x d n hn)
local notation "do_" => (dOrdinary x d n hn)
local notation "Br" => (Boundaries (V:=Vr) dr (dRel_sq x d n hn))
local notation "Bf" => (Boundaries (V:=Vf) df (dFilled_sq x d n hn))
local notation "Bc" => (Boundaries (V:=Vc) dc (dCompact_sq x d n hn))
local notation "Bo" => (Boundaries (V:=Vo) do_ (ordinary_D_squared x d n hn))
local notation "res" => (filledInteriorRestriction x d n hn)
local notation "r" => (regularizeCompact x d n hn)


abbrev SC10RelativePairFamily := ∀ p : Fin 5, HRel x d n hn p.val →ₛₗ[starRingEnd ℂ] (HF x d n hn (4-p.val) →ₗ[ℂ] ℂ)

def SC10RawPairReadback (P : SC10RelativePairFamily x d n hn) : Prop :=
  ∀ (p : Fin 5) (a : Cycles (V:=Vr) dr p.val) (b : Cycles (V:=Vf) df (4-p.val)),
    P p ((Br p.val).mkQ a) ((Bf (4-p.val)).mkQ b) = originalFilledFirstValue x d n hn p a.val b.val

def SC10RegularizationReadback : Prop :=
  ∀ (p : Fin 5) (a : Cycles (V:=Vr) dr p.val) (b : Cycles (V:=Vf) df (4-p.val)),
    originalFilledFirstValue x d n hn p a.val b.val =
      originalFilledFirstValue x d n hn p (zeroExtendRelative x d n hn p.val (r p.val a.val)) b.val

def SC10ImageReadback : Prop :=
  ∀ v w : LinearMap.range (forgetRelative x d n hn 2), relativeForgetImageForm x d n hn v w =
    compactForgetImageForm x d n hn ((actualForgetImagesEquiv x d n hn 2) v)
      ((actualForgetImagesEquiv x d n hn 2) w)

structure SC10CoreData (T : Type) (raw : T → Prop) (reg iso : Prop) where
  pairing : T
  literal : raw pairing
  regularizes : reg
  image_isometry : iso

abbrev SC10Data := SC10CoreData (SC10RelativePairFamily x d n hn) (SC10RawPairReadback x d n hn)
  (SC10RegularizationReadback x d n hn) (SC10ImageReadback x d n hn)

def actualSC10 : SC10Data x d n hn :=
  ⟨regularizedRelativeMixed x d n hn, regularizedRelativeMixed_eq_originalFilledFirstValue x d n hn,
    fun p a b => (originalFilledFirstValue_regularized x d n hn p a.val b.val a.property b.property).symm, actualForgetImage_formIsometry x d n hn⟩

#print axioms actualSC10
end KnotHolonomy.ContractRevision20261117.SourceForward0306
