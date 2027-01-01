import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC05ActualSupportQuotient
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC05LiftDescent
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC05
open SC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "O" => OmegaO x d n hn
local notation "WC" => OmegaC x d n hn
local notation "D" => dOrdinary x d n hn
local notation "C" => dCompact x d n hn
local notation "J" => piR x d n hn
local notation "DR" => dR x d n hn
local notation "Vc" => (fun j : ℕ => (WC j : Type))
local notation "Vo" => (fun j : ℕ => (O j : Type))
local instance oGrp : ∀ j, AddCommGroup (Vo j) := fun j => (O j).addCommGroup
local instance oMod : ∀ j, Module ℂ (Vo j) := fun j => (O j).module
local instance cGrp : ∀ j, AddCommGroup (Vc j) := fun j => by
  letI : AddCommGroup (Vo j) := (O j).addCommGroup
  exact (WC j).addCommGroup
local instance cMod : ∀ j, Module ℂ (Vc j) := fun j => (WC j).module
abbrev eligible (k : ℕ) := (WC (k+1)).comap (D k)
def liftedCycle (k : ℕ) : eligible x d n hn k →ₗ[ℂ] Cycles (V:=R x d n hn) DR k :=
  ((J k).comp (eligible x d n hn k).subtype).codRestrict _ (fun a =>
    (cycle_of_rep_iff x d n hn k a.val).mpr a.property)
theorem liftedCycle_surj (k : ℕ) : Function.Surjective (liftedCycle x d n hn k) := by
  intro z
  obtain ⟨a,ha⟩ := projection_surj x d n hn k z.val
  have h : DR k (J k a) = 0 := by rw [ha]; exact z.property
  exact ⟨⟨a,(cycle_of_rep_iff x d n hn k a).mp h⟩,Subtype.ext ha⟩
def liftDerivative (k : ℕ) : eligible x d n hn k →ₗ[ℂ] WC (k+1) :=
  ((D k).comp (eligible x d n hn k).subtype).codRestrict _ (fun a => a.property)
def liftClosedDerivative (k : ℕ) : eligible x d n hn k →ₗ[ℂ] Cycles (V:=Vc) C (k+1) :=
  (liftDerivative x d n hn k).codRestrict _ (fun a =>
    Subtype.ext (LinearMap.congr_fun (ordinary_D_squared x d n hn k) a.val))
def liftClass (k : ℕ) : eligible x d n hn k →ₗ[ℂ] Hc x d n hn (k+1) :=
  ((Boundaries (V:=Vc) C (dCompact_sq x d n hn) (k+1)).mkQ).comp (liftClosedDerivative x d n hn k)
/-- Two actual ordinary lifts differ by a compact form; the change in
their compact derivative is the compact boundary of this very difference. -/
theorem compact_lift_change (k : ℕ) :
    LinearMap.ker (liftedCycle x d n hn k) ≤ LinearMap.ker (liftClass x d n hn k) := by
  intro a ha
  have hq : J k a.val = 0 := congrArg Subtype.val (show liftedCycle x d n hn k a = 0 from ha)
  have hw : a.val ∈ WC k := (Submodule.Quotient.mk_eq_zero (WC k)).mp hq
  change (Boundaries (V:=Vc) C (dCompact_sq x d n hn) (k+1)).mkQ (liftClosedDerivative x d n hn k a) = 0
  apply (Submodule.Quotient.mk_eq_zero (Boundaries (V:=Vc) C (dCompact_sq x d n hn) (k+1))).mpr
  exact ⟨⟨a.val,hw⟩,rfl⟩
def deltaOnCycles (k : ℕ) : Cycles (V:=R x d n hn) DR k →ₗ[ℂ] Hc x d n hn (k+1) :=
  descendSurj (liftedCycle x d n hn k) (liftedCycle_surj x d n hn k)
    (liftClass x d n hn k) (compact_lift_change x d n hn k)
theorem delta_lift (k : ℕ) (a : eligible x d n hn k) :
    deltaOnCycles x d n hn k (liftedCycle x d n hn k a) = liftClass x d n hn k a :=
  descendSurj_apply _ _ _ _ a
#print axioms compact_lift_change
#print axioms delta_lift
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC05
