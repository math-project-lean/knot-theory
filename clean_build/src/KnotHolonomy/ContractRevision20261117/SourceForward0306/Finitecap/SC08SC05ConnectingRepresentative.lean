import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08ActualRegularization
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC05ActualConnecting
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC01 SC05 SC07
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Vr" => (fun j : ℕ => (Erel x d n hn j : Type))
local notation "Vc" => (fun j : ℕ => (OmegaC x d n hn j : Type))
local notation "Vo" => (fun j : ℕ => (OmegaO x d n hn j : Type))
local notation "Vf" => (fun j : ℕ => (OmegaF x d n hn j : Type))
local notation "Vb" => (fun j : ℕ => (OmegaB x d n hn j : Type))
local instance sc08ConnFG : ∀ j, AddCommGroup (Vf j) := fun j => (OmegaF x d n hn j).addCommGroup
local instance sc08ConnFM : ∀ j, Module ℂ (Vf j) := fun j => (OmegaF x d n hn j).module
local instance sc08ConnBG : ∀ j, AddCommGroup (Vb j) := fun j => (OmegaB x d n hn j).addCommGroup
local instance sc08ConnBM : ∀ j, Module ℂ (Vb j) := fun j => (OmegaB x d n hn j).module
local instance sc08ConnOG : ∀ j, AddCommGroup (Vo j) := fun j => (OmegaO x d n hn j).addCommGroup
local instance sc08ConnOM : ∀ j, Module ℂ (Vo j) := fun j => (OmegaO x d n hn j).module
local instance sc08ConnCG : ∀ j, AddCommGroup (Vc j) := fun j => by
  letI : AddCommGroup (Vo j) := (OmegaO x d n hn j).addCommGroup
  exact (OmegaC x d n hn j).addCommGroup
local instance sc08ConnCM : ∀ j, Module ℂ (Vc j) := fun j => (OmegaC x d n hn j).module

def derivativeRelativeLift (k : ℕ) (a : OmegaF x d n hn k)
    (h : dBoundary x d n hn k (tangentialTrace x d n hn k a) = 0) :
    Erel x d n hn (k+1) :=
  ⟨dFilled x d n hn k a,(LinearMap.congr_fun (trace_chain x d n hn k) a).symm.trans h⟩

theorem collapseExtend_derivative (k : ℕ) (a : OmegaF x d n hn k)
    (h : dBoundary x d n hn k (tangentialTrace x d n hn k a) = 0) :
    dOrdinary x d n hn k (filledInteriorRestriction x d n hn k (collapseEndpoint x d n hn k a)) =
      (regularizeCompact x d n hn (k+1) (derivativeRelativeLift x d n hn k a h)).val := by
  have h1 := LinearMap.congr_fun (filledInteriorRestriction_chain x d n hn k)
    (collapseEndpoint x d n hn k a)
  have h2 := LinearMap.congr_fun (collapseEndpoint_chain x d n hn k) a
  exact h1.trans (congrArg (filledInteriorRestriction x d n hn (k+1)) h2)

def collapseEligible (k : ℕ) (a : OmegaF x d n hn k)
    (h : dBoundary x d n hn k (tangentialTrace x d n hn k a) = 0) :
    eligible x d n hn k :=
  ⟨filledInteriorRestriction x d n hn k (collapseEndpoint x d n hn k a),by
    change dOrdinary x d n hn k _ ∈ OmegaC x d n hn (k+1)
    exact (collapseExtend_derivative x d n hn k a h).symm ▸
      (regularizeCompact x d n hn (k+1) (derivativeRelativeLift x d n hn k a h)).property⟩

theorem actualConnecting_of_collapsedLift (k : ℕ) (a : OmegaF x d n hn k)
    (h : dBoundary x d n hn k (tangentialTrace x d n hn k a) = 0) :
    ∃ c : Cycles (V:=Vc) (dCompact x d n hn) (k+1),
      c.val = regularizeCompact x d n hn (k+1) (derivativeRelativeLift x d n hn k a h) ∧
      delta x d n hn k ((Boundaries (V:=R x d n hn) (dR x d n hn) (dR_sq x d n hn) k).mkQ
        (liftedCycle x d n hn k (collapseEligible x d n hn k a h))) =
          (Boundaries (V:=Vc) (dCompact x d n hn) (dCompact_sq x d n hn) (k+1)).mkQ c := by
  let v := collapseEligible x d n hn k a h
  refine ⟨liftClosedDerivative x d n hn k v, Subtype.ext ?_, delta_actual_representative x d n hn k v⟩
  exact collapseExtend_derivative x d n hn k a h

#print axioms actualConnecting_of_collapsedLift
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
