import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08ActualRegularization
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC01 SC07
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "VR" => (fun k : ℕ => (Erel x d n hn k : Type))
local instance sc08RelHomGr : ∀ k, AddCommGroup (VR k) := SC01.relativeGroups x d n hn
local instance sc08RelHomMod : ∀ k, Module ℂ (VR k) := SC01.relativeMods x d n hn
local notation "KF" => (actualCollapsePrism x d n hn)
local notation "DF" => (dFilled x d n hn)
local notation "DR" => (dRel x d n hn)

def regularizeRelative (k : ℕ) : Erel x d n hn k →ₗ[ℂ] Erel x d n hn k :=
  (supportedToRelative x d n hn k).comp (regularizeFilled x d n hn k)

def relativePrismLower (k : ℕ) : Erel x d n hn (k+1) →ₗ[ℂ] Erel x d n hn k :=
  (((KF).lower k).comp (Erel x d n hn (k+1)).subtype).codRestrict
    (Erel x d n hn k) (fun a => actualPrism_tangential_zero x d n hn k a.val)

def actualRelativePrism :
    EndpointCochainHomotopy (V := VR) (W := VR) DR DR
      (regularizeRelative x d n hn) (fun _ => LinearMap.id) where
  lower := relativePrismLower x d n hn
  degreeZero := by
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    exact LinearMap.congr_fun ((KF).degreeZero) a.val
  degreeSucc k := by
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    exact LinearMap.congr_fun ((KF).degreeSucc k) a.val

def supportedPrismLower (k : ℕ) : filledCompact x d n hn (k+1) →ₗ[ℂ] filledCompact x d n hn k :=
  (((KF).lower k).comp (filledCompact x d n hn (k+1)).subtype).codRestrict
    (filledCompact x d n hn k) (fun a => by
      obtain ⟨A,hA,hAO,hz⟩ := a.property
      exact actualPrism_hasCompactInteriorBound x d n hn k a.val hA hAO hz)

#print axioms actualRelativePrism
#print axioms supportedPrismLower
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
