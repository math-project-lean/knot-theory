import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06BoundaryGermCochain
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
open GC01 SC01 SC05 SC07 SC08 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceActualCapInteriorModel
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "OB" => OmegaB x d n hn
local notation "O" => OmegaO x d n hn
local notation "Vb" => (fun k : ℕ => (OB k : Type))
local notation "Vo" => (fun k : ℕ => (O k : Type))
local instance gBext : ∀ k, AddCommGroup (Vb k) := fun k => (OB k).addCommGroup
local instance mBext : ∀ k, Module ℂ (Vb k) := fun k => (OB k).module
local instance gOext : ∀ k, AddCommGroup (Vo k) := fun k => (O k).addCommGroup
local instance mOext : ∀ k, Module ℂ (Vo k) := fun k => (O k).module
local instance gRext : ∀ k, AddCommGroup (R x d n hn k) := fun _ => inferInstance
local instance mRext : ∀ k, Module ℂ (R x d n hn k) := fun _ => inferInstance
variable (A : ActualNativeCollarData x d n hn) {r : ℝ} (hr : r ≤ A.time) (hp : 0 < r)
local notation "RR" => R x d n hn
local notation "DR" => dR x d n hn
local notation "DB" => dBoundary x d n hn
local notation "zR" => dR_sq x d n hn
local notation "zB" => dBoundary_sq x d n hn
local notation "Germ" => boundaryGermCochain x d n hn A hr hp
local notation "hG" => boundaryGermCochain_chain x d n hn A hr hp
def boundaryGermH (k : ℕ) : HB x d n hn k →ₗ[ℂ] HR x d n hn k :=
  inducedCohomologyMap (V:=Vb) (W:=RR) DB DR zB zR Germ hG k
theorem boundaryGermH_rep (k : ℕ) (β : Cycles (V:=Vb) DB k) :
    boundaryGermH x d n hn A hr hp k ((Boundaries (V:=Vb) DB zB k).mkQ β) =
      (Boundaries (V:=RR) DR zR k).mkQ (cycleMap (V:=Vb) (W:=RR) DB DR Germ hG k β) := rfl
theorem boundaryGermH_of_quotient_lift (k : ℕ) (β : Cycles (V:=Vb) DB k)
    (a : Cycles (V:=RR) DR k) (ha : a.val = Germ k β.val) :
    boundaryGermH x d n hn A hr hp k ((Boundaries (V:=Vb) DB zB k).mkQ β) =
      (Boundaries (V:=RR) DR zR k).mkQ a := by
  rw [boundaryGermH_rep]
  exact congrArg (Boundaries (V:=RR) DR zR k).mkQ (Subtype.ext ha.symm)
#print axioms boundaryGermH
#print axioms boundaryGermH_of_quotient_lift
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
