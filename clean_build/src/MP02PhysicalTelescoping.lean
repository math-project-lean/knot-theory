import MP02ActualAdjacentShift
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped BigOperators unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.ContractRevision20261109
open KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopNaturality
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapIntrinsicCollar
open SourceActualSeifertCap SourceActualCapNormalCharts
open CurrentCoefficients SC20Actual MP01Physical DG08 DG08.NativeCut

theorem finite_actual_differences {A : Type*} [AddCommGroup A] (p : ℕ) (f : Fin (p+1) → A) :
    (∑ j : Fin p, (f j.succ - f j.castSucc)) = f (Fin.last p)-f 0 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Fin.sum_univ_succ]
    have h := ih (fun j => f j.succ)
    change (f (0:Fin (p+1)).succ - f (0:Fin (p+1)).castSucc) +
      (∑ j : Fin p, (f j.succ.succ - f j.castSucc.succ)) = _
    rw [h]
    have e : (Fin.last p).succ = Fin.last (p+1) := rfl
    rw [e]
    change (f _ - f 0) + (f _ - f _) = _
    abel

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
local notation "N" => p+1
local notation "hn" => Nat.zero_lt_succ p

theorem actual_cycles_last_negative_sum {a : CapSurface x} (γ : Path a a) :
    capMembraneDifferenceCycle x d N hn (Fin.last p) 0 γ =
      -∑ j : Fin p, capMembraneDifferenceCycle x d N hn j.castSucc j.succ γ := by
  apply (cancel_mono ((chainComplexQ (CapFilledCarrier x d N)).iCycles 2)).mp
  rw [Preadditive.neg_comp,Preadditive.sum_comp]
  simp only [capMembraneDifferenceCycle_iCycles]
  rw [finite_actual_differences p (fun j => capLoopMembrane x d N hn j γ)]
  abel

theorem actual_class_last_negative_sum {a : CapSurface x} (γ : Path a a) :
    capMembraneDifferenceClass x d N hn (Fin.last p) 0 γ =
      -∑ j : Fin p, capMembraneDifferenceClass x d N hn j.castSucc j.succ γ := by
  unfold capMembraneDifferenceClass
  rw [actual_cycles_last_negative_sum,Preadditive.neg_comp,Preadditive.sum_comp]
#print axioms actual_cycles_last_negative_sum
#print axioms actual_class_last_negative_sum
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02
