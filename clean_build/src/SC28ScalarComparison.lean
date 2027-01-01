import SC28AnalyticReduction
import SC25TraceComparison

universe uRaw36

/-! Full scalar comparison: the independently defined PD-inverse / forget /
Kronecker form agrees with the original positive relative integral. The
P029 relative term is reused, and the missing scalar equality is proved here. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC28
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC01

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local instance : ∀ k, AddCommGroup (Erel x d n hn k) := relativeGroups x d n hn
local instance : ∀ k, Module ℂ (Erel x d n hn k) := relativeMods x d n hn

theorem scalar_matching (a b : HRel x d n hn 2) :
    Q_rel_pos x d n hn a b =
      ((1 / (n : ℝ) : ℝ) : ℂ) * Q_Z x d n hn
        (D_Z x d n hn ((actualDR04Data x d n hn raw).DR_rel 2 a))
        (D_Z x d n hn ((actualDR04Data x d n hn raw).DR_rel 2 b)) := by
  refine Quotient.inductionOn₂ a b ?_
  intro α β
  exact (P029SC28.Q_rel_pos_on_relative_cycles x d n hn α β).trans
    (congrArg (fun z : ℂ => ((1 / (n : ℝ) : ℝ) : ℂ) * z)
      ((actual_Q_Z_eq_topEvaluation x d n hn raw α β).trans
        (SC25.topEvaluation_eq_originalTrace x d n hn raw
          (SC25.topRelative x d n hn
            (SC10.originalFilledFirstProduct x d n hn (2 : Fin 5) α.val.val β.val.val))))).symm

theorem scalar_matching_actualRelativeTerm (a b : HRel x d n hn 2) :
    Q_rel_pos x d n hn a b = actualDR04RelativeTerm x d n hn raw a b :=
  scalar_matching x d n hn raw a b

theorem scalar_matching_same_eta (eta : ℂ) (a b : RelativeFormEta x d n hn eta) :
    P029SC28.inverseBaseDeck x d n hn
      (D_Z x d n hn ((actualDR04Data x d n hn raw).DR_rel 2 a.val)) =
        eta • D_Z x d n hn ((actualDR04Data x d n hn raw).DR_rel 2 a.val) ∧
    P029SC28.inverseBaseDeck x d n hn
      (D_Z x d n hn ((actualDR04Data x d n hn raw).DR_rel 2 b.val)) =
        eta • D_Z x d n hn ((actualDR04Data x d n hn raw).DR_rel 2 b.val) ∧
    Q_rel_pos x d n hn a.val b.val =
      ((1 / (n : ℝ) : ℝ) : ℂ) * Q_Z x d n hn
        (D_Z x d n hn ((actualDR04Data x d n hn raw).DR_rel 2 a.val))
        (D_Z x d n hn ((actualDR04Data x d n hn raw).DR_rel 2 b.val)) :=
  ⟨(actualDR04HomologicalEta x d n hn raw eta a).property,
   (actualDR04HomologicalEta x d n hn raw eta b).property,
   scalar_matching x d n hn raw a.val b.val⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC28
