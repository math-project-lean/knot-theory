import SC28ComplexPairingAdmissible
import SC24FundamentalComparison

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC28
open SC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local instance : ∀ k, AddCommGroup (Erel x d n hn k) := relativeGroups x d n hn
local instance : ∀ k, Module ℂ (Erel x d n hn k) := relativeMods x d n hn

/-- The independently defined PD/forget/Kronecker form is the literal
original FIRST wedge evaluated on the same PD06 fundamental class. -/
theorem actual_Q_Z_eq_topEvaluation (a b : Cycles (dRel x d n hn) 2) :
    Q_Z x d n hn
      (D_Z x d n hn ((actualDR04Data x d n hn raw).DR_rel 2
        ((Boundaries (dRel x d n hn) (dRel_sq x d n hn) 2).mkQ a)))
      (D_Z x d n hn ((actualDR04Data x d n hn raw).DR_rel 2
        ((Boundaries (dRel x d n hn) (dRel_sq x d n hn) 2).mkQ b))) =
      SC25.topEvaluation x d n hn raw
        (SC25.topRelative x d n hn
          (SC10.originalFilledFirstProduct x d n hn (2:Fin 5) a.val.val b.val.val)) := by
  have ha : dFilled x d n hn 2 a.val.val = 0 := congrArg Subtype.val a.property
  have hb : dFilled x d n hn 2 b.val.val = 0 := congrArg Subtype.val b.property
  exact (SC28ComplexPairing.actual_DR04_scalar_pairing x d n hn raw a b).trans
    (SC24.first_wedge_cup_same_fundamental x d n hn raw a.val b.val.val ha hb).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC28
