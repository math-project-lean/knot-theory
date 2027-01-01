import P029SC28IndependentForm

/-! The relative degree-two form with the requested positive normalization.
The historical original SC10 mixed form has factor -1/n.  Its sign is retained
as a readback theorem and explicitly reversed here to define Q_rel,+. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029SC28

open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC01

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

local notation "Vr" => (fun k : ℕ => (Erel x d n hn k : Type))
local instance : ∀ k, AddCommGroup (Vr k) := relativeGroups x d n hn
local instance : ∀ k, Module ℂ (Vr k) := relativeMods x d n hn
local notation "Vf" => (fun k : ℕ => (OmegaF x d n hn k : Type))
local instance : ∀ k, AddCommGroup (Vf k) := filledGroups x d n hn
local instance : ∀ k, Module ℂ (Vf k) := filledMods x d n hn
local instance (k : ℕ) : AddCommGroup ↥(Cycles (V:=Vr) (dRel x d n hn) k) :=
  (Cycles (V:=Vr) (dRel x d n hn) k).addCommGroup
local instance (k : ℕ) : Module ℂ ↥(Cycles (V:=Vr) (dRel x d n hn) k) :=
  (Cycles (V:=Vr) (dRel x d n hn) k).module
local instance (k : ℕ) : AddCommGroup (HRel x d n hn k) := by
  change AddCommGroup (↥(Cycles (V:=Vr) (dRel x d n hn) k) ⧸ _)
  infer_instance
local instance (k : ℕ) : Module ℂ (HRel x d n hn k) := by
  change Module ℂ (↥(Cycles (V:=Vr) (dRel x d n hn) k) ⧸ _)
  infer_instance

/-- The literal original SC10 mixed pairing, with its historical sign. -/
def originalRelativeMixed (a : HRel x d n hn 2) (b : HF x d n hn 2) : ℂ :=
  (actualSC10 x d n hn).pairing (2 : Fin 5) a b

/-- Positive-normalized mixed form.  The explicit minus sign is necessary
because the original SC10 literal integral uses -1/n. -/
def positiveRelativeMixed (a : HRel x d n hn 2) (b : HF x d n hn 2) : ℂ :=
  - originalRelativeMixed x d n hn a b

/-- Q_rel,+ on the original relative de Rham classes; the second argument is
sent through the original relative forget map. -/
def Q_rel_pos (a b : HRel x d n hn 2) : ℂ :=
  positiveRelativeMixed x d n hn a (forgetRelative x d n hn 2 b)

theorem Q_rel_pos_original (a b : HRel x d n hn 2) :
    Q_rel_pos x d n hn a b =
      -((actualSC10 x d n hn).pairing (2 : Fin 5) a
        (forgetRelative x d n hn 2 b)) := rfl

theorem Q_rel_pos_first_conjugation (c : ℂ) (a b : HRel x d n hn 2) :
    Q_rel_pos x d n hn (c • a) b = star c * Q_rel_pos x d n hn a b := by
  unfold Q_rel_pos positiveRelativeMixed originalRelativeMixed
  rw [map_smulₛₗ]
  change -(star c * _) = star c * -_
  exact (mul_neg _ _).symm

theorem Q_rel_pos_second_linearity (c : ℂ) (a b : HRel x d n hn 2) :
    Q_rel_pos x d n hn a (c • b) = c * Q_rel_pos x d n hn a b := by
  unfold Q_rel_pos positiveRelativeMixed originalRelativeMixed
  rw [map_smul, map_smul]
  change -(c * _) = c * -_
  exact (mul_neg _ _).symm

theorem positiveRelativeMixed_on_cycles
    (a : Cycles (V:=Vr) (dRel x d n hn) 2)
    (b : Cycles (V:=Vf) (dFilled x d n hn) 2) :
    positiveRelativeMixed x d n hn
      ((Boundaries (dRel x d n hn) (dRel_sq x d n hn) 2).mkQ a)
      ((Boundaries (dFilled x d n hn) (dFilled_sq x d n hn) 2).mkQ b) =
      ((1 / (n : ℝ) : ℝ) : ℂ) *
        SC09.actualTF x d n hn
          (SC10.originalFilledFirstProduct x d n hn (2 : Fin 5) a.val.val b.val) := by
  calc
    _ = - SC10.originalFilledFirstValue x d n hn (2 : Fin 5) a.val b.val :=
      congrArg Neg.neg ((actualSC10 x d n hn).literal (2 : Fin 5) a b)
    _ = _ := by
      rw [SC10.originalFilledFirstValue_literal]
      push_cast
      ring

theorem Q_rel_pos_on_relative_cycles
    (a b : Cycles (V:=Vr) (dRel x d n hn) 2) :
    Q_rel_pos x d n hn
      ((Boundaries (dRel x d n hn) (dRel_sq x d n hn) 2).mkQ a)
      ((Boundaries (dRel x d n hn) (dRel_sq x d n hn) 2).mkQ b) =
      ((1 / (n : ℝ) : ℝ) : ℂ) *
        SC09.actualTF x d n hn
          (SC10.originalFilledFirstProduct x d n hn (2 : Fin 5) a.val.val b.val.val) := by
  exact (congrArg
    (positiveRelativeMixed x d n hn
      ((Boundaries (dRel x d n hn) (dRel_sq x d n hn) 2).mkQ a))
    (forgetRelative_mk x d n hn 2 b)).trans
      (positiveRelativeMixed_on_cycles x d n hn a _)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029SC28

