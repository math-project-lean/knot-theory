import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DR04
import P029SC28ConcreteEtaInvocation

universe uRaw36

/-! Actual original P029 → SC28 consumption. Both arguments below use the
newly proved canonical actualDR04Data.DR_rel equivalence, on the same
original SC01 relative classes and the same eta. The independent Q_Z,
positive 1/n convention and first-variable conjugation are preserved. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC28
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P029SC28

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "Vr" => (fun k : ℕ => (SC01.Erel x d n hn k : Type))
local instance : ∀ k, AddCommGroup (Vr k) := SC01.relativeGroups x d n hn
local instance : ∀ k, Module ℂ (Vr k) := SC01.relativeMods x d n hn
local instance (k : ℕ) : AddCommGroup ↥(SC01.Cycles (V:=Vr) (SC01.dRel x d n hn) k) :=
  (SC01.Cycles (V:=Vr) (SC01.dRel x d n hn) k).addCommGroup
local instance (k : ℕ) : Module ℂ ↥(SC01.Cycles (V:=Vr) (SC01.dRel x d n hn) k) :=
  (SC01.Cycles (V:=Vr) (SC01.dRel x d n hn) k).module
local instance (k : ℕ) : AddCommGroup (SC01.HRel x d n hn k) := by
  change AddCommGroup (↥(SC01.Cycles (V:=Vr) (SC01.dRel x d n hn) k) ⧸ _)
  infer_instance
local instance (k : ℕ) : Module ℂ (SC01.HRel x d n hn k) := by
  change Module ℂ (↥(SC01.Cycles (V:=Vr) (SC01.dRel x d n hn) k) ⧸ _)
  infer_instance

/-- Readback of the canonical proved isomorphism to its literal original
SC22 integration / AD06 inverse forward map. -/
theorem actualDR04_relative_forward (q : ℕ) (a : SC01.HRel x d n hn q) :
    (actualDR04Data x d n hn raw).DR_rel q a =
      P029Ordinary.relativeH x d n hn raw q a :=
  LinearMap.congr_fun ((actualDR04Data x d n hn raw).DR_rel_toLinearMap q) a

def actualDR04RelativeTerm (alpha beta : SC01.HRel x d n hn 2) : ℂ :=
  ((1 / (n : ℝ) : ℝ) : ℂ) * SC28.Q_Z x d n hn
    (SC28.D_Z x d n hn ((actualDR04Data x d n hn raw).DR_rel 2 alpha))
    (SC28.D_Z x d n hn ((actualDR04Data x d n hn raw).DR_rel 2 beta))

theorem actualDR04RelativeTerm_forward (alpha beta : SC01.HRel x d n hn 2) :
    actualDR04RelativeTerm x d n hn raw alpha beta =
      concreteRelativeTerm x d n hn raw alpha beta := rfl

def actualDR04HomologicalEta (eta : ℂ) (alpha : RelativeFormEta x d n hn eta) :
    HomologicalEta x d n hn eta :=
  ⟨SC28.D_Z x d n hn ((actualDR04Data x d n hn raw).DR_rel 2 alpha.val), by
    rw [actualDR04_relative_forward]
    exact (concreteHomologicalEta x d n hn raw eta alpha).property⟩

/-- The two actual SC28 relative terms use the canonical DR_rel equivalence
and retain exactly the source eta under the original PD inverse-base action. -/
theorem actual_DR04_same_eta_relative_call (eta : ℂ)
    (alpha beta : RelativeFormEta x d n hn eta) :
    inverseBaseDeck x d n hn
        (SC28.D_Z x d n hn ((actualDR04Data x d n hn raw).DR_rel 2 alpha.val)) =
      eta • SC28.D_Z x d n hn ((actualDR04Data x d n hn raw).DR_rel 2 alpha.val) ∧
    inverseBaseDeck x d n hn
        (SC28.D_Z x d n hn ((actualDR04Data x d n hn raw).DR_rel 2 beta.val)) =
      eta • SC28.D_Z x d n hn ((actualDR04Data x d n hn raw).DR_rel 2 beta.val) ∧
    actualDR04RelativeTerm x d n hn raw alpha.val beta.val =
      ((1 / (n : ℝ) : ℝ) : ℂ) * SC28.Q_Z x d n hn
        (SC28.D_Z x d n hn ((actualDR04Data x d n hn raw).DR_rel 2 alpha.val))
        (SC28.D_Z x d n hn ((actualDR04Data x d n hn raw).DR_rel 2 beta.val)) :=
  ⟨(actualDR04HomologicalEta x d n hn raw eta alpha).property,
   (actualDR04HomologicalEta x d n hn raw eta beta).property, rfl⟩

theorem actualDR04RelativeTerm_first_conjugation (c : ℂ)
    (alpha beta : SC01.HRel x d n hn 2) :
    actualDR04RelativeTerm x d n hn raw (c • alpha) beta =
      star c * actualDR04RelativeTerm x d n hn raw alpha beta := by
  rw [actualDR04RelativeTerm_forward, actualDR04RelativeTerm_forward]
  exact concreteRelativeTerm_first_conjugation x d n hn raw c alpha beta

theorem actualDR04RelativeTerm_second_linearity (c : ℂ)
    (alpha beta : SC01.HRel x d n hn 2) :
    actualDR04RelativeTerm x d n hn raw alpha (c • beta) =
      c * actualDR04RelativeTerm x d n hn raw alpha beta := by
  rw [actualDR04RelativeTerm_forward, actualDR04RelativeTerm_forward]
  exact concreteRelativeTerm_second_linearity x d n hn raw c alpha beta

/-- The homological form is still the independently supplied original
PD inverse / physical forget / Kronecker pairing, without DR04 in its definition. -/
theorem actual_DR04_Q_Z_independent (u v : OriginalHomology x d n) :
    SC28.Q_Z x d n hn u v = PD12.originalPhysicalHermitian x d n hn
      ((P029SC28.D_Z x d n hn).symm u) ((P029SC28.D_Z x d n hn).symm v) :=
  Q_Z_original_PD_inverse x d n hn u v

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC28
