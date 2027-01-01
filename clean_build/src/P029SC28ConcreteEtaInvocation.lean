import P029OrdinaryDeck
import P029SC28ConcreteRelativeInvocation
import P029SC28SingularEta

universe uRaw36

/-! The actual SC28 relative call for two original de Rham classes in the
same eta block. The positive geometric pullback and inverse-base homology
actions are fixed original maps. The comparison is the concrete integration
map, with no free DR or hDR parameter. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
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

def RelativeFormEta (eta : ℂ) :=
  {alpha : SC01.HRel x d n hn 2 //
    P029Compatibility.relativePositiveFormH x d n hn 2 alpha = eta • alpha}

def concreteOrdinaryEta (eta : ℂ) (alpha : RelativeFormEta x d n hn eta) :
    OrdinaryRelativeEta x d n hn eta :=
  ⟨P029Ordinary.relativeH x d n hn raw 2 alpha.val, by
    rw [← P029Ordinary.relativeH_positive, alpha.property, map_smul]⟩

def concreteHomologicalEta (eta : ℂ) (alpha : RelativeFormEta x d n hn eta) :
    HomologicalEta x d n hn eta :=
  actualD_Z_eta x d n hn eta (concreteOrdinaryEta x d n hn raw eta alpha)

theorem concreteHomologicalEta_value (eta : ℂ) (alpha : RelativeFormEta x d n hn eta) :
    (concreteHomologicalEta x d n hn raw eta alpha).val =
      SC28.D_Z x d n hn (P029Ordinary.relativeH x d n hn raw 2 alpha.val) := rfl

/-- Both actual D_Z(DR_rel(-)) values have the unchanged eta. The positive
1/n factor and first-conjugated original Q_Z are retained in the call. -/
theorem actual_same_eta_relative_call (eta : ℂ)
    (alpha beta : RelativeFormEta x d n hn eta) :
    inverseBaseDeck x d n hn
        (SC28.D_Z x d n hn (P029Ordinary.relativeH x d n hn raw 2 alpha.val)) =
      eta • SC28.D_Z x d n hn (P029Ordinary.relativeH x d n hn raw 2 alpha.val) ∧
    inverseBaseDeck x d n hn
        (SC28.D_Z x d n hn (P029Ordinary.relativeH x d n hn raw 2 beta.val)) =
      eta • SC28.D_Z x d n hn (P029Ordinary.relativeH x d n hn raw 2 beta.val) ∧
    concreteRelativeTerm x d n hn raw alpha.val beta.val =
      ((1 / (n : ℝ) : ℝ) : ℂ) * SC28.Q_Z x d n hn
        (SC28.D_Z x d n hn (P029Ordinary.relativeH x d n hn raw 2 alpha.val))
        (SC28.D_Z x d n hn (P029Ordinary.relativeH x d n hn raw 2 beta.val)) :=
  ⟨(concreteHomologicalEta x d n hn raw eta alpha).property,
   (concreteHomologicalEta x d n hn raw eta beta).property,
   concreteRelativeTerm_literal x d n hn raw alpha.val beta.val⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC28
