import P029OrdinaryMaps
import P029SC28ActualRelativeTerm

universe uRaw36

/-! Actual SC28 relative terms at the concrete original P029 integration
map. The map is fixed to SC22 integration, categorical homology, and the
original AD06 inverse; no selectable comparison is an argument. -/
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

def concreteRelativeTerm (alpha beta : SC01.HRel x d n hn 2) : ℂ :=
  relativeTerm x d n hn (P029Ordinary.relativeH x d n hn raw 2 alpha)
    (P029Ordinary.relativeH x d n hn raw 2 beta)

theorem concreteRelativeTerm_literal (alpha beta : SC01.HRel x d n hn 2) :
    concreteRelativeTerm x d n hn raw alpha beta =
      ((1 / (n : ℝ) : ℝ) : ℂ) * Q_Z x d n hn
        (D_Z x d n hn (P029Ordinary.relativeH x d n hn raw 2 alpha))
        (D_Z x d n hn (P029Ordinary.relativeH x d n hn raw 2 beta)) := rfl

theorem concreteRelativeTerm_first_conjugation (c : ℂ)
    (alpha beta : SC01.HRel x d n hn 2) :
    concreteRelativeTerm x d n hn raw (c • alpha) beta =
      star c * concreteRelativeTerm x d n hn raw alpha beta := by
  unfold concreteRelativeTerm
  rw [map_smul, relativeTerm_first_conjugation]

theorem concreteRelativeTerm_second_linearity (c : ℂ)
    (alpha beta : SC01.HRel x d n hn 2) :
    concreteRelativeTerm x d n hn raw alpha (c • beta) =
      c * concreteRelativeTerm x d n hn raw alpha beta := by
  unfold concreteRelativeTerm
  rw [map_smul, relativeTerm_second_linearity]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC28
