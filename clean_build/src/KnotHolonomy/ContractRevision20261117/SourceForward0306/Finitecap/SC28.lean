import SC28ScalarComparison
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC26

universe uRaw36

/-! The complete original SC28 constructor. The scalar comparison is
proved for all original relative classes, using final P029 DR04. The
independent homological form, positive 1/n factor, inverse-base eta and
FIRST conjugation retain their original definitions. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC01 SC28

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "Vr" => (fun k : ℕ => (Erel x d n hn k : Type))
local instance : ∀ k, AddCommGroup (Vr k) := relativeGroups x d n hn
local instance : ∀ k, Module ℂ (Vr k) := relativeMods x d n hn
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

structure SC28Data : Prop where
  scalarPairing : ∀ a b : HRel x d n hn 2,
    Q_rel_pos x d n hn a b =
      ((1 / (n : ℝ) : ℝ) : ℂ) * Q_Z x d n hn
        (D_Z x d n hn ((actualDR04Data x d n hn raw).DR_rel 2 a))
        (D_Z x d n hn ((actualDR04Data x d n hn raw).DR_rel 2 b))
  sameEta : ∀ (eta : ℂ) (a b : RelativeFormEta x d n hn eta),
    P029SC28.inverseBaseDeck x d n hn
      (D_Z x d n hn ((actualDR04Data x d n hn raw).DR_rel 2 a.val)) =
        eta • D_Z x d n hn ((actualDR04Data x d n hn raw).DR_rel 2 a.val) ∧
    P029SC28.inverseBaseDeck x d n hn
      (D_Z x d n hn ((actualDR04Data x d n hn raw).DR_rel 2 b.val)) =
        eta • D_Z x d n hn ((actualDR04Data x d n hn raw).DR_rel 2 b.val) ∧
    Q_rel_pos x d n hn a.val b.val =
      ((1 / (n : ℝ) : ℝ) : ℂ) * Q_Z x d n hn
        (D_Z x d n hn ((actualDR04Data x d n hn raw).DR_rel 2 a.val))
        (D_Z x d n hn ((actualDR04Data x d n hn raw).DR_rel 2 b.val))
  firstConjugation : ∀ (c : ℂ) (a b : HRel x d n hn 2),
    Q_rel_pos x d n hn (c • a) b = star c * Q_rel_pos x d n hn a b
  secondLinearity : ∀ (c : ℂ) (a b : HRel x d n hn 2),
    Q_rel_pos x d n hn a (c • b) = c * Q_rel_pos x d n hn a b
  independentHomologicalForm : ∀ u v : OriginalHomology x d n,
    Q_Z x d n hn u v = PD12.originalPhysicalHermitian x d n hn
      ((P029SC28.D_Z x d n hn).symm u) ((P029SC28.D_Z x d n hn).symm v)
  sameFinalDR04 : ∀ (q : ℕ) (a : HRel x d n hn q),
    (actualDR04Data x d n hn raw).DR_rel q a = P029Ordinary.relativeH x d n hn raw q a

theorem actualSC28Data : SC28Data x d n hn raw where
  scalarPairing := scalar_matching x d n hn raw
  sameEta := scalar_matching_same_eta x d n hn raw
  firstConjugation c a b := by
    rw [scalar_matching_actualRelativeTerm x d n hn raw,
      scalar_matching_actualRelativeTerm x d n hn raw]
    exact actualDR04RelativeTerm_first_conjugation x d n hn raw c a b
  secondLinearity c a b := by
    rw [scalar_matching_actualRelativeTerm x d n hn raw,
      scalar_matching_actualRelativeTerm x d n hn raw]
    exact actualDR04RelativeTerm_second_linearity x d n hn raw c a b
  independentHomologicalForm := actual_DR04_Q_Z_independent x d n hn
  sameFinalDR04 := actualDR04_relative_forward x d n hn raw

end KnotHolonomy.ContractRevision20261117.SourceForward0306
