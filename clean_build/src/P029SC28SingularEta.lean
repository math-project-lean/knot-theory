import P029SC28FundamentalDeck

/-! Same eta for the actual ordinary relative cohomology and original
homological inverse-base action, under the literal physical D_Z. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC28
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P029SC28

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

def OrdinaryRelativeEta (eta : ℂ) :=
  {A : RelativeSingularCohomology x d n hn //
    ordinaryPositiveCohomology x d n hn 2 A = eta • A}

def actualD_Z_eta (eta : ℂ) (A : OrdinaryRelativeEta x d n hn eta) :
    HomologicalEta x d n hn eta :=
  ⟨SC28.D_Z x d n hn A.val, by
    have h := (D_Z_positive_deck x d n hn A.val).symm
    rw [A.property, map_smul] at h
    exact h⟩

theorem actualD_Z_eta_value (eta : ℂ) (A : OrdinaryRelativeEta x d n hn eta) :
    (actualD_Z_eta x d n hn eta A).val = SC28.D_Z x d n hn A.val := rfl

theorem relativeTerm_same_eta (eta : ℂ) (A B : OrdinaryRelativeEta x d n hn eta) :
    relativeTerm x d n hn A.val B.val =
      ((1 / (n : ℝ) : ℝ) : ℂ) * SC28.Q_Z x d n hn
        (actualD_Z_eta x d n hn eta A).val (actualD_Z_eta x d n hn eta B).val := rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC28
