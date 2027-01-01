import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC10ActualForgetImagesEquiv
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 410000
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC10
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC01 SC07 SC08 SC04
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

local notation "Vc" => (fun k : ℕ => (OmegaC x d n hn k : Type))
local instance sc10RelPaircG : ∀ k, AddCommGroup (Vc k) := SC01.compactGroups x d n hn
local instance sc10RelPaircM : ∀ k, Module ℂ (Vc k) := SC01.compactModules x d n hn
local notation "Vr" => (fun k : ℕ => (Erel x d n hn k : Type))
local instance sc10RelPairrG : ∀ k, AddCommGroup (Vr k) := SC01.relativeGroups x d n hn
local instance sc10RelPairrM : ∀ k, Module ℂ (Vr k) := SC01.relativeMods x d n hn
local notation "Vo" => (fun k : ℕ => (OmegaO x d n hn k : Type))
local instance sc10RelPairoG : ∀ k, AddCommGroup (Vo k) := SC01.ordinaryGroups x d n hn
local instance sc10RelPairoM : ∀ k, Module ℂ (Vo k) := SC01.ordinaryModules x d n hn
local notation "Vf" => (fun k : ℕ => (OmegaF x d n hn k : Type))
local instance sc10RelPairfG : ∀ k, AddCommGroup (Vf k) := SC01.filledGroups x d n hn
local instance sc10RelPairfM : ∀ k, Module ℂ (Vf k) := SC01.filledMods x d n hn


local instance sc10PairCyRG (k : ℕ) : AddCommGroup ↥(Cycles (V:=Vr) (dRel x d n hn) k) :=
  (Cycles (V:=Vr) (dRel x d n hn) k).addCommGroup
local instance sc10PairCyRM (k : ℕ) : Module ℂ ↥(Cycles (V:=Vr) (dRel x d n hn) k) :=
  (Cycles (V:=Vr) (dRel x d n hn) k).module
local instance sc10PairHRG (k : ℕ) : AddCommGroup (HRel x d n hn k) := by
  change AddCommGroup (↥(Cycles (V:=Vr) (dRel x d n hn) k) ⧸ _)
  infer_instance
local instance sc10PairHRM (k : ℕ) : Module ℂ (HRel x d n hn k) := by
  change Module ℂ (↥(Cycles (V:=Vr) (dRel x d n hn) k) ⧸ _)
  infer_instance


/-- A sesquilinear candidate on actual relative and filled cohomology. Its equality to
the filled native wedge integral is a separate representative theorem, not assumed here. -/
def regularizedRelativeMixed (p : Fin 5) :
    HRel x d n hn p.val →ₛₗ[starRingEnd ℂ] (HF x d n hn (4-p.val) →ₗ[ℂ] ℂ) :=
  (sesquiPrecomposeRight ((actualSC04 x d n hn).mixed p)
    (((sc07Data x d n hn).equivalence (4-p.val)).toLinearMap)).comp (regularizeH x d n hn p.val)

theorem regularizedRelativeMixed_apply (p : Fin 5) (a : HRel x d n hn p.val)
    (b : HF x d n hn (4-p.val)) :
    regularizedRelativeMixed x d n hn p a b = (actualSC04 x d n hn).mixed p
      (regularizeH x d n hn p.val a) (((sc07Data x d n hn).equivalence (4-p.val)) b) := rfl

/-- Middle-degree pairing after the genuine relative forget equals the original compact Q
on the two actual regularizations. This uses the literal SC07/SC08 square. -/
theorem regularizedRelativeQ_matches_compact (a b : HRel x d n hn 2) :
    regularizedRelativeMixed x d n hn (2 : Fin 5) a (forgetRelative x d n hn 2 b) =
       (actualSC04 x d n hn).compactQ (regularizeH x d n hn 2 a) (regularizeH x d n hn 2 b) := by
  let B := (actualSC04 x d n hn).mixed (2 : Fin 5) (regularizeH x d n hn 2 a)
  have h : B (((sc07Data x d n hn).equivalence 2) (forgetRelative x d n hn 2 b)) =
      B (compactForgetH x d n hn 2 (regularizeH x d n hn 2 b)) :=
    congrArg (fun u : Ho x d n hn 2 => B u) (regularizeH_forget_square_inverse x d n hn 2 b).symm
  exact h.trans ((actualSC04 x d n hn).compactQ_eq_mixed
    (regularizeH x d n hn 2 a) (regularizeH x d n hn 2 b)).symm

#print axioms regularizedRelativeMixed
#print axioms regularizedRelativeQ_matches_compact
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC10
