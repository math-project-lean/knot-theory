import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC10HermitianForgetImage
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC10RegularizedRelativePair
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC10
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC01 SC07 SC08 SC04
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

local notation "Vc" => (fun k : ℕ => (OmegaC x d n hn k : Type))
local instance sc10IsocG : ∀ k, AddCommGroup (Vc k) := SC01.compactGroups x d n hn
local instance sc10IsocM : ∀ k, Module ℂ (Vc k) := SC01.compactModules x d n hn
local notation "Vr" => (fun k : ℕ => (Erel x d n hn k : Type))
local instance sc10IsorG : ∀ k, AddCommGroup (Vr k) := SC01.relativeGroups x d n hn
local instance sc10IsorM : ∀ k, Module ℂ (Vr k) := SC01.relativeMods x d n hn
local notation "Vo" => (fun k : ℕ => (OmegaO x d n hn k : Type))
local instance sc10IsooG : ∀ k, AddCommGroup (Vo k) := SC01.ordinaryGroups x d n hn
local instance sc10IsooM : ∀ k, Module ℂ (Vo k) := SC01.ordinaryModules x d n hn
local notation "Vf" => (fun k : ℕ => (OmegaF x d n hn k : Type))
local instance sc10IsofG : ∀ k, AddCommGroup (Vf k) := SC01.filledGroups x d n hn
local instance sc10IsofM : ∀ k, Module ℂ (Vf k) := SC01.filledMods x d n hn


local instance sc10IsoCyRG (k : ℕ) : AddCommGroup ↥(Cycles (V:=Vr) (dRel x d n hn) k) :=
  (Cycles (V:=Vr) (dRel x d n hn) k).addCommGroup
local instance sc10IsoCyRM (k : ℕ) : Module ℂ ↥(Cycles (V:=Vr) (dRel x d n hn) k) :=
  (Cycles (V:=Vr) (dRel x d n hn) k).module
local instance sc10IsoHRG (k : ℕ) : AddCommGroup (HRel x d n hn k) := by
  change AddCommGroup (↥(Cycles (V:=Vr) (dRel x d n hn) k) ⧸ _)
  infer_instance
local instance sc10IsoHRM (k : ℕ) : Module ℂ (HRel x d n hn k) := by
  change Module ℂ (↥(Cycles (V:=Vr) (dRel x d n hn) k) ⧸ _)
  infer_instance



local notation "Q" => (actualSC04 x d n hn).compactQ
local notation "B" => ((actualSC04 x d n hn).mixed (2 : Fin 5))
local notation "R" => (regularizedRelativeMixed x d n hn (2 : Fin 5))
local notation "jc" => (compactForgetH x d n hn 2)
local notation "jr" => (forgetRelative x d n hn 2)
local notation "regH" => (regularizeH x d n hn 2)

theorem originalCompact_imageHermitian (a b : Hc x d n hn 2) :
    B a (jc b) = star (B b (jc a)) := by
  exact ((actualSC04 x d n hn).compactQ_eq_mixed a b).symm.trans
    (((actualSC04 x d n hn).compactQ_hermitian b a).trans
      (congrArg star ((actualSC04 x d n hn).compactQ_eq_mixed b a)))

theorem regularizedRelative_imageHermitian (a b : HRel x d n hn 2) :
    R a (jr b) = star (R b (jr a)) :=
  (regularizedRelativeQ_matches_compact x d n hn a b).trans
    (((actualSC04 x d n hn).compactQ_hermitian (regH b) (regH a)).trans
      (congrArg star (regularizedRelativeQ_matches_compact x d n hn b a).symm))

def compactForgetImageForm : LinearMap.range jc →ₛₗ[starRingEnd ℂ] (LinearMap.range jc →ₗ[ℂ] ℂ) :=
  originalImageForm jc B (originalCompact_imageHermitian x d n hn)

def relativeForgetImageForm : LinearMap.range jr →ₛₗ[starRingEnd ℂ] (LinearMap.range jr →ₗ[ℂ] ℂ) :=
  originalImageForm jr R (regularizedRelative_imageHermitian x d n hn)

/-- On the actual images the literal ambient restriction preserves the two original
sesquilinear forms. This is independent of every forgotten-form lift. -/
theorem actualForgetImage_formIsometry (v w : LinearMap.range jr) :
    relativeForgetImageForm x d n hn v w =
      compactForgetImageForm x d n hn ((actualForgetImagesEquiv x d n hn 2) v)
        ((actualForgetImagesEquiv x d n hn 2) w) := by
  let a : HRel x d n hn 2 := Classical.choose (show ∃ q : HRel x d n hn 2, jr q = v.val from v.property)
  have ha : jr a = v.val := Classical.choose_spec
    (show ∃ q : HRel x d n hn 2, jr q = v.val from v.property)
  have hreg : jc (regH a) = ((actualForgetImagesEquiv x d n hn 2) v).val :=
    (regularizeH_forget_square_inverse x d n hn 2 a).trans
      (congrArg ((sc07Data x d n hn).equivalence 2) ha)
  have hL := originalImageForm_read jr R (regularizedRelative_imageHermitian x d n hn) a v w ha
  have hC := originalImageForm_read jc B (originalCompact_imageHermitian x d n hn) (regH a)
    ((actualForgetImagesEquiv x d n hn 2) v) ((actualForgetImagesEquiv x d n hn 2) w) hreg
  exact hL.trans ((regularizedRelativeMixed_apply x d n hn (2 : Fin 5) a w.val).trans hC.symm)

#print axioms relativeForgetImageForm
#print axioms compactForgetImageForm
#print axioms actualForgetImage_formIsometry
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC10
