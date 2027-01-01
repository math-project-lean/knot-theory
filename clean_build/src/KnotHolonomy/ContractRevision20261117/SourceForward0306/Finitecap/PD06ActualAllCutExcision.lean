import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06OneSidedCutExcision
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06ReflectedCutCollar
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open DG01 GC01 PD05
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
local notation "B" => actualBoundary x d n hn
local notation "N" => actualSecondCopy (x:=x) (d:=d) (n:=n) (hn:=hn)
local notation "F" => range (inclusion (B) true)
variable (C : Set (doubleTop x d n hn))
theorem actual_allCut_firstCopy_iso (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (firstCopySmallCut x d n hn C) coeff k) := by
  obtain ⟨ε,he,γ,H,hh,_,_,sub,op,_,cov,K,_,_,_,_,L,l0,l1,lf,read⟩ := actualNegativeContraction x d n hn
  let U := range (fun z : ↥((B) ×ˢ Set.Ico 0 ε) => γ z.val)
  obtain ⟨inc,cover,T,t0,t1,tf,ts⟩ := reflectedContraction (B) U sub op cov K L l0 l1 lf read C
  let E := TopPair.excisionMap (X:=doubleTop x d n hn) (F) ((N) ∪ Cᶜ)
  let functor := TopPair.singularHomologyFunctor coeff k
  haveI : IsIso (functor.map E) := oneSided_cut_iso ((N) ∪ Cᶜ) inc T t0 t1 tf ts cover k
  let i : smallLeftPair (firstCopyTop x d n hn) (B) C ≅ TopPair.interPair (X:=doubleTop x d n hn) (F) ((N) ∪ Cᶜ) :=
    TopPair.ofSubsetIso (copyRangeHomeomorph (B) true) (fun z => by
      change (z ∈ (B) ∨ inclusion (B) true z ∉ C) ↔ (inclusion (B) true z ∈ (N) ∨ inclusion (B) true z ∉ C)
      rw [inclusion_true_mem_actualSecondCopy_iff])
  haveI : IsIso (functor.map i.hom) := functor.map_isIso i.hom
  have eq : firstCopySmallCut x d n hn C = i.hom ≫ E := by apply TopPair.hom_ext_of_fst;rfl
  change IsIso (functor.map _)
  rw [eq,functor.map_comp];infer_instance
#print axioms actual_allCut_firstCopy_iso
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
