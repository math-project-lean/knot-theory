import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25SheetTorsor
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualSeifertCap
open SourceActualCapCyclicCover SourceActualCapCyclicFibers SourceCapPositiveDeckMonodromy
open SourceActualCapPositiveDeck SourceActualCapPositiveMeridian
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open GG20 GG22 GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
theorem actual_cap_fibre_residue_eq {b : SourceCapComplement x d} (e : capCyclicCoverProjection x d n ⁻¹' {b}) (k l : ℕ) :
    (capPositiveDeckOnFiber x d n b)^[k] e=(capPositiveDeckOnFiber x d n b)^[l] e ↔ (k:ZMod n)=(l:ZMod n) := by
  let hp := capCyclicCoverProjection_isCovering x d n
  obtain ⟨γ,hγ⟩ := capCyclicFiber_exists_basePath x d n e
  let g := Path.Homotopic.Quotient.mk γ
  let a := capCyclicBasepointFiber x d n
  have comm : Function.Semiconj (hp.monodromy g) (capPositiveDeckOnFiber x d n _) (capPositiveDeckOnFiber x d n b) :=
    fun z => (capPositiveDeckOnFiber_monodromy x d n g z).symm
  have inj : Injective (hp.monodromy g) := by
    intro u v h
    have H := congrArg (hp.monodromy g.symm) h
    simpa only [←IsCoveringMap.monodromy_trans_apply,Path.Homotopic.Quotient.trans_symm,IsCoveringMap.monodromy_refl,id_eq] using H
  have coords (j : ℕ) : capCyclicBaseCoordinate x d n ((capPositiveDeckOnFiber x d n _)^[j] a)=capCyclicBaseCoordinate x d n a+j := by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply']; change capCyclicBaseCoordinate x d n (capPositiveDeckBaseFiber x d n _)=_; rw [capPositiveDeck_coordinate_add_one,ih,Nat.cast_succ,add_assoc]
  have e0 : hp.monodromy g a=e := hγ
  rw [←e0,←comm.iterate_right k a,←comm.iterate_right l a,inj.eq_iff]
  have idx : Injective (capCyclicBaseCoordinate x d n) := (capCyclicBaseFiberEquiv x d n).symm.injective
  rw [←idx.eq_iff,coords,coords,add_left_cancel_iff]
#print axioms actual_cap_fibre_residue_eq
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
