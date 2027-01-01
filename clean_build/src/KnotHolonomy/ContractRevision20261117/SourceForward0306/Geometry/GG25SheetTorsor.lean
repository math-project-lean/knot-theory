import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25PhysicalDeckNormalization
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

private theorem capBaseIterateCoordinate (e : capCyclicCoverProjection x d n ⁻¹' {capMeridianBasepoint x d}) (k : ℕ) :
    capCyclicBaseCoordinate x d n ((capPositiveDeckOnFiber x d n _)^[k] e) =
      capCyclicBaseCoordinate x d n e + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change capCyclicBaseCoordinate x d n (capPositiveDeckBaseFiber x d n _) = _
    rw [capPositiveDeck_coordinate_add_one,ih,Nat.cast_succ,add_assoc]

private theorem capBaseCoordinateInjective : Injective (capCyclicBaseCoordinate x d n) := by
  intro a b h
  apply (capCyclicBaseFiberEquiv x d n).symm.injective
  exact h

private theorem baseSheetForward (e f : capCyclicCoverProjection x d n ⁻¹' {capMeridianBasepoint x d})
    (k : ℕ) (hk : capCyclicBaseCoordinate x d n f = capCyclicBaseCoordinate x d n e + k) :
    (capPositiveDeckOnFiber x d n _)^[k] e=f :=
  capBaseCoordinateInjective x d n ((capBaseIterateCoordinate x d n e k).trans hk.symm)

private theorem transferCapSheet {b : SourceCapComplement x d}
    (e f : capCyclicCoverProjection x d n ⁻¹' {b}) :
    ∃ (a c : capCyclicCoverProjection x d n ⁻¹' {capMeridianBasepoint x d})
      (T : (capCyclicCoverProjection x d n ⁻¹' {capMeridianBasepoint x d}) →
        (capCyclicCoverProjection x d n ⁻¹' {b})),
      T a=e ∧ T c=f ∧ ∀ z (k : ℕ), T ((capPositiveDeckOnFiber x d n _)^[k] z)=
        (capPositiveDeckOnFiber x d n b)^[k] (T z) := by
  let hp := capCyclicCoverProjection_isCovering x d n
  obtain ⟨γ,hγ⟩ := capCyclicFiber_exists_basePath x d n e
  let g := Path.Homotopic.Quotient.mk γ
  refine ⟨capCyclicBasepointFiber x d n,hp.monodromy g.symm f,hp.monodromy g,hγ,?_,?_⟩
  · rw [←IsCoveringMap.monodromy_trans_apply,Path.Homotopic.Quotient.symm_trans,IsCoveringMap.monodromy_refl]
    rfl
  · intro z k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',←capPositiveDeckOnFiber_monodromy,ih]

theorem capSheet_orbit_zero {b : SourceCapComplement x d}
    (e f : capCyclicCoverProjection x d 0 ⁻¹' {b}) :
    (∃ k : ℕ,(capPositiveDeckOnFiber x d 0 b)^[k] e=f) ∨
    (∃ k : ℕ,(capPositiveDeckOnFiber x d 0 b)^[k] f=e) := by
  obtain ⟨a,c,T,ha,hc,hT⟩ := transferCapSheet x d 0 e f
  let A : ℤ := capCyclicBaseCoordinate x d 0 a
  let C : ℤ := capCyclicBaseCoordinate x d 0 c
  by_cases h : A ≤ C
  · left
    let k := (C-A).toNat
    have hk : (k:ℤ)=C-A := Int.toNat_of_nonneg (by omega)
    have ht := congrArg T (baseSheetForward x d 0 a c k (by change C=A+(k:ℤ); omega))
    exact ⟨k,by rwa [hT,ha,hc] at ht⟩
  · right
    let k := (A-C).toNat
    have hk : (k:ℤ)=A-C := Int.toNat_of_nonneg (by omega)
    have ht := congrArg T (baseSheetForward x d 0 c a k (by change A=C+(k:ℤ); omega))
    exact ⟨k,by rwa [hT,ha,hc] at ht⟩

theorem capSheet_orbit_positive [NeZero n] {b : SourceCapComplement x d}
    (e f : capCyclicCoverProjection x d n ⁻¹' {b}) :
    ∃ k : ℕ,k<n ∧ (capPositiveDeckOnFiber x d n b)^[k] e=f := by
  obtain ⟨a,c,T,ha,hc,hT⟩ := transferCapSheet x d n e f
  let delta := capCyclicBaseCoordinate x d n c - capCyclicBaseCoordinate x d n a
  refine ⟨delta.val,delta.val_lt,?_⟩
  have hk : capCyclicBaseCoordinate x d n c = capCyclicBaseCoordinate x d n a + (delta.val : ZMod n) := by
    rw [ZMod.natCast_zmod_val]; dsimp [delta]; abel
  have ht := congrArg T (baseSheetForward x d n a c _ hk)
  rwa [hT,ha,hc] at ht

variable (G : Completion.Geometry d.disk)

private theorem outgoingSameEndTransfer (e f : ActualOutgoingLiftedEnd x d G n)
    (hef : e.val.2=f.val.2) :
    ∃ (b : SourceCapComplement x d)
      (a c : capCyclicCoverProjection x d n ⁻¹' {b})
      (T : (capCyclicCoverProjection x d n ⁻¹' {b}) → ActualOutgoingLiftedEnd x d G n),
      T a=e ∧ T c=f ∧ ∀ z (k : ℕ), T ((capPositiveDeckOnFiber x d n b)^[k] z)=
        (actualOutgoingPositiveDeck x d G n)^[k] (T z) := by
  let y := actualPhysicalEndProjection G true e.val.2
  let inc := sourceCapBoundaryInclusion x d
  let T : (capCyclicCoverProjection x d n ⁻¹' {inc y}) → ActualOutgoingLiftedEnd x d G n :=
    fun z => ⟨(⟨(z.val,y),z.property⟩,e.val.2),rfl⟩
  have he := e.property
  have hf := f.property.trans (congrArg (actualPhysicalEndProjection G true) hef.symm)
  let a : capCyclicCoverProjection x d n ⁻¹' {inc y} :=
    ⟨e.val.1.val.1,e.val.1.property.trans (congrArg inc he)⟩
  let c : capCyclicCoverProjection x d n ⁻¹' {inc y} :=
    ⟨f.val.1.val.1,f.val.1.property.trans (congrArg inc hf)⟩
  refine ⟨inc y,a,c,T,?_,?_,?_⟩
  · exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl he.symm)) rfl)
  · exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl hf.symm)) hef)
  · intro z k
    have h : Function.Semiconj T (capPositiveDeckOnFiber x d n (inc y)) (actualOutgoingPositiveDeck x d G n) :=
      fun _ => rfl
    exact h.iterate_right k z

theorem actualOutgoingSheet_orbit_positive [NeZero n] (e f : ActualOutgoingLiftedEnd x d G n)
    (hef : e.val.2=f.val.2) :
    ∃ k : ℕ,k<n ∧ (actualOutgoingPositiveDeck x d G n)^[k] e=f := by
  obtain ⟨b,a,c,T,ha,hc,hT⟩ := outgoingSameEndTransfer x d n G e f hef
  obtain ⟨k,hk,H⟩ := capSheet_orbit_positive x d n a c
  have h := congrArg T H
  exact ⟨k,hk,by rwa [hT,ha,hc] at h⟩

theorem actualOutgoingSheet_orbit_zero (e f : ActualOutgoingLiftedEnd x d G 0)
    (hef : e.val.2=f.val.2) :
    (∃ k : ℕ,(actualOutgoingPositiveDeck x d G 0)^[k] e=f) ∨
    (∃ k : ℕ,(actualOutgoingPositiveDeck x d G 0)^[k] f=e) := by
  obtain ⟨b,a,c,T,ha,hc,hT⟩ := outgoingSameEndTransfer x d 0 G e f hef
  rcases capSheet_orbit_zero x d a c with ⟨k,H⟩ | ⟨k,H⟩
  · left; have h := congrArg T H; exact ⟨k,by rwa [hT,ha,hc] at h⟩
  · right; have h := congrArg T H; exact ⟨k,by rwa [hT,ha,hc] at h⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.capSheet_orbit_zero
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.capSheet_orbit_positive
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.actualOutgoingSheet_orbit_positive
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.actualOutgoingSheet_orbit_zero
