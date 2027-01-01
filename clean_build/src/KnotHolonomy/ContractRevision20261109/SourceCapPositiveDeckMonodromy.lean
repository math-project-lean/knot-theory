import KnotHolonomy.ContractRevision20261109.SourceCapCyclicMonodromy

/-!
Any ACTUAL original cap-complement loop of integral linking number +1 has
monodromy equal to the SAME positive deck on every literal fibre. The
integer +1 is Multiplicative.ofAdd 1, not the multiplicative unit.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261109.SourceCapPositiveDeckMonodromy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapPositiveMeridian
open SourceActualCapMeridianClock SourcePositiveMeridianCharacter SourceCapPointMeridianCharacter
open SourceActualCapCyclicCover SourceActualCapPositiveDeck SourceCapCyclicMonodromy
open SourceCoveringActualMonodromy

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capPositiveDeckContinuous (n : ℕ) : C(CapCyclicComplementCover x d n,CapCyclicComplementCover x d n) :=
  ⟨capPositiveDeck x d n,(capPositiveDeck x d n).continuous⟩

def capPositiveDeckOnFiber (n : ℕ) (b : SourceCapComplement x d)
    (e : capCyclicCoverProjection x d n ⁻¹' {b}) : capCyclicCoverProjection x d n ⁻¹' {b} :=
  ⟨capPositiveDeck x d n e.val,(capPositiveDeck_projection x d n e.val).trans e.property⟩

theorem capPositiveDeckOnFiber_monodromy (n : ℕ) {b c : SourceCapComplement x d}
    (γ : Path.Homotopic.Quotient b c) (e : capCyclicCoverProjection x d n ⁻¹' {b}) :
    capPositiveDeckOnFiber x d n c ((capCyclicCoverProjection_isCovering x d n).monodromy γ e)=
      (capCyclicCoverProjection_isCovering x d n).monodromy γ (capPositiveDeckOnFiber x d n b e) := by
  have hc : capCyclicCoverProjection x d n ∘ capPositiveDeckContinuous x d n=
      ContinuousMap.id (SourceCapComplement x d) ∘ capCyclicCoverProjection x d n :=
    funext (capPositiveDeck_projection x d n)
  have h := actualCoverFiberMap_monodromy (capCyclicCoverProjection_isCovering x d n)
    (capCyclicCoverProjection_isCovering x d n) (capPositiveDeckContinuous x d n)
    (ContinuousMap.id (SourceCapComplement x d)) hc γ e
  have hi : γ.map (ContinuousMap.id (SourceCapComplement x d))=γ := by
    obtain ⟨a⟩ := γ
    apply congrArg Path.Homotopic.Quotient.mk
    ext t
    rfl
  rw [hi] at h
  exact h.symm

theorem capPositiveMeridian_monodromy_fiber (n : ℕ) :
    (capCyclicCoverProjection_isCovering x d n).monodromy (capPositiveMeridianClass x d).toPath
      (capCyclicBasepointFiber x d n)=
    capPositiveDeckOnFiber x d n (capMeridianBasepoint x d) (capCyclicBasepointFiber x d n) :=
  Subtype.ext (capPositiveMeridian_monodromy x d n)

theorem capCyclicFiber_exists_basePath (n : ℕ) {b : SourceCapComplement x d}
    (e : capCyclicCoverProjection x d n ⁻¹' {b}) :
    ∃ γ : Path (capMeridianBasepoint x d) b,
      (capCyclicCoverProjection_isCovering x d n).monodromy (Path.Homotopic.Quotient.mk γ)
        (capCyclicBasepointFiber x d n)=e := by
  letI := capCyclicComplementCover_pathConnected x d n
  let hp := capCyclicCoverProjection_isCovering x d n
  let Γ := PathConnectedSpace.somePath (capCyclicCoverBasepoint x d n) e.val
  let γ : Path (capMeridianBasepoint x d) b :=
    (Γ.map hp.continuous).cast (capCyclicCoverProjection_basepoint x d n).symm e.property.symm
  refine ⟨γ,?_⟩
  apply hp.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk Γ)
  change (Path.Homotopic.Quotient.mk Γ).map ⟨capCyclicCoverProjection x d n,hp.continuous⟩=
    (((Path.Homotopic.Quotient.mk Γ).map
      ⟨capCyclicCoverProjection x d n,hp.continuous⟩).cast _ _).cast _ _
  rw [Path.Homotopic.Quotient.cast_cast]
  exact (eq_of_heq (((Path.Homotopic.Quotient.mk Γ).map
    ⟨capCyclicCoverProjection x d n,hp.continuous⟩).cast_heq _ _)).symm

theorem capPositiveDeck_monodromy_of_linking_one (n : ℕ) {b : SourceCapComplement x d}
    (e : capCyclicCoverProjection x d n ⁻¹' {b})
    (g : FundamentalGroup (SourceCapComplement x d) b)
    (hg : capLinkingCharacterAt x d b g=Multiplicative.ofAdd (1 : ℤ)) :
    (capCyclicCoverProjection_isCovering x d n).monodromy g.toPath e=
      capPositiveDeckOnFiber x d n b e := by
  obtain ⟨γ,he⟩ := capCyclicFiber_exists_basePath x d n e
  let hp := capCyclicCoverProjection_isCovering x d n
  let g₀ := FundamentalGroup.fundamentalGroupMulEquivOfPath γ.symm g
  have hg₀ : capLinkingCharacterAt x d (capMeridianBasepoint x d) g₀=
      capLinkingCharacterAt x d (capMeridianBasepoint x d) (capPositiveMeridianClass x d) := by
    change capLinkingCharacterAt x d (capMeridianBasepoint x d)
      (FundamentalGroup.fundamentalGroupMulEquivOfPath γ.symm g)=_
    rw [capLinkingCharacterAt_baseChange,hg]
    exact (capLinkingCharacter_positive x d).symm
  have hm : hp.monodromy g₀.toPath (capCyclicBasepointFiber x d n)=
      capPositiveDeckOnFiber x d n (capMeridianBasepoint x d) (capCyclicBasepointFiber x d n) :=
    (capCyclic_monodromy_eq_of_linking_eq x d n (capCyclicBasepointFiber x d n)
      g₀ (capPositiveMeridianClass x d) hg₀).trans (capPositiveMeridian_monodromy_fiber x d n)
  have hpath : g₀.toPath=(Path.Homotopic.Quotient.mk γ).trans
      (g.toPath.trans (Path.Homotopic.Quotient.mk γ).symm) := by
    change (FundamentalGroup.fundamentalGroupMulEquivOfPath γ.symm g).toPath=_
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_symm,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]
  have ht : hp.monodromy g.toPath (hp.monodromy (Path.Homotopic.Quotient.mk γ)
      (capCyclicBasepointFiber x d n))=
      hp.monodromy (Path.Homotopic.Quotient.mk γ)
        (hp.monodromy g₀.toPath (capCyclicBasepointFiber x d n)) := by
    rw [hpath,hp.monodromy_trans_apply,hp.monodromy_trans_apply]
    symm
    rw [←hp.monodromy_trans_apply,Path.Homotopic.Quotient.symm_trans,hp.monodromy_refl]
    rfl
  rw [←he]
  exact ht.trans ((congrArg (hp.monodromy (Path.Homotopic.Quotient.mk γ)) hm).trans
    (capPositiveDeckOnFiber_monodromy x d n (Path.Homotopic.Quotient.mk γ)
      (capCyclicBasepointFiber x d n)).symm)

#print axioms capPositiveDeckOnFiber_monodromy
#print axioms capPositiveDeck_monodromy_of_linking_one
end KnotHolonomy.ContractRevision20261109.SourceCapPositiveDeckMonodromy
