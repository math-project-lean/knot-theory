import KnotHolonomy.ContractRevision20261109.SourceActualCapCoverLoopKernel
import KnotHolonomy.ContractRevision20261109.SourceCoveringActualMonodromy

/-!
The original linking character determines actual monodromy on EVERY fibre
of the same cap cyclic covering. Consequently a local map that actually
supplies all integer linking values reaches the whole literal fibre by
mapped loops. The last helper's surjectivity premise is supplied internally
by the actual local positive meridian in the subsequent receiver.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261109.SourceCapCyclicMonodromy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapPositiveMeridian
open SourceActualCapMeridianClock SourceCapPointMeridianCharacter
open SourceActualCapCyclicCover SourceActualCapPositiveDeck SourceActualCapCoverLoopKernel
open SourceCoveringActualMonodromy

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capCyclic_anyFiber_monodromy_fixed_iff (n : ℕ) {b : SourceCapComplement x d}
    (e : capCyclicCoverProjection x d n ⁻¹' {b})
    (g : FundamentalGroup (SourceCapComplement x d) b) :
    (capCyclicCoverProjection_isCovering x d n).monodromy g.toPath e=e ↔
      (((Multiplicative.toAdd (capLinkingCharacterAt x d b g) : ℤ) : ZMod n)=0) := by
  letI := capCyclicComplementCover_pathConnected x d n
  let hp := capCyclicCoverProjection_isCovering x d n
  let Γ := PathConnectedSpace.somePath (capCyclicCoverBasepoint x d n) e.val
  let γ : Path (capMeridianBasepoint x d) b :=
    (Γ.map hp.continuous).cast (capCyclicCoverProjection_basepoint x d n).symm e.property.symm
  have he : hp.monodromy (Path.Homotopic.Quotient.mk γ) (capCyclicBasepointFiber x d n)=e := by
    apply hp.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk Γ)
    change (Path.Homotopic.Quotient.mk Γ).map ⟨capCyclicCoverProjection x d n,hp.continuous⟩=
      (((Path.Homotopic.Quotient.mk Γ).map
        ⟨capCyclicCoverProjection x d n,hp.continuous⟩).cast _ _).cast _ _
    rw [Path.Homotopic.Quotient.cast_cast]
    exact (eq_of_heq (((Path.Homotopic.Quotient.mk Γ).map
      ⟨capCyclicCoverProjection x d n,hp.continuous⟩).cast_heq _ _)).symm
  have h := capCyclic_transported_monodromy_fixed_iff x d n γ g
  rw [he] at h
  exact h

theorem capCyclic_monodromy_eq_of_linking_eq (n : ℕ) {b : SourceCapComplement x d}
    (e : capCyclicCoverProjection x d n ⁻¹' {b})
    (g h : FundamentalGroup (SourceCapComplement x d) b)
    (he : capLinkingCharacterAt x d b g=capLinkingCharacterAt x d b h) :
    (capCyclicCoverProjection_isCovering x d n).monodromy g.toPath e=
      (capCyclicCoverProjection_isCovering x d n).monodromy h.toPath e := by
  let μ := (capCyclicCoverProjection_isCovering x d n).monodromyPerm b
  have hz : capLinkingCharacterAt x d b (h⁻¹*g)=1 := by
    rw [map_mul,map_inv,he,inv_mul_cancel]
  have hf := (capCyclic_anyFiber_monodromy_fixed_iff x d n e (h⁻¹*g)).mpr
    (by rw [hz];simp)
  change μ (h⁻¹*g) e=e at hf
  have hh := congrArg (μ h) hf
  rw [map_mul,map_inv] at hh
  change μ h ((μ h).symm (μ g e))=μ h e at hh
  change μ g e=μ h e
  simpa only [Equiv.apply_symm_apply] using hh

theorem capCyclic_mapped_monodromy_surjective (n : ℕ)
    {A : Type*} [TopologicalSpace A] (f : C(A,SourceCapComplement x d)) (a : A)
    (hchar : Surjective ((capLinkingCharacterAt x d (f a)).comp (FundamentalGroup.map f a)))
    (e : capCyclicCoverProjection x d n ⁻¹' {f a}) :
    Surjective (fun g : FundamentalGroup A a =>
      (capCyclicCoverProjection_isCovering x d n).monodromy (FundamentalGroup.map f a g).toPath e) := by
  letI := capCyclicComplementCover_pathConnected x d n
  intro z
  obtain ⟨g,hg⟩ := actualMonodromy_surjective (capCyclicCoverProjection_isCovering x d n) e z
  obtain ⟨h,hh⟩ := hchar (capLinkingCharacterAt x d (f a) g)
  exact ⟨h,(capCyclic_monodromy_eq_of_linking_eq x d n e
    (FundamentalGroup.map f a h) g hh).trans hg⟩

#print axioms capCyclic_anyFiber_monodromy_fixed_iff
#print axioms capCyclic_monodromy_eq_of_linking_eq
#print axioms capCyclic_mapped_monodromy_surjective
end KnotHolonomy.ContractRevision20261109.SourceCapCyclicMonodromy
