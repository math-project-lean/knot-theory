import KnotHolonomy.ContractRevision20261029.ActualNormalSurfaceOrientation
import KnotHolonomy.ContractRevision20261029.ActualSurfaceStokesCutoff

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 Completion
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply

namespace KnotHolonomy.ContractRevision20261029.ActualSurfaceCoreDecomposition

def originalAttachRetraction {M : Type*} (A : Set M) : Attach M A → M :=
  Quotient.lift (Sum.elim id (fun p : A × EndTime => p.1.val)) (by
    intro x y h
    change Relation.EqvGen (seam A) x y at h
    induction h with
    | rel x y h => obtain ⟨a,rfl,rfl⟩ := h; rfl
    | refl x => rfl
    | symm x y h ih => exact ih.symm
    | trans x y z hxy hyz ihxy ihyz => exact ihxy.trans ihyz)

theorem originalAttachRetraction_core {M : Type*} (A : Set M) (p : M) :
    originalAttachRetraction A (core A p) = p := rfl

theorem originalCore_injective {M : Type*} (A : Set M) : Injective (core A) := by
  intro p q h
  exact congrArg (originalAttachRetraction A) h

theorem originalAttachRetraction_continuous {M : Type*} [TopologicalSpace M] (A : Set M) :
    Continuous (originalAttachRetraction A) := by
  unfold originalAttachRetraction
  exact (continuous_id.sumElim (continuous_subtype_val.comp continuous_fst)).quotient_lift _

theorem originalCore_isEmbedding {M : Type*} [TopologicalSpace M] (A : Set M) :
    Topology.IsEmbedding (core A) :=
  (show LeftInverse (originalAttachRetraction A) (core A) from
    originalAttachRetraction_core A).isEmbedding
      (originalAttachRetraction_continuous A) (core_continuous A)

variable {K : Representative} {d : ImmersedDisk K}

theorem originalSurfaceCore_injective : Injective (surfaceCore d) := originalCore_injective _

theorem originalSurface_core_or_positive_end (p : Surface d) :
    p ∈ range (surfaceCore d) ∨ 0 < actualAttachedTime d (surfaceMap d p) := by
  refine Quotient.inductionOn p ?_
  intro a
  cases a with
  | inl q => exact Or.inl ⟨q,rfl⟩
  | inr q =>
    rcases q with ⟨q,t⟩
    by_cases ht : t.val = 0
    · have he : t = endTimeZero := Subtype.ext ht
      subst t
      exact Or.inl ⟨q.val,core_eq_end_zero (SourceBoundary d) q⟩
    · exact Or.inr (lt_of_le_of_ne t.property (Ne.symm ht))

theorem originalSurfaceCore_zero_time (q : PuncturedSource d) :
    actualAttachedTime d (surfaceMap d (surfaceCore d q)) = 0 := rfl

theorem originalSurface_core_iff_zero_time (p : Surface d) :
    p ∈ range (surfaceCore d) ↔ actualAttachedTime d (surfaceMap d p) = 0 := by
  constructor
  · rintro ⟨q,rfl⟩; rfl
  · intro h
    rcases originalSurface_core_or_positive_end p with hp | ht
    · exact hp
    · rw [h] at ht
      exact (lt_irrefl _ ht).elim

#print axioms originalSurfaceCore_injective
#print axioms originalCore_isEmbedding
#print axioms originalSurface_core_or_positive_end
#print axioms originalSurface_core_iff_zero_time
end KnotHolonomy.ContractRevision20261029.ActualSurfaceCoreDecomposition
end
