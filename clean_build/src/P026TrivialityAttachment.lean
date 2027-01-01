import KnotHolonomy.ContractRevision20261029.ActualSurfaceCoreDecomposition
import Mathlib.Topology.Homotopy.Equiv

/-! Explicit deformation of the original attached ambient space to its
original compact core. The quotient, core map and end clock are the
existing Completion definitions. No triviality assumption is introduced. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology unitInterval

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality
open KnotHolonomy.FullContracts20261013 Completion
open KnotHolonomy.ContractRevision20261029.ActualSurfaceCoreDecomposition

variable {M : Type*} [TopologicalSpace M] (A : Set M)

def contractEndTime (s : I) (t : EndTime) : EndTime :=
  ⟨(1 - (s : ℝ)) * (t : ℝ), mul_nonneg (sub_nonneg.mpr s.property.2) t.property⟩

@[simp] theorem contractEndTime_zero (t : EndTime) :
    contractEndTime 0 t = t := by
  apply Subtype.ext
  change (1 - (0 : ℝ)) * (t : ℝ) = (t : ℝ)
  ring

@[simp] theorem contractEndTime_one (t : EndTime) :
    contractEndTime 1 t = endTimeZero := by
  apply Subtype.ext
  change (1 - (1 : ℝ)) * (t : ℝ) = 0
  ring

@[simp] theorem contractEndTime_endTimeZero (s : I) :
    contractEndTime s endTimeZero = endTimeZero := by
  apply Subtype.ext
  change (1 - (s : ℝ)) * 0 = 0
  ring

def attachContractionRaw (s : I) : M ⊕ (A × EndTime) → Attach M A :=
  Sum.elim (core A) (fun p => endMap A (p.1, contractEndTime s p.2))

omit [TopologicalSpace M] in
theorem attachContractionRaw_respects (s : I) {a b : M ⊕ (A × EndTime)}
    (h : Relation.EqvGen (seam A) a b) :
    attachContractionRaw A s a = attachContractionRaw A s b := by
  induction h with
  | rel a b h =>
      obtain ⟨p, rfl, rfl⟩ := h
      change core A p.val = endMap A (p, contractEndTime s endTimeZero)
      rw [contractEndTime_endTimeZero]
      exact core_eq_end_zero A p
  | refl a => rfl
  | symm a b h ih => exact ih.symm
  | trans a b c h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

def attachContraction (s : I) : Attach M A → Attach M A :=
  Quotient.lift (attachContractionRaw A s) (fun _ _ h => attachContractionRaw_respects A s h)

omit [TopologicalSpace M] in
@[simp] theorem attachContraction_core (s : I) (p : M) :
    attachContraction A s (core A p) = core A p := rfl

omit [TopologicalSpace M] in
@[simp] theorem attachContraction_end (s : I) (p : A) (t : EndTime) :
    attachContraction A s (endMap A (p,t)) =
      endMap A (p, contractEndTime s t) := rfl

theorem attachContraction_continuous :
    Continuous (fun p : I × Attach M A => attachContraction A p.1 p.2) := by
  apply (isQuotientMap_quotient_mk' (s := seamSetoid A)).continuous_lift_prod_right
  let e : I × (M ⊕ (A × EndTime)) ≃ₜ (I × M) ⊕ (I × (A × EndTime)) :=
    Homeomorph.prodSumDistrib
  have ct : Continuous (fun p : I × (A × EndTime) => contractEndTime p.1 p.2.2) := by
    apply Continuous.subtype_mk
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  have c₁ : Continuous (fun p : I × M => core A p.2) :=
    (core_continuous A).comp continuous_snd
  have c₂ : Continuous (fun p : I × (A × EndTime) =>
      (endMap A (p.2.1, contractEndTime p.1 p.2.2))) :=
    (endMap_continuous A).comp ((continuous_fst.comp continuous_snd).prodMk ct)
  convert (c₁.sumElim c₂).comp e.continuous using 1
  funext p
  rcases p with ⟨s, q⟩
  cases q <;> rfl

omit [TopologicalSpace M] in
@[simp] theorem attachContraction_zero (p : Attach M A) :
    attachContraction A 0 p = p := by
  refine Quotient.inductionOn p ?_
  intro p
  cases p with
  | inl q => rfl
  | inr q =>
      change endMap A (q.1, contractEndTime 0 q.2) = _
      rw [contractEndTime_zero]
      rfl

omit [TopologicalSpace M] in
@[simp] theorem attachContraction_one (p : Attach M A) :
    attachContraction A 1 p = core A (originalAttachRetraction A p) := by
  refine Quotient.inductionOn p ?_
  intro p
  cases p with
  | inl q => rfl
  | inr q =>
      change endMap A (q.1, contractEndTime 1 q.2) = core A q.1.val
      rw [contractEndTime_one]
      exact (core_eq_end_zero A q.1).symm

omit [TopologicalSpace M] in
theorem attachContraction_preserves_retraction (s : I) (p : Attach M A) :
    originalAttachRetraction A (attachContraction A s p) = originalAttachRetraction A p := by
  refine Quotient.inductionOn p ?_
  intro p
  cases p <;> rfl

def originalCoreMap : C(M, Attach M A) := ⟨core A, core_continuous A⟩

def originalCoreRetraction : C(Attach M A, M) :=
  ⟨originalAttachRetraction A, originalAttachRetraction_continuous A⟩

/-- The literal attachment strongly deformation retracts to the literal core. -/
def originalAttachmentHomotopy :
    ContinuousMap.Homotopy (ContinuousMap.id (Attach M A))
      ((originalCoreMap A).comp (originalCoreRetraction A)) where
  toFun p := attachContraction A p.1 p.2
  continuous_toFun := attachContraction_continuous A
  map_zero_left := attachContraction_zero A
  map_one_left := attachContraction_one A

theorem originalAttachmentHomotopy_fixes_core (s : I) (p : M) :
    originalAttachmentHomotopy A (s, core A p) = core A p := rfl

theorem originalCoreMap_leftInverse :
    Function.LeftInverse (originalCoreRetraction A) (originalCoreMap A) :=
  originalAttachRetraction_core A

def originalAttachmentHomotopyEquiv : ContinuousMap.HomotopyEquiv (Attach M A) M where
  toFun := originalCoreRetraction A
  invFun := originalCoreMap A
  left_inv := ⟨(originalAttachmentHomotopy A).symm⟩
  right_inv := by
    have he : (originalCoreRetraction A).comp (originalCoreMap A) = ContinuousMap.id M := by
      ext p
      rfl
    rw [he]

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism

variable {K : Representative} (d : ImmersedDisk K)

/-- Actual original ambient and original compact blowup core, with no new space. -/
def actualAmbientCoreHomotopyEquiv :
    ContinuousMap.HomotopyEquiv (Completion.Ambient d) (GlobalBlowup d) :=
  originalAttachmentHomotopyEquiv (AmbientBoundary d)

theorem actualAmbientCoreHomotopyEquiv_core (p : GlobalBlowup d) :
    actualAmbientCoreHomotopyEquiv d (ambientCore d p) = p := rfl

theorem actualAmbientCoreHomotopyEquiv_inverse (p : GlobalBlowup d) :
    (actualAmbientCoreHomotopyEquiv d).symm p = ambientCore d p := rfl

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply

/-- The contraction changes only the actual end clock by its stated factor. -/
theorem actualAmbientContraction_clock (s : I) (p : Completion.Ambient d) :
    actualAttachedTime d (attachContraction (AmbientBoundary d) s p) =
      (1 - (s : ℝ)) * actualAttachedTime d p := by
  refine Quotient.inductionOn p ?_
  intro p
  cases p with
  | inl q => change 0 = (1 - (s : ℝ)) * 0; ring
  | inr q => rfl

#print axioms originalAttachmentHomotopy
#print axioms originalAttachmentHomotopy_fixes_core
#print axioms originalCoreMap_leftInverse
#print axioms actualAmbientCoreHomotopyEquiv
#print axioms actualAmbientContraction_clock
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality
