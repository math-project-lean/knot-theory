import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01BoundedSeamModel
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

theorem boundedSeamForward_range (Y : Type*) [TopologicalSpace Y] (ε : ℝ) :
    range (boundedSeamForward Y ε) = {z : Y × ℝ | |z.2| < ε} := by
  ext z
  constructor
  · rintro ⟨w,rfl⟩
    obtain ⟨side,⟨y,t⟩,rfl⟩ := every_point_on_original_copy (boundedHalfBoundary Y ε) w
    rw [boundedSeamForward_inclusion]
    cases side
    · change |-t.val| < ε
      rw [abs_neg,abs_of_nonneg t.property.1]
      exact t.property.2
    · change |t.val| < ε
      rw [abs_of_nonneg t.property.1]
      exact t.property.2
  · intro hz
    change |z.2| < ε at hz
    by_cases ht : 0 ≤ z.2
    · have hlt : z.2 < ε := by simpa only [abs_of_nonneg ht] using hz
      refine ⟨inclusion (boundedHalfBoundary Y ε) true (z.1,⟨z.2,⟨ht,hlt⟩⟩),?_⟩
      rw [boundedSeamForward_inclusion]
      rfl
    · have hneg : z.2 < 0 := lt_of_not_ge ht
      have hlt : -z.2 < ε := by simpa only [abs_of_neg hneg] using hz
      refine ⟨inclusion (boundedHalfBoundary Y ε) false (z.1,⟨-z.2,⟨(neg_pos.mpr hneg).le,hlt⟩⟩),?_⟩
      rw [boundedSeamForward_inclusion]
      simp [signedNormal]

def boundedSeamHomeomorph (Y : Type*) [TopologicalSpace Y] (ε : ℝ) :
    Double (boundedHalfBoundary Y ε) ≃ₜ range (boundedSeamForward Y ε) :=
  homeomorphRangeOfOpenInjection (boundedSeamForward Y ε)
    (boundedSeamForward_continuous Y ε) (boundedSeamForward_injective Y ε)
    (boundedSeamForward_isOpenMap Y ε)

theorem boundedSeamHomeomorph_readback (Y : Type*) [TopologicalSpace Y] (ε : ℝ)
    (z : Double (boundedHalfBoundary Y ε)) :
    (boundedSeamHomeomorph Y ε z).val = boundedSeamForward Y ε z := rfl

theorem boundedSeam_range_open (Y : Type*) [TopologicalSpace Y] (ε : ℝ) :
    IsOpen (range (boundedSeamForward Y ε)) := by
  rw [boundedSeamForward_range]
  exact isOpen_lt continuous_snd.abs continuous_const

/-- Explicit finite-radius seam inverse: positive signed time uses the first
copy, negative time uses the reflected copy, and zero glues exactly. -/
def boundedSeamInverse (Y : Type*) [TopologicalSpace Y] (ε : ℝ)
    (z : range (boundedSeamForward Y ε)) : Double (boundedHalfBoundary Y ε) := by
  classical
  have hz : |z.val.2| < ε := by
    exact Eq.mp (congrArg (fun S : Set (Y × ℝ) => z.val ∈ S)
      (boundedSeamForward_range Y ε)) z.property
  exact if ht : 0 ≤ z.val.2 then
    inclusion (boundedHalfBoundary Y ε) true
      (z.val.1,⟨z.val.2,⟨ht,by simpa only [abs_of_nonneg ht] using hz⟩⟩)
    else inclusion (boundedHalfBoundary Y ε) false
      (z.val.1,⟨-z.val.2,⟨(neg_pos.mpr (lt_of_not_ge ht)).le,
        by simpa only [abs_of_neg (lt_of_not_ge ht)] using hz⟩⟩)

theorem boundedSeamInverse_right_inverse (Y : Type*) [TopologicalSpace Y] (ε : ℝ)
    (z : range (boundedSeamForward Y ε)) :
    boundedSeamForward Y ε (boundedSeamInverse Y ε z) = z.val := by
  classical
  by_cases ht : 0 ≤ z.val.2
  · simp only [boundedSeamInverse,dif_pos ht,boundedSeamForward_inclusion]
    rfl
  · simp only [boundedSeamInverse,dif_neg ht,boundedSeamForward_inclusion]
    simp [signedNormal]

theorem boundedSeamHomeomorph_inverse_formula (Y : Type*) [TopologicalSpace Y] (ε : ℝ)
    (z : range (boundedSeamForward Y ε)) :
    (boundedSeamHomeomorph Y ε).symm z = boundedSeamInverse Y ε z := by
  apply (boundedSeamHomeomorph Y ε).injective
  apply Subtype.ext
  rw [(boundedSeamHomeomorph Y ε).apply_symm_apply,boundedSeamHomeomorph_readback]
  exact (boundedSeamInverse_right_inverse Y ε z).symm

theorem boundedSeam_transition {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (ε : ℝ) (f : Y → Z) (w : Double (boundedHalfBoundary Y ε)) :
    boundedSeamForward Z ε
      (map (boundedHalfBoundary Y ε) (boundedHalfBoundary Z ε)
        (fun z : BoundedHalfProduct Y ε => (f z.1,z.2)) (fun _ h => h) w) =
      (f (boundedSeamForward Y ε w).1,(boundedSeamForward Y ε w).2) := by
  obtain ⟨side,⟨y,t⟩,rfl⟩ := every_point_on_original_copy (boundedHalfBoundary Y ε) w
  rfl

#print axioms boundedSeamForward_range
#print axioms boundedSeamHomeomorph
#print axioms boundedSeamHomeomorph_inverse_formula
#print axioms boundedSeam_transition
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
