import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Analysis.Normed.Module.Basic

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

run_cmd Lean.logInfo "BOREL_PATCH_BEGIN_NOT_PASS"

open Set MeasureTheory TopologicalSpace
open scoped Function

namespace KnotHolonomy.ProofExecution20261113.CountableBorelPatch

variable {X F C : Type*}

/-- The actual first-occurrence cell, with no nonemptiness assumption. -/
def cell (U : ℕ → Set X) (i : ℕ) : Set X := U i \ ⋃ j < i, U j

theorem cell_value (U : ℕ → Set X) : cell U = fun i => U i \ ⋃ j < i, U j := rfl

theorem mem_cell_iff (U : ℕ → Set X) (i : ℕ) (x : X) :
    x ∈ cell U i ↔ x ∈ U i ∧ ∀ j < i, x ∉ U j := by
  simp [cell]

theorem cell_subset (U : ℕ → Set X) (i : ℕ) : cell U i ⊆ U i :=
  fun _ hx => (mem_cell_iff U i _).mp hx |>.1

theorem cell_disjoint (U : ℕ → Set X) : Pairwise (Disjoint on cell U) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact ((mem_cell_iff U j x).mp hj).2 i h ((mem_cell_iff U i x).mp hi).1
  · exact ((mem_cell_iff U i x).mp hi).2 j h ((mem_cell_iff U j x).mp hj).1

theorem cell_measurable [MeasurableSpace X] (U : ℕ → Set X)
    (hU : ∀ i, MeasurableSet (U i)) (i : ℕ) : MeasurableSet (cell U i) := by
  exact (hU i).diff (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hU j)

noncomputable def firstIndex (U : ℕ → Set X) (hcover : ∀ x, ∃ i, x ∈ U i) (x : X) : ℕ := by
  classical
  exact Nat.find (hcover x)

theorem firstIndex_value (U : ℕ → Set X) (hcover : ∀ x, ∃ i, x ∈ U i) :
    firstIndex U hcover = (by classical exact fun x => Nat.find (hcover x)) := rfl

theorem firstIndex_mem (U : ℕ → Set X) (hcover : ∀ x, ∃ i, x ∈ U i) (x : X) :
    x ∈ cell U (firstIndex U hcover x) := by
  classical
  apply (mem_cell_iff U _ x).2
  exact ⟨Nat.find_spec (hcover x), fun j hj => Nat.find_min (hcover x) hj⟩

theorem firstIndex_fiber (U : ℕ → Set X) (hcover : ∀ x, ∃ i, x ∈ U i)
    (i : ℕ) : {x | firstIndex U hcover x = i} = cell U i := by
  ext x
  constructor
  · intro h
    rw [← h]
    exact firstIndex_mem U hcover x
  · intro hx
    by_contra h
    exact (Set.disjoint_left.mp (cell_disjoint U h) (firstIndex_mem U hcover x) hx)

theorem cell_union (U : ℕ → Set X) (hcover : ∀ x, ∃ i, x ∈ U i) :
    (⋃ i, cell U i) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨firstIndex U hcover x, firstIndex_mem U hcover x⟩

run_cmd Lean.logInfo "BOREL_PATCH_CELLS_BOUNDARY_NOT_PASS"

/-- Subtype measurability is the precise local-on-set hypothesis. -/
def LocalMeasurable [MeasurableSpace X] [MeasurableSpace F]
    (s : Set X) (f : X → F) : Prop := Measurable (fun x : s => f x.1)

theorem localMeasurable_value [MeasurableSpace X] [MeasurableSpace F]
    (s : Set X) (f : X → F) : LocalMeasurable s f ↔ Measurable (fun x : s => f x.1) := Iff.rfl

noncomputable def patch (U : ℕ → Set X) (hcover : ∀ x, ∃ i, x ∈ U i)
    (f : ℕ → X → F) : X → F := fun x => f (firstIndex U hcover x) x

theorem patch_value (U : ℕ → Set X) (hcover : ∀ x, ∃ i, x ∈ U i)
    (f : ℕ → X → F) : patch U hcover f = fun x => f (firstIndex U hcover x) x := rfl

theorem patch_on_cell (U : ℕ → Set X) (hcover : ∀ x, ∃ i, x ∈ U i)
    (f : ℕ → X → F) (i : ℕ) (x : X) (hx : x ∈ cell U i) :
    patch U hcover f x = f i x := by
  have hi : firstIndex U hcover x = i := by
    have := hx
    rw [← firstIndex_fiber U hcover i] at this
    exact this
  simp [patch, hi]

theorem patch_measurable [MeasurableSpace X] [MeasurableSpace F]
    (U : ℕ → Set X) (hcover : ∀ x, ∃ i, x ∈ U i)
    (hU : ∀ i, MeasurableSet (U i)) (f : ℕ → X → F)
    (hf : ∀ i, LocalMeasurable (U i) (f i)) : Measurable (patch U hcover f) := by
  intro t ht
  have heq : (patch U hcover f) ⁻¹' t =
      ⋃ i, cell U i ∩ ((Subtype.val : U i → X) '' ((fun x : U i => f i x.1) ⁻¹' t)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_image]
    constructor
    · intro hx
      let i := firstIndex U hcover x
      have hxi : x ∈ cell U i := firstIndex_mem U hcover x
      refine ⟨i, hxi, ⟨⟨x, cell_subset U i hxi⟩, ?_, rfl⟩⟩
      simpa [patch, i] using hx
    · rintro ⟨i, hxi, ⟨y, hy, rfl⟩⟩
      rw [patch_on_cell U hcover f i y.1 hxi]
      exact hy
  rw [heq]
  exact MeasurableSet.iUnion fun i => (cell_measurable U hU i).inter
    ((hU i).subtype_image ((hf i) ht))

theorem patch_stronglyMeasurable [MeasurableSpace X] [MeasurableSpace F]
    [TopologicalSpace F] [PseudoMetrizableSpace F] [SecondCountableTopology F]
    [OpensMeasurableSpace F] (U : ℕ → Set X) (hcover : ∀ x, ∃ i, x ∈ U i)
    (hU : ∀ i, MeasurableSet (U i)) (f : ℕ → X → F)
    (hf : ∀ i, LocalMeasurable (U i) (f i)) : StronglyMeasurable (patch U hcover f) :=
  (patch_measurable U hcover hU f hf).stronglyMeasurable

run_cmd Lean.logInfo "BOREL_PATCH_MEASURABILITY_BOUNDARY_NOT_PASS"

noncomputable def linearPatch [AddCommMonoid C] [Module ℝ C]
    [AddCommMonoid F] [Module ℝ F] (U : ℕ → Set X)
    (hcover : ∀ x, ∃ i, x ∈ U i) (L : ℕ → C →ₗ[ℝ] (X → F)) : C →ₗ[ℝ] (X → F) where
  toFun c := patch U hcover (fun i => L i c)
  map_add' c d := by
    funext x
    exact congrFun ((L (firstIndex U hcover x)).map_add c d) x
  map_smul' a c := by
    funext x
    exact congrFun ((L (firstIndex U hcover x)).map_smul a c) x

theorem linearPatch_value [AddCommMonoid C] [Module ℝ C]
    [AddCommMonoid F] [Module ℝ F] (U : ℕ → Set X)
    (hcover : ∀ x, ∃ i, x ∈ U i) (L : ℕ → C →ₗ[ℝ] (X → F)) :
    ⇑(linearPatch U hcover L) = fun c x => L (firstIndex U hcover x) c x := rfl

theorem linearPatch_measurable [MeasurableSpace X] [MeasurableSpace F]
    [AddCommMonoid C] [Module ℝ C] [AddCommMonoid F] [Module ℝ F]
    (U : ℕ → Set X) (hcover : ∀ x, ∃ i, x ∈ U i)
    (hU : ∀ i, MeasurableSet (U i)) (L : ℕ → C →ₗ[ℝ] (X → F))
    (hL : ∀ i c, LocalMeasurable (U i) (L i c)) (c : C) :
    Measurable (linearPatch U hcover L c) :=
  patch_measurable U hcover hU (fun i => L i c) (fun i => hL i c)

theorem linearPatch_norm [AddCommMonoid C] [Module ℝ C] [NormedAddCommGroup F]
    [Module ℝ F] (U : ℕ → Set X) (hcover : ∀ x, ∃ i, x ∈ U i)
    (L : ℕ → C →ₗ[ℝ] (X → F)) (nrm : C → X → ℝ)
    (hn : ∀ i c x, x ∈ U i → ‖L i c x‖ = nrm c x) (c : C) (x : X) :
    ‖linearPatch U hcover L c x‖ = nrm c x := by
  exact hn _ c x (cell_subset U _ (firstIndex_mem U hcover x))

run_cmd Lean.logInfo "BOREL_PATCH_SOURCE_EOF_NOT_PASS"
end KnotHolonomy.ProofExecution20261113.CountableBorelPatch
