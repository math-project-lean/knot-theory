import KnotHolonomy.ContractRevision20261020.NativeModelCovariantPartials

/-! One finite compact coefficient bound for the literal ordinary
partials recovered from two adjacent covering covariant tensors.
The constant uses the SAME smooth B and SAME model metric and precedes
all tensor fields, coefficient indices, and eventual limiting fields. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeModelCovariantPartialBounds
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev NativeCovariantCalculus
open NativeModelCovariantPartials

variable {n p : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

local instance : NormedAddCommGroup (W →L[ℝ] W) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedAddCommGroup (Model n →L[ℝ] W →L[ℝ] W) :=
  ContinuousLinearMap.toNormedAddCommGroup

theorem actualModelChristoffel_contDiff
    (g : SmoothMetric (n := n) (Model n)) (l i j : Fin n) :
    ContDiff ℝ ∞ (fun z => christoffel g (0 : Model n) z l i j) := by
  apply contDiffOn_univ.mp
  simpa only [extChartAt_model_space_eq_id,PartialEquiv.refl_target] using
    nativeChristoffel_contDiffOn g (0 : Model n) l i j

theorem actualModelPartialSize_continuousOn
    (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (U : Set (Model n)) (hB : ContinuousOn B U)
    (i : Fin n) (index : Fin p → Fin n) :
    ContinuousOn (actualModelPartialSize g B i index) U := by
  apply hB.norm.add
  apply continuousOn_finsetSum
  intro slot hs
  apply continuousOn_finsetSum
  intro l hl
  exact (actualModelChristoffel_contDiff g l i (index slot)).continuous.continuousOn.abs

theorem actualModelPartialSize_compact_bound
    (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (U : Set (Model n)) (hB : ContinuousOn B U)
    (P : Set (Model n)) (hP : IsCompact P) (hsub : P ⊆ U) (p : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z ∈ P, ∀ (i : Fin n) (index : Fin p → Fin n),
      actualModelPartialSize g B i index z ≤ C := by
  let H : Model n → ℝ := fun z => ∑ i : Fin n, ∑ index : Fin p → Fin n,
    actualModelPartialSize g B i index z
  have hH : ContinuousOn H U := by
    apply continuousOn_finsetSum
    intro i hi
    apply continuousOn_finsetSum
    intro index hindex
    exact actualModelPartialSize_continuousOn g B U hB i index
  obtain ⟨M,hM⟩ := hP.exists_bound_of_continuousOn (f := H) (hH.mono hsub)
  refine ⟨max 1 M,le_max_left _ _,?_⟩
  intro z hz i index
  calc
    _ ≤ ∑ k : Fin p → Fin n, actualModelPartialSize g B i k z :=
      Finset.single_le_sum (fun k _ => actualModelPartialSize_nonneg g B i k z) (Finset.mem_univ index)
    _ ≤ H z := Finset.single_le_sum (fun j _ => Finset.sum_nonneg
      (fun k _ => actualModelPartialSize_nonneg g B j k z)) (Finset.mem_univ i)
    _ ≤ ‖H z‖ := le_abs_self _
    _ ≤ M := hM z hz
    _ ≤ max 1 M := le_max_right _ _

theorem actualModelPartialCoefficient_compact_bound
    (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (U : Set (Model n)) (hB : ContinuousOn B U)
    (P : Set (Model n)) (hP : IsCompact P) (hsub : P ⊆ U) (p : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (f : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W)
        (df : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model n) W)
        (z : Model n), z ∈ P → ∀ (i : Fin n) (index : Fin p → Fin n),
        ‖actualModelPartialCoefficient g B f df i index z‖ ≤ C * (‖df z‖ + ‖f z‖) := by
  obtain ⟨C,hC,hbound⟩ := actualModelPartialSize_compact_bound g B U hB P hP hsub p
  refine ⟨C,hC,?_⟩
  intro f df z hz i index
  have hfirst : ‖df z‖ ≤ C * ‖df z‖ :=
    le_mul_of_one_le_left (norm_nonneg _) hC
  calc
    _ ≤ ‖df z‖ + actualModelPartialSize g B i index z * ‖f z‖ :=
      actualModelPartialCoefficient_norm_le g B f df i index z
    _ ≤ C * ‖df z‖ + C * ‖f z‖ := add_le_add hfirst
      (mul_le_mul_of_nonneg_right (hbound z hz i index) (norm_nonneg _))
    _ = _ := (mul_add _ _ _).symm

#print axioms actualModelPartialCoefficient_compact_bound

end KnotHolonomy.ContractRevision20261020.NativeModelCovariantPartialBounds
