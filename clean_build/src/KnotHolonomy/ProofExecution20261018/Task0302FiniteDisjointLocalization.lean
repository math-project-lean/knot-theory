import KnotHolonomy.ProofExecution20261018.Task0302DisjointLocalization
import KnotHolonomy.ProofExecution20261018.Task0302FiniteLocalizationNaturality
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeHomeomorphism

/-!
# Finite disjoint localization by the original inclusion maps

For finitely many pairwise disjoint open neighborhoods, the literal sum of
original relative-homology inclusion maps is a linear equivalence.  The proof
iterates the proved binary disjoint decomposition, using actual subspace
homeomorphisms and exact functoriality for every intermediate inclusion.
Neither a finite-fibre assertion, a preferred generator, a degree formula,
nor a Gauss-map value is an input or a conclusion of this module.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function CategoryTheory CategoryTheory.Limits
universe u

namespace KnotHolonomy.ProofExecution20261018.Task0302.FiniteDisjointLocalization
open DifferentialGeometry.Topology
open DisjointLocalization FiniteLocalizationNaturality
attribute [local instance 2000] Prod.instModule Pi.module

variable {X : Type u} [TopologicalSpace X]

/-- The sum consists of the SAME original inclusion-induced maps. -/
def finiteRelativeSum {k : ℕ} (n : ℕ) (A : Set X) (U : Fin k → Set X) :
    (∀ i, integralRelativeHomology n (subspaceIntersection A (U i))) →ₗ[ℤ]
      integralRelativeHomology n A :=
  ∑ i, (integralRelativeHomologyMap n (singularSubspaceInclusion (U i))
    (subspaceIntersection_mapsTo A (U i))).comp (LinearMap.proj i)

/-- This formula fixes the forward map before any bijectivity argument. -/
theorem finiteRelativeSum_apply {k : ℕ} (n : ℕ) (A : Set X) (U : Fin k → Set X)
    (x : ∀ i, integralRelativeHomology n (subspaceIntersection A (U i))) :
    finiteRelativeSum n A U x = ∑ i,
      integralRelativeHomologyMap n (singularSubspaceInclusion (U i))
        (subspaceIntersection_mapsTo A (U i)) (x i) := by
  simp [finiteRelativeSum] 

private def nestedSubspaceHomeomorph (U W : Set X) (hUW : U ⊆ W) :
    U ≃ₜ subspaceIntersection U W where
  toFun x := ⟨⟨x.val, hUW x.property⟩, x.property⟩
  invFun x := ⟨x.val.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

private def nestedRelativeEquiv (n : ℕ) (A U W : Set X) (hUW : U ⊆ W) :
    integralRelativeHomology n (subspaceIntersection A U) ≃ₗ[ℤ]
      integralRelativeHomology n
        (subspaceIntersection (subspaceIntersection A W) (subspaceIntersection U W)) :=
  (integralRelativeHomologyHomeomorphIso n (nestedSubspaceHomeomorph U W hUW)
    (subspaceIntersection A U)
    (subspaceIntersection (subspaceIntersection A W) (subspaceIntersection U W))
    (fun _ h => h) (fun _ h => h)).toLinearEquiv

private theorem nested_inclusion (n : ℕ) (A U W : Set X) (hUW : U ⊆ W)
    (x : integralRelativeHomology n (subspaceIntersection A U)) :
    integralRelativeHomologyMap n (singularSubspaceInclusion W)
      (subspaceIntersection_mapsTo A W)
      (integralRelativeHomologyMap n (singularSubspaceInclusion (subspaceIntersection U W))
        (subspaceIntersection_mapsTo (subspaceIntersection A W) (subspaceIntersection U W))
        (nestedRelativeEquiv n A U W hUW x)) =
    integralRelativeHomologyMap n (singularSubspaceInclusion U)
      (subspaceIntersection_mapsTo A U) x := by
  have he : (nestedRelativeEquiv n A U W hUW).toLinearMap =
      integralRelativeHomologyMap n
        ⟨nestedSubspaceHomeomorph U W hUW, (nestedSubspaceHomeomorph U W hUW).continuous⟩
        (show MapsTo (nestedSubspaceHomeomorph U W hUW) (subspaceIntersection A U)
          (subspaceIntersection (subspaceIntersection A W) (subspaceIntersection U W)) from
          fun _ h => h) := rfl
  have hc : ((integralRelativeHomologyMap n (singularSubspaceInclusion W)
      (subspaceIntersection_mapsTo A W)).comp
      (integralRelativeHomologyMap n (singularSubspaceInclusion (subspaceIntersection U W))
        (subspaceIntersection_mapsTo (subspaceIntersection A W) (subspaceIntersection U W)))).comp
      (nestedRelativeEquiv n A U W hUW).toLinearMap =
      integralRelativeHomologyMap n (singularSubspaceInclusion U)
        (subspaceIntersection_mapsTo A U) := by
    rw [he, ← integralRelativeHomologyMap_comp, ← integralRelativeHomologyMap_comp]
    rfl
  exact LinearMap.congr_fun hc x

/-- The literal finite sum is bijective in every degree of the original
relative singular homology, including the empty finite family. -/
theorem finiteRelativeSum_bijective {k : ℕ} (n : ℕ) (A : Set X) (U : Fin k → Set X)
    (hA : IsOpen A) (hU : ∀ i, IsOpen (U i))
    (hdisj : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hcover : A ∪ (⋃ i, U i) = univ) :
    Function.Bijective (finiteRelativeSum n A U) := by
  induction k generalizing X with
  | zero =>
    have hAu : A = univ := by simpa using hcover
    subst A
    have hz := relativeHomologyMap_zero_of_range n (ContinuousMap.id X)
      (univ : Set X) univ (fun _ h => h) (fun _ => mem_univ _)
    rw [integralRelativeHomologyMap_id] at hz
    have hzero (z : integralRelativeHomology n (univ : Set X)) : z = 0 :=
      LinearMap.congr_fun hz z
    constructor
    · intro x y _
      funext i
      exact Fin.elim0 i
    · intro z
      refine ⟨fun i => Fin.elim0 i, ?_⟩
      simpa [finiteRelativeSum] using (hzero z).symm
  | succ k ih =>
    let W : Set X := ⋃ i : Fin k, U i.succ
    let V : Fin k → Set W := fun i => subspaceIntersection (U i.succ) W
    have hUW (i : Fin k) : U i.succ ⊆ W := subset_iUnion (fun i : Fin k => U i.succ) i
    have hW : IsOpen W := isOpen_iUnion (fun i => hU i.succ)
    have hAW : IsOpen (subspaceIntersection A W) := hA.preimage continuous_subtype_val
    have hV (i : Fin k) : IsOpen (V i) := (hU i.succ).preimage continuous_subtype_val
    have hVW : Pairwise (fun i j => Disjoint (V i) (V j)) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      intro x hxi hxj
      exact Set.disjoint_left.mp (hdisj (fun he => hij (Fin.ext (Nat.succ.inj (congrArg Fin.val he))))) hxi hxj
    have hVWcover : subspaceIntersection A W ∪ (⋃ i, V i) = univ := by
      apply eq_univ_of_forall
      intro x
      right
      obtain ⟨i, hi⟩ := mem_iUnion.mp x.property
      exact mem_iUnion.mpr ⟨i, hi⟩
    have h0W : Disjoint (U 0) W := by
      apply Set.disjoint_left.mpr
      intro x hx0 hxW
      obtain ⟨i, hi⟩ := mem_iUnion.mp hxW
      exact Set.disjoint_left.mp (hdisj (Fin.succ_ne_zero i).symm) hx0 hi
    have hc : A ∪ U 0 ∪ W = univ := by
      apply eq_univ_of_forall
      intro x
      have hx : x ∈ A ∪ (⋃ i, U i) := hcover.symm ▸ mem_univ x
      rcases hx with ha | hu
      · exact Or.inl (Or.inl ha)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hu
        cases i using Fin.cases with
        | zero => exact Or.inl (Or.inr hi)
        | succ i => exact Or.inr (mem_iUnion.mpr ⟨i, hi⟩)
    let E (i : Fin k) := nestedRelativeEquiv n A (U i.succ) W (hUW i)
    let tail (x : ∀ i, integralRelativeHomology n (subspaceIntersection A (U i))) :=
      fun i : Fin k => E i (x i.succ)
    have hb := disjointRelativeSum_bijective n A (U 0) W hA (hU 0) hW h0W hc
    have ht := ih (subspaceIntersection A W) V hAW hV hVW hVWcover
    have hsplit (x : ∀ i, integralRelativeHomology n (subspaceIntersection A (U i))) :
        finiteRelativeSum n A U x =
          disjointRelativeSum n A (U 0) W
            (x 0, finiteRelativeSum n (subspaceIntersection A W) V (tail x)) := by
      rw [finiteRelativeSum_apply, Fin.sum_univ_succ]
      change _ = _ + integralRelativeHomologyMap n (singularSubspaceInclusion W)
        (subspaceIntersection_mapsTo A W) (finiteRelativeSum n (subspaceIntersection A W) V (tail x))
      rw [finiteRelativeSum_apply, map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact (nested_inclusion n A (U i.succ) W (hUW i) (x i.succ)).symm
    constructor
    · intro x y hxy
      rw [hsplit x, hsplit y] at hxy
      have hp := hb.1 hxy
      have hhead := congrArg Prod.fst hp
      have htail := ht.1 (congrArg Prod.snd hp)
      funext i
      cases i using Fin.cases with
      | zero => exact hhead
      | succ i => exact (E i).injective (congrFun htail i)
    · intro z
      obtain ⟨⟨x0, ztail⟩, hz⟩ := hb.2 z
      obtain ⟨ytail, hytail⟩ := ht.2 ztail
      let x : ∀ i, integralRelativeHomology n (subspaceIntersection A (U i)) :=
        Fin.cons x0 (fun i => (E i).symm (ytail i))
      refine ⟨x, ?_⟩
      rw [hsplit]
      have htail : tail x = ytail := by
        funext i
        exact (E i).apply_symm_apply (ytail i)
      rw [htail, hytail]
      exact hz

/-- The equivalence is built from the proved bijectivity of the actual sum,
so its forward map cannot introduce a new generator or sign convention. -/
def finiteRelativeEquiv {k : ℕ} (n : ℕ) (A : Set X) (U : Fin k → Set X)
    (hA : IsOpen A) (hU : ∀ i, IsOpen (U i))
    (hdisj : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hcover : A ∪ (⋃ i, U i) = univ) :
    (∀ i, integralRelativeHomology n (subspaceIntersection A (U i))) ≃ₗ[ℤ]
      integralRelativeHomology n A :=
  LinearEquiv.ofBijective (finiteRelativeSum n A U)
    (finiteRelativeSum_bijective n A U hA hU hdisj hcover)

theorem finiteRelativeEquiv_apply {k : ℕ} (n : ℕ) (A : Set X) (U : Fin k → Set X)
    (hA : IsOpen A) (hU : ∀ i, IsOpen (U i))
    (hdisj : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hcover : A ∪ (⋃ i, U i) = univ)
    (x : ∀ i, integralRelativeHomology n (subspaceIntersection A (U i))) :
    finiteRelativeEquiv n A U hA hU hdisj hcover x = ∑ i,
      integralRelativeHomologyMap n (singularSubspaceInclusion (U i))
        (subspaceIntersection_mapsTo A (U i)) (x i) :=
  finiteRelativeSum_apply n A U x

/-- Every original relative class is the sum of the original inclusions of
its uniquely determined finite local components. -/
theorem finiteRelative_decomposition {k : ℕ} (n : ℕ) (A : Set X) (U : Fin k → Set X)
    (hA : IsOpen A) (hU : ∀ i, IsOpen (U i))
    (hdisj : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hcover : A ∪ (⋃ i, U i) = univ) (z : integralRelativeHomology n A) :
    (∑ i, integralRelativeHomologyMap n (singularSubspaceInclusion (U i))
      (subspaceIntersection_mapsTo A (U i))
      ((finiteRelativeEquiv n A U hA hU hdisj hcover).symm z i)) = z :=
  by
    rw [← finiteRelativeEquiv_apply n A U hA hU hdisj hcover]
    exact (finiteRelativeEquiv n A U hA hU hdisj hcover).apply_symm_apply z

end KnotHolonomy.ProofExecution20261018.Task0302.FiniteDisjointLocalization
