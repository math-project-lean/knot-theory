import KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
import KnotHolonomy.ProofExecution20261021.Task0304ActualBarycentricGeometry
import Mathlib.GroupTheory.Perm.Fin

/-!
Actual integral barycentric subdivision, on the original Mathlib singular
chain objects at every universe u. The degree maps below are constructed by
`Sigma.desc` on the actual coproduct defining singular chains. There is no
replacement Finsupp chain model, coefficient rationalization, or universe-zero
specialization.

SOURCE-ONLY DRAFT. No native Lean execution, printer, registration, complete
all-current-declaration axiom audit, or canonical adoption has occurred.
The exact boundary theorem scope is recorded separately in the handoff.
-/

noncomputable section
open CategoryTheory Limits AlgebraicTopology Convexity
open scoped Simplicial BigOperators
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.ProofExecution20261021.Task0304ActualBarycentricGeometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualBarycentricChains

/-- The SAME singular simplicial set used by the original singular functor. -/
abbrev actualSingularSet (X : Type u) [TopologicalSpace X] : SSet.{u} :=
  TopCat.toSSet.obj (TopCat.of X)

/-- The ORIGINAL singular chain functor, with the actual lifted integer coefficient. -/
abbrev actualChains (X : Type u) [TopologicalSpace X] :
    ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  ((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj integerCoefficient.{u}).obj
    (TopCat.of X)

/-- The actual continuous-map-induced chain map in the original chain functor. -/
abbrev actualChainMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : actualChains X ⟶ actualChains Y :=
  ((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj integerCoefficient.{u}).map
    (TopCat.ofHom f)

/-- A literal singular simplex is the universe lift of its actual topological morphism.
Precomposition uses the same `SimplexCategory.toTop` including its universe lift. -/
def precomposeSimplex {X : Type u} [TopologicalSpace X] {m n : ℕ}
    (a : SimplexCategory.toTop.{u}.obj ⦋m⦌ ⟶ SimplexCategory.toTop.{u}.obj ⦋n⦌)
    (σ : (actualSingularSet X) _⦋n⦌) : (actualSingularSet X) _⦋m⦌ :=
  ULift.up (a ≫ σ.down)

@[simp]
theorem precomposeSimplex_id {X : Type u} [TopologicalSpace X] {n : ℕ}
    (σ : (actualSingularSet X) _⦋n⦌) : precomposeSimplex (𝟙 _) σ = σ := by
  apply ULift.ext
  change (𝟙 _ ≫ σ.down) = σ.down
  exact Category.id_comp _

/-- The actual simplicial face is literal precomposition by the realized face. -/
@[simp]
theorem actual_face_precompose {X : Type u} [TopologicalSpace X] {m n : ℕ}
    (a : SimplexCategory.toTop.{u}.obj ⦋m + 1⦌ ⟶ SimplexCategory.toTop.{u}.obj ⦋n⦌)
    (σ : (actualSingularSet X) _⦋n⦌) (i : Fin (m + 2)) :
    (actualSingularSet X).δ i (precomposeSimplex a σ) =
      precomposeSimplex (SimplexCategory.toTop.map (SimplexCategory.δ i) ≫ a) σ := by
  apply ULift.ext
  change SimplexCategory.toTop.map (SimplexCategory.δ i) ≫ (a ≫ σ.down) =
    (SimplexCategory.toTop.map (SimplexCategory.δ i) ≫ a) ≫ σ.down
  exact (Category.assoc _ _ _).symm

/-- The geometric cell acts on a genuine actual singular simplex. -/
def barycentricSimplex {X : Type u} [TopologicalSpace X] {n : ℕ}
    (π : Equiv.Perm (Fin (n + 1))) (σ : (actualSingularSet X) _⦋n⦌) :
    (actualSingularSet X) _⦋n⦌ :=
  precomposeSimplex (barycentricTopMap.{u} π) σ

/-- Exact comparison with unlifted continuous maps, not a new simplex model. -/
theorem barycentricSimplex_toSSetObjEquiv {X : Type u} [TopologicalSpace X] {n : ℕ}
    (π : Equiv.Perm (Fin (n + 1))) (σ : (actualSingularSet X) _⦋n⦌) :
    TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌) (barycentricSimplex π σ) =
      (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌) σ).comp
        (barycentricContinuousMap π) := by
  ext x
  rfl

@[simp]
theorem barycentricSimplex_zero {X : Type u} [TopologicalSpace X]
    (π : Equiv.Perm (Fin 1)) (σ : (actualSingularSet X) _⦋0⦌) :
    barycentricSimplex π σ = σ := by
  simp [barycentricSimplex]

/-- The integral signed subdivision in degree n, by the ACTUAL coproduct universal property. -/
def sd (X : Type u) [TopologicalSpace X] (n : ℕ) :
    (actualChains X).X n ⟶ (actualChains X).X n :=
  Sigma.desc fun σ : (actualSingularSet X) _⦋n⦌ =>
    ∑ π : Equiv.Perm (Fin (n + 1)),
      (π.sign : ℤ) • (actualSingularSet X).ιChainComplex
        (R := integerCoefficient.{u}) (barycentricSimplex π σ)

/-- Full generator normalization on the unchanged integral chain objects. -/
@[reassoc (attr := simp)]
theorem ι_sd (X : Type u) [TopologicalSpace X] {n : ℕ}
    (σ : (actualSingularSet X) _⦋n⦌) :
    (actualSingularSet X).ιChainComplex (R := integerCoefficient.{u}) σ ≫ sd X n =
      ∑ π : Equiv.Perm (Fin (n + 1)),
        (π.sign : ℤ) • (actualSingularSet X).ιChainComplex
          (R := integerCoefficient.{u}) (barycentricSimplex π σ) := by
  classical
  simp [sd, SSet.ιChainComplex]

/-- Degree zero is the identity, including the actual coefficient lift at every u. -/
@[simp]
theorem sd_zero (X : Type u) [TopologicalSpace X] :
    sd X 0 = 𝟙 ((actualChains X).X 0) := by
  classical
  apply SSet.chainComplex_hom_ext
  intro σ
  simp
  exact (Category.comp_id _).symm

/-- Literal postcomposition commutes with the same lifted barycentric cell. -/
theorem barycentricSimplex_map {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (σ : (actualSingularSet X) _⦋n⦌) :
    (TopCat.toSSet.map (TopCat.ofHom f)).app _ (barycentricSimplex π σ) =
      barycentricSimplex π ((TopCat.toSSet.map (TopCat.ofHom f)).app _ σ) := by
  apply ULift.ext
  change (barycentricTopMap.{u} π ≫ σ.down) ≫ TopCat.ofHom f =
    barycentricTopMap.{u} π ≫ (σ.down ≫ TopCat.ofHom f)
  exact Category.assoc _ _ _

@[reassoc (attr := simp)]
theorem ι_actualChainMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {n : ℕ} (σ : (actualSingularSet X) _⦋n⦌) :
    (actualSingularSet X).ιChainComplex (R := integerCoefficient.{u}) σ ≫
      (actualChainMap f).f n =
        (actualSingularSet Y).ιChainComplex (R := integerCoefficient.{u})
          ((TopCat.toSSet.map (TopCat.ofHom f)).app _ σ) := by
  exact SSet.ι_chainComplexMap_f (actualSingularSet X) (actualSingularSet Y)
    (TopCat.toSSet.map (TopCat.ofHom f)) integerCoefficient.{u} σ

/-- Naturality of every degree map under actual same-universe continuous maps. -/
theorem sd_naturality {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) :
    sd X n ≫ (actualChainMap f).f n = (actualChainMap f).f n ≫ sd Y n := by
  classical
  apply SSet.chainComplex_hom_ext
  intro σ
  simp only [ι_sd_assoc, ι_actualChainMap_assoc, Preadditive.sum_comp,
    Preadditive.zsmul_comp, ι_actualChainMap, ι_sd, barycentricSimplex_map]

/-- The exact full all-u data type of subdivision is fixed by this bare-constant equality. -/
theorem sd_exact_type :
    ((@KnotHolonomy.ProofExecution20261021.Task0304ActualBarycentricChains.sd.{u} :
      ∀ (X : Type u) [TopologicalSpace X] (n : ℕ),
        (actualChains X).X n ⟶ (actualChains X).X n) =
      @KnotHolonomy.ProofExecution20261021.Task0304ActualBarycentricChains.sd.{u}) := rfl


namespace PermutationAlgebra


/-- Right multiplication by a swap pairs an invariant function with opposite signs.
This uses the actual integral permutation sign and no division by two. -/
theorem signed_sum_eq_zero_of_right_swap
    {A : Type*} [Fintype A] [DecidableEq A]
    {M : Type*} [AddCommGroup M]
    (a b : A) (hab : a ≠ b)
    (F : Equiv.Perm A → M)
    (hF : ∀ π, F (π * Equiv.swap a b) = F π) :
    (∑ π : Equiv.Perm A, (π.sign : ℤ) • F π) = 0 := by
  classical
  apply Finset.sum_ninvolution (s := Finset.univ)
    (fun π : Equiv.Perm A => π * Equiv.swap a b)
  · intro π
    have hsign : ((π * Equiv.swap a b).sign : ℤ) = -(π.sign : ℤ) := by
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab]
      simp only [mul_neg_one, Units.val_neg]
    change (π.sign : ℤ) • F π +
      ((π * Equiv.swap a b).sign : ℤ) • F (π * Equiv.swap a b) = 0
    rw [hF π, hsign, neg_smul, add_neg_cancel]
  · intro π _ hfix
    have hval := congrArg (fun e : Equiv.Perm A => e a) hfix
    have heq : π b = π a := by
      simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] using hval
    exact hab (π.injective heq).symm
  · intro π
    exact Finset.mem_univ _
  · intro π
    ext x
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_self]

/-- The adjacent flag swap used for an internal face of dimension `n + 1`. -/
theorem signed_sum_eq_zero_of_adjacent_swap
    {M : Type*} [AddCommGroup M]
    (n : ℕ) (k : Fin (n + 1))
    (F : Equiv.Perm (Fin (n + 2)) → M)
    (hF : ∀ π, F (π * Equiv.swap k.castSucc k.succ) = F π) :
    (∑ π : Equiv.Perm (Fin (n + 2)), (π.sign : ℤ) • F π) = 0 := by
  apply signed_sum_eq_zero_of_right_swap k.castSucc k.succ _ F hF
  intro h
  exact (Nat.ne_of_lt (Nat.lt_succ_self k.val)) (congrArg Fin.val h)

private def rightRotateEquiv (n : ℕ) :
    Equiv.Perm (Fin (n + 2)) ≃ Equiv.Perm (Fin (n + 2)) where
  toFun π := π * finRotate (n + 2)
  invFun π := π * (finRotate (n + 2))⁻¹
  left_inv π := by simp only [mul_assoc, mul_inv_cancel, mul_one]
  right_inv π := by simp only [mul_assoc, inv_mul_cancel, mul_one]

/-- The unique permutation with final value `i` and ordered deletion permutation `τ`.
Its first `n + 1` values are `i.succAbove (τ j)`. -/
def lastExtension {n : ℕ} (i : Fin (n + 2)) (τ : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm (Fin (n + 2)) :=
  Equiv.Perm.decomposeFin'Symm i τ * finRotate (n + 2)

/-- Reindex permutations by their final image and the remaining order-preserving permutation. -/
def lastDecomposition (n : ℕ) :
    Equiv.Perm (Fin (n + 2)) ≃ Fin (n + 2) × Equiv.Perm (Fin (n + 1)) :=
  (rightRotateEquiv n).symm.trans Equiv.Perm.decomposeFin'

@[simp]
theorem lastDecomposition_symm (n : ℕ)
    (i : Fin (n + 2)) (τ : Equiv.Perm (Fin (n + 1))) :
    (lastDecomposition n).symm (i, τ) = lastExtension i τ := rfl

@[simp]
theorem lastExtension_last {n : ℕ}
    (i : Fin (n + 2)) (τ : Equiv.Perm (Fin (n + 1))) :
    lastExtension i τ (Fin.last (n + 1)) = i := by
  simp only [lastExtension, Equiv.Perm.mul_apply, finRotate_last,
    Equiv.Perm.decomposeFin'Symm_zero]

@[simp]
theorem lastExtension_castSucc {n : ℕ}
    (i : Fin (n + 2)) (τ : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    lastExtension i τ j.castSucc = i.succAbove (τ j) := by
  have hr : finRotate (n + 2) j.castSucc = j.succ := by
    simpa using (finRotate_of_lt (n := n + 1) (k := j.val) j.isLt)
  simp only [lastExtension, Equiv.Perm.mul_apply, hr,
    Equiv.Perm.decomposeFin'Symm_succ]

/-- Unit-valued parity identity before coercion to the actual integer coefficient. -/
theorem sign_lastExtension_units {n : ℕ}
    (i : Fin (n + 2)) (τ : Equiv.Perm (Fin (n + 1))) :
    (lastExtension i τ).sign * (-1 : ℤˣ) ^ (n + 1) =
      (-1 : ℤˣ) ^ i.val * τ.sign := by
  have hlen : n + 2 - 1 = n + 1 := by
    exact Nat.add_sub_assoc (show 1 ≤ 2 by decide) n
  simp only [lastExtension, Equiv.Perm.sign_mul,
    Equiv.Perm.sign_decomposeFin'Symm, sign_finRotate, hlen]
  simp only [mul_assoc, Int.units_mul_self, mul_one]

/-- The exterior-face sign: the final face contributes `(-1)^(n + 1)`. -/
theorem sign_lastExtension {n : ℕ}
    (i : Fin (n + 2)) (τ : Equiv.Perm (Fin (n + 1))) :
    ((lastExtension i τ).sign : ℤ) * (-1 : ℤ) ^ (n + 1) =
      (-1 : ℤ) ^ i.val * (τ.sign : ℤ) := by
  have h := congrArg (fun z : ℤˣ => (z : ℤ)) (sign_lastExtension_units i τ)
  simpa only [Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_neg_one] using h


end PermutationAlgebra

/-- An adjacent swap does not change any prefix ending away from its lower
index. The exceptional prefix is precisely the deleted internal vertex. -/
private theorem adjacent_swap_le_iff {n : ℕ} (k : Fin (n + 1))
    (l t : Fin (n + 2)) (hl : l ≠ k.castSucc) :
    Equiv.swap k.castSucc k.succ t ≤ l ↔ t ≤ l := by
  have hval : l.val ≠ k.val := by
    intro h
    apply hl
    apply Fin.ext
    exact h
  by_cases ht : t = k.castSucc
  · subst t
    rw [Equiv.swap_apply_left]
    change k.val + 1 ≤ l.val ↔ k.val ≤ l.val
    omega
  by_cases ht' : t = k.succ
  · subst t
    rw [Equiv.swap_apply_right]
    change k.val ≤ l.val ↔ k.val + 1 ≤ l.val
    omega
  rw [Equiv.swap_apply_of_ne_of_ne ht ht']

/-- The actual finite prefix sets agree after the cancelling adjacent swap. -/
theorem prefixSet_adjacent_swap {n : ℕ}
    (π : Equiv.Perm (Fin (n + 2))) (k : Fin (n + 1))
    (l : Fin (n + 2)) (hl : l ≠ k.castSucc) :
    prefixSet (π * Equiv.swap k.castSucc k.succ) l = prefixSet π l := by
  classical
  unfold prefixSet
  ext j
  constructor
  · intro hj
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hj
    refine Finset.mem_image.mpr ⟨Equiv.swap k.castSucc k.succ t, ?_, ?_⟩
    · exact Finset.mem_Iic.mpr
        ((adjacent_swap_le_iff k l t hl).2 (Finset.mem_Iic.mp ht))
    · rfl
  · intro hj
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hj
    refine Finset.mem_image.mpr ⟨Equiv.swap k.castSucc k.succ t, ?_, ?_⟩
    · exact Finset.mem_Iic.mpr
        ((adjacent_swap_le_iff k l t hl).2 (Finset.mem_Iic.mp ht))
    · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_self]

/-- Prefix barycentres are literal equal simplex elements on the paired faces. -/
theorem prefixBarycenter_adjacent_swap {n : ℕ}
    (π : Equiv.Perm (Fin (n + 2))) (k : Fin (n + 1))
    (l : Fin (n + 2)) (hl : l ≠ k.castSucc) :
    prefixBarycenter (π * Equiv.swap k.castSucc k.succ) l = prefixBarycenter π l := by
  unfold prefixBarycenter
  congr 1
  exact prefixSet_adjacent_swap π k l hl

/-- Internal barycentric faces agree as actual affine maps. Their chain
coefficients have opposite signs in the separate chain argument. -/
theorem barycentricAffine_internal_face {n : ℕ}
    (π : Equiv.Perm (Fin (n + 2))) (k : Fin (n + 1)) :
    (barycentricAffine π).comp
        (StdSimplex.affineMap (Fin.succAbove k.castSucc)) =
      (barycentricAffine (π * Equiv.swap k.castSucc k.succ)).comp
        (StdSimplex.affineMap (Fin.succAbove k.castSucc)) := by
  apply StdSimplex.affineMap_ext
  intro j
  change barycentricAffine π
      (StdSimplex.map (Fin.succAbove k.castSucc) (StdSimplex.single j)) =
    barycentricAffine (π * Equiv.swap k.castSucc k.succ)
      (StdSimplex.map (Fin.succAbove k.castSucc) (StdSimplex.single j))
  simp only [StdSimplex.map_single, barycentricAffine_single]
  exact (prefixBarycenter_adjacent_swap π k _ (Fin.succAbove_ne _ _)).symm

/-- Natural transport of the actual uniformly weighted simplex element along
an injective vertex map. This is proved from finitely supported weights. -/
private theorem actual_map_subBarycenter {I J : Type*} [DecidableEq I] [DecidableEq J]
    (f : I → J) (hf : Function.Injective f) (s : Finset I) (hs : s.Nonempty) :
    StdSimplex.map f (StdSimplex.subBarycenter (K := ℝ) s hs) =
      StdSimplex.subBarycenter (K := ℝ) (s.image f) (hs.image f) := by
  apply StdSimplex.ext
  rw [StdSimplex.weights_map, StdSimplex.weights_subBarycenter,
    StdSimplex.weights_subBarycenter, Finsupp.mapDomain_finsetSum,
    Finset.card_image_of_injective _ hf]
  simp only [Finsupp.mapDomain_single]
  exact (Finset.sum_image (f := fun j : J => Finsupp.single j ((s.card : ℝ)⁻¹))
    (fun a _ b _ h => hf h)).symm

/-- Vertex extension putting the omitted original vertex last. -/
def faceExtension {n : ℕ} (i : Fin (n + 2)) (τ : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm (Fin (n + 2)) :=
  Equiv.Perm.decomposeFin'Symm i τ * finRotate (n + 2)

@[simp]
theorem faceExtension_castSucc {n : ℕ} (i : Fin (n + 2))
    (τ : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    faceExtension i τ j.castSucc = i.succAbove (τ j) := by
  have hrotate : finRotate (n + 2) j.castSucc = j.succ :=
    finRotate_of_lt j.isLt
  simp only [faceExtension, Equiv.Perm.mul_apply, hrotate,
    Equiv.Perm.decomposeFin'Symm_succ]

@[simp]
theorem faceExtension_last {n : ℕ} (i : Fin (n + 2))
    (τ : Equiv.Perm (Fin (n + 1))) :
    faceExtension i τ (Fin.last (n + 1)) = i := by
  simp only [faceExtension, Equiv.Perm.mul_apply, finRotate_last,
    Equiv.Perm.decomposeFin'Symm_zero]

/-- The outer prefix is the literal image of the lower-dimensional prefix. -/
theorem prefixSet_faceExtension {n : ℕ} (i : Fin (n + 2))
    (τ : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    prefixSet (faceExtension i τ) j.castSucc = (prefixSet τ j).image i.succAbove := by
  classical
  unfold prefixSet
  rw [← Fin.finsetImage_castSucc_Iic j]
  simp only [Finset.image_image]
  apply Finset.image_congr
  intro a _
  exact faceExtension_castSucc i τ a

/-- Uniform weights transport exactly; no orientation or chain premise is used. -/
theorem prefixBarycenter_faceExtension {n : ℕ} (i : Fin (n + 2))
    (τ : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    prefixBarycenter (faceExtension i τ) j.castSucc =
      StdSimplex.map i.succAbove (prefixBarycenter τ j) := by
  unfold prefixBarycenter
  rw [actual_map_subBarycenter i.succAbove (Fin.succAbove_right_injective (p := i))]
  congr 1
  exact prefixSet_faceExtension i τ j

/-- The last barycentric face is exactly the original omitted-vertex face
composed with lower-dimensional barycentric subdivision. -/
theorem barycentricAffine_outer_face {n : ℕ} (i : Fin (n + 2))
    (τ : Equiv.Perm (Fin (n + 1))) :
    (barycentricAffine (faceExtension i τ)).comp
        (StdSimplex.affineMap (Fin.castSucc : Fin (n + 1) → Fin (n + 2))) =
      (StdSimplex.affineMap i.succAbove).comp (barycentricAffine τ) := by
  apply StdSimplex.affineMap_ext
  intro j
  change barycentricAffine (faceExtension i τ)
      (StdSimplex.map Fin.castSucc (StdSimplex.single j)) =
    StdSimplex.map i.succAbove (barycentricAffine τ (StdSimplex.single j))
  simp only [StdSimplex.map_single, barycentricAffine_single]
  exact prefixBarycenter_faceExtension i τ j

/-- The helper's geometric extension and signed outer-face extension are literally identical. -/
theorem faceExtension_eq_lastExtension {n : ℕ} (i : Fin (n + 2))
    (τ : Equiv.Perm (Fin (n + 1))) :
    faceExtension i τ = PermutationAlgebra.lastExtension i τ := rfl

/-- Literal internal face compatibility on the actual lifted topological domain. -/
theorem barycentricTopMap_internal_face {n : ℕ}
    (π : Equiv.Perm (Fin (n + 2))) (k : Fin (n + 1)) :
    SimplexCategory.toTop.{u}.map (SimplexCategory.δ k.castSucc) ≫
        barycentricTopMap.{u} π =
      SimplexCategory.toTop.{u}.map (SimplexCategory.δ k.castSucc) ≫
        barycentricTopMap.{u} (π * Equiv.swap k.castSucc k.succ) := by
  apply TopCat.ext
  intro x
  apply ULift.ext
  change barycentricAffine π
      (StdSimplex.map (Fin.succAbove k.castSucc) x.down) =
    barycentricAffine (π * Equiv.swap k.castSucc k.succ)
      (StdSimplex.map (Fin.succAbove k.castSucc) x.down)
  exact DFunLike.congr_fun (barycentricAffine_internal_face π k) x.down

/-- Literal outer face compatibility on the actual lifted topological domain. -/
theorem barycentricTopMap_outer_face {n : ℕ} (i : Fin (n + 2))
    (τ : Equiv.Perm (Fin (n + 1))) :
    SimplexCategory.toTop.{u}.map (SimplexCategory.δ (Fin.last (n + 1))) ≫
        barycentricTopMap.{u} (PermutationAlgebra.lastExtension i τ) =
      barycentricTopMap.{u} τ ≫ SimplexCategory.toTop.{u}.map (SimplexCategory.δ i) := by
  apply TopCat.ext
  intro x
  apply ULift.ext
  change barycentricAffine (faceExtension i τ)
      (StdSimplex.map (Fin.succAbove (Fin.last (n + 1))) x.down) =
    StdSimplex.map i.succAbove (barycentricAffine τ x.down)
  rw [Fin.succAbove_last]
  exact DFunLike.congr_fun (barycentricAffine_outer_face i τ) x.down

/-- Internal faces are the SAME actual singular simplex in the two cancelling terms. -/
theorem barycentricSimplex_internal_face {X : Type u} [TopologicalSpace X] {n : ℕ}
    (π : Equiv.Perm (Fin (n + 2))) (k : Fin (n + 1))
    (σ : (actualSingularSet X) _⦋n + 1⦌) :
    (actualSingularSet X).δ k.castSucc (barycentricSimplex π σ) =
      (actualSingularSet X).δ k.castSucc
        (barycentricSimplex (π * Equiv.swap k.castSucc k.succ) σ) := by
  change (actualSingularSet X).δ k.castSucc
      (precomposeSimplex (barycentricTopMap.{u} π) σ) =
    (actualSingularSet X).δ k.castSucc
      (precomposeSimplex (barycentricTopMap.{u} (π * Equiv.swap k.castSucc k.succ)) σ)
  rw [actual_face_precompose, actual_face_precompose, barycentricTopMap_internal_face]

/-- The exterior face is exactly the actual original face followed by the lower-dimensional cell. -/
theorem barycentricSimplex_outer_face {X : Type u} [TopologicalSpace X] {n : ℕ}
    (i : Fin (n + 2)) (τ : Equiv.Perm (Fin (n + 1)))
    (σ : (actualSingularSet X) _⦋n + 1⦌) :
    (actualSingularSet X).δ (Fin.last (n + 1))
        (barycentricSimplex (PermutationAlgebra.lastExtension i τ) σ) =
      barycentricSimplex τ ((actualSingularSet X).δ i σ) := by
  apply ULift.ext
  change SimplexCategory.toTop.{u}.map (SimplexCategory.δ (Fin.last (n + 1))) ≫
      (barycentricTopMap.{u} (PermutationAlgebra.lastExtension i τ) ≫ σ.down) =
    barycentricTopMap.{u} τ ≫ (SimplexCategory.toTop.{u}.map (SimplexCategory.δ i) ≫ σ.down)
  rw [← Category.assoc, barycentricTopMap_outer_face, Category.assoc]

/-- Actual integral boundary commutation in every positive degree. The proof is
an exact signed cancellation of actual simplex summands, including both the
internal adjacent-swap faces and the exterior omitted-vertex faces. -/
theorem sd_comm (X : Type u) [TopologicalSpace X] (n : ℕ) :
    sd X (n + 1) ≫ (actualChains X).d (n + 1) n =
      (actualChains X).d (n + 1) n ≫ sd X n := by
  classical
  apply SSet.chainComplex_hom_ext
  intro σ
  let F : Equiv.Perm (Fin (n + 2)) → Fin (n + 2) →
      (integerCoefficient.{u} ⟶ (actualChains X).X n) :=
    fun π i => (actualSingularSet X).ιChainComplex (R := integerCoefficient.{u})
      ((actualSingularSet X).δ i (barycentricSimplex π σ))
  have hd (x : (actualSingularSet X) _⦋n + 1⦌) :
      (actualSingularSet X).ιChainComplex (R := integerCoefficient.{u}) x ≫
        (actualChains X).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        (actualSingularSet X).ιChainComplex (R := integerCoefficient.{u})
          ((actualSingularSet X).δ i x) := by
    exact SSet.ιChainComplex_d (actualSingularSet X) integerCoefficient.{u} x
  have hcancel (k : Fin (n + 1)) :
      (∑ π : Equiv.Perm (Fin (n + 2)),
        (π.sign : ℤ) • ((-1 : ℤ) ^ k.val • F π k.castSucc)) = 0 := by
    apply PermutationAlgebra.signed_sum_eq_zero_of_adjacent_swap n k
    intro π
    change (-1 : ℤ) ^ k.val •
        (actualSingularSet X).ιChainComplex (R := integerCoefficient.{u})
          ((actualSingularSet X).δ k.castSucc
            (barycentricSimplex (π * Equiv.swap k.castSucc k.succ) σ)) =
      (-1 : ℤ) ^ k.val •
        (actualSingularSet X).ιChainComplex (R := integerCoefficient.{u})
          ((actualSingularSet X).δ k.castSucc (barycentricSimplex π σ))
    rw [← barycentricSimplex_internal_face π k σ]
  have hfaceSum (π : Equiv.Perm (Fin (n + 2))) :
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • F π i) =
        (∑ k : Fin (n + 1), (-1 : ℤ) ^ k.val • F π k.castSucc) +
          (-1 : ℤ) ^ (n + 1) • F π (Fin.last (n + 1)) := by
    simpa only [Fin.val_castSucc, Fin.val_last] using
      (Fin.sum_univ_castSucc (fun i : Fin (n + 2) => (-1 : ℤ) ^ i.val • F π i))
  have hsplit :
      (∑ π : Equiv.Perm (Fin (n + 2)),
        (π.sign : ℤ) • ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • F π i) =
      ∑ π : Equiv.Perm (Fin (n + 2)),
        (π.sign : ℤ) • ((-1 : ℤ) ^ (n + 1) • F π (Fin.last (n + 1))) := by
    calc
      _ = (∑ k : Fin (n + 1), ∑ π : Equiv.Perm (Fin (n + 2)),
          (π.sign : ℤ) • ((-1 : ℤ) ^ k.val • F π k.castSucc)) +
        ∑ π : Equiv.Perm (Fin (n + 2)),
          (π.sign : ℤ) • ((-1 : ℤ) ^ (n + 1) • F π (Fin.last (n + 1))) := by
        simp only [hfaceSum, smul_add, Finset.smul_sum, Finset.sum_add_distrib]
        rw [Finset.sum_comm]
      _ = _ := by simp only [hcancel, Finset.sum_const_zero, zero_add]
  have houter :
      (∑ π : Equiv.Perm (Fin (n + 2)),
        (π.sign : ℤ) • ((-1 : ℤ) ^ (n + 1) • F π (Fin.last (n + 1)))) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        ∑ τ : Equiv.Perm (Fin (n + 1)),
          (τ.sign : ℤ) • (actualSingularSet X).ιChainComplex (R := integerCoefficient.{u})
            (barycentricSimplex τ ((actualSingularSet X).δ i σ)) := by
    rw [← Equiv.sum_comp (PermutationAlgebra.lastDecomposition n).symm]
    simp only [Fintype.sum_prod_type, PermutationAlgebra.lastDecomposition_symm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro τ hτ
    dsimp only [F]
    simp only [smul_smul, PermutationAlgebra.sign_lastExtension,
      barycentricSimplex_outer_face]
  calc
    (actualSingularSet X).ιChainComplex (R := integerCoefficient.{u}) σ ≫
        (sd X (n + 1) ≫ (actualChains X).d (n + 1) n) =
      ∑ π : Equiv.Perm (Fin (n + 2)),
        (π.sign : ℤ) • ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • F π i := by
      rw [ι_sd_assoc]
      simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, hd]
      rfl
    _ = _ := hsplit
    _ = _ := houter
    _ = (actualSingularSet X).ιChainComplex (R := integerCoefficient.{u}) σ ≫
        ((actualChains X).d (n + 1) n ≫ sd X n) := by
      rw [← Category.assoc, hd]
      simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, ι_sd]

/-- Requested literal degree-one boundary identity. -/
theorem sd_one_boundary (X : Type u) [TopologicalSpace X] :
    sd X 1 ≫ (actualChains X).d 1 0 = (actualChains X).d 1 0 ≫ sd X 0 :=
  sd_comm X 0

/-- Requested literal degree-two boundary identity. -/
theorem sd_two_boundary (X : Type u) [TopologicalSpace X] :
    sd X 2 ≫ (actualChains X).d 2 1 = (actualChains X).d 2 1 ≫ sd X 1 :=
  sd_comm X 1

/-- Requested literal degree-three boundary identity. -/
theorem sd_three_boundary (X : Type u) [TopologicalSpace X] :
    sd X 3 ≫ (actualChains X).d 3 2 = (actualChains X).d 3 2 ≫ sd X 2 :=
  sd_comm X 2

/-- Exact full boundary contract; the equality has the bare theorem on both sides. -/
theorem sd_comm_exact_type :
    ((@KnotHolonomy.ProofExecution20261021.Task0304ActualBarycentricChains.sd_comm.{u} :
      ∀ (X : Type u) [TopologicalSpace X] (n : ℕ),
        sd X (n + 1) ≫ (actualChains X).d (n + 1) n =
          (actualChains X).d (n + 1) n ≫ sd X n) =
      @KnotHolonomy.ProofExecution20261021.Task0304ActualBarycentricChains.sd_comm.{u}) := rfl

/-- ASCII spelling of the original full theorem, by its bare constant. -/
theorem iota_sd : ∀ (X : Type u) [TopologicalSpace X] {n : ℕ} (σ : (actualSingularSet X) _⦋n⦌), (actualSingularSet X).ιChainComplex (R := integerCoefficient.{u}) σ ≫ sd X n = ∑ π : Equiv.Perm (Fin (n + 1)), (π.sign : ℤ) • (actualSingularSet X).ιChainComplex (R := integerCoefficient.{u}) (barycentricSimplex π σ) := @ι_sd.{u}

/-- ASCII spelling of the original full theorem, by its bare constant. -/
theorem iota_actualChainMap : ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {n : ℕ} (σ : (actualSingularSet X) _⦋n⦌), (actualSingularSet X).ιChainComplex (R := integerCoefficient.{u}) σ ≫ (actualChainMap f).f n = (actualSingularSet Y).ιChainComplex (R := integerCoefficient.{u}) ((TopCat.toSSet.map (TopCat.ofHom f)).app _ σ) := @ι_actualChainMap.{u}

end KnotHolonomy.ProofExecution20261021.Task0304ActualBarycentricChains
