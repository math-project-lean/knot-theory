import KnotHolonomy.ProofExecution20261021.Task0304ActualBarycentricChains
import KnotHolonomy.ProofExecution20261021.Task0304ActualSmallUnionExcision
import KnotHolonomy.ProofExecution20261021.Task0304ActualSubdivisionCoverSmallness
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.CategoryTheory.Endomorphism

/-!
Finite support and eventual SMALL membership for the ORIGINAL integral singular
chain objects. The finite expression is proved from the actual categorical
coproduct universal property. A Finsupp object is used only to construct a
right inverse to its finite-sum map; no chain-model isomorphism is assumed.

Every actual subdivision power is expanded into signed genuine barycentric
words. The exact lifted geometric smallness theorem then gives eventual
membership in the image of the actual SMALL-subcomplex chain inclusion.
This is an absolute chain-image theorem. It does not assert any relative
homology comparison, open excision on full relative H2, Thom theorem, global
meridian functional, or W construction.

Mutable development source. Native validation, full-type bindings, and the
all-current-declaration axiom audit are tracked by the registered batch receipts.
Kernel publication, independent final review, and canonical adoption are distinct.
-/

noncomputable section
open CategoryTheory Limits AlgebraicTopology Opposite
open scoped Simplicial BigOperators
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.ProofExecution20261021.Task0304ActualBarycentricGeometry
open KnotHolonomy.ProofExecution20261021.Task0304ActualBarycentricChains
open KnotHolonomy.ProofExecution20261021.Task0304ActualSmallUnionExcision
open KnotHolonomy.ProofExecution20261021.Task0304ActualSubdivisionCoverSmallness
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

/-- The standard endomorphism monoid, exposed locally at the literal Hom type
for elaboration of powers; multiplication is reverse categorical composition. -/
private local instance actualChainEndMonoid
    (X : Type u) [TopologicalSpace X] (n : ℕ) :
    Monoid ((actualChains X).X n ⟶ (actualChains X).X n) :=
  CategoryTheory.End.monoid

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualSmallChainFiniteSupport

/-- Every element of the ACTUAL singular-chain coproduct has a genuine finite
expression with values in the original lifted integral coefficient object.
The coproduct-to-Finsupp map below is constructed, rather than postulated. -/
theorem actualChain_finite_expression
    (X : Type u) [TopologicalSpace X] (n : ℕ) (c : (actualChains X).X n) :
    ∃ (s : Finset ((actualSingularSet X) _⦋n⦌))
      (a : (actualSingularSet X) _⦋n⦌ → integerCoefficient.{u}),
      c = ∑ σ ∈ s,
        (actualSingularSet X).ιChainComplex (R := integerCoefficient.{u}) σ (a σ) := by
  classical
  let I := (actualSingularSet X) _⦋n⦌
  let M : ModuleCat.{u} ℤ := ModuleCat.of ℤ (I →₀ integerCoefficient.{u})
  let toActual : M ⟶ (actualChains X).X n :=
    ModuleCat.ofHom (Finsupp.lsum ℕ (fun σ : I =>
      ((actualSingularSet X).ιChainComplex (R := integerCoefficient.{u}) σ).hom))
  let fromActual : (actualChains X).X n ⟶ M :=
    Sigma.desc (fun σ : I => ModuleCat.ofHom (Finsupp.lsingle (R := ℤ) σ))
  have hRetract : fromActual ≫ toActual = 𝟙 ((actualChains X).X n) := by
    apply SSet.chainComplex_hom_ext
    intro σ
    rw [← Category.assoc]
    change (Sigma.ι (fun _ : I => integerCoefficient.{u}) σ ≫
      Sigma.desc (fun τ : I => ModuleCat.ofHom (Finsupp.lsingle (R := ℤ) τ))) ≫
        toActual = (actualSingularSet X).ιChainComplex σ ≫ 𝟙 _
    rw [Sigma.ι_comp_desc, Category.comp_id]
    ext a
    exact Finsupp.lsum_single ℕ
      (fun τ : I => ((actualSingularSet X).ιChainComplex
        (R := integerCoefficient.{u}) τ).hom) σ a
  let b : I →₀ integerCoefficient.{u} := fromActual c
  refine ⟨b.support, b, ?_⟩
  calc
    c = toActual (fromActual c) := by
      have h := congrArg
        (fun f : (actualChains X).X n ⟶ (actualChains X).X n => f c) hRetract
      exact h.symm
    _ = ∑ σ ∈ b.support,
        (actualSingularSet X).ιChainComplex (R := integerCoefficient.{u}) σ (b σ) := by
      rfl

/-- A literal power of the actual degree endomorphism, at the unchanged
coefficient object. This definition introduces no replacement chain object. -/
def sdPower (X : Type u) [TopologicalSpace X] (n r : ℕ) :
    (actualChains X).X n ⟶ (actualChains X).X n :=
  (sd X n : End ((actualChains X).X n)) ^ r

@[simp]
theorem sdPower_zero (X : Type u) [TopologicalSpace X] (n : ℕ) :
    sdPower X n 0 = 𝟙 _ := rfl

theorem sdPower_succ (X : Type u) [TopologicalSpace X] (n r : ℕ) :
    sdPower X n (r + 1) = sdPower X n r ≫ sd X n := by
  exact pow_succ' (sd X n : End ((actualChains X).X n)) r

/-- A finite type of genuine r-fold barycentric choices. Its recursion records
the same order as iteratedAffine: each new cell is precomposed last. -/
def SubdivisionWord (n : ℕ) : ℕ → Type :=
  Nat.rec PUnit (fun _ previous => previous × Equiv.Perm (Fin (n + 1)))

instance subdivisionWordFintype (n r : ℕ) : Fintype (SubdivisionWord n r) := by
  induction r with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ r ih =>
    letI := ih
    exact inferInstanceAs (Fintype (SubdivisionWord n r × Equiv.Perm (Fin (n + 1))))

/-- Extend a finite word by the identity after its final choice. -/
def wordFlags {n : ℕ} : {r : ℕ} → SubdivisionWord n r → ℕ → Equiv.Perm (Fin (n + 1)) :=
  fun {r} => Nat.rec
    (motive := fun r => SubdivisionWord n r → ℕ → Equiv.Perm (Fin (n + 1)))
    (fun _ _ => 1)
    (fun r previous w k => if k = r then w.2 else previous w.1 k) r

/-- The exact integral product of permutation signs, with no division. -/
def wordSign {n : ℕ} : {r : ℕ} → SubdivisionWord n r → ℤ :=
  fun {r} => Nat.rec (motive := fun r => SubdivisionWord n r → ℤ)
    (fun _ => 1)
    (fun _ previous w => previous w.1 * (w.2.sign : ℤ)) r

/-- Restrict a genuine actual singular simplex by a genuine finite word. -/
def wordSimplex {X : Type u} [TopologicalSpace X] {n : ℕ} :
    {r : ℕ} → SubdivisionWord n r →
      (actualSingularSet X) _⦋n⦌ → (actualSingularSet X) _⦋n⦌ :=
  fun {r} => Nat.rec
    (motive := fun r => SubdivisionWord n r →
      (actualSingularSet X) _⦋n⦌ → (actualSingularSet X) _⦋n⦌)
    (fun _ σ => σ)
    (fun _ previous w σ => barycentricSimplex w.2 (previous w.1 σ)) r

private theorem precomposeSimplex_comp
    {X : Type u} [TopologicalSpace X] {l m n : ℕ}
    (a : SimplexCategory.toTop.{u}.obj ⦋l⦌ ⟶ SimplexCategory.toTop.{u}.obj ⦋m⦌)
    (b : SimplexCategory.toTop.{u}.obj ⦋m⦌ ⟶ SimplexCategory.toTop.{u}.obj ⦋n⦌)
    (σ : (actualSingularSet X) _⦋n⦌) :
    precomposeSimplex a (precomposeSimplex b σ) = precomposeSimplex (a ≫ b) σ := by
  apply ULift.ext
  exact (Category.assoc a b σ.down).symm

@[simp]
private theorem iteratedTopMap_zero {n : ℕ}
    (flags : ℕ → Equiv.Perm (Fin (n + 1))) :
    iteratedTopMap.{u} flags 0 = 𝟙 _ := by
  apply TopCat.ext
  intro x
  rfl

private theorem iteratedTopMap_succ {n : ℕ}
    (flags : ℕ → Equiv.Perm (Fin (n + 1))) (r : ℕ) :
    iteratedTopMap.{u} flags (r + 1) =
      barycentricTopMap.{u} (flags r) ≫ iteratedTopMap.{u} flags r := by
  apply TopCat.ext
  intro x
  rfl

private theorem iteratedTopMap_congr_prefix {n : ℕ}
    (flags flags' : ℕ → Equiv.Perm (Fin (n + 1))) (r : ℕ)
    (h : ∀ k < r, flags k = flags' k) :
    iteratedTopMap.{u} flags r = iteratedTopMap.{u} flags' r := by
  revert h
  induction r with
  | zero =>
    intro h
    simp only [iteratedTopMap_zero]
  | succ r ih =>
    intro h
    rw [iteratedTopMap_succ, iteratedTopMap_succ,
      ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h r (Nat.lt_succ_self r)]

/-- Exact actual-lifted comparison of each algebraic word and the iterated
geometric cell used by the open-cover theorem. -/
theorem wordSimplex_eq_precompose
    {X : Type u} [TopologicalSpace X] {n r : ℕ}
    (w : SubdivisionWord n r) (σ : (actualSingularSet X) _⦋n⦌) :
    wordSimplex w σ = precomposeSimplex (iteratedTopMap.{u} (wordFlags w) r) σ := by
  induction r with
  | zero =>
    simp only [wordSimplex, iteratedTopMap_zero, precomposeSimplex_id]
    rfl
  | succ r ih =>
    change barycentricSimplex w.2 (wordSimplex w.1 σ) = _
    have hprefix :
        iteratedTopMap.{u} (wordFlags w) r = iteratedTopMap.{u} (wordFlags w.1) r := by
      apply iteratedTopMap_congr_prefix
      intro k hk
      simp only [wordFlags, ite_eq_right (Nat.ne_of_lt hk)]
    rw [ih w.1, iteratedTopMap_succ, hprefix]
    simp only [wordFlags]
    exact precomposeSimplex_comp (barycentricTopMap.{u} w.2)
      (iteratedTopMap.{u} (wordFlags w.1) r) σ

/-- Exact signed finite-word expansion of the ACTUAL iterated subdivision,
as an equality of maps from the unchanged integer coefficient object. -/
theorem ι_sdPower (X : Type u) [TopologicalSpace X] {n : ℕ}
    (σ : (actualSingularSet X) _⦋n⦌) (r : ℕ) :
    (actualSingularSet X).ιChainComplex (R := integerCoefficient.{u}) σ ≫ sdPower X n r =
      ∑ w : SubdivisionWord n r, wordSign w •
        (actualSingularSet X).ιChainComplex (R := integerCoefficient.{u}) (wordSimplex w σ) := by
  classical
  induction r with
  | zero =>
    simp [sdPower, actualChains, SubdivisionWord, wordSign, wordSimplex]
    exact Category.comp_id _
  | succ r ih =>
    rw [sdPower_succ, ← Category.assoc, ih]
    change (∑ w : SubdivisionWord n r, wordSign w •
        (actualSingularSet X).ιChainComplex (R := integerCoefficient.{u}) (wordSimplex w σ)) ≫
          sd X n =
      ∑ w : SubdivisionWord n r × Equiv.Perm (Fin (n + 1)),
        (wordSign w.1 * (w.2.sign : ℤ)) •
          (actualSingularSet X).ιChainComplex (R := integerCoefficient.{u})
            (barycentricSimplex w.2 (wordSimplex w.1 σ))
    simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, ι_sd,
      Fintype.sum_prod_type, Finset.smul_sum, smul_smul]

/-- The same exact signed expansion, evaluated at an ACTUAL lifted integer
coefficient. No basis vector normalization or coefficient rationalization. -/
theorem sdPower_generator (X : Type u) [TopologicalSpace X] {n : ℕ}
    (σ : (actualSingularSet X) _⦋n⦌) (a : integerCoefficient.{u}) (r : ℕ) :
    sdPower X n r ((actualSingularSet X).ιChainComplex (R := integerCoefficient.{u}) σ a) =
      ∑ w : SubdivisionWord n r, wordSign w •
        ((actualSingularSet X).ιChainComplex (R := integerCoefficient.{u}) (wordSimplex w σ) a) := by
  let e : (integerCoefficient.{u} ⟶ (actualChains X).X n) →+
      (actualChains X).X n :=
    { toFun := fun f => f a
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h := congrArg e (ι_sdPower X σ r)
  rw [map_sum] at h
  simp only [map_zsmul] at h
  exact h

/-- The literal SMALL-subcomplex inclusion on actual chain objects. -/
def actualSmallChainInclusion
    (X : Type u) [TopologicalSpace X] (U A : Set X) (n : ℕ) :
    ((actualSmallSingularUnion X U A).toSSet.chainComplex integerCoefficient.{u}).X n ⟶
      (actualChains X).X n :=
  (SSet.chainComplexMap (actualSmallSingularUnion X U A).ι integerCoefficient.{u}).f n

/-- The actual linear image of that actual inclusion, not a new chain model. -/
def actualSmallChainImage
    (X : Type u) [TopologicalSpace X] (U A : Set X) (n : ℕ) :
    Submodule ℤ ((actualChains X).X n) :=
  LinearMap.range (actualSmallChainInclusion X U A n).hom

private theorem actualSingularImage_mem_of_values
    (X : Type u) [TopologicalSpace X] (U : Set X) {n : ℕ}
    (σ : (actualSingularSet X) _⦋n⦌)
    (h : ∀ t : SimplexCategory.toTop.{u}.obj ⦋n⦌, σ.down.hom t ∈ U) :
    σ ∈ (actualSingularImage X U).obj (op ⦋n⦌) := by
  change ∃ τ : (TopCat.toSSet.obj (TopCat.of ↥U)).obj (op ⦋n⦌),
    (TopCat.toSSet.map (KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSubsetInclusion X U)).app (op ⦋n⦌) τ = σ
  let f : SimplexCategory.toTop.{u}.obj ⦋n⦌ ⟶ TopCat.of ↥U :=
    TopCat.ofHom ⟨fun t => ⟨σ.down.hom t, h t⟩, σ.down.hom.continuous.subtype_mk h⟩
  refine ⟨ULift.up f, ?_⟩
  change ULift.up (f ≫ KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSubsetInclusion X U) = σ
  apply ULift.ext
  exact TopCat.ext (fun _ => rfl)

/-- Actual whole-value smallness gives membership in the actual degreewise
union of the two singular-image subcomplexes. -/
theorem actualSmallSingularUnion_mem_of_values
    (X : Type u) [TopologicalSpace X] (U A : Set X) {n : ℕ}
    (σ : (actualSingularSet X) _⦋n⦌)
    (h : (∀ t : SimplexCategory.toTop.{u}.obj ⦋n⦌, σ.down.hom t ∈ U) ∨
      (∀ t : SimplexCategory.toTop.{u}.obj ⦋n⦌, σ.down.hom t ∈ A)) :
    σ ∈ (actualSmallSingularUnion X U A).obj (op ⦋n⦌) := by
  change σ ∈ (actualSingularImage X U).obj (op ⦋n⦌) ∪
    (actualSingularImage X A).obj (op ⦋n⦌)
  exact h.imp (actualSingularImage_mem_of_values X U σ)
    (actualSingularImage_mem_of_values X A σ)

/-- Every actual generator whose actual simplex is SMALL lies in the actual
SMALL chain inclusion's image, for every lifted integral coefficient. -/
theorem actualSmall_generator_mem_image
    (X : Type u) [TopologicalSpace X] (U A : Set X) {n : ℕ}
    (σ : (actualSingularSet X) _⦋n⦌)
    (hσ : σ ∈ (actualSmallSingularUnion X U A).obj (op ⦋n⦌))
    (a : integerCoefficient.{u}) :
    (actualSingularSet X).ιChainComplex (R := integerCoefficient.{u}) σ a ∈
      actualSmallChainImage X U A n := by
  let C := actualSmallSingularUnion X U A
  let τ : C.toSSet.obj (op ⦋n⦌) := ⟨σ, hσ⟩
  refine ⟨C.toSSet.ιChainComplex (R := integerCoefficient.{u}) τ a, ?_⟩
  have h := SSet.ι_chainComplexMap_f C.toSSet (actualSingularSet X) C.ι
    integerCoefficient.{u} τ
  exact congrArg (fun f : integerCoefficient.{u} ⟶ (actualChains X).X n => f a) h

/-- Exact finite-word smallness is sufficient for the image statement on an
actual subdivided generator. All signed terms are handled in the actual
image submodule; no subdivision-smallness provider is assumed. -/
theorem sdPower_generator_mem_image_of_words
    (X : Type u) [TopologicalSpace X] (U A : Set X) {n : ℕ}
    (σ : (actualSingularSet X) _⦋n⦌) (a : integerCoefficient.{u}) (r : ℕ)
    (hsmall : ∀ w : SubdivisionWord n r,
      wordSimplex w σ ∈ (actualSmallSingularUnion X U A).obj (op ⦋n⦌)) :
    sdPower X n r ((actualSingularSet X).ιChainComplex (R := integerCoefficient.{u}) σ a) ∈
      actualSmallChainImage X U A n := by
  rw [sdPower_generator]
  apply Submodule.sum_mem
  intro w _
  exact (actualSmallChainImage X U A n).toAddSubgroup.zsmul_mem
    (actualSmall_generator_mem_image X U A (wordSimplex w σ) (hsmall w) a) (wordSign w)

/-- Exact finite-family-to-SMALL statement on the original chains. This is
proved using the actual word expansion and the actual inclusion map. -/
theorem finite_family_sdPower_mem_image_of_words
    (X : Type u) [TopologicalSpace X] (U A : Set X) (n : ℕ)
    (s : Finset ((actualSingularSet X) _⦋n⦌))
    (a : (actualSingularSet X) _⦋n⦌ → integerCoefficient.{u}) (r : ℕ)
    (hsmall : ∀ σ ∈ s, ∀ w : SubdivisionWord n r,
      wordSimplex w σ ∈ (actualSmallSingularUnion X U A).obj (op ⦋n⦌)) :
    sdPower X n r (∑ σ ∈ s,
      (actualSingularSet X).ιChainComplex (R := integerCoefficient.{u}) σ (a σ)) ∈
        actualSmallChainImage X U A n := by
  change (sdPower X n r).hom (∑ σ ∈ s,
    (actualSingularSet X).ιChainComplex (R := integerCoefficient.{u}) σ (a σ)) ∈ _
  rw [map_sum]
  apply Submodule.sum_mem
  intro σ hσ
  exact sdPower_generator_mem_image_of_words X U A σ (a σ) r (hsmall σ hσ)

/-- The geometric eventual bound is transported to the SAME actual singular
simplex words. The topological domain is the genuine universe-lifted domain,
and values are evaluated through the original σ.down.hom. -/
theorem actualSimplex_eventually_words_small
    (X : Type u) [TopologicalSpace X] (U A : Set X) (n : ℕ)
    (σ : (actualSingularSet X) _⦋n⦌)
    (hU : IsOpen U) (hA : IsOpen A) (hcover : U ∪ A = Set.univ) :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r → ∀ w : SubdivisionWord n r,
      wordSimplex w σ ∈ (actualSmallSingularUnion X U A).obj (op ⦋n⦌) := by
  obtain ⟨R, hR⟩ := actualTopSimplex_eventually_two_open_cover_small
    (TopCat.of X) σ.down U A hU hA hcover
  refine ⟨R, ?_⟩
  intro r hr w
  apply actualSmallSingularUnion_mem_of_values
  rw [wordSimplex_eq_precompose w σ]
  change (∀ t : SimplexCategory.toTop.{u}.obj ⦋n⦌,
    σ.down.hom (iteratedTopMap.{u} (wordFlags w) r t) ∈ U) ∨
    (∀ t : SimplexCategory.toTop.{u}.obj ⦋n⦌,
      σ.down.hom (iteratedTopMap.{u} (wordFlags w) r t) ∈ A)
  exact hR r hr (wordFlags w)

/-- EVERY actual integral chain is eventually SMALL at EVERY later subdivision
depth. Finite support, individual simplex smallness, and the finite maximum
are all proved here or supplied by the proved geometric parent theorem. -/
theorem actualChain_eventually_sdPower_mem_smallImage
    (X : Type u) [TopologicalSpace X] (U A : Set X)
    (hU : IsOpen U) (hA : IsOpen A) (hcover : U ∪ A = Set.univ)
    (n : ℕ) (c : (actualChains X).X n) :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      sdPower X n r c ∈ actualSmallChainImage X U A n := by
  classical
  obtain ⟨s, a, hc⟩ := actualChain_finite_expression X n c
  choose R hR using fun σ : (actualSingularSet X) _⦋n⦌ =>
    actualSimplex_eventually_words_small X U A n σ hU hA hcover
  refine ⟨s.sup R, ?_⟩
  intro r hr
  rw [hc]
  apply finite_family_sdPower_mem_image_of_words
  intro σ hσ w
  exact hR σ r ((Finset.le_sup hσ).trans hr) w

/-- The main result with the actual inclusion preimage displayed explicitly,
so its absolute SMALL-chain image meaning requires no notation unfolding. -/
theorem actualChain_eventually_sdPower_has_small_preimage
    (X : Type u) [TopologicalSpace X] (U A : Set X)
    (hU : IsOpen U) (hA : IsOpen A) (hcover : U ∪ A = Set.univ)
    (n : ℕ) (c : (actualChains X).X n) :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      ∃ d : ((actualSmallSingularUnion X U A).toSSet.chainComplex
        integerCoefficient.{u}).X n,
        (SSet.chainComplexMap (actualSmallSingularUnion X U A).ι
          integerCoefficient.{u}).f n d =
            ((sd X n : End ((actualChains X).X n)) ^ r) c := by
  exact actualChain_eventually_sdPower_mem_smallImage X U A hU hA hcover n c


/-- Full original public type bindings; no additional mathematical conclusion. -/
theorem native_full_contract_00 : ((@actualChain_finite_expression.{u} : ∀ (X : Type u) [TopologicalSpace X] (n : ℕ) (c : (actualChains X).X n), ∃ (s : Finset ((actualSingularSet X) _⦋n⦌)) (a : (actualSingularSet X) _⦋n⦌ → integerCoefficient.{u}), c = ∑ σ ∈ s, (actualSingularSet X).ιChainComplex (R := integerCoefficient.{u}) σ (a σ)) = @actualChain_finite_expression.{u}) := rfl

theorem native_full_contract_01 : ((@sdPower.{u} : ∀ (X : Type u) [TopologicalSpace X] (n r : ℕ), (actualChains X).X n ⟶ (actualChains X).X n) = @sdPower.{u}) := rfl

theorem native_full_contract_02 : ((@SubdivisionWord : ℕ → ℕ → Type) = @SubdivisionWord) := rfl

theorem native_full_contract_03 : ((@wordFlags : ∀ {n r : ℕ}, SubdivisionWord n r → ℕ → Equiv.Perm (Fin (n + 1))) = @wordFlags) := rfl

theorem native_full_contract_04 : ((@wordSign : ∀ {n r : ℕ}, SubdivisionWord n r → ℤ) = @wordSign) := rfl

theorem native_full_contract_05 : ((@wordSimplex.{u} : ∀ {X : Type u} [TopologicalSpace X] {n r : ℕ}, SubdivisionWord n r → (actualSingularSet X) _⦋n⦌ → (actualSingularSet X) _⦋n⦌) = @wordSimplex.{u}) := rfl

theorem native_full_contract_06 : ((@wordSimplex_eq_precompose.{u} : ∀ {X : Type u} [TopologicalSpace X] {n r : ℕ} (w : SubdivisionWord n r) (σ : (actualSingularSet X) _⦋n⦌), wordSimplex w σ = precomposeSimplex (KnotHolonomy.ProofExecution20261021.Task0304ActualSubdivisionCoverSmallness.iteratedTopMap.{u} (wordFlags w) r) σ) = @wordSimplex_eq_precompose.{u}) := rfl

theorem native_full_contract_07 : ((@ι_sdPower.{u} : ∀ (X : Type u) [TopologicalSpace X] {n : ℕ} (σ : (actualSingularSet X) _⦋n⦌) (r : ℕ), (actualSingularSet X).ιChainComplex (R := integerCoefficient.{u}) σ ≫ sdPower X n r = ∑ w : SubdivisionWord n r, wordSign w • (actualSingularSet X).ιChainComplex (R := integerCoefficient.{u}) (wordSimplex w σ)) = @ι_sdPower.{u}) := rfl

theorem native_full_contract_08 : ((@actualSmallChainInclusion.{u} : ∀ (X : Type u) [TopologicalSpace X] (U A : Set X) (n : ℕ), ((actualSmallSingularUnion X U A).toSSet.chainComplex integerCoefficient.{u}).X n ⟶ (actualChains X).X n) = @actualSmallChainInclusion.{u}) := rfl

theorem native_full_contract_09 : ((@actualSmallChainImage.{u} : ∀ (X : Type u) [TopologicalSpace X] (U A : Set X) (n : ℕ), Submodule ℤ ((actualChains X).X n)) = @actualSmallChainImage.{u}) := rfl

theorem native_full_contract_10 : ((@finite_family_sdPower_mem_image_of_words.{u} : ∀ (X : Type u) [TopologicalSpace X] (U A : Set X) (n : ℕ) (s : Finset ((actualSingularSet X) _⦋n⦌)) (a : (actualSingularSet X) _⦋n⦌ → integerCoefficient.{u}) (r : ℕ), (∀ σ ∈ s, ∀ w : SubdivisionWord n r, wordSimplex w σ ∈ (actualSmallSingularUnion X U A).obj (op ⦋n⦌)) → sdPower X n r (∑ σ ∈ s, (actualSingularSet X).ιChainComplex (R := integerCoefficient.{u}) σ (a σ)) ∈ actualSmallChainImage X U A n) = @finite_family_sdPower_mem_image_of_words.{u}) := rfl

theorem native_full_contract_11 : ((@actualChain_eventually_sdPower_mem_smallImage.{u} : ∀ (X : Type u) [TopologicalSpace X] (U A : Set X), IsOpen U → IsOpen A → U ∪ A = Set.univ → ∀ (n : ℕ) (c : (actualChains X).X n), ∃ R : ℕ, ∀ r : ℕ, R ≤ r → sdPower X n r c ∈ actualSmallChainImage X U A n) = @actualChain_eventually_sdPower_mem_smallImage.{u}) := rfl

theorem native_full_contract_12 : ((@actualChain_eventually_sdPower_has_small_preimage.{u} : ∀ (X : Type u) [TopologicalSpace X] (U A : Set X), IsOpen U → IsOpen A → U ∪ A = Set.univ → ∀ (n : ℕ) (c : (actualChains X).X n), ∃ R : ℕ, ∀ r : ℕ, R ≤ r → ∃ d : ((actualSmallSingularUnion X U A).toSSet.chainComplex integerCoefficient.{u}).X n, (SSet.chainComplexMap (actualSmallSingularUnion X U A).ι integerCoefficient.{u}).f n d = ((sd X n : End ((actualChains X).X n)) ^ r) c) = @actualChain_eventually_sdPower_has_small_preimage.{u}) := rfl

theorem native_full_contract_13 : ((@sdPower_zero.{u} : ∀ (X : Type u) [TopologicalSpace X] (n : ℕ), sdPower X n 0 = 𝟙 _) = @sdPower_zero.{u}) := rfl

theorem native_full_contract_14 : ((@sdPower_succ.{u} : ∀ (X : Type u) [TopologicalSpace X] (n r : ℕ), sdPower X n (r + 1) = sdPower X n r ≫ sd X n) = @sdPower_succ.{u}) := rfl

theorem native_full_contract_15 : ((@subdivisionWordFintype : ∀ (n r : ℕ), Fintype (SubdivisionWord n r)) = @subdivisionWordFintype) := rfl

theorem native_full_contract_16 : ((@sdPower_generator.{u} : ∀ (X : Type u) [TopologicalSpace X] {n : ℕ} (σ : (actualSingularSet X) _⦋n⦌) (a : integerCoefficient.{u}) (r : ℕ), sdPower X n r ((actualSingularSet X).ιChainComplex (R := integerCoefficient.{u}) σ a) = ∑ w : SubdivisionWord n r, wordSign w • ((actualSingularSet X).ιChainComplex (R := integerCoefficient.{u}) (wordSimplex w σ) a)) = @sdPower_generator.{u}) := rfl

theorem native_full_contract_17 : ((@actualSmallSingularUnion_mem_of_values.{u} : ∀ (X : Type u) [TopologicalSpace X] (U A : Set X) {n : ℕ} (σ : (actualSingularSet X) _⦋n⦌), ((∀ t : SimplexCategory.toTop.{u}.obj ⦋n⦌, σ.down.hom t ∈ U) ∨ (∀ t : SimplexCategory.toTop.{u}.obj ⦋n⦌, σ.down.hom t ∈ A)) → σ ∈ (actualSmallSingularUnion X U A).obj (op ⦋n⦌)) = @actualSmallSingularUnion_mem_of_values.{u}) := rfl

theorem native_full_contract_18 : ((@actualSmall_generator_mem_image.{u} : ∀ (X : Type u) [TopologicalSpace X] (U A : Set X) {n : ℕ} (σ : (actualSingularSet X) _⦋n⦌), σ ∈ (actualSmallSingularUnion X U A).obj (op ⦋n⦌) → ∀ (a : integerCoefficient.{u}), (actualSingularSet X).ιChainComplex (R := integerCoefficient.{u}) σ a ∈ actualSmallChainImage X U A n) = @actualSmall_generator_mem_image.{u}) := rfl

theorem native_full_contract_19 : ((@sdPower_generator_mem_image_of_words.{u} : ∀ (X : Type u) [TopologicalSpace X] (U A : Set X) {n : ℕ} (σ : (actualSingularSet X) _⦋n⦌) (a : integerCoefficient.{u}) (r : ℕ), (∀ w : SubdivisionWord n r, wordSimplex w σ ∈ (actualSmallSingularUnion X U A).obj (op ⦋n⦌)) → sdPower X n r ((actualSingularSet X).ιChainComplex (R := integerCoefficient.{u}) σ a) ∈ actualSmallChainImage X U A n) = @sdPower_generator_mem_image_of_words.{u}) := rfl

theorem native_full_contract_20 : ((@actualSimplex_eventually_words_small.{u} : ∀ (X : Type u) [TopologicalSpace X] (U A : Set X) (n : ℕ) (σ : (actualSingularSet X) _⦋n⦌), IsOpen U → IsOpen A → U ∪ A = Set.univ → ∃ R : ℕ, ∀ r : ℕ, R ≤ r → ∀ w : SubdivisionWord n r, wordSimplex w σ ∈ (actualSmallSingularUnion X U A).obj (op ⦋n⦌)) = @actualSimplex_eventually_words_small.{u}) := rfl

end KnotHolonomy.ProofExecution20261021.Task0304ActualSmallChainFiniteSupport
