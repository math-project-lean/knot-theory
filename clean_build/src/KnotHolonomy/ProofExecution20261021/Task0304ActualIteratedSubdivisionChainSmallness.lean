import KnotHolonomy.ProofExecution20261021.Task0304ActualLocalSubdivisionChainHomotopy
import KnotHolonomy.ProofExecution20261021.Task0304ActualBarycentricWordOpenCoverSmallness
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Module.ULift
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Algebra.Field.Rat
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Basic

/-! Source-only candidate. Parent artifacts and registration are not yet a
kernel claim for this file. This proves finite-chain eventual smallness only. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u v
open CategoryTheory Limits AlgebraicTopology Convexity
open scoped BigOperators Simplicial

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualIteratedSubdivisionChainSmallness

private abbrev actualDelta (n : ℕ) : Type :=
  StdSimplex ℝ (Fin (n + 1))

private abbrev actualR : ModuleCat.{u} ℚ :=
  ModuleCat.of ℚ (ULift.{u} ℚ)

private abbrev actualC : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj actualR.{u}

private abbrev actualChains (X : Type u) [TopologicalSpace X] :=
  actualC.obj (TopCat.of X)

private abbrev actualSSet (X : Type u) [TopologicalSpace X] : SSet.{u} :=
  TopCat.toSSet.obj (TopCat.of X)

/-- Exactly the unit coproduct generator from the first prefix of M613's type. -/
private def actualIota (X : Type u) [TopologicalSpace X] (n : ℕ)
    (σ : C(actualDelta n, X)) : (actualChains X).X n :=
  (((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := actualR.{u})
    ((TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌)).symm σ)).hom
      (ULift.up (1 : ℚ)))

/-- The actual unit singular-simplex chains span every actual chain degree. -/
private theorem actual_generator_span
    (X : Type u) [TopologicalSpace X] (n : ℕ) :
    Submodule.span ℚ (Set.range (actualIota X n)) = ⊤ := by
  let S : Submodule ℚ ((actualChains X).X n) :=
    Submodule.span ℚ (Set.range (actualIota X n))
  let V : ModuleCat.{u} ℚ :=
    ModuleCat.of ℚ (((actualChains X).X n) ⧸ S)
  let q : (actualChains X).X n →ₗ[ℚ] V := S.mkQ
  have hqcat : ModuleCat.ofHom q =
      ModuleCat.ofHom (0 : (actualChains X).X n →ₗ[ℚ] V) := by
    apply SSet.chainComplex_hom_ext (X := actualSSet X) (R := actualR.{u})
    intro s
    apply ModuleCat.hom_ext
    ext r
    change q (((actualSSet X).ιChainComplex (R := actualR.{u}) s).hom r) = 0
    have hunit :
        actualIota X n (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌) s) =
          (((actualSSet X).ιChainComplex (R := actualR.{u}) s).hom
            (ULift.up (1 : ℚ))) := by
      unfold actualIota
      rw [Equiv.symm_apply_apply]
    have hu :
        q (((actualSSet X).ιChainComplex (R := actualR.{u}) s).hom
          (ULift.up (1 : ℚ))) = 0 := by
      rw [← hunit]
      change (Submodule.Quotient.mk
        (actualIota X n (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌) s)) :
          ((actualChains X).X n) ⧸ S) = 0
      apply (Submodule.Quotient.mk_eq_zero S).mpr
      exact Submodule.subset_span ⟨_, rfl⟩
    have hr : r = r.down • (ULift.up (1 : ℚ) : actualR.{u}) := by
      apply ULift.ext
      change r.down = r.down * (1 : ℚ)
      exact (mul_one r.down).symm
    rw [hr, map_smul, map_smul, hu, smul_zero]
  have hq : q = (0 : (actualChains X).X n →ₗ[ℚ] V) :=
    congrArg (fun k : (actualChains X).X n ⟶ V => k.hom) hqcat
  change S = ⊤
  apply top_unique
  intro z _hz
  apply (Submodule.Quotient.mk_eq_zero S).mp
  change q z = 0
  exact congrArg (fun L : (actualChains X).X n →ₗ[ℚ] V => L z) hq


/-- The span of the actual W-values of exactly length k. -/
private def wordSpan {M : Type u} [AddCommMonoid M] [Module ℚ M]
    {A : Type v} (W : List A → M) (k : ℕ) : Submodule ℚ M :=
  Submodule.span ℚ (W '' (Set.ofPred (fun w : List A => w.length = k)))

private theorem word_mem_wordSpan {M : Type u} [AddCommMonoid M] [Module ℚ M]
    {A : Type v} (W : List A → M) (w : List A) {k : ℕ}
    (hw : w.length = k) : W w ∈ wordSpan W k := by
  apply Submodule.subset_span
  exact ⟨w, hw, rfl⟩

/-- B sends the length-k span into the length-(k+1) span.
The actual recurrence uses a::w, matching word(a::w)(x)=word(w)(beta(a)(x)). -/
private theorem wordSpan_step {M : Type u} [AddCommMonoid M] [Module ℚ M]
    {A : Type v} [Fintype A]
    (B : Module.End ℚ M) (c : A → ℚ) (W : List A → M)
    (hStep : ∀ w : List A, B (W w) = ∑ a : A, c a • W (a :: w))
    (k : ℕ) (x : M) (hx : x ∈ wordSpan W k) :
    B x ∈ wordSpan W (k + 1) := by
  change x ∈ Submodule.span ℚ (W '' (Set.ofPred (fun w : List A => w.length = k))) at hx
  refine Submodule.span_induction
    (p := fun z _ => B z ∈ wordSpan W (k + 1)) ?_ ?_ ?_ ?_ hx
  · intro z hz
    rcases hz with ⟨w, hw, rfl⟩
    change w.length = k at hw
    rw [hStep w]
    apply (wordSpan W (k + 1)).sum_mem
    intro a ha
    apply (wordSpan W (k + 1)).smul_mem (c a)
    exact word_mem_wordSpan W (a :: w) (by simp [hw])
  · simpa only [map_zero] using (wordSpan W (k + 1)).zero_mem
  · intro x y hx hy ihx ihy
    simpa only [map_add] using (wordSpan W (k + 1)).add_mem ihx ihy
  · intro q x hx ih
    simpa only [map_smul] using (wordSpan W (k + 1)).smul_mem q ih

/-- Multiplication in Module.End is composition in the order f*g = f.comp g.
Thus pow_succ' gives B^(k+1)(v) = B(B^k(v)), exactly the needed span step. -/
private theorem pow_mem_wordSpan {M : Type u} [AddCommMonoid M] [Module ℚ M]
    {A : Type v} [Fintype A]
    (B : Module.End ℚ M) (c : A → ℚ) (v : M) (W : List A → M)
    (hNil : W [] = v)
    (hStep : ∀ w : List A, B (W w) = ∑ a : A, c a • W (a :: w))
    (k : ℕ) :
    (B ^ k) v ∈ wordSpan W k := by
  have hv : v ∈ wordSpan W 0 := by
    rw [← hNil]
    exact word_mem_wordSpan W [] (by simp)
  induction k with
  | zero =>
      simpa only [pow_zero, Module.End.one_apply] using hv
  | succ k ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact wordSpan_step B c W hStep k ((B ^ k) v) ih

/-- If every sufficiently long actual word lies in S, its exact-length span lies in S.
No finiteness or basis property of the set of W-values is assumed. -/
private theorem wordSpan_le_of_long_words
    {M : Type u} [AddCommMonoid M] [Module ℚ M] {A : Type v}
    (W : List A → M) (S : Submodule ℚ M) (N : ℕ)
    (hLong : ∀ w : List A, N ≤ w.length → W w ∈ S)
    (k : ℕ) (hk : N ≤ k) :
    wordSpan W k ≤ S := by
  apply Submodule.span_le.mpr
  rintro z ⟨w, hw, rfl⟩
  change w.length = k at hw
  apply hLong w
  rw [hw]
  exact hk

/-- A fixed threshold for long words is also a threshold for actual B-powers. -/
private theorem pow_mem_of_long_words
    {M : Type u} [AddCommMonoid M] [Module ℚ M]
    {A : Type v} [Fintype A]
    (B : Module.End ℚ M) (c : A → ℚ) (v : M) (W : List A → M)
    (hNil : W [] = v)
    (hStep : ∀ w : List A, B (W w) = ∑ a : A, c a • W (a :: w))
    (S : Submodule ℚ M) (N : ℕ)
    (hLong : ∀ w : List A, N ≤ w.length → W w ∈ S) :
    ∀ k : ℕ, N ≤ k → (B ^ k) v ∈ S := by
  intro k hk
  exact (wordSpan_le_of_long_words W S N hLong k hk)
    (pow_mem_wordSpan B c v W hNil hStep k)

/-- Existential eventual form, consuming only the actual long-word condition. -/
private theorem eventually_pow_mem_of_long_words
    {M : Type u} [AddCommMonoid M] [Module ℚ M]
    {A : Type v} [Fintype A]
    (B : Module.End ℚ M) (c : A → ℚ) (v : M) (W : List A → M)
    (hNil : W [] = v)
    (hStep : ∀ w : List A, B (W w) = ∑ a : A, c a • W (a :: w))
    (S : Submodule ℚ M)
    (hLong : ∃ N : ℕ, ∀ w : List A, N ≤ w.length → W w ∈ S) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → (B ^ k) v ∈ S := by
  obtain ⟨N, hN⟩ := hLong
  exact ⟨N, pow_mem_of_long_words B c v W hNil hStep S N hN⟩


private theorem m628_end_pow_succ_apply
    {M : Type u} [AddCommGroup M] [Module ℚ M]
    (B : Module.End ℚ M) (n : ℕ) (z : M) :
    (B ^ (n + 1)) z = B ((B ^ n) z) := by
  rw [pow_succ', Module.End.mul_apply]

private def m628_eventual_submodule
    {M : Type u} [AddCommGroup M] [Module ℚ M]
    (B : Module.End ℚ M) (S : Submodule ℚ M) :
    Submodule ℚ M where
  carrier := {z | ∃ N : ℕ, ∀ k : ℕ, N ≤ k → (B ^ k) z ∈ S}
  zero_mem' := by
    refine ⟨0, ?_⟩
    intro k _
    simpa only [map_zero] using S.zero_mem
  add_mem' {x y} hx hy := by
    rcases hx with ⟨Nx, hx⟩
    rcases hy with ⟨Ny, hy⟩
    refine ⟨max Nx Ny, ?_⟩
    intro k hk
    have hNx : Nx ≤ k := Nat.le_trans (Nat.le_max_left Nx Ny) hk
    have hNy : Ny ≤ k := Nat.le_trans (Nat.le_max_right Nx Ny) hk
    simpa only [map_add] using S.add_mem (hx k hNx) (hy k hNy)
  smul_mem' a x hx := by
    rcases hx with ⟨N, hx⟩
    refine ⟨N, ?_⟩
    intro k hk
    simpa only [map_smul] using S.smul_mem a (hx k hk)

private theorem m628_mem_eventual_submodule_iff
    {M : Type u} [AddCommGroup M] [Module ℚ M]
    (B : Module.End ℚ M) (S : Submodule ℚ M) (z : M) :
    z ∈ m628_eventual_submodule B S ↔
      ∃ N : ℕ, ∀ k : ℕ, N ≤ k → (B ^ k) z ∈ S := Iff.rfl

private theorem m628_eventual_of_span_eq_top
    {M : Type u} [AddCommGroup M] [Module ℚ M]
    (B : Module.End ℚ M) (S : Submodule ℚ M) (G : Set M)
    (hG : ∀ g ∈ G, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → (B ^ k) g ∈ S)
    (hspan : Submodule.span ℚ G = ⊤) :
    ∀ z : M, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → (B ^ k) z ∈ S := by
  let E : Submodule ℚ M := m628_eventual_submodule B S
  have hG' : G ⊆ E := by
    intro g hg
    exact hG g hg
  have hle : Submodule.span ℚ G ≤ E := Submodule.span_le.mpr hG'
  intro z
  have hz : z ∈ Submodule.span ℚ G := by
    simpa only [hspan] using
      (show z ∈ (⊤ : Submodule ℚ M) from trivial)
  exact hle hz

private lemma weights_family_unique
    (β γ : ∀ n : ℕ, Equiv.Perm (Fin (n + 1)) → C(actualDelta n, actualDelta n))
    (hweights : ∀ (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) (x : actualDelta n),
      (β n π x).weights = (γ n π x).weights) :
    β = γ := by
  funext n π
  apply ContinuousMap.ext
  intro x
  apply (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).injective
  exact congrArg (fun a : Fin (n + 1) →₀ ℝ => (a : Fin (n + 1) → ℝ))
    (hweights n π x)

private def actualSmall
    (X : Type u) [TopologicalSpace X] (𝒰 : Set (Set X)) (n : ℕ) :
    Submodule ℚ ((actualChains X).X n) :=
  Submodule.span ℚ ((actualIota X n) ''
    (Set.ofPred (fun σ : C(actualDelta n, X) => ∃ U ∈ 𝒰, Set.range σ ⊆ U)))

private theorem actualIota_mem_actualSmall
    (X : Type u) [TopologicalSpace X] (𝒰 : Set (Set X)) (n : ℕ)
    (τ : C(actualDelta n, X)) (hτ : ∃ U ∈ 𝒰, Set.range τ ⊆ U) :
    actualIota X n τ ∈ actualSmall X 𝒰 n := by
  apply Submodule.subset_span
  exact ⟨τ, hτ, rfl⟩

/-- The word-nil pointwise equation supplies the exact actual generator hNil. -/
private theorem actualWord_hNil
    (word : ∀ n : ℕ, List (Equiv.Perm (Fin (n + 1))) →
      C(actualDelta n, actualDelta n))
    (hnil : ∀ (n : ℕ) (x : actualDelta n), word n [] x = x)
    (X : Type u) [TopologicalSpace X] (n : ℕ) (σ : C(actualDelta n, X)) :
    actualIota X n (σ.comp (word n [])) = actualIota X n σ := by
  have hσ : σ.comp (word n []) = σ := by
    ext x
    change σ (word n [] x) = σ x
    rw [hnil n x]
  exact congrArg (actualIota X n) hσ

/-- The SAME beta in hcons and the actual B generator formula supplies hStep. -/
private theorem actualWord_hStep
    (β : ∀ n : ℕ, Equiv.Perm (Fin (n + 1)) → C(actualDelta n, actualDelta n))
    (word : ∀ n : ℕ, List (Equiv.Perm (Fin (n + 1))) →
      C(actualDelta n, actualDelta n))
    (hcons : ∀ (n : ℕ) (π : Equiv.Perm (Fin (n + 1)))
      (w : List (Equiv.Perm (Fin (n + 1)))) (x : actualDelta n),
      word n (π :: w) x = word n w (β n π x))
    (B : ∀ (Y : Type u) [TopologicalSpace Y] (k : ℕ),
      (actualC.obj (TopCat.of Y)).X k →ₗ[ℚ] (actualC.obj (TopCat.of Y)).X k)
    (hBformula : ∀ (Y : Type u) [TopologicalSpace Y] (k : ℕ), k ≤ 3 →
      ∀ τ : C(actualDelta k, Y), B Y k (actualIota Y k τ) =
        ∑ π : Equiv.Perm (Fin (k + 1)),
          ((((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℚ)) •
            actualIota Y k (τ.comp (β k π)))
    (X : Type u) [TopologicalSpace X] (n : ℕ) (hn : n ≤ 3)
    (σ : C(actualDelta n, X)) (w : List (Equiv.Perm (Fin (n + 1)))) :
    B X n (actualIota X n (σ.comp (word n w))) =
      ∑ π : Equiv.Perm (Fin (n + 1)),
        ((((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℚ)) •
          actualIota X n (σ.comp (word n (π :: w))) := by
  rw [hBformula X n hn (σ.comp (word n w))]
  apply Finset.sum_congr rfl
  intro π hπ
  apply congrArg (fun τ : C(actualDelta n, X) =>
    ((((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℚ)) • actualIota X n τ)
  ext x
  change σ (word n w (β n π x)) = σ (word n (π :: w) x)
  rw [hcons n π w x]

/-- Private actual binding: every actual basis simplex is eventually small.
The long-word premise is exactly the public M624 cover conclusion for the SAME
word family. It is a private consumption interface, not a new public provider. -/
private theorem actual_word_basis_eventually_small
    (β : ∀ n : ℕ, Equiv.Perm (Fin (n + 1)) → C(actualDelta n, actualDelta n))
    (word : ∀ n : ℕ, List (Equiv.Perm (Fin (n + 1))) →
      C(actualDelta n, actualDelta n))
    (hnil : ∀ (n : ℕ) (x : actualDelta n), word n [] x = x)
    (hcons : ∀ (n : ℕ) (π : Equiv.Perm (Fin (n + 1)))
      (w : List (Equiv.Perm (Fin (n + 1)))) (x : actualDelta n),
      word n (π :: w) x = word n w (β n π x))
    (B : ∀ (Y : Type u) [TopologicalSpace Y] (k : ℕ),
      (actualC.obj (TopCat.of Y)).X k →ₗ[ℚ] (actualC.obj (TopCat.of Y)).X k)
    (hBformula : ∀ (Y : Type u) [TopologicalSpace Y] (k : ℕ), k ≤ 3 →
      ∀ τ : C(actualDelta k, Y), B Y k (actualIota Y k τ) =
        ∑ π : Equiv.Perm (Fin (k + 1)),
          ((((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℚ)) •
            actualIota Y k (τ.comp (β k π)))
    (hlong : ∀ (k : ℕ) (Y : Type u) [TopologicalSpace Y]
      (τ : C(actualDelta k, Y)) (𝒱 : Set (Set Y)),
      (∀ U ∈ 𝒱, IsOpen U) →
      (∀ y : Y, ∃ U ∈ 𝒱, y ∈ U) →
      ∃ N : ℕ, ∀ w : List (Equiv.Perm (Fin (k + 1))),
        N ≤ w.length → ∃ U ∈ 𝒱, Set.range (τ.comp (word k w)) ⊆ U)
    (X : Type u) [TopologicalSpace X] (𝒰 : Set (Set X))
    (hOpen : ∀ U ∈ 𝒰, IsOpen U)
    (hCover : ∀ x : X, ∃ U ∈ 𝒰, x ∈ U)
    (n : ℕ) (hn : n ≤ 3) (σ : C(actualDelta n, X)) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      ((B X n) ^ k) (actualIota X n σ) ∈ actualSmall X 𝒰 n := by
  let M : Type u := ↥((actualC.obj (TopCat.of X)).X n)
  let Bn : Module.End ℚ M := B X n
  let v : M := actualIota X n σ
  let c : Equiv.Perm (Fin (n + 1)) → ℚ :=
    fun π => ((((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℚ))
  let W : List (Equiv.Perm (Fin (n + 1))) → M :=
    fun w => actualIota X n (σ.comp (word n w))
  have hNil : W [] = v :=
    actualWord_hNil word hnil X n σ
  have hStep : ∀ w : List (Equiv.Perm (Fin (n + 1))),
      Bn (W w) = ∑ π : Equiv.Perm (Fin (n + 1)), c π • W (π :: w) := by
    intro w
    exact actualWord_hStep β word hcons B hBformula X n hn σ w
  have hLongW : ∃ N : ℕ, ∀ w : List (Equiv.Perm (Fin (n + 1))),
      N ≤ w.length → W w ∈ actualSmall X 𝒰 n := by
    obtain ⟨N, hN⟩ := hlong n X σ 𝒰 hOpen hCover
    refine ⟨N, ?_⟩
    intro w hw
    obtain ⟨U, hU, hRange⟩ := hN w hw
    exact actualIota_mem_actualSmall X 𝒰 n (σ.comp (word n w)) ⟨U, hU, hRange⟩
  change ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
    (Bn ^ k) v ∈ actualSmall X 𝒰 n
  exact eventually_pow_mem_of_long_words
    (M := M) (A := Equiv.Perm (Fin (n + 1)))
    Bn c v W hNil hStep (actualSmall X 𝒰 n) hLongW

/-- Every actual finite chain is eventually small for any open cover, using
ONE same low-degree subdivision and preserving its low chain homotopy. -/
theorem actual_iterated_subdivision_chain_smallness :
    let Δ : ℕ → Type := fun n => Convexity.StdSimplex ℝ (Fin (n + 1))
    let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
    let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
      (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
    let ι : ∀ (X : Type u) [TopologicalSpace X] (n : ℕ),
        C(Δ n, X) → (C.obj (TopCat.of X)).X n :=
      fun X _ n σ =>
        (((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := R)
          ((TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌)).symm σ)).hom (ULift.up (1 : ℚ)))
    ∃ β : ∀ n : ℕ, Equiv.Perm (Fin (n + 1)) → C(Δ n, Δ n),
      (∀ (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) (x : Δ n),
        (β n π x).weights =
          ∑ k : Fin (n + 1), x.weights k •
            (((Finset.Iic k).image π).sum (fun v =>
              Finsupp.single v ((((Finset.Iic k).image π).card : ℝ)⁻¹)))) ∧
      ∃ B : ∀ (X : Type u) [TopologicalSpace X] (n : ℕ),
          (C.obj (TopCat.of X)).X n →ₗ[ℚ] (C.obj (TopCat.of X)).X n,
        (∀ (X : Type u) [TopologicalSpace X] (n : ℕ), n ≤ 3 →
          ∀ σ : C(Δ n, X), B X n (ι X n σ) =
            ∑ π : Equiv.Perm (Fin (n + 1)),
              ((((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℚ)) • ι X n (σ.comp (β n π))) ∧
        (∀ (X : Type u) [TopologicalSpace X], B X 0 = LinearMap.id) ∧
        (∀ (X : Type u) [TopologicalSpace X] (n : ℕ), n < 3 →
          (((C.obj (TopCat.of X)).d (n + 1) n).hom).comp (B X (n + 1)) =
            (B X n).comp (((C.obj (TopCat.of X)).d (n + 1) n).hom)) ∧
        (∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
            (f : C(X, Y)) (n : ℕ), n ≤ 3 →
          (((C.map (TopCat.ofHom f)).f n).hom).comp (B X n) =
            (B Y n).comp (((C.map (TopCat.ofHom f)).f n).hom)) ∧
        (∀ (X : Type u) [TopologicalSpace X] (S : Set X) (n : ℕ), n ≤ 3 →
          let j : C(↥S, X) := ⟨Subtype.val, continuous_subtype_val⟩
          let jn := ((C.map (TopCat.ofHom j)).f n).hom
          ∀ z, z ∈ LinearMap.range jn → B X n z ∈ LinearMap.range jn) ∧
        (∀ (X : Type u) [TopologicalSpace X] (n : ℕ), n ≤ 3 →
          ∀ (π : Equiv.Perm (Fin (n + 1))) (σ : C(Δ n, X)),
            Set.range (σ.comp (β n π)) ⊆ Set.range σ)    ∧ ∃ P : ∀ (X : Type u) [TopologicalSpace X] (n : ℕ),
            (C.obj (TopCat.of X)).X n →ₗ[ℚ] (C.obj (TopCat.of X)).X (n + 1),
          (∀ (X : Type u) [TopologicalSpace X], P X 0 = 0) ∧
          (∀ (X : Type u) [TopologicalSpace X],
            (((C.obj (TopCat.of X)).d 1 0).hom).comp (P X 0) =
              LinearMap.id (R := ℚ) (M := (C.obj (TopCat.of X)).X 0) - B X 0) ∧
          (∀ (X : Type u) [TopologicalSpace X] (n : ℕ), n < 2 →
            (((C.obj (TopCat.of X)).d (n + 2) (n + 1)).hom).comp (P X (n + 1)) +
              (P X n).comp (((C.obj (TopCat.of X)).d (n + 1) n).hom) =
                LinearMap.id (R := ℚ) (M := (C.obj (TopCat.of X)).X (n + 1)) - B X (n + 1)) ∧
          (∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
              (f : C(X, Y)) (n : ℕ), n ≤ 2 →
            (((C.map (TopCat.ofHom f)).f (n + 1)).hom).comp (P X n) =
              (P Y n).comp (((C.map (TopCat.ofHom f)).f n).hom)) ∧
          (∀ (X : Type u) [TopologicalSpace X] (S : Set X) (n : ℕ), n ≤ 2 →
            let j : C(↥S, X) := ⟨Subtype.val, continuous_subtype_val⟩
            let jn := ((C.map (TopCat.ofHom j)).f n).hom
            let jn1 := ((C.map (TopCat.ofHom j)).f (n + 1)).hom
            ∀ z, z ∈ LinearMap.range jn → P X n z ∈ LinearMap.range jn1) ∧
        let Small : ∀ (X : Type u) [TopologicalSpace X] (𝒰 : Set (Set X)) (n : ℕ),
            Submodule ℚ ((C.obj (TopCat.of X)).X n) :=
          fun X _ 𝒰 n =>
            Submodule.span ℚ ((ι X n) ''
              (Set.ofPred (fun σ : C(Δ n, X) => ∃ U ∈ 𝒰, Set.range σ ⊆ U)))
        ∀ (X : Type u) [TopologicalSpace X] (𝒰 : Set (Set X)),
          (∀ U ∈ 𝒰, IsOpen U) →
          (∀ x : X, ∃ U ∈ 𝒰, x ∈ U) →
          ∀ (n : ℕ), n ≤ 3 → ∀ z : (C.obj (TopCat.of X)).X n,
            ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ((B X n) ^ k) z ∈ Small X 𝒰 n := by
  classical
  dsimp only
  obtain ⟨β, hβ, B, hBformula, hBzero, hBchain, hBnatural, hBsupport, hBrange,
      P, hPzero, hPbase, hPhigher, hPnatural, hPsupport⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualLocalSubdivisionChainHomotopy.actual_local_subdivision_chain_homotopy_low_degrees.{u}
  obtain ⟨γ, hγ, _Bunused, _hFormulaUnused, _hZeroUnused, _hChainUnused,
      _hNaturalUnused, _hSupportUnused, _hRangeUnused, word, hnil, hcons, hlong⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualBarycentricWordOpenCoverSmallness.actual_barycentric_word_open_cover_smallness.{u}
  have hSame : γ = β :=
    weights_family_unique γ β (fun n π x => (hγ n π x).trans (hβ n π x).symm)
  have hconsSame : ∀ (n : ℕ) (π : Equiv.Perm (Fin (n + 1)))
      (w : List (Equiv.Perm (Fin (n + 1)))) (x : actualDelta n),
      word n (π :: w) x = word n w (β n π x) := by
    intro n π w x
    simpa only [hSame] using hcons n π w x
  refine ⟨β, hβ, B, hBformula, hBzero, hBchain, hBnatural, hBsupport, hBrange,
    P, hPzero, hPbase, hPhigher, hPnatural, hPsupport, ?_⟩
  intro X instX 𝒰 hOpen hCover n hn z
  change ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
    ((B X n) ^ k) z ∈ actualSmall X 𝒰 n
  apply m628_eventual_of_span_eq_top (B X n) (actualSmall X 𝒰 n)
    (Set.range (actualIota X n)) ?_ (actual_generator_span X n) z
  rintro _ ⟨σ, rfl⟩
  exact actual_word_basis_eventually_small β word hnil hconsSame B hBformula hlong
    X 𝒰 hOpen hCover n hn σ

end KnotHolonomy.ProofExecution20261021.Task0304ActualIteratedSubdivisionChainSmallness
