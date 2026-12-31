import KnotHolonomy.ProofExecution20261021.Task0304ActualSmallPairBridge
import KnotHolonomy.ProofExecution20261021.Task0304ActualSmallChainFiniteSupport
import KnotHolonomy.ProofExecution20261021.Task0304ActualSubdivisionHomotopy
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
Genuine SMALL-to-FULL comparison on the ORIGINAL integral singular-chain
objects. The degreewise splitting below is only a graded splitting; it is
never asserted to be a chain map. Natural operators preserve SMALL because
each actual SMALL simplex lifts through U or A. The finite telescoping
homotopy is the actual subdivision homotopy, with no excision premise.

DEVELOPMENT SOURCE. Native verification and publication are recorded by
strict run receipts, after parent publication and pinning, the Root model
gate, and registration of the whole contract. A written proof body alone
is not a claim of kernel verification or canonical adoption.
-/

noncomputable section
open CategoryTheory Limits AlgebraicTopology Opposite
open scoped Simplicial BigOperators
open HomologicalComplex
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.ProofExecution20261021.Task0304ActualBarycentricChains
open KnotHolonomy.ProofExecution20261021.Task0304ActualSmallUnionExcision
open KnotHolonomy.ProofExecution20261021.Task0304ActualSmallPairBridge
open KnotHolonomy.ProofExecution20261021.Task0304ActualSmallChainFiniteSupport
open KnotHolonomy.ProofExecution20261021.Task0304ActualSubdivisionHomotopy
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualSmallRelativeComparison

/-- The original SMALL chain complex, with the original coefficient. -/
abbrev actualSmallChains (X : Type u) [TopologicalSpace X] (U A : Set X) :
    ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  (actualSmallSingularUnion X U A).toSSet.chainComplex integerCoefficient.{u}

/-- The literal inclusion of the SMALL chain complex in the full one. -/
abbrev actualSmallInclusion (X : Type u) [TopologicalSpace X] (U A : Set X) :
    actualSmallChains X U A ⟶ actualChains X :=
  SSet.chainComplexMap (actualSmallSingularUnion X U A).ι integerCoefficient.{u}

/-- Graded projection: retain a SMALL generator and kill every other one.
There is deliberately no claim that this projection commutes with d. -/
def actualSmallDegreeRetraction (X : Type u) [TopologicalSpace X]
    (U A : Set X) (n : ℕ) :
    (actualChains X).X n ⟶ (actualSmallChains X U A).X n := by
  classical
  exact Sigma.desc (fun σ : (actualSingularSet X) _⦋n⦌ =>
    if hσ : σ ∈ (actualSmallSingularUnion X U A).obj (op ⦋n⦌) then
      (actualSmallSingularUnion X U A).toSSet.ιChainComplex
        (R := integerCoefficient.{u}) ⟨σ, hσ⟩
    else 0)

/-- An explicit degreewise left inverse proves actual injectivity. -/
theorem actualSmallInclusion_degree_retract
    (X : Type u) [TopologicalSpace X] (U A : Set X) (n : ℕ) :
    (actualSmallInclusion X U A).f n ≫ actualSmallDegreeRetraction X U A n =
      𝟙 ((actualSmallChains X U A).X n) := by
  classical
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, SSet.ι_chainComplexMap_f, Category.comp_id]
  change (actualSingularSet X).ιChainComplex σ.val ≫
    actualSmallDegreeRetraction X U A n =
      (actualSmallSingularUnion X U A).toSSet.ιChainComplex σ
  dsimp only [actualSmallDegreeRetraction, SSet.ιChainComplex]
  rw [Sigma.ι_comp_desc, dite_eq_left σ.property]
  congr 1

/-- Actual injectivity is obtained from the coproduct retraction, rather
than an unproved assertion that the chain functor preserves monomorphisms. -/
theorem actualSmallInclusion_degree_injective
    (X : Type u) [TopologicalSpace X] (U A : Set X) (n : ℕ) :
    Function.Injective ((actualSmallInclusion X U A).f n) := by
  have hleft : ∀ c : (actualSmallChains X U A).X n,
      actualSmallDegreeRetraction X U A n ((actualSmallInclusion X U A).f n c) = c := by
    intro c
    exact congrArg (fun f : (actualSmallChains X U A).X n ⟶
      (actualSmallChains X U A).X n => f c)
      (actualSmallInclusion_degree_retract X U A n)
  intro c d h
  calc
    c = actualSmallDegreeRetraction X U A n ((actualSmallInclusion X U A).f n c) :=
      (hleft c).symm
    _ = actualSmallDegreeRetraction X U A n ((actualSmallInclusion X U A).f n d) :=
      congrArg (actualSmallDegreeRetraction X U A n) h
    _ = d := hleft d

/-- Any actual degree operator natural for continuous maps preserves SMALL.
The proof factors every actual SMALL generator through its actual U or A
singular simplex; no support-preservation premise is supplied. -/
private theorem naturalDegree_preserves_small_image
    (n m : ℕ)
    (F : ∀ (Y : Type u) [TopologicalSpace Y],
      (actualChains Y).X n ⟶ (actualChains Y).X m)
    (hF : ∀ {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
      (f : C(Y, Z)), F Y ≫ (actualChainMap f).f m =
        (actualChainMap f).f n ≫ F Z)
    (X : Type u) [TopologicalSpace X] (U A : Set X)
    (c : (actualSmallChains X U A).X n) :
    ∃ b : (actualSmallChains X U A).X m,
      (actualSmallInclusion X U A).f m b =
        F X ((actualSmallInclusion X U A).f n c) := by
  classical
  let S := actualSmallSingularUnion X U A
  let toSmall (B : Set X) (hB : actualSingularImage X B ≤ S) :
      actualChains B ⟶ actualSmallChains X U A :=
    SSet.chainComplexMap
      (actualSingularImageFactor X B ≫ SSet.Subcomplex.homOfLE hB)
      integerCoefficient.{u}
  have htoSmall (B : Set X) (hB : actualSingularImage X B ≤ S) :
      toSmall B hB ≫ actualSmallInclusion X U A =
        actualChainMap (_root_.ContinuousMap.subtypeVal B : C(B, X)) := by
    let C := (SSet.chainComplexFunctor (ModuleCat.{u} ℤ)).obj integerCoefficient.{u}
    change C.map (actualSingularImageFactor X B ≫ SSet.Subcomplex.homOfLE hB) ≫
      C.map S.ι = C.map (TopCat.toSSet.map (KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSubsetInclusion X B))
    rw [← Functor.map_comp, Category.assoc, SSet.Subcomplex.homOfLE_ι]
    exact congrArg C.map (SSet.Subcomplex.toRange_ι _)
  have hOne (τ : S.toSSet _⦋n⦌) (B : Set X)
      (hB : actualSingularImage X B ≤ S)
      (hτ : τ.val ∈ (actualSingularImage X B).obj (op ⦋n⦌)) :
      ∃ g : integerCoefficient.{u} ⟶ (actualSmallChains X U A).X m,
        g ≫ (actualSmallInclusion X U A).f m =
          (actualSingularSet X).ιChainComplex (R := integerCoefficient.{u}) τ.val ≫ F X := by
    change ∃ σ : (actualSingularSet B) _⦋n⦌,
      (TopCat.toSSet.map (KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSubsetInclusion X B)).app (op ⦋n⦌) σ = τ.val at hτ
    obtain ⟨σ, hσ⟩ := hτ
    refine ⟨(actualSingularSet B).ιChainComplex σ ≫ F B ≫ (toSmall B hB).f m, ?_⟩
    have hdeg := congrArg (fun f : actualChains B ⟶ actualChains X => f.f m)
      (htoSmall B hB)
    change (toSmall B hB).f m ≫ (actualSmallInclusion X U A).f m =
      (actualChainMap (_root_.ContinuousMap.subtypeVal B : C(B, X))).f m at hdeg
    calc
      ((actualSingularSet B).ιChainComplex σ ≫ F B ≫ (toSmall B hB).f m) ≫
          (actualSmallInclusion X U A).f m =
        (actualSingularSet B).ιChainComplex σ ≫ F B ≫
          (actualChainMap (_root_.ContinuousMap.subtypeVal B : C(B, X))).f m := by
            rw [Category.assoc, Category.assoc, hdeg]
      _ = (actualSingularSet B).ιChainComplex σ ≫
          (actualChainMap (_root_.ContinuousMap.subtypeVal B : C(B, X))).f n ≫ F X := by
            rw [hF]
      _ = (actualSingularSet X).ιChainComplex τ.val ≫ F X := by
            have hσ' :
                ((TopCat.toSSet.map (TopCat.ofHom
                  (_root_.ContinuousMap.subtypeVal B : C(B, X)))).app (op ⦋n⦌)) σ =
                    τ.val := hσ
            rw [← Category.assoc, ι_actualChainMap]
            exact congrArg (fun θ : (actualSingularSet X) _⦋n⦌ =>
              (actualSingularSet X).ιChainComplex θ ≫ F X) hσ'
  have hGenerators (τ : S.toSSet _⦋n⦌) :
      ∃ g : integerCoefficient.{u} ⟶ (actualSmallChains X U A).X m,
        g ≫ (actualSmallInclusion X U A).f m =
          (actualSingularSet X).ιChainComplex (R := integerCoefficient.{u}) τ.val ≫ F X := by
    have hτ : τ.val ∈ (actualSingularImage X U).obj (op ⦋n⦌) ∨
      τ.val ∈ (actualSingularImage X A).obj (op ⦋n⦌) := τ.property
    rcases hτ with hU | hA
    · exact hOne τ U le_sup_left hU
    · exact hOne τ A le_sup_right hA
  choose g hg using hGenerators
  let lift : (actualSmallChains X U A).X n ⟶ (actualSmallChains X U A).X m :=
    Sigma.desc g
  have hlift : lift ≫ (actualSmallInclusion X U A).f m =
      (actualSmallInclusion X U A).f n ≫ F X := by
    apply SSet.chainComplex_hom_ext
    intro τ
    rw [← Category.assoc, ← Category.assoc, SSet.ι_chainComplexMap_f]
    change (Sigma.ι (fun _ : S.toSSet _⦋n⦌ => integerCoefficient.{u}) τ ≫
      Sigma.desc g) ≫ (actualSmallInclusion X U A).f m = _
    rw [Sigma.ι_comp_desc]
    exact hg τ
  refine ⟨lift c, ?_⟩
  exact congrArg (fun f : (actualSmallChains X U A).X n ⟶ (actualChains X).X m => f c) hlift

/-- The ordinary categorical End monoid on the same actual chain complex. -/
@[instance_reducible] private def actualChainEndMonoid (X : Type u) [TopologicalSpace X] :
    Monoid (actualChains X ⟶ actualChains X) := CategoryTheory.End.monoid

attribute [local instance] actualChainEndMonoid

/-- Literal powers as chain maps, used to retain the standard homology API. -/
def actualSdPowerChainMap (X : Type u) [TopologicalSpace X] (r : ℕ) :
    actualChains X ⟶ actualChains X :=
  (sdChainMap X : End (actualChains X)) ^ r

/-- The chain-map power has exactly the parent's actual degreewise power. -/
theorem actualSdPowerChainMap_succ (X : Type u) [TopologicalSpace X] (r : ℕ) :
    actualSdPowerChainMap X (r + 1) = actualSdPowerChainMap X r ≫ sdChainMap X := by
  change (sdChainMap X : End (actualChains X)) ^ (r + 1) =
    ((sdChainMap X : End (actualChains X)) ^ r) ≫ sdChainMap X
  exact pow_succ' (sdChainMap X : End (actualChains X)) r

/-- Exact degreewise comparison with the parent power. -/
theorem actualSdPowerChainMap_f (X : Type u) [TopologicalSpace X] (n r : ℕ) :
    (actualSdPowerChainMap X r).f n = sdPower X n r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [actualSdPowerChainMap_succ, HomologicalComplex.comp_f, ih,
      sdChainMap_f, sdPower_succ]

/-- The actual power is the identity on standard homology in every degree. -/
theorem actualSdPowerChainMap_homology_eq_id
    (X : Type u) [TopologicalSpace X] (r n : ℕ) :
    HomologicalComplex.homologyMap (actualSdPowerChainMap X r) n = 𝟙 _ := by
  induction r with
  | zero => exact HomologicalComplex.homologyMap_id (actualChains X) n
  | succ r ih =>
    rw [actualSdPowerChainMap_succ, HomologicalComplex.homologyMap_comp,
      ih, sd_homologyMap_eq_id, Category.id_comp]

/-- Powers commute with the actual differential. -/
theorem actualSdPower_comm (X : Type u) [TopologicalSpace X] (n r : ℕ) :
    sdPower X (n + 1) r ≫ (actualChains X).d (n + 1) n =
      (actualChains X).d (n + 1) n ≫ sdPower X n r := by
  simpa only [actualSdPowerChainMap_f] using (actualSdPowerChainMap X r).comm (n + 1) n

/-- Naturality of the literal power, proved by iterating actual sd naturality. -/
theorem actualSdPower_naturality
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n r : ℕ) :
    sdPower X n r ≫ (actualChainMap f).f n =
      (actualChainMap f).f n ≫ sdPower Y n r := by
  induction r with
  | zero => simp only [sdPower_zero, Category.id_comp, Category.comp_id]
  | succ r ih =>
    rw [sdPower_succ, sdPower_succ, Category.assoc, sd_naturality,
      ← Category.assoc, ih, Category.assoc]

/-- The genuine finite telescoping homotopy, with integral coefficients. -/
def actualTpower (X : Type u) [TopologicalSpace X] (n : ℕ) : ℕ →
    ((actualChains X).X n ⟶ (actualChains X).X (n + 1)) :=
  Nat.rec 0 (fun r t => t + sdPower X n r ≫ T X n)

@[simp] theorem actualTpower_zero (X : Type u) [TopologicalSpace X] (n : ℕ) :
    actualTpower X n 0 = 0 := rfl

@[simp] theorem actualTpower_succ (X : Type u) [TopologicalSpace X] (n r : ℕ) :
    actualTpower X n (r + 1) = actualTpower X n r + sdPower X n r ≫ T X n := rfl

/-- This is inherited from actual naturality, rather than an assumed SMALL
homotopy or an excision conclusion. -/
theorem actualTpower_naturality
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n r : ℕ) :
    actualTpower X n r ≫ (actualChainMap f).f (n + 1) =
      (actualChainMap f).f n ≫ actualTpower Y n r := by
  induction r with
  | zero => simp only [actualTpower_zero, zero_comp, comp_zero]
  | succ r ih =>
    rw [actualTpower_succ, actualTpower_succ, Preadditive.add_comp,
      Preadditive.comp_add, ih, Category.assoc, T_naturality,
      ← Category.assoc, actualSdPower_naturality, Category.assoc]

/-- Exact telescoping identity in every positive degree. -/
theorem actualTpower_boundary
    (X : Type u) [TopologicalSpace X] (n r : ℕ) :
    actualTpower X (n + 1) r ≫ (actualChains X).d (n + 2) (n + 1) +
      (actualChains X).d (n + 1) n ≫ actualTpower X n r =
        𝟙 _ - sdPower X (n + 1) r := by
  induction r with
  | zero => simp only [actualTpower_zero, sdPower_zero, zero_comp,
      comp_zero, add_zero, sub_self]
  | succ r ih =>
    calc
      actualTpower X (n + 1) (r + 1) ≫ (actualChains X).d (n + 2) (n + 1) +
          (actualChains X).d (n + 1) n ≫ actualTpower X n (r + 1) =
        (actualTpower X (n + 1) r ≫ (actualChains X).d (n + 2) (n + 1) +
          (actualChains X).d (n + 1) n ≫ actualTpower X n r) +
        (sdPower X (n + 1) r ≫ T X (n + 1) ≫ (actualChains X).d (n + 2) (n + 1) +
          (actualChains X).d (n + 1) n ≫ sdPower X n r ≫ T X n) := by
            simp only [actualTpower_succ, Preadditive.add_comp,
              Preadditive.comp_add, Category.assoc]
            abel
      _ = (𝟙 _ - sdPower X (n + 1) r) +
          sdPower X (n + 1) r ≫
            (T X (n + 1) ≫ (actualChains X).d (n + 2) (n + 1) +
              (actualChains X).d (n + 1) n ≫ T X n) := by
            rw [ih, Preadditive.comp_add]
            congr 1
            rw [← Category.assoc ((actualChains X).d (n + 1) n)
              (sdPower X n r) (T X n), ← actualSdPower_comm, Category.assoc]
      _ = (𝟙 _ - sdPower X (n + 1) r) +
          sdPower X (n + 1) r ≫ (𝟙 _ - sd X (n + 1)) := by rw [T_boundary]
      _ = 𝟙 _ - sdPower X (n + 1) (r + 1) := by
            rw [Preadditive.comp_sub, Category.comp_id, ← sdPower_succ]
            abel

/-- Every actual power of the real homotopy preserves the actual SMALL
inclusion's image, proved by the explicit generator factorization above. -/
theorem actualTpower_preserves_small_image
    (X : Type u) [TopologicalSpace X] (U A : Set X) (n r : ℕ)
    (c : (actualSmallChains X U A).X n) :
    ∃ b : (actualSmallChains X U A).X (n + 1),
      (actualSmallInclusion X U A).f (n + 1) b =
        actualTpower X n r ((actualSmallInclusion X U A).f n c) := by
  exact naturalDegree_preserves_small_image n (n + 1)
    (fun Y => actualTpower Y n r)
    (fun f => actualTpower_naturality f n r) X U A c

/-- The same proof provides the real power's SMALL support preservation. -/
theorem actualSdPower_preserves_small_image
    (X : Type u) [TopologicalSpace X] (U A : Set X) (n r : ℕ)
    (c : (actualSmallChains X U A).X n) :
    ∃ b : (actualSmallChains X U A).X n,
      (actualSmallInclusion X U A).f n b =
        sdPower X n r ((actualSmallInclusion X U A).f n c) := by
  exact naturalDegree_preserves_small_image n n
    (fun Y => sdPower Y n r)
    (fun f => actualSdPower_naturality f n r) X U A c


private lemma differential_map_apply
    {K L : ChainComplex (ModuleCat.{u} ℤ) ℕ} (f : K ⟶ L)
    (a b : ℕ) (x : K.X a) :
    L.d a b (f.f a x) = f.f b (K.d a b x) := by
  have h := congrArg (fun g : K.X a ⟶ L.X b => g x) (f.comm a b)
  simpa only [ModuleCat.comp_apply] using h

private lemma cycle_differential_apply
    (K : ChainComplex (ModuleCat.{u} ℤ) ℕ) (a b : ℕ) (z : K.cycles a) :
    K.d a b (K.iCycles a z) = 0 := by
  have h := congrArg (fun g : K.cycles a ⟶ K.X b => g z) (K.iCycles_d a b)
  change K.d a b (K.iCycles a z) = 0 at h
  exact h

private lemma cycles_map_inclusion_apply
    {K L : ChainComplex (ModuleCat.{u} ℤ) ℕ} (f : K ⟶ L)
    (a : ℕ) (z : K.cycles a) :
    L.iCycles a (cyclesMap f a z) = f.f a (K.iCycles a z) := by
  have h := congrArg (fun g : K.cycles a ⟶ L.X a => g z) (cyclesMap_i f a)
  simpa only [ModuleCat.comp_apply] using h

private lemma homology_map_class_apply
    {K L : ChainComplex (ModuleCat.{u} ℤ) ℕ} (f : K ⟶ L)
    (a : ℕ) (z : K.cycles a) :
    homologyMap f a (K.homologyπ a z) = L.homologyπ a (cyclesMap f a z) := by
  have h := congrArg (fun g : K.cycles a ⟶ L.homology a => g z)
    (homologyπ_naturality f a)
  simpa only [ModuleCat.comp_apply] using h

/-- A boundary criterion for the existing standard categorical homology.
The proof uses its monomorphism into opcycles and the existing ModuleCat
opcycles/range theorem. No replacement homology object is defined. -/
private lemma standard_class_zero_iff_boundary
    (K : ChainComplex (ModuleCat.{u} ℤ) ℕ) (n : ℕ)
    (z : K.cycles (n + 1)) :
    K.homologyπ (n + 1) z = 0 ↔
      ∃ b : K.X (n + 2), K.d (n + 2) (n + 1) b = K.iCycles (n + 1) z := by
  have hprev : (ComplexShape.down ℕ).prev (n + 1) = n + 2 :=
    (ComplexShape.down ℕ).prev_eq' (by rfl)
  have hπi :
      K.homologyι (n + 1) (K.homologyπ (n + 1) z) =
        K.pOpcycles (n + 1) (K.iCycles (n + 1) z) := by
    have h := congrArg
      (fun g : K.cycles (n + 1) ⟶ K.opcycles (n + 1) => g z)
      (homology_π_ι (K := K) (n + 1))
    simpa only [ModuleCat.comp_apply] using h
  constructor
  · intro hz
    have hzero : K.pOpcycles (n + 1) (K.iCycles (n + 1) z) = 0 := by
      rw [← hπi, hz]
      exact map_zero _
    have hboundary :=
      ((K.sc (n + 1)).moduleCat_pOpcycles_eq_zero_iff (K.iCycles (n + 1) z)).1
        hzero
    change ∃ b : K.X ((ComplexShape.down ℕ).prev (n + 1)),
      K.d ((ComplexShape.down ℕ).prev (n + 1)) (n + 1) b =
        K.iCycles (n + 1) z at hboundary
    rw [hprev] at hboundary
    exact hboundary
  · rintro ⟨b, hb⟩
    have hboundary : K.iCycles (n + 1) z ∈
        LinearMap.range (K.sc (n + 1)).f.hom := by
      change ∃ b : K.X ((ComplexShape.down ℕ).prev (n + 1)),
        K.d ((ComplexShape.down ℕ).prev (n + 1)) (n + 1) b =
          K.iCycles (n + 1) z
      rw [hprev]
      exact ⟨b, hb⟩
    have hzero : K.pOpcycles (n + 1) (K.iCycles (n + 1) z) = 0 :=
      ((K.sc (n + 1)).moduleCat_pOpcycles_eq_zero_iff (K.iCycles (n + 1) z)).2
        hboundary
    apply (ModuleCat.mono_iff_injective (K.homologyι (n + 1))).1 inferInstance
    calc
      K.homologyι (n + 1) (K.homologyπ (n + 1) z) =
          K.pOpcycles (n + 1) (K.iCycles (n + 1) z) := hπi
      _ = 0 := hzero
      _ = K.homologyι (n + 1) 0 := (map_zero _).symm

/-- Genuine SMALL-inclusion comparison in every positive degree.

`p r` is an actual chain endomorphism, not a map on a replacement cycle model.
The conclusion concerns the original `HomologicalComplex.homologyMap i`.
The actual caller must construct every hypothesis from the actual subdivision,
its support-preserving homotopy, and finite-chain eventual smallness.

Native kernel verification and publication are recorded by strict run receipts. -/
theorem positive_homologyMap_isIso_of_eventual_preimages
    (K L : ChainComplex (ModuleCat.{u} ℤ) ℕ) (i : K ⟶ L)
    (hinj : ∀ k : ℕ, Function.Injective (i.f k))
    (p : ℕ → (L ⟶ L))
    (hp : ∀ (r k : ℕ), homologyMap (p r) k = 𝟙 (L.homology k))
    (T : ∀ (k r : ℕ), L.X k ⟶ L.X (k + 1))
    (hidentity : ∀ (n r : ℕ),
      T (n + 1) r ≫ L.d (n + 2) (n + 1) +
          L.d (n + 1) n ≫ T n r =
        𝟙 (L.X (n + 1)) - (p r).f (n + 1))
    (hsupport : ∀ (k r : ℕ) (x : K.X k),
      ∃ y : K.X (k + 1), i.f (k + 1) y = T k r (i.f k x))
    (heventual : ∀ (k : ℕ) (x : L.X k),
      ∃ (r : ℕ) (y : K.X k), i.f k y = (p r).f k x)
    (n : ℕ) :
    IsIso (homologyMap i (n + 1)) := by
  classical
  have hzero : ∀ x : K.homology (n + 1),
      homologyMap i (n + 1) x = 0 → x = 0 := by
    intro x hx
    obtain ⟨z, rfl⟩ :=
      (ModuleCat.epi_iff_surjective (K.homologyπ (n + 1))).1 inferInstance x
    have htarget : L.homologyπ (n + 1) (cyclesMap i (n + 1) z) = 0 := by
      rw [← homology_map_class_apply i (n + 1) z]
      exact hx
    obtain ⟨b, hb⟩ :=
      (standard_class_zero_iff_boundary L n (cyclesMap i (n + 1) z)).1 htarget
    rw [cycles_map_inclusion_apply i (n + 1) z] at hb
    obtain ⟨r, a, ha⟩ := heventual (n + 2) b
    obtain ⟨t, ht⟩ := hsupport (n + 1) r (K.iCycles (n + 1) z)
    have hc : L.d (n + 1) n (i.f (n + 1) (K.iCycles (n + 1) z)) = 0 := by
      rw [differential_map_apply i (n + 1) n,
        cycle_differential_apply K (n + 1) n z, map_zero]
    have hT :
        L.d (n + 2) (n + 1)
            (T (n + 1) r (i.f (n + 1) (K.iCycles (n + 1) z))) =
          i.f (n + 1) (K.iCycles (n + 1) z) -
            (p r).f (n + 1) (i.f (n + 1) (K.iCycles (n + 1) z)) := by
      have h := congrArg
        (fun g : L.X (n + 1) ⟶ L.X (n + 1) =>
          g (i.f (n + 1) (K.iCycles (n + 1) z))) (hidentity n r)
      change L.d (n + 2) (n + 1)
          (T (n + 1) r (i.f (n + 1) (K.iCycles (n + 1) z))) +
          T n r (L.d (n + 1) n (i.f (n + 1) (K.iCycles (n + 1) z))) =
        i.f (n + 1) (K.iCycles (n + 1) z) -
          (p r).f (n + 1) (i.f (n + 1) (K.iCycles (n + 1) z)) at h
      simpa only [hc, map_zero, add_zero] using h
    have hdpa : L.d (n + 2) (n + 1) (i.f (n + 2) a) =
        (p r).f (n + 1) (i.f (n + 1) (K.iCycles (n + 1) z)) := by
      rw [ha, differential_map_apply (p r) (n + 2) (n + 1), hb]
    have hfill : K.d (n + 2) (n + 1) (a + t) = K.iCycles (n + 1) z := by
      apply hinj (n + 1)
      calc
        i.f (n + 1) (K.d (n + 2) (n + 1) (a + t)) =
            L.d (n + 2) (n + 1) (i.f (n + 2) (a + t)) :=
          (differential_map_apply i (n + 2) (n + 1) (a + t)).symm
        _ = L.d (n + 2) (n + 1) (i.f (n + 2) a) +
            L.d (n + 2) (n + 1) (i.f (n + 2) t) := by rw [map_add, map_add]
        _ = (p r).f (n + 1) (i.f (n + 1) (K.iCycles (n + 1) z)) +
            (i.f (n + 1) (K.iCycles (n + 1) z) -
              (p r).f (n + 1) (i.f (n + 1) (K.iCycles (n + 1) z))) := by
          rw [hdpa, ht, hT]
        _ = i.f (n + 1) (K.iCycles (n + 1) z) := by abel
    exact (standard_class_zero_iff_boundary K n z).2 ⟨a + t, hfill⟩
  apply (ConcreteCategory.isIso_iff_bijective (homologyMap i (n + 1))).2
  constructor
  · intro x y hxy
    apply sub_eq_zero.mp
    apply hzero
    rw [map_sub, hxy, sub_self]
  · intro y
    obtain ⟨z, rfl⟩ :=
      (ModuleCat.epi_iff_surjective (L.homologyπ (n + 1))).1 inferInstance y
    obtain ⟨r, a, ha⟩ := heventual (n + 1) (L.iCycles (n + 1) z)
    have hcycle : K.d (n + 1) n a = 0 := by
      apply hinj n
      rw [map_zero]
      calc
        i.f n (K.d (n + 1) n a) =
            L.d (n + 1) n (i.f (n + 1) a) :=
          (differential_map_apply i (n + 1) n a).symm
        _ = L.d (n + 1) n ((p r).f (n + 1) (L.iCycles (n + 1) z)) := by rw [ha]
        _ = (p r).f n (L.d (n + 1) n (L.iCycles (n + 1) z)) :=
          differential_map_apply (p r) (n + 1) n _
        _ = 0 := by rw [cycle_differential_apply L (n + 1) n z, map_zero]
    have hnext : (ComplexShape.down ℕ).next (n + 1) = n :=
      (ComplexShape.down ℕ).next_eq' (by rfl)
    let az : K.cycles (n + 1) := K.cyclesMk a n hnext hcycle
    have haz : K.iCycles (n + 1) az = a := K.i_cyclesMk a n hnext hcycle
    have hlift : cyclesMap i (n + 1) az = cyclesMap (p r) (n + 1) z := by
      apply (ModuleCat.mono_iff_injective (L.iCycles (n + 1))).1 inferInstance
      calc
        L.iCycles (n + 1) (cyclesMap i (n + 1) az) =
            i.f (n + 1) (K.iCycles (n + 1) az) :=
          cycles_map_inclusion_apply i (n + 1) az
        _ = i.f (n + 1) a := by rw [haz]
        _ = (p r).f (n + 1) (L.iCycles (n + 1) z) := ha
        _ = L.iCycles (n + 1) (cyclesMap (p r) (n + 1) z) :=
          (cycles_map_inclusion_apply (p r) (n + 1) z).symm
    refine ⟨K.homologyπ (n + 1) az, ?_⟩
    calc
      homologyMap i (n + 1) (K.homologyπ (n + 1) az) =
          L.homologyπ (n + 1) (cyclesMap i (n + 1) az) :=
        homology_map_class_apply i (n + 1) az
      _ = L.homologyπ (n + 1) (cyclesMap (p r) (n + 1) z) := by rw [hlift]
      _ = homologyMap (p r) (n + 1) (L.homologyπ (n + 1) z) :=
        (homology_map_class_apply (p r) (n + 1) z).symm
      _ = L.homologyπ (n + 1) z := by rw [hp r (n + 1)]; rfl


/-- Genuine absolute SMALL comparison in EVERY positive degree. Every
premise of the algebraic comparison is now discharged using the actual
subdivision, actual homotopy, coproduct injectivity and actual open-cover
small-chain theorem. There is no supplied comparison/excision hypothesis. -/
theorem actualSmallInclusion_positive_homologyMap_isIso
    (X : Type u) [TopologicalSpace X] (U A : Set X)
    (hU : IsOpen U) (hA : IsOpen A) (hcover : U ∪ A = Set.univ)
    (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap (actualSmallInclusion X U A) (n + 1)) := by
  apply positive_homologyMap_isIso_of_eventual_preimages
    (actualSmallChains X U A) (actualChains X) (actualSmallInclusion X U A)
    (actualSmallInclusion_degree_injective X U A)
    (actualSdPowerChainMap X) (actualSdPowerChainMap_homology_eq_id X)
    (actualTpower X)
  · intro k r
    rw [actualSdPowerChainMap_f]
    exact actualTpower_boundary X k r
  · intro k r c
    exact actualTpower_preserves_small_image X U A k r c
  · intro k c
    obtain ⟨R, hR⟩ := actualChain_eventually_sdPower_has_small_preimage
      X U A hU hA hcover k c
    obtain ⟨d, hd⟩ := hR R (Nat.le_refl R)
    refine ⟨R, d, ?_⟩
    rw [actualSdPowerChainMap_f]
    exact hd

/-- The literal map between the two standard short exact relative-chain
rows. The right component is the ORIGINAL SSetPair.chainComplexMap. -/
private def relativeChainRowMap {P Q : SSetPair.{u}} (f : P ⟶ Q)
    (R : ModuleCat.{u} ℤ) :
    P.chainComplexShortComplex R ⟶ Q.chainComplexShortComplex R where
  τ₁ := SSet.chainComplexMap f.left R
  τ₂ := SSet.chainComplexMap f.right R
  τ₃ := SSetPair.chainComplexMap f R
  comm₁₂ := by
    let F := (SSet.chainComplexFunctor (ModuleCat.{u} ℤ)).obj R
    change F.map f.left ≫ F.map Q.hom = F.map P.hom ≫ F.map f.right
    have hw : f.left ≫ Q.hom = P.hom ≫ f.right := f.w
    simpa only [Functor.map_comp] using congrArg (fun g => F.map g) hw
  comm₂₃ := by
    exact ((SSetPair.chainComplexFunctorπ (ModuleCat.{u} ℤ)).app R).naturality f

/-- An algebraic intermediate lemma: an actual pair map with isomorphic
left component induces a relative-H2 isomorphism if its actual ambient-chain
map induces an H2 isomorphism and an H1 monomorphism. This is the standard
short-exact-row homology comparison, not an excision assumption. -/
private theorem relative_h2_isIso_of_absolute {P Q : SSetPair.{u}}
    (f : P ⟶ Q) (R : ModuleCat.{u} ℤ) [IsIso f.left]
    (h₂ : IsIso (HomologicalComplex.homologyMap
      (SSet.chainComplexMap f.right R) 2))
    (h₁ : Mono (HomologicalComplex.homologyMap
      (SSet.chainComplexMap f.right R) 1)) :
    IsIso (SSetPair.homologyMap f R 2) := by
  let φ := relativeChainRowMap f R
  haveI : IsIso (SSet.chainComplexMap f.left R) := by
    change IsIso (((SSet.chainComplexFunctor (ModuleCat.{u} ℤ)).obj R).map f.left)
    infer_instance
  change IsIso (HomologicalComplex.homologyMap φ.τ₃ 2)
  apply HomologicalComplex.HomologySequence.isIso_homologyMap_τ₃ φ
    (P.shortExact_chainComplexShortComplex R)
    (Q.shortExact_chainComplexShortComplex R) 2
  · change Epi (HomologicalComplex.homologyMap
      (SSet.chainComplexMap f.left R) 2)
    infer_instance
  · change IsIso (HomologicalComplex.homologyMap
      (SSet.chainComplexMap f.right R) 2)
    exact h₂
  · intro j _
    change IsIso (HomologicalComplex.homologyMap
      (SSet.chainComplexMap f.left R) j)
    infer_instance
  · intro j hj
    change j + 1 = 2 at hj
    have hj' : j + 1 = 1 + 1 := hj
    have hj'' : j = 1 := Nat.add_right_cancel hj'
    subst j
    change Mono (HomologicalComplex.homologyMap
      (SSet.chainComplexMap f.right R) 1)
    exact h₁

/-- INTERMEDIATE TRANSFER ONLY. The premises refer to the literal inclusion
of the ACTUAL SMALL singular union into full Sing(X), with the unchanged
original integerCoefficient. A consuming proof must establish both premises
from actual subdivision before claiming the open-cover comparison. -/
theorem actualSmallToFull_h2Z_isIso_of_absolute
    (X : Type u) [TopologicalSpace X] (U A : Set X)
    (h₂ : IsIso (HomologicalComplex.homologyMap
      (SSet.chainComplexMap (actualSmallSingularUnion X U A).ι
        integerCoefficient.{u}) 2))
    (h₁ : Mono (HomologicalComplex.homologyMap
      (SSet.chainComplexMap (actualSmallSingularUnion X U A).ι
        integerCoefficient.{u}) 1)) :
    IsIso (SSetPair.homologyMap (actualSmallToFull X U A)
      integerCoefficient.{u} 2) := by
  letI := actualSingularImageFactor_isIso X A
  haveI : IsIso (actualSmallToFull X U A).left := by
    change IsIso (inv (actualSingularImageFactor X A))
    infer_instance
  apply relative_h2_isIso_of_absolute (actualSmallToFull X U A)
    integerCoefficient.{u}
  · change IsIso (HomologicalComplex.homologyMap
      (SSet.chainComplexMap (actualSmallSingularUnion X U A).ι
        integerCoefficient.{u}) 2)
    exact h₂
  · change Mono (HomologicalComplex.homologyMap
      (SSet.chainComplexMap (actualSmallSingularUnion X U A).ι
        integerCoefficient.{u}) 1)
    exact h₁

/-- The same algebraic intermediate transfer for the ORIGINAL actual subset
pair map. The only additional step is the parent's exact canonical iff; the
absolute hypotheses remain explicit obligations of the consuming proof. -/
theorem actualSubsetPairMap_h2Z_isIso_of_absolute
    (X : Type u) [TopologicalSpace X] (U A : Set X)
    (h₂ : IsIso (HomologicalComplex.homologyMap
      (SSet.chainComplexMap (actualSmallSingularUnion X U A).ι
        integerCoefficient.{u}) 2))
    (h₁ : Mono (HomologicalComplex.homologyMap
      (SSet.chainComplexMap (actualSmallSingularUnion X U A).ι
        integerCoefficient.{u}) 1)) :
    IsIso (SSetPair.homologyMap (actualSubsetPairMap X U A)
      integerCoefficient.{u} 2) := by
  apply (actualSubsetPairMap_h2Z_isIso_iff X U A).2
  exact actualSmallToFull_h2Z_isIso_of_absolute X U A h₂ h₁


/-- The requested genuine SMALL-to-FULL comparison for the ORIGINAL
standard relative integral H2, under only the actual two-open-cover
hypotheses. Standard short-exact-row homology comparison connects the
proved absolute result to the literal SSetPair.homologyMap. -/
theorem actualSmallToFull_h2ZMap_isIso
    (X : Type u) [TopologicalSpace X] (U A : Set X)
    (hU : IsOpen U) (hA : IsOpen A) (hcover : U ∪ A = Set.univ) :
    IsIso (SSetPair.homologyMap (actualSmallToFull X U A)
      integerCoefficient.{u} 2) := by
  haveI h₂ : IsIso (HomologicalComplex.homologyMap (actualSmallInclusion X U A) 2) :=
    actualSmallInclusion_positive_homologyMap_isIso X U A hU hA hcover 1
  haveI h₁ : IsIso (HomologicalComplex.homologyMap (actualSmallInclusion X U A) 1) :=
    actualSmallInclusion_positive_homologyMap_isIso X U A hU hA hcover 0
  exact actualSmallToFull_h2Z_isIso_of_absolute X U A h₂ inferInstance

/-- Open-cover excision for the ORIGINAL actual subset-pair H2 map. Its
canonical source-to-SMALL factor is the proved M161 isomorphism, so the
exact canonical iff transports the actual comparison just established. -/
theorem actualSubsetPairMap_h2ZMap_isIso
    (X : Type u) [TopologicalSpace X] (U A : Set X)
    (hU : IsOpen U) (hA : IsOpen A) (hcover : U ∪ A = Set.univ) :
    IsIso (SSetPair.homologyMap (actualSubsetPairMap X U A)
      integerCoefficient.{u} 2) := by
  exact (actualSubsetPairMap_h2Z_isIso_iff X U A).2
    (actualSmallToFull_h2ZMap_isIso X U A hU hA hcover)


/-- Exact full type of original actual data; no new mathematical conclusion. -/
theorem native_data_full_type_00 : ((@actualSmallChains.{u} : ∀ (X : Type u) [TopologicalSpace X] (U A : Set X), ChainComplex (ModuleCat.{u} ℤ) ℕ) = @actualSmallChains.{u}) := rfl

/-- Exact full type of original actual data; no new mathematical conclusion. -/
theorem native_data_full_type_01 : ((@actualSmallInclusion.{u} : ∀ (X : Type u) [TopologicalSpace X] (U A : Set X), actualSmallChains X U A ⟶ actualChains X) = @actualSmallInclusion.{u}) := rfl

/-- Exact full type of original actual data; no new mathematical conclusion. -/
theorem native_data_full_type_02 : ((@actualSmallDegreeRetraction.{u} : ∀ (X : Type u) [TopologicalSpace X] (U A : Set X) (n : ℕ), (actualChains X).X n ⟶ (actualSmallChains X U A).X n) = @actualSmallDegreeRetraction.{u}) := rfl

/-- Exact full type of original actual data; no new mathematical conclusion. -/
theorem native_data_full_type_03 : ((@actualSdPowerChainMap.{u} : ∀ (X : Type u) [TopologicalSpace X] (r : ℕ), actualChains X ⟶ actualChains X) = @actualSdPowerChainMap.{u}) := rfl

/-- Exact full type of original actual data; no new mathematical conclusion. -/
theorem native_data_full_type_04 : ((@actualTpower.{u} : ∀ (X : Type u) [TopologicalSpace X] (n : ℕ), ℕ → ((actualChains X).X n ⟶ (actualChains X).X (n + 1))) = @actualTpower.{u}) := rfl

end KnotHolonomy.ProofExecution20261021.Task0304ActualSmallRelativeComparison
