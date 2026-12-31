import KnotHolonomy.ProofExecution20261021.Task0304ActualBarycentricChains
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Topology.Homotopy.Contractible

/-!
Actual integral subdivision homotopy on the ORIGINAL singular chain functor.

The universal fillers live in the SAME actual lifted real standard simplex.
They are obtained from its explicit contraction and the actual ModuleCat
exactness theorem. Their extensions use the actual chain coproduct Sigma.desc.
A single Nat recursion makes all successive choices coherent.

SOURCE-ONLY DRAFT: no native Lean, printer, registration, axiom audit or adoption
has been run by this author. A source proof body is not a kernel-verified result.
No cover-smallness, excision, Thom evaluation, global meridian functional, W,
or 03.06 statement is asserted here.
-/

noncomputable section
open CategoryTheory Limits AlgebraicTopology Convexity
open scoped Simplicial BigOperators
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.ProofExecution20261021.Task0304ActualBarycentricChains
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualSubdivisionHomotopy

/-- The literal domain of the ORIGINAL singular n-simplices, including its lift. -/
abbrev Model (n : ℕ) : Type u := SimplexCategory.toTop.{u}.obj ⦋n⦌

/-- The actual identity singular simplex in its own actual domain. -/
def modelSimplex (n : ℕ) : (actualSingularSet (Model.{u} n)) _⦋n⦌ :=
  ULift.up (𝟙 (SimplexCategory.toTop.{u}.obj ⦋n⦌))

/-- Direct contraction of the actual Finsupp-weight simplex, without a proxy. -/
private def simplexContraction (n : ℕ) :
    (ContinuousMap.id (StdSimplex ℝ (Fin (n + 1)))).Homotopy
      (ContinuousMap.const _ (StdSimplex.single 0)) where
  toFun p := convexCombPair (R := ℝ) (unitInterval.symm p.1) p.1
    (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp)
    p.2 (StdSimplex.single 0)
  continuous_toFun := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous_iff]
    unfold Function.comp
    refine continuous_pi (fun i => ?_)
    simp only [unitInterval.coe_symm_eq, StdSimplex.weights_convexCombPair,
      Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  map_zero_left := by intro x; simp
  map_one_left := by intro x; simp

/-- The contraction transfers through the exact homeomorphism used by toTop. -/
theorem model_contractible (n : ℕ) : ContractibleSpace (Model.{u} n) := by
  letI : ContractibleSpace (StdSimplex ℝ (Fin (n + 1))) :=
    (contractible_iff_id_nullhomotopic _).mpr
      ⟨StdSimplex.single 0, ⟨simplexContraction n⟩⟩
  letI : ContractibleSpace (SimplexCategory.toTop₀.obj ⦋n⦌) := by
    change ContractibleSpace (StdSimplex ℝ (Fin (n + 1)))
    infer_instance
  exact ((SimplexCategory.toTop₀.obj ⦋n⦌).uliftFunctorObjHomeo).symm.contractibleSpace

/-- Genuine actual integral higher-homology vanishing. The argument is the same
as the canonical contractible-relative-boundary helper, restated locally so no
private declaration or additional geometry dependency is imported. -/
private theorem integer_higher_homology_isZero_of_contractible
    (X : Type u) [TopologicalSpace X] [ContractibleSpace X]
    (n : ℕ) (hn : n ≠ 0) : IsZero (HnObjectZ n X) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv X (ULift.{u} Unit)
  let f : TopCat.of X ⟶ TopCat.of (ULift.{u} Unit) := TopCat.ofHom e.toFun
  let g : TopCat.of (ULift.{u} Unit) ⟶ TopCat.of X := TopCat.ofHom e.invFun
  obtain ⟨H⟩ := e.left_inv
  have hH : (HnFunctorZ n).map (f ≫ g) =
      (HnFunctorZ n).map (𝟙 (TopCat.of X)) := by
    exact (show TopCat.Homotopy (f ≫ g) (𝟙 (TopCat.of X)) from H).congr_homologyMap_singularChainComplexFunctor integerCoefficient.{u} n
  have hpoint : IsZero (HnObjectZ n (ULift.{u} Unit)) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{u} ℤ) n integerCoefficient.{u} (TopCat.of (ULift.{u} Unit)) hn
  apply (IsZero.iff_id_eq_zero (HnObjectZ n X)).2
  calc
    𝟙 (HnObjectZ n X) = (HnFunctorZ n).map (𝟙 (TopCat.of X)) :=
      ((HnFunctorZ n).map_id _).symm
    _ = (HnFunctorZ n).map (f ≫ g) := hH.symm
    _ = (HnFunctorZ n).map f ≫ (HnFunctorZ n).map g := (HnFunctorZ n).map_comp f g
    _ = 0 := by rw [hpoint.eq_zero_of_tgt ((HnFunctorZ n).map f), zero_comp]

/-- No acyclicity provider is assumed: this is proved from the actual contraction. -/
theorem model_higher_homology_isZero (m n : ℕ) (hn : n ≠ 0) :
    IsZero ((actualChains (Model.{u} m)).homology n) := by
  letI := model_contractible.{u} m
  exact integer_higher_homology_isZero_of_contractible (Model.{u} m) n hn

/-- Fill a positive-degree actual cycle INSIDE the given original chain complex. -/
private theorem actual_cycle_fills
    (K : ChainComplex (ModuleCat.{u} ℤ) ℕ) (n : ℕ)
    (hH : IsZero (K.homology (n + 1)))
    (z : K.X (n + 1)) (hz : K.d (n + 1) n z = 0) :
    ∃ b : K.X (n + 2), K.d (n + 2) (n + 1) b = z := by
  have hExactAt : K.ExactAt (n + 1) :=
    (K.exactAt_iff_isZero_homology (n + 1)).2 hH
  have hi : (ComplexShape.down ℕ).prev (n + 1) = n + 2 :=
    (ComplexShape.down ℕ).prev_eq' (by simp)
  have hk : (ComplexShape.down ℕ).next (n + 1) = n :=
    (ComplexShape.down ℕ).next_eq' (by simp)
  have hExact : (K.sc' (n + 2) (n + 1) n).Exact :=
    (K.exactAt_iff' (n + 2) (n + 1) n hi hk).1 hExactAt
  exact (ShortComplex.moduleCat_exact_iff _).1 hExact z hz

/-- A chain element is the image of 1 under a map from the SAME lifted ℤ object. -/
def coefficientMap {M : ModuleCat.{u} ℤ} (b : M) : integerCoefficient.{u} ⟶ M :=
  ModuleCat.ofHom
    ((LinearMap.toSpanSingleton ℤ M b).comp integerCoefficientLinearEquiv.{u}.toLinearMap)

@[simp]
theorem coefficientMap_one {M : ModuleCat.{u} ℤ} (b : M) :
    coefficientMap b (ULift.up (1 : ℤ)) = b := by
  change LinearMap.toSpanSingleton ℤ M b
    (integerCoefficientLinearEquiv.{u} (ULift.up (1 : ℤ))) = b
  rw [integerCoefficientLinearEquiv_one.{u}]
  exact LinearMap.toSpanSingleton_apply_one ℤ M b

/-- All coefficients, not merely the selected generator, are determined by 1. -/
private theorem coefficient_hom_ext {M : ModuleCat.{u} ℤ}
    {f g : integerCoefficient.{u} ⟶ M}
    (h : f (ULift.up (1 : ℤ)) = g (ULift.up (1 : ℤ))) : f = g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  have hz : z = z.down • (ULift.up (1 : ℤ) : integerCoefficient.{u}) := by
    apply ULift.ext
    simp
  change f.hom z = g.hom z
  rw [hz, map_zsmul, map_zsmul, h]

/-- Actual pushforward along the topological map encoded by a singular simplex. -/
abbrev simplexPush {X : Type u} [TopologicalSpace X] {n : ℕ}
    (σ : (actualSingularSet X) _⦋n⦌) :
    actualChains (Model.{u} n) ⟶ actualChains X := actualChainMap σ.down.hom

@[reassoc (attr := simp)]
theorem modelSimplex_push {X : Type u} [TopologicalSpace X] {n : ℕ}
    (σ : (actualSingularSet X) _⦋n⦌) :
    (actualSingularSet (Model.{u} n)).ιChainComplex
        (R := integerCoefficient.{u}) (modelSimplex n) ≫ (simplexPush σ).f n =
      (actualSingularSet X).ιChainComplex (R := integerCoefficient.{u}) σ := by
  rw [ι_actualChainMap]
  congr 1

private theorem simplexPush_postcompose {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {n : ℕ}
    (σ : (actualSingularSet X) _⦋n⦌) :
    simplexPush ((TopCat.toSSet.map (TopCat.ofHom f)).app _ σ) =
      simplexPush σ ≫ actualChainMap f := by
  change ((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj integerCoefficient.{u}).map
      (σ.down ≫ TopCat.ofHom f) = _
  exact ((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj integerCoefficient.{u}).map_comp _ _

/-- Extend ONE universal chain by the actual chain coproduct universal property. -/
def extendUniversal (n : ℕ)
    (t : integerCoefficient.{u} ⟶ (actualChains (Model.{u} n)).X (n + 1))
    (X : Type u) [TopologicalSpace X] :
    (actualChains X).X n ⟶ (actualChains X).X (n + 1) :=
  Sigma.desc fun σ : (actualSingularSet X) _⦋n⦌ => t ≫ (simplexPush σ).f (n + 1)

@[reassoc (attr := simp)]
theorem ι_extendUniversal (n : ℕ)
    (t : integerCoefficient.{u} ⟶ (actualChains (Model.{u} n)).X (n + 1))
    (X : Type u) [TopologicalSpace X] (σ : (actualSingularSet X) _⦋n⦌) :
    (actualSingularSet X).ιChainComplex (R := integerCoefficient.{u}) σ ≫
        extendUniversal n t X = t ≫ (simplexPush σ).f (n + 1) := by
  simp [extendUniversal, SSet.ιChainComplex]

/-- The selected filler is chosen only in the model, so its extension is natural. -/
theorem extendUniversal_naturality (n : ℕ)
    (t : integerCoefficient.{u} ⟶ (actualChains (Model.{u} n)).X (n + 1))
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    extendUniversal n t X ≫ (actualChainMap f).f (n + 1) =
      (actualChainMap f).f n ≫ extendUniversal n t Y := by
  apply SSet.chainComplex_hom_ext
  intro σ
  simp only [ι_extendUniversal_assoc, ι_actualChainMap_assoc,
    ι_extendUniversal, simplexPush_postcompose, HomologicalComplex.comp_f]

/-- A universal boundary equation propagates to EVERY actual singular chain. -/
private theorem extendUniversal_boundary (n : ℕ)
    (A : ∀ (X : Type u) [TopologicalSpace X],
      (actualChains X).X n ⟶ (actualChains X).X n)
    (hA : ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)),
      A X ≫ (actualChainMap f).f n = (actualChainMap f).f n ≫ A Y)
    (t : integerCoefficient.{u} ⟶ (actualChains (Model.{u} n)).X (n + 1))
    (ht : t ≫ (actualChains (Model.{u} n)).d (n + 1) n =
      (actualSingularSet (Model.{u} n)).ιChainComplex
        (R := integerCoefficient.{u}) (modelSimplex n) ≫ A (Model.{u} n))
    (X : Type u) [TopologicalSpace X] :
    extendUniversal n t X ≫ (actualChains X).d (n + 1) n = A X := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [ι_extendUniversal_assoc]
  calc
    t ≫ (simplexPush σ).f (n + 1) ≫ (actualChains X).d (n + 1) n =
        t ≫ (actualChains (Model.{u} n)).d (n + 1) n ≫ (simplexPush σ).f n := by
      rw [(simplexPush σ).comm]
    _ = (actualSingularSet (Model.{u} n)).ιChainComplex
          (R := integerCoefficient.{u}) (modelSimplex n) ≫ A (Model.{u} n) ≫
            (simplexPush σ).f n := by rw [← Category.assoc, ht, Category.assoc]
    _ = (actualSingularSet (Model.{u} n)).ιChainComplex
          (R := integerCoefficient.{u}) (modelSimplex n) ≫ (simplexPush σ).f n ≫ A X := by
      simpa only [Category.assoc] using congrArg
        (fun k => (actualSingularSet (Model.{u} n)).ιChainComplex
          (R := integerCoefficient.{u}) (modelSimplex n) ≫ k)
        (hA (X := Model.{u} n) (Y := X) σ.down.hom)
    _ = (actualSingularSet X).ιChainComplex (R := integerCoefficient.{u}) σ ≫ A X := by
      rw [← Category.assoc, modelSimplex_push]

/-- The minimal coherent recursion state. The sandwich equation is precisely
what proves that the next universal defect is closed. It assumes no filling. -/
structure Stage (n : ℕ) where
  map : ∀ (X : Type u) [TopologicalSpace X],
    (actualChains X).X n ⟶ (actualChains X).X (n + 1)
  naturality : ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)),
    map X ≫ (actualChainMap f).f (n + 1) = (actualChainMap f).f n ≫ map Y
  sandwich : ∀ (X : Type u) [TopologicalSpace X],
    (actualChains X).d (n + 1) n ≫ map X ≫ (actualChains X).d (n + 1) n =
      (actualChains X).d (n + 1) n ≫ (𝟙 _ - sd X n)

/-- The literal chain endomorphism whose universal generator will be filled. -/
def defect {n : ℕ} (s : Stage.{u} n) (X : Type u) [TopologicalSpace X] :
    (actualChains X).X (n + 1) ⟶ (actualChains X).X (n + 1) :=
  𝟙 _ - sd X (n + 1) - (actualChains X).d (n + 1) n ≫ s.map X

private theorem defect_naturality {n : ℕ} (s : Stage.{u} n)
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    defect s X ≫ (actualChainMap f).f (n + 1) =
      (actualChainMap f).f (n + 1) ≫ defect s Y := by
  have htail : ((actualChains X).d (n + 1) n ≫ s.map X) ≫
        (actualChainMap f).f (n + 1) =
      (actualChainMap f).f (n + 1) ≫ ((actualChains Y).d (n + 1) n ≫ s.map Y) := by
    rw [Category.assoc, s.naturality, ← Category.assoc, ← (actualChainMap f).comm,
      Category.assoc]
  simp only [defect, Preadditive.sub_comp, Preadditive.comp_sub,
    Category.id_comp, Category.comp_id]
  rw [sd_naturality f (n + 1), htail]

private theorem defect_closed {n : ℕ} (s : Stage.{u} n)
    (X : Type u) [TopologicalSpace X] :
    defect s X ≫ (actualChains X).d (n + 1) n = 0 := by
  rw [defect, Preadditive.sub_comp, Preadditive.sub_comp,
    Category.id_comp, sd_comm, Category.assoc, s.sandwich]
  simp only [Preadditive.comp_sub, Category.comp_id]
  abel

/-- The ACTUAL universal closed chain, with all integer coefficients retained. -/
def universalDefect (n : ℕ) (s : Stage.{u} n) :
    integerCoefficient.{u} ⟶ (actualChains (Model.{u} (n + 1))).X (n + 1) :=
  (actualSingularSet (Model.{u} (n + 1))).ιChainComplex
    (R := integerCoefficient.{u}) (modelSimplex (n + 1)) ≫ defect s (Model.{u} (n + 1))

private theorem universalDefect_closed (n : ℕ) (s : Stage.{u} n) :
    universalDefect n s ≫ (actualChains (Model.{u} (n + 1))).d (n + 1) n = 0 := by
  rw [universalDefect, Category.assoc, defect_closed, comp_zero]

private theorem universalFiller_exists (n : ℕ) (s : Stage.{u} n) :
    ∃ b : (actualChains (Model.{u} (n + 1))).X (n + 2),
      (actualChains (Model.{u} (n + 1))).d (n + 2) (n + 1) b =
        universalDefect n s (ULift.up (1 : ℤ)) := by
  apply actual_cycle_fills _ n
    (model_higher_homology_isZero (n + 1) (n + 1) (Nat.succ_ne_zero n))
  exact congrArg (fun f => f (ULift.up (1 : ℤ))) (universalDefect_closed n s)

/-- A chosen filler in C_(n+2)(Δ_(n+1)), converted to the original rank-one map. -/
def universalFiller (n : ℕ) (s : Stage.{u} n) :
    integerCoefficient.{u} ⟶ (actualChains (Model.{u} (n + 1))).X (n + 2) :=
  coefficientMap (Classical.choose (universalFiller_exists n s))

/-- Evaluation at 1 is upgraded to an equality for the entire coefficient object. -/
theorem universalFiller_boundary (n : ℕ) (s : Stage.{u} n) :
    universalFiller n s ≫ (actualChains (Model.{u} (n + 1))).d (n + 2) (n + 1) =
      universalDefect n s := by
  apply coefficient_hom_ext
  change (actualChains (Model.{u} (n + 1))).d (n + 2) (n + 1)
    (coefficientMap (Classical.choose (universalFiller_exists n s)) (ULift.up (1 : ℤ))) = _
  rw [coefficientMap_one]
  exact Classical.choose_spec (universalFiller_exists n s)

/-- The successor is extended from the SINGLE actual universal filler. -/
def nextMap {n : ℕ} (s : Stage.{u} n) (X : Type u) [TopologicalSpace X] :
    (actualChains X).X (n + 1) ⟶ (actualChains X).X (n + 2) :=
  extendUniversal (n + 1) (universalFiller n s) X

private theorem nextMap_boundary {n : ℕ} (s : Stage.{u} n)
    (X : Type u) [TopologicalSpace X] :
    nextMap s X ≫ (actualChains X).d (n + 2) (n + 1) = defect s X :=
  extendUniversal_boundary (n + 1) (defect s) (defect_naturality s)
    (universalFiller n s) (universalFiller_boundary n s) X

/-- The full successor homotopy equation is derived, not included as a hypothesis. -/
theorem nextMap_equation {n : ℕ} (s : Stage.{u} n)
    (X : Type u) [TopologicalSpace X] :
    nextMap s X ≫ (actualChains X).d (n + 2) (n + 1) +
        (actualChains X).d (n + 1) n ≫ s.map X = 𝟙 _ - sd X (n + 1) := by
  rw [nextMap_boundary, defect]
  abel

/-- Initial choice: subdivision is literally the identity in degree zero. -/
def initialStage : Stage.{u} 0 where
  map _ := 0
  naturality _ := by simp
  sandwich X := by simp

/-- Coherent successor. Its sandwich law follows by precomposing the full
successor equation with the next differential and using d² = 0. -/
def nextStage {n : ℕ} (s : Stage.{u} n) : Stage.{u} (n + 1) where
  map := nextMap s
  naturality := extendUniversal_naturality (n + 1) (universalFiller n s)
  sandwich X := by
    intro inst
    have h := congrArg
      (fun f => (actualChains X).d (n + 2) (n + 1) ≫ f) (nextMap_equation s X)
    simpa only [Preadditive.comp_add, ← Category.assoc,
      HomologicalComplex.d_comp_d, zero_comp, add_zero] using h

/-- ONE actual natural-number recursion; no independent finite-stage choices. -/
def stages : (n : ℕ) → Stage.{u} n :=
  Nat.rec initialStage (fun _ s => nextStage s)

/-- The actual integral raising operator in every degree. -/
def T (X : Type u) [TopologicalSpace X] (n : ℕ) :
    (actualChains X).X n ⟶ (actualChains X).X (n + 1) := (stages n).map X

@[simp]
theorem T_zero (X : Type u) [TopologicalSpace X] : T X 0 = 0 := rfl

/-- Explicit first component: the chosen interval filler is extended to every edge. -/
theorem T_one (X : Type u) [TopologicalSpace X] :
    T X 1 = extendUniversal 1 (universalFiller 0 initialStage) X := rfl

/-- Explicit second component uses EXACTLY the first component's recursion state. -/
theorem T_two (X : Type u) [TopologicalSpace X] :
    T X 2 = extendUniversal 2 (universalFiller 1 (nextStage initialStage)) X := rfl

/-- Naturality holds in every universe and degree, for all actual chain coefficients. -/
theorem T_naturality {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) :
    T X n ≫ (actualChainMap f).f (n + 1) = (actualChainMap f).f n ≫ T Y n :=
  (stages n).naturality f

/-- The literal degree-zero homotopy identity. -/
theorem T_zero_boundary (X : Type u) [TopologicalSpace X] :
    T X 0 ≫ (actualChains X).d 1 0 = 𝟙 _ - sd X 0 := by simp

/-- The complete all-degree component identity on the ORIGINAL integer chains. -/
theorem T_boundary (X : Type u) [TopologicalSpace X] (n : ℕ) :
    T X (n + 1) ≫ (actualChains X).d (n + 2) (n + 1) +
      (actualChains X).d (n + 1) n ≫ T X n = 𝟙 _ - sd X (n + 1) :=
  nextMap_equation (stages n) X

/-- The parent's actual all-degree subdivision maps bundled as an actual chain map. -/
def sdChainMap (X : Type u) [TopologicalSpace X] : actualChains X ⟶ actualChains X where
  f := sd X
  comm' i j hij := by
    change j + 1 = i at hij
    subst i
    exact sd_comm X j

@[simp]
theorem sdChainMap_f (X : Type u) [TopologicalSpace X] (n : ℕ) :
    (sdChainMap X).f n = sd X n := rfl

private def raisingFamily (X : Type u) [TopologicalSpace X] (i j : ℕ) :
    (actualChains X).X i ⟶ (actualChains X).X j :=
  if h : i + 1 = j then T X i ≫ eqToHom (congrArg (actualChains X).X h) else 0

/-- Actual chain homotopy from the identity to actual subdivision. -/
def idSdHomotopy (X : Type u) [TopologicalSpace X] :
    Homotopy (𝟙 (actualChains X)) (sdChainMap X) where
  hom := raisingFamily X
  zero i j hij := by
    have hne : i + 1 ≠ j := hij
    simp only [raisingFamily, dite_eq_right hne]
  comm i := by
    cases i with
    | zero =>
        rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex]
        simp [raisingFamily]
    | succ n =>
        rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex]
        simp only [raisingFamily, eqToHom_refl, Category.comp_id,
          HomologicalComplex.id_f, sdChainMap_f]
        have h := T_boundary X n
        calc
          𝟙 _ = (𝟙 _ - sd X (n + 1)) + sd X (n + 1) := by abel
          _ = (T X (n + 1) ≫ (actualChains X).d (n + 2) (n + 1) +
              (actualChains X).d (n + 1) n ≫ T X n) + sd X (n + 1) := by rw [h]
          _ = _ := by
            change (T X (n + 1) ≫ (actualChains X).d (n + 2) (n + 1) +
              (actualChains X).d (n + 1) n ≫ T X n) + sd X (n + 1) =
              ((actualChains X).d (n + 1) n ≫ T X n +
              T X (n + 1) ≫ (actualChains X).d (n + 2) (n + 1)) + sd X (n + 1)
            abel

/-- The requested actual Homotopy(sd,id), obtained by symmetry of the constructed one. -/
def sdHomotopy (X : Type u) [TopologicalSpace X] :
    Homotopy (sdChainMap X) (𝟙 (actualChains X)) := (idSdHomotopy X).symm

/-- Actual subdivision acts as the identity on all ORIGINAL integral homology objects. -/
theorem sd_homologyMap_eq_id (X : Type u) [TopologicalSpace X] (n : ℕ) :
    HomologicalComplex.homologyMap (sdChainMap X) n = 𝟙 ((actualChains X).homology n) := by
  simpa using (sdHomotopy X).homologyMap_eq n

/-- In particular this is the actual integer H2 action needed by relative H2 work. -/
theorem sd_H2_eq_id (X : Type u) [TopologicalSpace X] :
    HomologicalComplex.homologyMap (sdChainMap X) 2 = 𝟙 (HnObjectZ 2 X) :=
  sd_homologyMap_eq_id X 2

/-- The original spelling of the exact canonical subtype-inclusion map. -/
abbrev ContinuousMap.subtype_val {X : Type u} [TopologicalSpace X] {U : Set X} : C(U, X) :=
  _root_.ContinuousMap.subtypeVal U

/-- Literal preservation of chains in Sing(U), stated as the image of the actual
subtype-inclusion chain map. No openness or cover assumption is used. -/
theorem T_preserves_subset_chain_image
    (X : Type u) [TopologicalSpace X] (U : Set X) (n : ℕ)
    (x : (actualChains X).X n)
    (hx : ∃ c : (actualChains U).X n,
      (actualChainMap (ContinuousMap.subtype_val : C(U, X))).f n c = x) :
    ∃ c : (actualChains U).X (n + 1),
      (actualChainMap (ContinuousMap.subtype_val : C(U, X))).f (n + 1) c = T X n x := by
  obtain ⟨c, rfl⟩ := hx
  refine ⟨T U n c, ?_⟩
  exact congrArg (fun f => f c)
    (T_naturality (ContinuousMap.subtype_val : C(U, X)) n)

/-- Each simplex generator is sent to a pushforward of a chain in THAT SAME
standard simplex. Hence its entire image remains inside the simplex image. -/
theorem T_simplex_pushforward_image
    (X : Type u) [TopologicalSpace X] (n : ℕ)
    (σ : (actualSingularSet X) _⦋n⦌) (r : integerCoefficient.{u}) :
    ∃ c : (actualChains (Model.{u} n)).X (n + 1),
      (simplexPush σ).f (n + 1) c =
        T X n ((actualSingularSet X).ιChainComplex (R := integerCoefficient.{u}) σ r) := by
  cases n with
  | zero =>
      refine ⟨0, ?_⟩
      simp
  | succ n =>
      refine ⟨universalFiller n (stages n) r, ?_⟩
      exact (congrArg (fun f => f r)
        (ι_extendUniversal (n + 1) (universalFiller n (stages n)) X σ)).symm
/-- Exact all-u data contract for the actual recursively constructed components. -/
theorem T_exact_type :
    ((@KnotHolonomy.ProofExecution20261021.Task0304ActualSubdivisionHomotopy.T.{u} :
      ∀ (X : Type u) [TopologicalSpace X] (n : ℕ),
        (actualChains X).X n ⟶ (actualChains X).X (n + 1)) =
      @KnotHolonomy.ProofExecution20261021.Task0304ActualSubdivisionHomotopy.T.{u}) := rfl

/-- Bare-constant equality fixes every quantified boundary component and its model. -/
theorem T_boundary_exact_type :
    ((@KnotHolonomy.ProofExecution20261021.Task0304ActualSubdivisionHomotopy.T_boundary.{u} :
      ∀ (X : Type u) [TopologicalSpace X] (n : ℕ),
        T X (n + 1) ≫ (actualChains X).d (n + 2) (n + 1) +
          (actualChains X).d (n + 1) n ≫ T X n = 𝟙 _ - sd X (n + 1)) =
      @KnotHolonomy.ProofExecution20261021.Task0304ActualSubdivisionHomotopy.T_boundary.{u}) := rfl

/-- ASCII interface with exactly the original full quantified type. -/
theorem iota_extendUniversal : ∀ (n : ℕ) (t : integerCoefficient.{u} ⟶ (actualChains (Model.{u} n)).X (n + 1)) (X : Type u) [TopologicalSpace X] (σ : (actualSingularSet X) _⦋n⦌), (actualSingularSet X).ιChainComplex (R := integerCoefficient.{u}) σ ≫ extendUniversal n t X = t ≫ (simplexPush σ).f (n + 1) := @ι_extendUniversal.{u}

/-- Prop guard for the full type of the actual constructed Homotopy data. -/
theorem sdHomotopy_exact_type :
    ((@sdHomotopy.{u} : ∀ (X : Type u) [TopologicalSpace X],
      Homotopy (sdChainMap X) (𝟙 (actualChains X))) = @sdHomotopy.{u}) := rfl

end KnotHolonomy.ProofExecution20261021.Task0304ActualSubdivisionHomotopy

