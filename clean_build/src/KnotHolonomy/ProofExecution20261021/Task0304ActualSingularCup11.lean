import KnotHolonomy.Geometry.SurfaceGenusUniverse
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section
open CategoryTheory AlgebraicTopology
open scoped Simplicial
open KnotHolonomy.Geometry SurfaceHomology SurfaceGenusUniverse
set_option autoImplicit false
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualSingularCup11

/-- The unchanged actual singular chain complex, with the unchanged lifted Q coefficient. -/
abbrev actualChains (X : Type u) [TopologicalSpace X] :
    ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  ((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj rationalCoefficient.{u}).obj (TopCat.of X)

abbrev actualSingularSet (X : Type u) [TopologicalSpace X] := TopCat.toSSet.obj (TopCat.of X)
abbrev Cochain (X : Type u) [TopologicalSpace X] (n : ℕ) :=
  (actualChains X).X n →ₗ[ℚ] ℚ

/-- Evaluate the literal actual simplex inclusion at the literal coefficient unit. -/
noncomputable def simplexChain (X : Type u) [TopologicalSpace X] {n : ℕ}
    (sigma : (actualSingularSet X) _⦋n⦌) : (actualChains X).X n :=
  ((actualSingularSet X).ιChainComplex (R := rationalCoefficient.{u}) sigma).hom (ULift.up (1 : ℚ))

-- This is only a degreewise coordinate equivalence, not a replacement chain complex.
private noncomputable def degreeCoordinates (X : Type u) [TopologicalSpace X] (n : ℕ) :
    (actualChains X).X n ≃ₗ[ℚ] ((actualSingularSet X) _⦋n⦌ →₀ ℚ) :=
  (chainFinsuppIso X n).toLinearEquiv.trans
    (Finsupp.mapRange.linearEquiv rationalCoefficientLinearEquiv.{u})

private theorem degreeCoordinates_coefficient
    (X : Type u) [TopologicalSpace X] {n : ℕ}
    (sigma : (actualSingularSet X) _⦋n⦌) (r : rationalCoefficient.{u}) :
    degreeCoordinates X n
      (((actualSingularSet X).ιChainComplex (R := rationalCoefficient.{u}) sigma).hom r) =
        Finsupp.single sigma (rationalCoefficientLinearEquiv r) := by
  classical
  have hi : (chainFinsuppIso X n).hom.hom
      (((actualSingularSet X).ιChainComplex (R := rationalCoefficient.{u}) sigma).hom r) =
        Finsupp.single sigma r := by
    have h := congrArg
      (fun k : rationalCoefficient.{u} ⟶
        ModuleCat.of ℚ ((actualSingularSet X) _⦋n⦌ →₀ rationalCoefficient.{u}) => k.hom r)
      (singularι_chainFinsuppIso X sigma)
    exact h
  change Finsupp.mapRange (fun q : rationalCoefficient.{u} => q.down) (by rfl)
    ((chainFinsuppIso X n).hom.hom
      (((actualSingularSet X).ιChainComplex (R := rationalCoefficient.{u}) sigma).hom r)) = _
  rw [hi]
  simp [rationalCoefficientLinearEquiv]

private theorem degreeCoordinates_unit
    (X : Type u) [TopologicalSpace X] {n : ℕ}
    (sigma : (actualSingularSet X) _⦋n⦌) :
    degreeCoordinates X n (simplexChain X sigma) = Finsupp.single sigma 1 := by
  have h := degreeCoordinates_coefficient X sigma (ULift.up (1 : ℚ))
  have hunit : rationalCoefficientLinearEquiv.{u} (ULift.up (1 : ℚ)) = 1 := rfl
  rw [hunit] at h
  exact h

private theorem cochain_ext
    (X : Type u) [TopologicalSpace X] (n : ℕ) (a b : Cochain X n)
    (h : ∀ sigma : (actualSingularSet X) _⦋n⦌,
      a (simplexChain X sigma) = b (simplexChain X sigma)) : a = b := by
  classical
  let e := degreeCoordinates X n
  have ht : a.comp e.symm.toLinearMap = b.comp e.symm.toLinearMap := by
    apply Finsupp.lhom_ext
    intro sigma q
    have hs : e.symm (Finsupp.single sigma q) = q • simplexChain X sigma := by
      apply e.injective
      rw [LinearEquiv.apply_symm_apply, map_smul]
      change Finsupp.single sigma q = q • degreeCoordinates X n (simplexChain X sigma)
      rw [degreeCoordinates_unit]
      simp
    change a (e.symm (Finsupp.single sigma q)) = b (e.symm (Finsupp.single sigma q))
    rw [hs]
    simp only [map_smul, h]
  apply LinearMap.ext
  intro z
  obtain ⟨t, rfl⟩ := e.symm.surjective z
  exact LinearMap.congr_fun ht t

private noncomputable def fromWeights
    (X : Type u) [TopologicalSpace X] (n : ℕ)
    (w : (actualSingularSet X) _⦋n⦌ → ℚ) : Cochain X n :=
  (Finsupp.linearCombination ℚ w).comp (degreeCoordinates X n).toLinearMap

private theorem fromWeights_unit
    (X : Type u) [TopologicalSpace X] (n : ℕ)
    (w : (actualSingularSet X) _⦋n⦌ → ℚ) (sigma : (actualSingularSet X) _⦋n⦌) :
    fromWeights X n w (simplexChain X sigma) = w sigma := by
  change Finsupp.linearCombination ℚ w
    (degreeCoordinates X n (simplexChain X sigma)) = _
  rw [degreeCoordinates_unit]
  simp only [Finsupp.linearCombination_single, one_smul]

private noncomputable def rawCup (X : Type u) [TopologicalSpace X]
    (a b : Cochain X 1) : Cochain X 2 :=
  fromWeights X 2 fun sigma =>
    a (simplexChain X ((actualSingularSet X).δ (2 : Fin 3) sigma)) *
      b (simplexChain X ((actualSingularSet X).δ (0 : Fin 3) sigma))

private theorem rawCup_unit (X : Type u) [TopologicalSpace X]
    (a b : Cochain X 1) (sigma : (actualSingularSet X) _⦋2⦌) :
    rawCup X a b (simplexChain X sigma) =
      a (simplexChain X ((actualSingularSet X).δ (2 : Fin 3) sigma)) *
        b (simplexChain X ((actualSingularSet X).δ (0 : Fin 3) sigma)) :=
  fromWeights_unit X 2 _ sigma

private theorem rawCup_add_left (X : Type u) [TopologicalSpace X]
    (a a' b : Cochain X 1) : rawCup X (a + a') b = rawCup X a b + rawCup X a' b := by
  apply cochain_ext X 2
  intro sigma
  simp only [rawCup_unit, LinearMap.add_apply, add_mul]

private theorem rawCup_add_right (X : Type u) [TopologicalSpace X]
    (a b b' : Cochain X 1) : rawCup X a (b + b') = rawCup X a b + rawCup X a b' := by
  apply cochain_ext X 2
  intro sigma
  simp only [rawCup_unit, LinearMap.add_apply, mul_add]

private theorem rawCup_smul_left (X : Type u) [TopologicalSpace X]
    (q : ℚ) (a b : Cochain X 1) : rawCup X (q • a) b = q • rawCup X a b := by
  apply cochain_ext X 2
  intro sigma
  simp only [rawCup_unit, LinearMap.smul_apply, smul_eq_mul]
  ring

private theorem rawCup_smul_right (X : Type u) [TopologicalSpace X]
    (q : ℚ) (a b : Cochain X 1) : rawCup X a (q • b) = q • rawCup X a b := by
  apply cochain_ext X 2
  intro sigma
  simp only [rawCup_unit, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- The actual ordered degree-(1,1) singular cup operation, Q-bilinear in its cochains. -/
noncomputable def actualCup11 (X : Type u) [TopologicalSpace X] :
    Cochain X 1 →ₗ[ℚ] Cochain X 1 →ₗ[ℚ] Cochain X 2 where
  toFun a :=
    { toFun b := rawCup X a b
      map_add' b b' := rawCup_add_right X a b b'
      map_smul' q b := rawCup_smul_right X q a b }
  map_add' a a' := by
    apply LinearMap.ext
    intro b
    exact rawCup_add_left X a a' b
  map_smul' q a := by
    apply LinearMap.ext
    intro b
    exact rawCup_smul_left X q a b

/-- The unchanged full data signature is checked in a Prop without applying the operator. -/
theorem actualCup11_exact_type :
    ((@KnotHolonomy.ProofExecution20261021.Task0304ActualSingularCup11.actualCup11.{u} :
      ∀ (X : Type u) [TopologicalSpace X], Cochain X 1 →ₗ[ℚ] Cochain X 1 →ₗ[ℚ] Cochain X 2) =
      @KnotHolonomy.ProofExecution20261021.Task0304ActualSingularCup11.actualCup11.{u}) := rfl

-- Supplement the fixed external certificate check with an exact raw-AST assertion.
-- The check reads declaration metadata; its proof is the ordinary rfl theorem above.
-- BEGIN_RAW_CUP_TYPE_AUDIT
run_elab do
  let dataName := `KnotHolonomy.ProofExecution20261021.Task0304ActualSingularCup11.actualCup11
  let certificateName := `KnotHolonomy.ProofExecution20261021.Task0304ActualSingularCup11.actualCup11_exact_type
  let dataInfo ← Lean.getConstInfo dataName
  let certificateInfo ← Lean.getConstInfo certificateName
  match dataInfo with
  | .defnInfo _ => pure ()
  | _ => throwError "Cup11 data signature: operation is not a definition"
  match certificateInfo with
  | .thmInfo _ => pure ()
  | _ => throwError "Cup11 data signature: certificate is not a theorem"
  unless dataInfo.levelParams == [`u] && certificateInfo.levelParams == [`u] do
    throwError "Cup11 data signature: operation/certificate must each have exactly universe u"
  unless certificateInfo.type.isAppOfArity ``Eq 3 do
    throwError "Cup11 data signature: certificate is not a raw Eq with exactly three arguments"
  let args := certificateInfo.type.getAppArgs
  let expectedType ← (args[0]?).getDM (throwError "Cup11 data signature: missing Eq type argument")
  let lhs ← (args[1]?).getDM (throwError "Cup11 data signature: missing Eq lhs")
  let rhs ← (args[2]?).getDM (throwError "Cup11 data signature: missing Eq rhs")
  let expectedLevels : List Lean.Level := [Lean.Level.param `u]
  for side in #[lhs, rhs] do
    match side with
    | .const name levels =>
      unless name == dataName && levels == expectedLevels do
        throwError "Cup11 data signature: Eq sides must be the same bare operation at universe u"
    | _ => throwError "Cup11 data signature: applied/eta-expanded/coerced/cast Eq side is forbidden"
  unless ← Lean.Meta.isDefEq dataInfo.type expectedType do
    throwError "Cup11 data signature: actual whole data type differs from the Eq type argument"
-- END_RAW_CUP_TYPE_AUDIT

/-- Literal coefficient-unit normalization: edge 01 first, edge 12 second. -/
theorem actualCup11_simplex (X : Type u) [TopologicalSpace X]
    (a b : Cochain X 1) (sigma : (actualSingularSet X) _⦋2⦌) :
    actualCup11 X a b (simplexChain X sigma) =
      a (simplexChain X ((actualSingularSet X).δ (2 : Fin 3) sigma)) *
        b (simplexChain X ((actualSingularSet X).δ (0 : Fin 3) sigma)) :=
  rawCup_unit X a b sigma

private theorem simplex_boundary_two (X : Type u) [TopologicalSpace X]
    (sigma : (actualSingularSet X) _⦋2⦌) :
    ((actualChains X).d 2 1).hom (simplexChain X sigma) =
      simplexChain X ((actualSingularSet X).δ (0 : Fin 3) sigma) -
      simplexChain X ((actualSingularSet X).δ (1 : Fin 3) sigma) +
      simplexChain X ((actualSingularSet X).δ (2 : Fin 3) sigma) := by
  have hd := (actualSingularSet X).ιChainComplex_d (R := rationalCoefficient.{u}) sigma
  rw [Fin.sum_univ_three] at hd
  have h := congrArg
    (fun k : rationalCoefficient.{u} ⟶ (actualChains X).X 1 => k.hom (ULift.up (1 : ℚ))) hd
  change ((actualChains X).d 2 1).hom (simplexChain X sigma) =
    ((1 : ℤ) • simplexChain X ((actualSingularSet X).δ (0 : Fin 3) sigma) +
      (-1 : ℤ) • simplexChain X ((actualSingularSet X).δ (1 : Fin 3) sigma)) +
      (1 : ℤ) • simplexChain X ((actualSingularSet X).δ (2 : Fin 3) sigma) at h
  simpa only [one_smul, neg_one_smul, sub_eq_add_neg, add_assoc] using h

private theorem simplex_boundary_three (X : Type u) [TopologicalSpace X]
    (sigma : (actualSingularSet X) _⦋3⦌) :
    ((actualChains X).d 3 2).hom (simplexChain X sigma) =
      simplexChain X ((actualSingularSet X).δ (0 : Fin 4) sigma) -
      simplexChain X ((actualSingularSet X).δ (1 : Fin 4) sigma) +
      simplexChain X ((actualSingularSet X).δ (2 : Fin 4) sigma) -
      simplexChain X ((actualSingularSet X).δ (3 : Fin 4) sigma) := by
  have hd := (actualSingularSet X).ιChainComplex_d (R := rationalCoefficient.{u}) sigma
  rw [Fin.sum_univ_four] at hd
  have h := congrArg
    (fun k : rationalCoefficient.{u} ⟶ (actualChains X).X 2 => k.hom (ULift.up (1 : ℚ))) hd
  change ((actualChains X).d 3 2).hom (simplexChain X sigma) =
    (((1 : ℤ) • simplexChain X ((actualSingularSet X).δ (0 : Fin 4) sigma) +
      (-1 : ℤ) • simplexChain X ((actualSingularSet X).δ (1 : Fin 4) sigma)) +
      (1 : ℤ) • simplexChain X ((actualSingularSet X).δ (2 : Fin 4) sigma)) +
      (-1 : ℤ) • simplexChain X ((actualSingularSet X).δ (3 : Fin 4) sigma) at h
  simpa only [one_smul, neg_one_smul, sub_eq_add_neg, add_assoc] using h

private theorem triangle_cocycle (X : Type u) [TopologicalSpace X]
    (a : Cochain X 1) (ha : a.comp ((actualChains X).d 2 1).hom = 0)
    (sigma : (actualSingularSet X) _⦋2⦌) :
    a (simplexChain X ((actualSingularSet X).δ (0 : Fin 3) sigma)) -
      a (simplexChain X ((actualSingularSet X).δ (1 : Fin 3) sigma)) +
      a (simplexChain X ((actualSingularSet X).δ (2 : Fin 3) sigma)) = 0 := by
  have h := LinearMap.congr_fun ha (simplexChain X sigma)
  simpa only [LinearMap.comp_apply, LinearMap.zero_apply, simplex_boundary_two,
    map_add, map_sub] using h

/-- The actual degree-2 cup cochain of two 1-cocycles vanishes on actual 3-boundaries. -/
theorem actualCup11_cocycle (X : Type u) [TopologicalSpace X]
    (a b : Cochain X 1)
    (ha : a.comp ((actualChains X).d 2 1).hom = 0)
    (hb : b.comp ((actualChains X).d 2 1).hom = 0) :
    (actualCup11 X a b).comp ((actualChains X).d 3 2).hom = 0 := by
  apply cochain_ext X 3
  intro sigma
  let A := actualSingularSet X
  have h20 : A.δ (2 : Fin 3) (A.δ (0 : Fin 4) sigma) =
      A.δ (0 : Fin 3) (A.δ (3 : Fin 4) sigma) := by
    simpa using (SSet.δ_comp_δ_apply (S := A) (n := 1)
      (i := (0 : Fin 3)) (j := (2 : Fin 3)) (by decide) sigma).symm
  have h21 : A.δ (2 : Fin 3) (A.δ (1 : Fin 4) sigma) =
      A.δ (1 : Fin 3) (A.δ (3 : Fin 4) sigma) := by
    simpa using (SSet.δ_comp_δ_apply (S := A) (n := 1)
      (i := (1 : Fin 3)) (j := (2 : Fin 3)) (by decide) sigma).symm
  have h22 : A.δ (2 : Fin 3) (A.δ (2 : Fin 4) sigma) =
      A.δ (2 : Fin 3) (A.δ (3 : Fin 4) sigma) := by
    simpa using (SSet.δ_comp_δ_apply (S := A) (n := 1)
      (i := (2 : Fin 3)) (j := (2 : Fin 3)) (by decide) sigma).symm
  have h01 : A.δ (0 : Fin 3) (A.δ (1 : Fin 4) sigma) =
      A.δ (0 : Fin 3) (A.δ (0 : Fin 4) sigma) := by
    simpa using (SSet.δ_comp_δ_apply (S := A) (n := 1)
      (i := (0 : Fin 3)) (j := (0 : Fin 3)) (by decide) sigma)
  have h02 : A.δ (0 : Fin 3) (A.δ (2 : Fin 4) sigma) =
      A.δ (1 : Fin 3) (A.δ (0 : Fin 4) sigma) := by
    simpa using (SSet.δ_comp_δ_apply (S := A) (n := 1)
      (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide) sigma)
  have hA := triangle_cocycle X a ha (A.δ (3 : Fin 4) sigma)
  have hB := triangle_cocycle X b hb (A.δ (0 : Fin 4) sigma)
  change a (simplexChain X (A.δ 0 (A.δ 3 sigma))) -
    a (simplexChain X (A.δ 1 (A.δ 3 sigma))) +
    a (simplexChain X (A.δ 2 (A.δ 3 sigma))) = 0 at hA
  rw [h20] at hB
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, simplex_boundary_three,
    map_sub, map_add, actualCup11_simplex]
  change a (simplexChain X (A.δ 2 (A.δ 0 sigma))) *
      b (simplexChain X (A.δ 0 (A.δ 0 sigma))) -
    a (simplexChain X (A.δ 2 (A.δ 1 sigma))) *
      b (simplexChain X (A.δ 0 (A.δ 1 sigma))) +
    a (simplexChain X (A.δ 2 (A.δ 2 sigma))) *
      b (simplexChain X (A.δ 0 (A.δ 2 sigma))) -
    a (simplexChain X (A.δ 2 (A.δ 3 sigma))) *
      b (simplexChain X (A.δ 0 (A.δ 3 sigma))) = 0
  rw [h20, h21, h22, h01, h02]
  linear_combination b (simplexChain X (A.δ 0 (A.δ 0 sigma))) * hA -
    a (simplexChain X (A.δ 2 (A.δ 3 sigma))) * hB

private theorem simplexChain_map
    (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) {n : ℕ} (sigma : (actualSingularSet X) _⦋n⦌) :
    ((((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj rationalCoefficient.{u}).map
      (TopCat.ofHom f)).f n).hom (simplexChain X sigma) =
        simplexChain Y ((TopCat.toSSet.map (TopCat.ofHom f)).app _ sigma) := by
  have h := congrArg
    (fun k : rationalCoefficient.{u} ⟶ (actualChains Y).X n => k.hom (ULift.up (1 : ℚ)))
    (SSet.ι_chainComplexMap_f (actualSingularSet X) (actualSingularSet Y)
      (TopCat.toSSet.map (TopCat.ofHom f)) rationalCoefficient.{u} sigma)
  exact h

/-- Naturality for the actual singular chain map of a same-universe continuous map. -/
theorem actualCup11_naturality
    (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (a b : Cochain Y 1) :
    let F := ((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj rationalCoefficient.{u}).map
      (TopCat.ofHom f)
    (actualCup11 Y a b).comp (F.f 2).hom =
      actualCup11 X (a.comp (F.f 1).hom) (b.comp (F.f 1).hom) := by
  let F := ((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj rationalCoefficient.{u}).map
    (TopCat.ofHom f)
  let k := TopCat.toSSet.map (TopCat.ofHom f)
  apply cochain_ext X 2
  intro sigma
  simp only [LinearMap.comp_apply, simplexChain_map, actualCup11_simplex]
  rw [← SSet.δ_naturality_apply k (2 : Fin 3) sigma,
    ← SSet.δ_naturality_apply k (0 : Fin 3) sigma]

end KnotHolonomy.ProofExecution20261021.Task0304ActualSingularCup11
