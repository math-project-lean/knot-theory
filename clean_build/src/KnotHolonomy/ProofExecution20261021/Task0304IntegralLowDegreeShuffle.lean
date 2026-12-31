import KnotHolonomy.Handoff20261011.IntegralTorusGaussCycle
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-!
Development source for the finite integral products needed by the SAME-ball
Gauss comparison. Native execution waits for Root model/contract registration
and resource admission. This file keeps the original integerCoefficient and
FIRST-X / SECOND-Y clock order. No general Eilenberg--Zilber equivalence is used.
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Convexity
open scoped Simplicial Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304IntegralLowDegreeShuffle
open KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Handoff20261011.IntegralTorusGaussCycle

abbrev Chains (X : Type u) [TopologicalSpace X] (n : ℕ) :=
  (chainComplexZ X).X n

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Recover the actual continuous representative of a singular simplex. -/
def simplexContinuous {n : ℕ} (sigma : (singularSet X) _⦋n⦌) :
    C(StdSimplex ℝ (Fin (n + 1)), X) :=
  TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌) sigma

@[simp] theorem simplexContinuous_singularSimplex {n : ℕ}
    (sigma : C(StdSimplex ℝ (Fin (n + 1)), X)) :
    simplexContinuous (singularSimplex sigma) = sigma :=
  (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌)).apply_symm_apply sigma

@[simp] theorem singularSimplex_simplexContinuous {n : ℕ}
    (sigma : (singularSet X) _⦋n⦌) :
    singularSimplex (simplexContinuous sigma) = sigma :=
  (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌)).symm_apply_apply sigma

/-- An arbitrary finite vertex map already supplies the required affine map. -/
def vertexSimplexMap {n p : ℕ} (l : Fin (n + 1) → Fin (p + 1)) :
    C(StdSimplex ℝ (Fin (n + 1)), StdSimplex ℝ (Fin (p + 1))) :=
  ⟨StdSimplex.map l, StdSimplex.continuous_map ℝ l⟩

/-- A shuffle simplex retains the same ordered pair of input simplices. -/
def productSimplex {n p q : ℕ}
    (l : Fin (n + 1) → Fin (p + 1)) (r : Fin (n + 1) → Fin (q + 1))
    (sigma : (singularSet X) _⦋p⦌) (tau : (singularSet Y) _⦋q⦌) :
    (singularSet (X × Y)) _⦋n⦌ :=
  singularSimplex (((simplexContinuous sigma).prodMap (simplexContinuous tau)).comp
    ((vertexSimplexMap l).prodMk (vertexSimplexMap r)))

@[simp] theorem productSimplex_apply {n p q : ℕ}
    (l : Fin (n + 1) → Fin (p + 1)) (r : Fin (n + 1) → Fin (q + 1))
    (sigma : (singularSet X) _⦋p⦌) (tau : (singularSet Y) _⦋q⦌)
    (z : StdSimplex ℝ (Fin (n + 1))) :
    simplexContinuous (productSimplex l r sigma tau) z =
      (simplexContinuous sigma (StdSimplex.map l z),
        simplexContinuous tau (StdSimplex.map r z)) := by
  rw [productSimplex, simplexContinuous_singularSimplex]
  rfl

/-- In particular, support lies in the same two input simplex images. -/
theorem productSimplex_mem_product_ranges {n p q : ℕ}
    (l : Fin (n + 1) → Fin (p + 1)) (r : Fin (n + 1) → Fin (q + 1))
    (sigma : (singularSet X) _⦋p⦌) (tau : (singularSet Y) _⦋q⦌)
    (z : StdSimplex ℝ (Fin (n + 1))) :
    simplexContinuous (productSimplex l r sigma tau) z ∈
      Set.range (simplexContinuous sigma) ×ˢ Set.range (simplexContinuous tau) := by
  rw [productSimplex_apply]
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- A face is composition of the two finite vertex maps with succAbove. -/
theorem productSimplex_face {n p q : ℕ}
    (l : Fin (n + 2) → Fin (p + 1)) (r : Fin (n + 2) → Fin (q + 1))
    (sigma : (singularSet X) _⦋p⦌) (tau : (singularSet Y) _⦋q⦌)
    (i : Fin (n + 2)) :
    (singularSet (X × Y)).δ i (productSimplex l r sigma tau) =
      productSimplex (l ∘ Fin.succAbove i) (r ∘ Fin.succAbove i) sigma tau := by
  rw [productSimplex, singularSimplex_face, productSimplex]
  apply congrArg singularSimplex
  apply ContinuousMap.ext
  intro z
  apply Prod.ext
  · apply congrArg (simplexContinuous sigma)
    change StdSimplex.map l (StdSimplex.map (Fin.succAbove i) z) = _
    exact StdSimplex.map_map z (Fin.succAbove i) l
  · apply congrArg (simplexContinuous tau)
    change StdSimplex.map r (StdSimplex.map (Fin.succAbove i) z) = _
    exact StdSimplex.map_map z (Fin.succAbove i) r

/-- Evaluate the actual coefficient summand on its original integer unit. -/
def unitChain {n : ℕ} (sigma : (singularSet X) _⦋n⦌) : Chains X n :=
  ((singularSet X).ιChainComplex (R := integerCoefficient.{u}) sigma).hom
    (ULift.up (1 : ℤ))

def left11 (k : Fin 2) : Fin 3 → Fin 2 :=
  ![![0, 1, 1], ![0, 0, 1]] k

def right11 (k : Fin 2) : Fin 3 → Fin 2 :=
  ![![0, 0, 1], ![0, 1, 1]] k

def sign11 : Fin 2 → ℤ := ![1, -1]

def left12 (k : Fin 3) : Fin 4 → Fin 2 :=
  ![![0, 1, 1, 1], ![0, 0, 1, 1], ![0, 0, 0, 1]] k

def right12 (k : Fin 3) : Fin 4 → Fin 3 :=
  ![![0, 0, 1, 2], ![0, 1, 1, 2], ![0, 1, 2, 2]] k

def left21 (k : Fin 3) : Fin 4 → Fin 3 :=
  ![![0, 1, 2, 2], ![0, 1, 1, 2], ![0, 0, 1, 2]] k

def right21 (k : Fin 3) : Fin 4 → Fin 2 :=
  ![![0, 0, 0, 1], ![0, 0, 1, 1], ![0, 1, 1, 1]] k

def sign12 : Fin 3 → ℤ := ![1, -1, 1]
def sign21 : Fin 3 → ℤ := ![1, -1, 1]

def left22 (k : Fin 6) : Fin 5 → Fin 3 :=
  ![![0, 1, 2, 2, 2], ![0, 1, 1, 2, 2], ![0, 1, 1, 1, 2],
    ![0, 0, 1, 2, 2], ![0, 0, 1, 1, 2], ![0, 0, 0, 1, 2]] k

def right22 (k : Fin 6) : Fin 5 → Fin 3 :=
  ![![0, 0, 0, 1, 2], ![0, 0, 1, 1, 2], ![0, 0, 1, 2, 2],
    ![0, 1, 1, 1, 2], ![0, 1, 1, 2, 2], ![0, 1, 2, 2, 2]] k

def sign22 : Fin 6 → ℤ := ![1, -1, 1, 1, -1, 1]

/-- Internal endpoint products needed by the mixed degree-three boundary formulas. -/
def genCross02 (sigma : (singularSet X) _⦋0⦌) (tau : (singularSet Y) _⦋2⦌) :
    Chains (X × Y) 2 := unitChain (productSimplex (fun _ => 0) id sigma tau)

def genCross20 (sigma : (singularSet X) _⦋2⦌) (tau : (singularSet Y) _⦋0⦌) :
    Chains (X × Y) 2 := unitChain (productSimplex id (fun _ => 0) sigma tau)

def genCross11 (sigma : (singularSet X) _⦋1⦌) (tau : (singularSet Y) _⦋1⦌) :
    Chains (X × Y) 2 :=
  ∑ k : Fin 2, sign11 k • unitChain (productSimplex (left11 k) (right11 k) sigma tau)

def genCross12 (sigma : (singularSet X) _⦋1⦌) (tau : (singularSet Y) _⦋2⦌) :
    Chains (X × Y) 3 :=
  ∑ k : Fin 3, sign12 k • unitChain (productSimplex (left12 k) (right12 k) sigma tau)

def genCross21 (sigma : (singularSet X) _⦋2⦌) (tau : (singularSet Y) _⦋1⦌) :
    Chains (X × Y) 3 :=
  ∑ k : Fin 3, sign21 k • unitChain (productSimplex (left21 k) (right21 k) sigma tau)

def genCross22 (sigma : (singularSet X) _⦋2⦌) (tau : (singularSet Y) _⦋2⦌) :
    Chains (X × Y) 4 :=
  ∑ k : Fin 6, sign22 k • unitChain (productSimplex (left22 k) (right22 k) sigma tau)


namespace Coproduct

open KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass

abbrev SimplexZ (X : Type u) [TopologicalSpace X] (n : ℕ) :=
  (singularSet X) _⦋n⦌

abbrev ChainZ (X : Type u) [TopologicalSpace X] (n : ℕ) : Type u :=
  (chainComplexZ X).X n

/-- The actual integer coefficient generator of a literal singular simplex. -/
def simplexUnit (X : Type u) [TopologicalSpace X] (n : ℕ)
    (σ : SimplexZ X n) : ChainZ X n :=
  ((singularSet X).ιChainComplex (R := integerCoefficient.{u}) σ).hom
    (ULift.up (1 : ℤ))

variable (X : Type u) [TopologicalSpace X] (n : ℕ)
variable {M : Type u} [AddCommGroup M] [Module ℤ M]

/-- Descend the simplex-indexed coefficient-summand maps through the ACTUAL
chain coproduct, using the unchanged ULift-integer coefficient. -/
def chainLiftZHom (f : SimplexZ X n → M) :
    (chainComplexZ X).X n ⟶ ModuleCat.of ℤ M :=
  ((singularSet X).isColimitChainComplexXCofan integerCoefficient.{u} n).desc
    (Cofan.mk (ModuleCat.of ℤ M) (fun σ : SimplexZ X n =>
      ModuleCat.ofHom ((LinearMap.toSpanSingleton ℤ M (f σ)).comp
        integerCoefficientLinearEquiv.{u}.toLinearMap)))

/-- The resulting ordinary integer-linear map on the original chain degree. -/
def chainLiftZ (f : SimplexZ X n → M) : ChainZ X n →ₗ[ℤ] M :=
  (chainLiftZHom X n f).hom

/-- The coproduct desc has the prescribed map on EACH actual summand. -/
theorem chainLiftZHom_ι (f : SimplexZ X n → M) (σ : SimplexZ X n) :
    (singularSet X).ιChainComplex (R := integerCoefficient.{u}) σ ≫
        chainLiftZHom X n f =
      ModuleCat.ofHom ((LinearMap.toSpanSingleton ℤ M (f σ)).comp
        integerCoefficientLinearEquiv.{u}.toLinearMap) := by
  exact ((singularSet X).isColimitChainComplexXCofan integerCoefficient.{u} n).fac
    (Cofan.mk (ModuleCat.of ℤ M) (fun τ : SimplexZ X n =>
      ModuleCat.ofHom ((LinearMap.toSpanSingleton ℤ M (f τ)).comp
        integerCoefficientLinearEquiv.{u}.toLinearMap))) ⟨σ⟩

/-- Evaluation at coefficient up(1) is literally the supplied simplex value. -/
theorem chainLiftZ_simplexUnit (f : SimplexZ X n → M) (σ : SimplexZ X n) :
    chainLiftZ X n f (simplexUnit X n σ) = f σ := by
  have h := ConcreteCategory.congr_hom (chainLiftZHom_ι X n f σ)
    (ULift.up (1 : ℤ))
  change chainLiftZ X n f (simplexUnit X n σ) =
    (LinearMap.toSpanSingleton ℤ M (f σ))
      (integerCoefficientLinearEquiv.{u} (ULift.up (1 : ℤ))) at h
  change chainLiftZ X n f (simplexUnit X n σ) =
    (LinearMap.toSpanSingleton ℤ M (f σ)) (1 : ℤ) at h
  simpa only [LinearMap.toSpanSingleton_apply_one] using h

/-- Bilinear extension from actual simplex-pair values, by TWO integer
coproduct descs. There is no tensor-total, field, or rationalization input. -/
def bilinearFromSimplexPairs
    (Y : Type u) [TopologicalSpace Y] (q : ℕ)
    (f : SimplexZ X n → SimplexZ Y q → M) :
    ChainZ X n →ₗ[ℤ] ChainZ Y q →ₗ[ℤ] M :=
  chainLiftZ X n (fun σ => chainLiftZ Y q (f σ))

/-- Both generator clocks and the coefficient up(1) are retained exactly. -/
theorem bilinearFromSimplexPairs_simplexUnit
    (Y : Type u) [TopologicalSpace Y] (q : ℕ)
    (f : SimplexZ X n → SimplexZ Y q → M)
    (σ : SimplexZ X n) (τ : SimplexZ Y q) :
    bilinearFromSimplexPairs X n Y q f
      (simplexUnit X n σ) (simplexUnit Y q τ) = f σ τ := by
  simp only [bilinearFromSimplexPairs, chainLiftZ_simplexUnit]

/-- Every coefficient in a fixed summand is an integer multiple of its up(1)
value. This is the rank-one coefficient fact used by the ext principles. -/
theorem simplexCoefficient_eq_smul_unit (σ : SimplexZ X n)
    (z : integerCoefficient.{u}) :
    ((singularSet X).ιChainComplex (R := integerCoefficient.{u}) σ).hom z =
      integerCoefficientLinearEquiv.{u} z • simplexUnit X n σ := by
  have hz : z = integerCoefficientLinearEquiv.{u} z •
      (ULift.up (1 : ℤ) : integerCoefficient.{u}) := by
    apply integerCoefficientLinearEquiv.{u}.injective
    change z.down = z.down * (1 : ℤ)
    simp only [mul_one]
  calc
    ((singularSet X).ιChainComplex (R := integerCoefficient.{u}) σ).hom z =
        ((singularSet X).ιChainComplex (R := integerCoefficient.{u}) σ).hom
          (integerCoefficientLinearEquiv.{u} z • (ULift.up (1 : ℤ))) :=
      congrArg
        (((singularSet X).ιChainComplex (R := integerCoefficient.{u}) σ).hom) hz
    _ = integerCoefficientLinearEquiv.{u} z • simplexUnit X n σ := by
      rw [map_zsmul]
      rfl

/-- An integer-linear map from the actual chain degree is determined by its
values on simplexUnit, proved through the actual coproduct hom-ext theorem. -/
theorem chainLinearMap_ext {g h : ChainZ X n →ₗ[ℤ] M}
    (hu : ∀ σ : SimplexZ X n,
      g (simplexUnit X n σ) = h (simplexUnit X n σ)) : g = h := by
  have hm :
      (ModuleCat.ofHom g : (chainComplexZ X).X n ⟶ ModuleCat.of ℤ M) =
        ModuleCat.ofHom h := by
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change g (((singularSet X).ιChainComplex
      (R := integerCoefficient.{u}) σ).hom z) =
      h (((singularSet X).ιChainComplex
        (R := integerCoefficient.{u}) σ).hom z)
    calc
      g (((singularSet X).ιChainComplex
          (R := integerCoefficient.{u}) σ).hom z) =
          integerCoefficientLinearEquiv.{u} z • g (simplexUnit X n σ) := by
        rw [simplexCoefficient_eq_smul_unit, map_zsmul]
      _ = integerCoefficientLinearEquiv.{u} z • h (simplexUnit X n σ) :=
        congrArg (fun m : M => integerCoefficientLinearEquiv.{u} z • m) (hu σ)
      _ = h (((singularSet X).ιChainComplex
          (R := integerCoefficient.{u}) σ).hom z) := by
        rw [simplexCoefficient_eq_smul_unit, map_zsmul]
  exact congrArg
    (fun f : (chainComplexZ X).X n ⟶ ModuleCat.of ℤ M => f.hom) hm

/-- Uniqueness of the actual coproduct extension from its up(1) values. -/
theorem chainLiftZ_unique (f : SimplexZ X n → M) (g : ChainZ X n →ₗ[ℤ] M)
    (hg : ∀ σ : SimplexZ X n, g (simplexUnit X n σ) = f σ) :
    g = chainLiftZ X n f := by
  apply chainLinearMap_ext X n
  intro σ
  exact (hg σ).trans (chainLiftZ_simplexUnit X n f σ).symm

/-- A bilinear map is determined by its values on all actual simplex pairs. -/
theorem bilinear_ext_on_simplexUnits
    (Y : Type u) [TopologicalSpace Y] (q : ℕ)
    {g h : ChainZ X n →ₗ[ℤ] ChainZ Y q →ₗ[ℤ] M}
    (hu : ∀ (σ : SimplexZ X n) (τ : SimplexZ Y q),
      g (simplexUnit X n σ) (simplexUnit Y q τ) =
        h (simplexUnit X n σ) (simplexUnit Y q τ)) : g = h := by
  apply chainLinearMap_ext X n
  intro σ
  apply chainLinearMap_ext Y q
  intro τ
  exact hu σ τ

/-- Uniqueness of the double coproduct extension, without a tensor complex. -/
theorem bilinearFromSimplexPairs_unique
    (Y : Type u) [TopologicalSpace Y] (q : ℕ)
    (f : SimplexZ X n → SimplexZ Y q → M)
    (g : ChainZ X n →ₗ[ℤ] ChainZ Y q →ₗ[ℤ] M)
    (hg : ∀ (σ : SimplexZ X n) (τ : SimplexZ Y q),
      g (simplexUnit X n σ) (simplexUnit Y q τ) = f σ τ) :
    g = bilinearFromSimplexPairs X n Y q f := by
  apply bilinear_ext_on_simplexUnits X n Y q
  intro σ τ
  exact (hg σ τ).trans
    (bilinearFromSimplexPairs_simplexUnit X n Y q f σ τ).symm


end Coproduct

namespace Faces1221


/-- FIRST clock is horizontal; SECOND clock is vertical. -/
def left11 : Fin 2 → Fin 3 → Fin 2 := ![![0, 1, 1], ![0, 0, 1]]
def right11 : Fin 2 → Fin 3 → Fin 2 := ![![0, 0, 1], ![0, 1, 1]]
def left12 : Fin 3 → Fin 4 → Fin 2 := ![![0, 1, 1, 1], ![0, 0, 1, 1], ![0, 0, 0, 1]]
def right12 : Fin 3 → Fin 4 → Fin 3 := ![![0, 0, 1, 2], ![0, 1, 1, 2], ![0, 1, 2, 2]]
def left21 : Fin 3 → Fin 4 → Fin 3 := ![![0, 1, 2, 2], ![0, 1, 1, 2], ![0, 0, 1, 2]]
def right21 : Fin 3 → Fin 4 → Fin 2 := ![![0, 0, 0, 1], ![0, 0, 1, 1], ![0, 1, 1, 1]]
def sign3 : Fin 3 → ℤ := ![1, -1, 1]

abbrev FacePair12 := (Fin 3 → Fin 2) × (Fin 3 → Fin 3)
abbrev FacePair21 := (Fin 3 → Fin 3) × (Fin 3 → Fin 2)

def facePair12 (k : Fin 3) (i : Fin 4) : FacePair12 :=
  (left12 k ∘ Fin.succAbove i, right12 k ∘ Fin.succAbove i)
def facePair21 (k : Fin 3) (i : Fin 4) : FacePair21 :=
  (left21 k ∘ Fin.succAbove i, right21 k ∘ Fin.succAbove i)

/-- A face of the first input edge, followed by the unique (0,2) shuffle. -/
def xFace12 (i : Fin 2) : FacePair12 :=
  (Fin.succAbove i ∘ (fun _ : Fin 3 => (0 : Fin 1)), id)
/-- A face of the second input triangle, followed by HV or VH. -/
def yFace12 (j : Fin 3) (k : Fin 2) : FacePair12 :=
  (left11 k, Fin.succAbove j ∘ right11 k)
/-- A face of the first input triangle, followed by HV or VH. -/
def xFace21 (j : Fin 3) (k : Fin 2) : FacePair21 :=
  (Fin.succAbove j ∘ left11 k, right11 k)
/-- A face of the second input edge, followed by the unique (2,0) shuffle. -/
def yFace21 (i : Fin 2) : FacePair21 :=
  (id, Fin.succAbove i ∘ (fun _ : Fin 3 => (0 : Fin 1)))

-- Each proof below is an equality of the actual finite vertex maps.
-- StdSimplex.map_comp transports it to an equality of continuous simplex maps.

theorem face12_00 : facePair12 0 0 = xFace12 0 := by
  apply Prod.ext <;> funext a <;> fin_cases a <;> rfl
theorem face12_02 : facePair12 0 2 = yFace12 1 0 := by
  apply Prod.ext <;> funext a <;> fin_cases a <;> rfl
theorem face12_03 : facePair12 0 3 = yFace12 2 0 := by
  apply Prod.ext <;> funext a <;> fin_cases a <;> rfl
theorem face12_10 : facePair12 1 0 = yFace12 0 0 := by
  apply Prod.ext <;> funext a <;> fin_cases a <;> rfl
theorem face12_13 : facePair12 1 3 = yFace12 2 1 := by
  apply Prod.ext <;> funext a <;> fin_cases a <;> rfl
theorem face12_20 : facePair12 2 0 = yFace12 0 1 := by
  apply Prod.ext <;> funext a <;> fin_cases a <;> rfl
theorem face12_21 : facePair12 2 1 = yFace12 1 1 := by
  apply Prod.ext <;> funext a <;> fin_cases a <;> rfl
theorem face12_23 : facePair12 2 3 = xFace12 1 := by
  apply Prod.ext <;> funext a <;> fin_cases a <;> rfl

theorem internal12_01 : facePair12 0 1 = facePair12 1 1 := by
  apply Prod.ext <;> funext a <;> fin_cases a <;> rfl
theorem internal12_12 : facePair12 1 2 = facePair12 2 2 := by
  apply Prod.ext <;> funext a <;> fin_cases a <;> rfl

theorem face21_00 : facePair21 0 0 = xFace21 0 0 := by
  apply Prod.ext <;> funext a <;> fin_cases a <;> rfl
theorem face21_01 : facePair21 0 1 = xFace21 1 0 := by
  apply Prod.ext <;> funext a <;> fin_cases a <;> rfl
theorem face21_03 : facePair21 0 3 = yFace21 1 := by
  apply Prod.ext <;> funext a <;> fin_cases a <;> rfl
theorem face21_10 : facePair21 1 0 = xFace21 0 1 := by
  apply Prod.ext <;> funext a <;> fin_cases a <;> rfl
theorem face21_13 : facePair21 1 3 = xFace21 2 0 := by
  apply Prod.ext <;> funext a <;> fin_cases a <;> rfl
theorem face21_20 : facePair21 2 0 = yFace21 0 := by
  apply Prod.ext <;> funext a <;> fin_cases a <;> rfl
theorem face21_22 : facePair21 2 2 = xFace21 1 1 := by
  apply Prod.ext <;> funext a <;> fin_cases a <;> rfl
theorem face21_23 : facePair21 2 3 = xFace21 2 1 := by
  apply Prod.ext <;> funext a <;> fin_cases a <;> rfl

theorem internal21_02 : facePair21 0 2 = facePair21 1 2 := by
  apply Prod.ext <;> funext a <;> fin_cases a <;> rfl
theorem internal21_11 : facePair21 1 1 = facePair21 2 1 := by
  apply Prod.ext <;> funext a <;> fin_cases a <;> rfl

/-- Actual signed finite cancellation, before any singular-simplex interpretation.
G will be the original integral unit generator of productSimplex. -/
theorem signed_faces12 {M : Type*} [AddCommGroup M] (G : FacePair12 → M) :
    (∑ k : Fin 3, sign3 k •
      (∑ i : Fin 4, (-1 : ℤ) ^ i.val • G (facePair12 k i))) =
      (G (xFace12 0) - G (xFace12 1)) -
        (∑ j : Fin 3, (-1 : ℤ) ^ j.val •
          (G (yFace12 j 0) - G (yFace12 j 1))) := by
  simp only [Fin.sum_univ_succ]
  norm_num [sign3]
  rw [face12_00, face12_02, face12_03, face12_10, face12_13,
    face12_20, face12_21, face12_23, internal12_01, internal12_12]
  abel

/-- The corresponding mixed identity has a plus on the second input boundary. -/
theorem signed_faces21 {M : Type*} [AddCommGroup M] (G : FacePair21 → M) :
    (∑ k : Fin 3, sign3 k •
      (∑ i : Fin 4, (-1 : ℤ) ^ i.val • G (facePair21 k i))) =
      (∑ j : Fin 3, (-1 : ℤ) ^ j.val •
        (G (xFace21 j 0) - G (xFace21 j 1))) +
      (G (yFace21 0) - G (yFace21 1)) := by
  simp only [Fin.sum_univ_succ]
  norm_num [sign3]
  rw [face21_00, face21_01, face21_03, face21_10, face21_13,
    face21_20, face21_22, face21_23, internal21_02, internal21_11]
  abel


end Faces1221

namespace Faces22


/-- HHVV, HVHV, HVVH, VHHV, VHVH, VVHH, in that order. -/
def left22 : Fin 6 → Fin 5 → Fin 3 :=
  ![![0, 1, 2, 2, 2], ![0, 1, 1, 2, 2], ![0, 1, 1, 1, 2],
    ![0, 0, 1, 2, 2], ![0, 0, 1, 1, 2], ![0, 0, 0, 1, 2]]

def right22 : Fin 6 → Fin 5 → Fin 3 :=
  ![![0, 0, 0, 1, 2], ![0, 0, 1, 1, 2], ![0, 0, 1, 2, 2],
    ![0, 1, 1, 1, 2], ![0, 1, 1, 2, 2], ![0, 1, 2, 2, 2]]

/-- HVV, VHV, VVH. -/
def left12 : Fin 3 → Fin 4 → Fin 2 :=
  ![![0, 1, 1, 1], ![0, 0, 1, 1], ![0, 0, 0, 1]]

def right12 : Fin 3 → Fin 4 → Fin 3 :=
  ![![0, 0, 1, 2], ![0, 1, 1, 2], ![0, 1, 2, 2]]

/-- HHV, HVH, VHH. -/
def left21 : Fin 3 → Fin 4 → Fin 3 :=
  ![![0, 1, 2, 2], ![0, 1, 1, 2], ![0, 0, 1, 2]]

def right21 : Fin 3 → Fin 4 → Fin 2 :=
  ![![0, 0, 0, 1], ![0, 0, 1, 1], ![0, 1, 1, 1]]

def sign22 : Fin 6 → ℤ := ![1, -1, 1, 1, -1, 1]
def sign12 : Fin 3 → ℤ := ![1, -1, 1]
def sign21 : Fin 3 → ℤ := ![1, -1, 1]

/-- Nine external X faces: simplex, removed domain vertex, removed X vertex,
then the remaining (1,2) shuffle. -/
def xS : Fin 9 → Fin 6 := ![0, 0, 1, 2, 2, 3, 4, 5, 5]
def xI : Fin 9 → Fin 5 := ![0, 1, 0, 0, 4, 2, 4, 3, 4]
def xJ : Fin 9 → Fin 3 := ![0, 1, 0, 0, 2, 1, 2, 1, 2]
def xK : Fin 9 → Fin 3 := ![0, 0, 1, 2, 0, 1, 1, 2, 2]

/-- Nine external Y faces, with the remaining (2,1) shuffle. -/
def yS : Fin 9 → Fin 6 := ![0, 0, 1, 2, 3, 3, 4, 5, 5]
def yI : Fin 9 → Fin 5 := ![3, 4, 4, 2, 0, 4, 0, 0, 1]
def yJ : Fin 9 → Fin 3 := ![1, 2, 2, 1, 0, 2, 0, 0, 1]
def yK : Fin 9 → Fin 3 := ![0, 0, 1, 1, 0, 2, 1, 2, 2]

/-- Six interior pairs, sharing the same removed-domain-vertex index. -/
def pairS : Fin 6 → Fin 6 := ![0, 1, 1, 2, 3, 4]
def pairT : Fin 6 → Fin 6 := ![1, 2, 3, 4, 4, 5]
def pairI : Fin 6 → Fin 5 := ![2, 3, 1, 1, 3, 2]

/-- These two function equations give each external X face after map_comp. -/
theorem x_left (k : Fin 9) :
    left22 (xS k) ∘ Fin.succAbove (xI k) =
      Fin.succAbove (xJ k) ∘ left12 (xK k) := by
  funext z
  fin_cases k <;> fin_cases z <;> decide

theorem x_right (k : Fin 9) :
    right22 (xS k) ∘ Fin.succAbove (xI k) = right12 (xK k) := by
  funext z
  fin_cases k <;> fin_cases z <;> decide

/-- These give each external Y face. -/
theorem y_left (k : Fin 9) :
    left22 (yS k) ∘ Fin.succAbove (yI k) = left21 (yK k) := by
  funext z
  fin_cases k <;> fin_cases z <;> decide

theorem y_right (k : Fin 9) :
    right22 (yS k) ∘ Fin.succAbove (yI k) =
      Fin.succAbove (yJ k) ∘ right21 (yK k) := by
  funext z
  fin_cases k <;> fin_cases z <;> decide

/-- The two interior faces have literally equal product-vertex functions. -/
theorem pair_left (k : Fin 6) :
    left22 (pairS k) ∘ Fin.succAbove (pairI k) =
      left22 (pairT k) ∘ Fin.succAbove (pairI k) := by
  funext z
  fin_cases k <;> fin_cases z <;> decide

theorem pair_right (k : Fin 6) :
    right22 (pairS k) ∘ Fin.succAbove (pairI k) =
      right22 (pairT k) ∘ Fin.succAbove (pairI k) := by
  funext z
  fin_cases k <;> fin_cases z <;> decide

theorem x_sign (k : Fin 9) :
    sign22 (xS k) * (-1 : ℤ) ^ (xI k).val =
      (-1 : ℤ) ^ (xJ k).val * sign12 (xK k) := by
  fin_cases k <;> decide

theorem y_sign (k : Fin 9) :
    sign22 (yS k) * (-1 : ℤ) ^ (yI k).val =
      (-1 : ℤ) ^ (yJ k).val * sign21 (yK k) := by
  fin_cases k <;> decide

theorem pair_sign (k : Fin 6) :
    sign22 (pairS k) * (-1 : ℤ) ^ (pairI k).val =
      -(sign22 (pairT k) * (-1 : ℤ) ^ (pairI k).val) := by
  fin_cases k <;> decide

/-- Exhaustiveness only; the consumer can use direct finite expansion and abel
rather than introducing an all-dimensional shuffle permutation theorem. -/
theorem face_coverage (s : Fin 6) (i : Fin 5) :
    (∃ k : Fin 9, s = xS k ∧ i = xI k) ∨
    (∃ k : Fin 9, s = yS k ∧ i = yI k) ∨
    (∃ k : Fin 6, s = pairS k ∧ i = pairI k) ∨
    (∃ k : Fin 6, s = pairT k ∧ i = pairI k) := by
  fin_cases s <;> fin_cases i <;> decide


open scoped BigOperators

/-- The fixed signed (2,2) face sum, with no all-dimensional shuffle theory.
Only the already supplied vertex-function equalities are used here. -/
theorem signed_faces22 {M : Type*} [AddCommGroup M]
    (G : ((Fin 4 → Fin 3) × (Fin 4 → Fin 3)) → M) :
    (∑ s : Fin 6, sign22 s •
      ∑ i : Fin 5, (-1 : ℤ) ^ i.val •
        G (left22 s ∘ Fin.succAbove i, right22 s ∘ Fin.succAbove i)) =
      (∑ j : Fin 3, (-1 : ℤ) ^ j.val •
        ∑ k : Fin 3, sign12 k •
          G (Fin.succAbove j ∘ left12 k, right12 k)) +
      (∑ j : Fin 3, (-1 : ℤ) ^ j.val •
        ∑ k : Fin 3, sign21 k •
          G (left21 k, Fin.succAbove j ∘ right21 k)) := by
  have hx (k : Fin 9) :
      G (left22 (xS k) ∘ Fin.succAbove (xI k),
          right22 (xS k) ∘ Fin.succAbove (xI k)) =
        G (Fin.succAbove (xJ k) ∘ left12 (xK k), right12 (xK k)) :=
    congrArg G (Prod.ext (x_left k) (x_right k))
  have hy (k : Fin 9) :
      G (left22 (yS k) ∘ Fin.succAbove (yI k),
          right22 (yS k) ∘ Fin.succAbove (yI k)) =
        G (left21 (yK k), Fin.succAbove (yJ k) ∘ right21 (yK k)) :=
    congrArg G (Prod.ext (y_left k) (y_right k))
  have hc (k : Fin 6) :
      G (left22 (pairS k) ∘ Fin.succAbove (pairI k),
          right22 (pairS k) ∘ Fin.succAbove (pairI k)) =
        G (left22 (pairT k) ∘ Fin.succAbove (pairI k),
          right22 (pairT k) ∘ Fin.succAbove (pairI k)) :=
    congrArg G (Prod.ext (pair_left k) (pair_right k))
  have hx0 := hx (0 : Fin 9)
  norm_num [xS, xI, xJ, xK] at hx0
  have hx1 := hx (1 : Fin 9)
  norm_num [xS, xI, xJ, xK] at hx1
  have hx2 := hx (2 : Fin 9)
  norm_num [xS, xI, xJ, xK] at hx2
  have hx3 := hx (3 : Fin 9)
  norm_num [xS, xI, xJ, xK] at hx3
  have hx4 := hx (4 : Fin 9)
  norm_num [xS, xI, xJ, xK] at hx4
  have hx5 := hx (5 : Fin 9)
  norm_num [xS, xI, xJ, xK] at hx5
  have hx6 := hx (6 : Fin 9)
  norm_num [xS, xI, xJ, xK] at hx6
  have hx7 := hx (7 : Fin 9)
  norm_num [xS, xI, xJ, xK] at hx7
  have hx8 := hx (8 : Fin 9)
  norm_num [xS, xI, xJ, xK] at hx8
  have hy0 := hy (0 : Fin 9)
  norm_num [yS, yI, yJ, yK] at hy0
  have hy1 := hy (1 : Fin 9)
  norm_num [yS, yI, yJ, yK] at hy1
  have hy2 := hy (2 : Fin 9)
  norm_num [yS, yI, yJ, yK] at hy2
  have hy3 := hy (3 : Fin 9)
  norm_num [yS, yI, yJ, yK] at hy3
  have hy4 := hy (4 : Fin 9)
  norm_num [yS, yI, yJ, yK] at hy4
  have hy5 := hy (5 : Fin 9)
  norm_num [yS, yI, yJ, yK] at hy5
  have hy6 := hy (6 : Fin 9)
  norm_num [yS, yI, yJ, yK] at hy6
  have hy7 := hy (7 : Fin 9)
  norm_num [yS, yI, yJ, yK] at hy7
  have hy8 := hy (8 : Fin 9)
  norm_num [yS, yI, yJ, yK] at hy8
  have hc0 := hc (0 : Fin 6)
  norm_num [pairS, pairT, pairI] at hc0
  have hc1 := hc (1 : Fin 6)
  norm_num [pairS, pairT, pairI] at hc1
  have hc2 := hc (2 : Fin 6)
  norm_num [pairS, pairT, pairI] at hc2
  have hc3 := hc (3 : Fin 6)
  norm_num [pairS, pairT, pairI] at hc3
  have hc4 := hc (4 : Fin 6)
  norm_num [pairS, pairT, pairI] at hc4
  have hc5 := hc (5 : Fin 6)
  norm_num [pairS, pairT, pairI] at hc5
  norm_num [Fin.sum_univ_succ, sign22, sign12, sign21, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8, hc0, hc1, hc2, hc3, hc4, hc5] <;> abel


end Faces22

/-- The original differential, used as an ordinary integer-linear map. -/
def boundary (X : Type u) [TopologicalSpace X] (n : ℕ) :
    Chains X (n + 1) →ₗ[ℤ] Chains X n :=
  ((chainComplexZ X).d (n + 1) n).hom

/-- Generator boundary with the original integer alternating signs. -/
theorem boundary_unitChain {n : ℕ} (sigma : (singularSet X) _⦋n + 1⦌) :
    boundary X n (unitChain sigma) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        unitChain ((singularSet X).δ i sigma) := by
  have h := ConcreteCategory.congr_hom
    ((singularSet X).ιChainComplex_d (R := integerCoefficient.{u}) sigma)
    (ULift.up (1 : ℤ))
  simpa only [boundary, unitChain, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_smul,
    LinearMap.smul_apply] using h

/-- The actual representative of an input face is literal face precomposition. -/
theorem simplexContinuous_face {n : ℕ}
    (sigma : (singularSet X) _⦋n + 1⦌) (i : Fin (n + 2)) :
    simplexContinuous ((singularSet X).δ i sigma) =
      (simplexContinuous sigma).comp (faceMap i) := by
  apply (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌)).symm.injective
  change singularSimplex (simplexContinuous ((singularSet X).δ i sigma)) =
    singularSimplex ((simplexContinuous sigma).comp (faceMap i))
  rw [singularSimplex_simplexContinuous, ← singularSimplex_face,
    singularSimplex_simplexContinuous]

/-- The first input face is composition on the FIRST finite vertex function. -/
theorem productSimplex_left_face {n p q : ℕ}
    (l : Fin (n + 1) → Fin (p + 1)) (r : Fin (n + 1) → Fin (q + 1))
    (sigma : (singularSet X) _⦋p + 1⦌) (tau : (singularSet Y) _⦋q⦌)
    (i : Fin (p + 2)) :
    productSimplex (Fin.succAbove i ∘ l) r sigma tau =
      productSimplex l r ((singularSet X).δ i sigma) tau := by
  apply (TopCat.toSSetObjEquiv (TopCat.of (X × Y)) (Opposite.op ⦋n⦌)).injective
  change simplexContinuous _ = simplexContinuous _
  apply ContinuousMap.ext
  intro z
  rw [productSimplex_apply, productSimplex_apply, simplexContinuous_face]
  apply Prod.ext
  · exact congrArg (simplexContinuous sigma) (StdSimplex.map_comp z l (Fin.succAbove i))
  · rfl

/-- The second input face is composition on the SECOND finite vertex function. -/
theorem productSimplex_right_face {n p q : ℕ}
    (l : Fin (n + 1) → Fin (p + 1)) (r : Fin (n + 1) → Fin (q + 1))
    (sigma : (singularSet X) _⦋p⦌) (tau : (singularSet Y) _⦋q + 1⦌)
    (i : Fin (q + 2)) :
    productSimplex l (Fin.succAbove i ∘ r) sigma tau =
      productSimplex l r sigma ((singularSet Y).δ i tau) := by
  apply (TopCat.toSSetObjEquiv (TopCat.of (X × Y)) (Opposite.op ⦋n⦌)).injective
  change simplexContinuous _ = simplexContinuous _
  apply ContinuousMap.ext
  intro z
  rw [productSimplex_apply, productSimplex_apply, simplexContinuous_face]
  apply Prod.ext
  · rfl
  · exact congrArg (simplexContinuous tau) (StdSimplex.map_comp z r (Fin.succAbove i))

/-- Only the (0,2) and (2,0) internal endpoint products are required. -/
private def cross02 : Chains X 0 →ₗ[ℤ] Chains Y 2 →ₗ[ℤ] Chains (X × Y) 2 :=
  Coproduct.bilinearFromSimplexPairs X 0 Y 2 genCross02

private def cross20 : Chains X 2 →ₗ[ℤ] Chains Y 0 →ₗ[ℤ] Chains (X × Y) 2 :=
  Coproduct.bilinearFromSimplexPairs X 2 Y 0 genCross20

def cross11 : Chains X 1 →ₗ[ℤ] Chains Y 1 →ₗ[ℤ] Chains (X × Y) 2 :=
  Coproduct.bilinearFromSimplexPairs X 1 Y 1 genCross11

def cross12 : Chains X 1 →ₗ[ℤ] Chains Y 2 →ₗ[ℤ] Chains (X × Y) 3 :=
  Coproduct.bilinearFromSimplexPairs X 1 Y 2 genCross12

def cross21 : Chains X 2 →ₗ[ℤ] Chains Y 1 →ₗ[ℤ] Chains (X × Y) 3 :=
  Coproduct.bilinearFromSimplexPairs X 2 Y 1 genCross21

def cross22 : Chains X 2 →ₗ[ℤ] Chains Y 2 →ₗ[ℤ] Chains (X × Y) 4 :=
  Coproduct.bilinearFromSimplexPairs X 2 Y 2 genCross22

private theorem cross02_unit (sigma : (singularSet X) _⦋0⦌)
    (tau : (singularSet Y) _⦋2⦌) :
    cross02 (unitChain sigma) (unitChain tau) = genCross02 sigma tau := by
  exact Coproduct.bilinearFromSimplexPairs_simplexUnit X 0 Y 2 genCross02 sigma tau

private theorem cross20_unit (sigma : (singularSet X) _⦋2⦌)
    (tau : (singularSet Y) _⦋0⦌) :
    cross20 (unitChain sigma) (unitChain tau) = genCross20 sigma tau := by
  exact Coproduct.bilinearFromSimplexPairs_simplexUnit X 2 Y 0 genCross20 sigma tau

@[simp] theorem cross11_unit (sigma : (singularSet X) _⦋1⦌)
    (tau : (singularSet Y) _⦋1⦌) :
    cross11 (unitChain sigma) (unitChain tau) = genCross11 sigma tau := by
  exact Coproduct.bilinearFromSimplexPairs_simplexUnit X 1 Y 1 genCross11 sigma tau

@[simp] theorem cross12_unit (sigma : (singularSet X) _⦋1⦌)
    (tau : (singularSet Y) _⦋2⦌) :
    cross12 (unitChain sigma) (unitChain tau) = genCross12 sigma tau := by
  exact Coproduct.bilinearFromSimplexPairs_simplexUnit X 1 Y 2 genCross12 sigma tau

@[simp] theorem cross21_unit (sigma : (singularSet X) _⦋2⦌)
    (tau : (singularSet Y) _⦋1⦌) :
    cross21 (unitChain sigma) (unitChain tau) = genCross21 sigma tau := by
  exact Coproduct.bilinearFromSimplexPairs_simplexUnit X 2 Y 1 genCross21 sigma tau

@[simp] theorem cross22_unit (sigma : (singularSet X) _⦋2⦌)
    (tau : (singularSet Y) _⦋2⦌) :
    cross22 (unitChain sigma) (unitChain tau) = genCross22 sigma tau := by
  exact Coproduct.bilinearFromSimplexPairs_simplexUnit X 2 Y 2 genCross22 sigma tau

/-- The signed twelve-face identity for the FIRST-edge/SECOND-triangle product. -/
theorem genCross12_boundary (sigma : (singularSet X) _⦋1⦌)
    (tau : (singularSet Y) _⦋2⦌) :
    boundary (X × Y) 2 (genCross12 sigma tau) =
      (genCross02 ((singularSet X).δ 0 sigma) tau -
        genCross02 ((singularSet X).δ 1 sigma) tau) -
      ∑ j : Fin 3, (-1 : ℤ) ^ j.val • genCross11 sigma ((singularSet Y).δ j tau) := by
  simp only [genCross12, map_sum, map_zsmul, boundary_unitChain, productSimplex_face]
  let G : Faces1221.FacePair12 → Chains (X × Y) 2 :=
    fun f => unitChain (productSimplex f.1 f.2 sigma tau)
  have h := Faces1221.signed_faces12 G
  simpa only [G, Faces1221.facePair12, Faces1221.xFace12, Faces1221.yFace12,
    productSimplex_left_face, productSimplex_right_face, genCross02, genCross11,
    Fin.sum_univ_two, sign11, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_smul, one_zsmul, neg_one_smul, neg_one_zsmul, sub_eq_add_neg,
    sign12, sign21, left11, right11, left12, right12, left21, right21,
    Faces1221.sign3, Faces1221.left11, Faces1221.right11,
    Faces1221.left12, Faces1221.right12, Faces1221.left21, Faces1221.right21,
    Int.cast_smul_eq_zsmul, Int.cast_id] using h

/-- The signed twelve-face identity for the FIRST-triangle/SECOND-edge product. -/
theorem genCross21_boundary (sigma : (singularSet X) _⦋2⦌)
    (tau : (singularSet Y) _⦋1⦌) :
    boundary (X × Y) 2 (genCross21 sigma tau) =
      (∑ j : Fin 3, (-1 : ℤ) ^ j.val • genCross11 ((singularSet X).δ j sigma) tau) +
      (genCross20 sigma ((singularSet Y).δ 0 tau) -
        genCross20 sigma ((singularSet Y).δ 1 tau)) := by
  simp only [genCross21, map_sum, map_zsmul, boundary_unitChain, productSimplex_face]
  let G : Faces1221.FacePair21 → Chains (X × Y) 2 :=
    fun f => unitChain (productSimplex f.1 f.2 sigma tau)
  have h := Faces1221.signed_faces21 G
  simpa only [G, Faces1221.facePair21, Faces1221.xFace21, Faces1221.yFace21,
    productSimplex_left_face, productSimplex_right_face, genCross20, genCross11,
    Fin.sum_univ_two, sign11, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_smul, one_zsmul, neg_one_smul, neg_one_zsmul, sub_eq_add_neg,
    sign12, sign21, left11, right11, left12, right12, left21, right21,
    Faces1221.sign3, Faces1221.left11, Faces1221.right11,
    Faces1221.left12, Faces1221.right12, Faces1221.left21, Faces1221.right21,
    Int.cast_smul_eq_zsmul, Int.cast_id] using h

/-- The signed thirty-face identity for the two-triangle product. -/
theorem genCross22_boundary (sigma : (singularSet X) _⦋2⦌)
    (tau : (singularSet Y) _⦋2⦌) :
    boundary (X × Y) 3 (genCross22 sigma tau) =
      (∑ j : Fin 3, (-1 : ℤ) ^ j.val • genCross12 ((singularSet X).δ j sigma) tau) +
      (∑ j : Fin 3, (-1 : ℤ) ^ j.val • genCross21 sigma ((singularSet Y).δ j tau)) := by
  simp only [genCross22, map_sum, map_zsmul, boundary_unitChain, productSimplex_face]
  let G : (Fin 4 → Fin 3) × (Fin 4 → Fin 3) → Chains (X × Y) 3 :=
    fun f => unitChain (productSimplex f.1 f.2 sigma tau)
  have h := Faces22.signed_faces22 G
  simpa only [G, productSimplex_left_face, productSimplex_right_face,
    genCross12, genCross21, sign12, sign21, sign22,
    left12, right12, left21, right21, left22, right22,
    Faces22.sign12, Faces22.sign21, Faces22.sign22,
    Faces22.left12, Faces22.right12, Faces22.left21, Faces22.right21,
    Faces22.left22, Faces22.right22, Int.cast_smul_eq_zsmul, Int.cast_id] using h

section LinearCompositions
variable {A B C D : Type u}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  [Module ℤ A] [Module ℤ B] [Module ℤ C] [Module ℤ D]

private def postBilinear (f : A →ₗ[ℤ] B →ₗ[ℤ] C) (g : C →ₗ[ℤ] D) :
    A →ₗ[ℤ] B →ₗ[ℤ] D where
  toFun a := g.comp (f a)
  map_add' a b := by ext z; simp
  map_smul' r a := by
    let H : A →+ (B →ₗ[ℤ] D) :=
      { toFun := fun a => g.comp (f a)
        map_zero' := by ext z; simp
        map_add' := by intro a b; ext z; simp }
    exact map_intCast_smul H ℤ ℤ r a

private def preRight (f : A →ₗ[ℤ] B →ₗ[ℤ] C) (g : D →ₗ[ℤ] B) :
    A →ₗ[ℤ] D →ₗ[ℤ] C where
  toFun a := (f a).comp g
  map_add' a b := by ext z; simp
  map_smul' r a := by
    let H : A →+ (D →ₗ[ℤ] C) :=
      { toFun := fun a => (f a).comp g
        map_zero' := by ext z; simp
        map_add' := by intro a b; ext z; simp }
    exact map_intCast_smul H ℤ ℤ r a
private theorem bilinear_sum_left {ι : Type*}
    (F : A →ₗ[ℤ] B →ₗ[ℤ] C) (s : Finset ι) (v : ι → A) (b : B) :
    F (∑ i ∈ s, v i) b = ∑ i ∈ s, F (v i) b := by
  exact map_sum ((LinearMap.evalAddMonoidHom b).comp F.toAddMonoidHom) v s

private theorem bilinear_zsmul_left
    (F : A →ₗ[ℤ] B →ₗ[ℤ] C) (r : ℤ) (a : A) (b : B) :
    F (r • a) b = r • F a b := by
  exact map_zsmul ((LinearMap.evalAddMonoidHom b).comp F.toAddMonoidHom) r a

end LinearCompositions

/-- Leibniz on all original integer two-chains, with the original even sign. -/
theorem cross22_boundary (A : Chains X 2) (B : Chains Y 2) :
    boundary (X × Y) 3 (cross22 A B) =
      cross12 (boundary X 1 A) B + cross21 A (boundary Y 1 B) := by
  have hm : postBilinear (cross22 (X := X) (Y := Y)) (boundary (X × Y) 3) =
      (cross12 (X := X) (Y := Y)).comp (boundary X 1) +
        preRight (cross21 (X := X) (Y := Y)) (boundary Y 1) := by
    apply Coproduct.bilinear_ext_on_simplexUnits X 2 Y 2
    intro sigma tau
    change boundary (X × Y) 3 (cross22 (unitChain sigma) (unitChain tau)) =
      cross12 (boundary X 1 (unitChain sigma)) (unitChain tau) +
        cross21 (unitChain sigma) (boundary Y 1 (unitChain tau))
    rw [cross22_unit]
    simp only [boundary_unitChain]
    rw [bilinear_sum_left]
    simp only [bilinear_zsmul_left]
    simpa only [map_sum, map_zsmul, cross12_unit, cross21_unit]
      using genCross22_boundary (X := X) (Y := Y) sigma tau
  exact congrArg (fun f => f A B) hm

private theorem cross12_boundary_mixed (a : Chains X 1) (B : Chains Y 2) :
    boundary (X × Y) 2 (cross12 a B) =
      cross02 (boundary X 0 a) B - cross11 a (boundary Y 1 B) := by
  have hm : postBilinear (cross12 (X := X) (Y := Y)) (boundary (X × Y) 2) =
      (cross02 (X := X) (Y := Y)).comp (boundary X 0) -
        preRight (cross11 (X := X) (Y := Y)) (boundary Y 1) := by
    apply Coproduct.bilinear_ext_on_simplexUnits X 1 Y 2
    intro sigma tau
    change boundary (X × Y) 2 (cross12 (unitChain sigma) (unitChain tau)) =
      cross02 (boundary X 0 (unitChain sigma)) (unitChain tau) -
        cross11 (unitChain sigma) (boundary Y 1 (unitChain tau))
    rw [cross12_unit]
    simp only [boundary_unitChain]
    rw [bilinear_sum_left]
    simp only [bilinear_zsmul_left]
    simp only [map_sum, map_zsmul, cross02_unit, cross11_unit]
    rw [Fin.sum_univ_two]
    simpa [sub_eq_add_neg]
      using genCross12_boundary (X := X) (Y := Y) sigma tau
  exact congrArg (fun f => f a B) hm

private theorem cross21_boundary_mixed (A : Chains X 2) (b : Chains Y 1) :
    boundary (X × Y) 2 (cross21 A b) =
      cross11 (boundary X 1 A) b + cross20 A (boundary Y 0 b) := by
  have hm : postBilinear (cross21 (X := X) (Y := Y)) (boundary (X × Y) 2) =
      (cross11 (X := X) (Y := Y)).comp (boundary X 1) +
        preRight (cross20 (X := X) (Y := Y)) (boundary Y 0) := by
    apply Coproduct.bilinear_ext_on_simplexUnits X 2 Y 1
    intro sigma tau
    change boundary (X × Y) 2 (cross21 (unitChain sigma) (unitChain tau)) =
      cross11 (boundary X 1 (unitChain sigma)) (unitChain tau) +
        cross20 (unitChain sigma) (boundary Y 0 (unitChain tau))
    rw [cross21_unit]
    simp only [boundary_unitChain]
    rw [bilinear_sum_left]
    simp only [bilinear_zsmul_left]
    simp only [map_sum, map_zsmul, cross20_unit, cross11_unit]
    rw [Fin.sum_univ_two]
    simpa [sub_eq_add_neg]
      using genCross21_boundary (X := X) (Y := Y) sigma tau
  exact congrArg (fun f => f A b) hm

/-- FIRST loop boundary contributes the negative common product boundary. -/
theorem cross12_boundary_of_cycle (a : Chains X 1) (B : Chains Y 2)
    (ha : boundary X 0 a = 0) :
    boundary (X × Y) 2 (cross12 a B) = -cross11 a (boundary Y 1 B) := by
  rw [cross12_boundary_mixed, ha, map_zero, LinearMap.zero_apply, zero_sub]

/-- SECOND loop boundary contributes the positive common product boundary. -/
theorem cross21_boundary_of_cycle (A : Chains X 2) (b : Chains Y 1)
    (hb : boundary Y 0 b = 0) :
    boundary (X × Y) 2 (cross21 A b) = cross11 (boundary X 1 A) b := by
  rw [cross21_boundary_mixed, hb, map_zero, add_zero]


open KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Handoff20261011
open IntegralSingularLoopClass IntegralTorusGaussCycle
open TargetLinkingGaussMap (LoopCircle Torus)

/-- Exactly the one-simplex/unit-interval homeomorphism already used by pathSimplex. -/
def literal11OneSimplexMap : C(StdSimplex ℝ (Fin 2), unitInterval) :=
  ⟨oneSimplexHomeomorph, oneSimplexHomeomorph.continuous⟩

/-- The original period-one circle clock as one actual singular edge. -/
def literalCircleSimplex : (singularSet LoopCircle) _⦋1⦌ :=
  singularSimplex (circleClock.comp literal11OneSimplexMap)

/-- Its actual integer unit chain, with the existing lifted integer coefficient. -/
def literalCircleChain : Chains LoopCircle 1 := unitChain literalCircleSimplex

/-- The pair of interval coordinates of one of the two original shuffles. -/
def literal11IntervalMap (k : Fin 2) :
    C(StdSimplex ℝ (Fin 3), unitInterval × unitInterval) :=
  (literal11OneSimplexMap.comp (vertexSimplexMap (left11 k))).prodMk
    (literal11OneSimplexMap.comp (vertexSimplexMap (right11 k)))

/-- HV is literally the existing B triangle, without a homology-orientation appeal. -/
theorem literal11IntervalMap_zero : literal11IntervalMap 0 = triangleSquareB := by
  apply ContinuousMap.ext
  intro z
  apply Prod.ext <;> apply Subtype.ext
  · change (StdSimplex.map (left11 0) z).weights 1 = z.weights 1 + z.weights 2
    simp [StdSimplex.weights_map, Finsupp.mapDomain_fintype, left11, Fin.sum_univ_three]
  · change (StdSimplex.map (right11 0) z).weights 1 = z.weights 2
    simp [StdSimplex.weights_map, Finsupp.mapDomain_fintype, right11, Fin.sum_univ_three]

/-- VH is literally the existing A triangle, in the unchanged clock order. -/
theorem literal11IntervalMap_one : literal11IntervalMap 1 = triangleSquareA := by
  apply ContinuousMap.ext
  intro z
  apply Prod.ext <;> apply Subtype.ext
  · change (StdSimplex.map (left11 1) z).weights 1 = z.weights 2
    simp [StdSimplex.weights_map, Finsupp.mapDomain_fintype, left11, Fin.sum_univ_three]
  · change (StdSimplex.map (right11 1) z).weights 1 = z.weights 1 + z.weights 2
    simp [StdSimplex.weights_map, Finsupp.mapDomain_fintype, right11, Fin.sum_univ_three]

/-- Product of the original circle edge in shuffle zero is the actual B simplex. -/
theorem productSimplex_circle_zero :
    productSimplex (left11 0) (right11 0) literalCircleSimplex literalCircleSimplex =
      torusSimplexB := by
  simp only [productSimplex, literalCircleSimplex, simplexContinuous_singularSimplex,
    torusSimplexB]
  apply congrArg singularSimplex
  apply ContinuousMap.ext
  intro z
  change torusSquare (literal11IntervalMap 0 z) = torusSquare (triangleSquareB z)
  rw [literal11IntervalMap_zero]

/-- Product of the original circle edge in shuffle one is the actual A simplex. -/
theorem productSimplex_circle_one :
    productSimplex (left11 1) (right11 1) literalCircleSimplex literalCircleSimplex =
      torusSimplexA := by
  simp only [productSimplex, literalCircleSimplex, simplexContinuous_singularSimplex,
    torusSimplexA]
  apply congrArg singularSimplex
  apply ContinuousMap.ext
  intro z
  change torusSquare (literal11IntervalMap 1 z) = torusSquare (triangleSquareA z)
  rw [literal11IntervalMap_one]

/-- Exact integer B-minus-A equality on the original coefficient unit. -/
theorem genCross11_circle_eq_torus2ChainZ :
    genCross11 literalCircleSimplex literalCircleSimplex =
      torus2ChainZ.hom (ULift.up (1 : ℤ)) := by
  simp [genCross11, Fin.sum_univ_two, sign11, productSimplex_circle_zero,
    productSimplex_circle_one, torus2ChainZ, unitChain, sub_eq_add_neg]

section Postcomposition
variable {X₀ Y₀ X₁ Y₁ : Type u}
  [TopologicalSpace X₀] [TopologicalSpace Y₀]
  [TopologicalSpace X₁] [TopologicalSpace Y₁]

/-- Continuous representatives of the actual singular-set postcomposition map. -/
theorem simplexContinuous_postcompose {n : ℕ} (f : C(X₀, X₁))
    (sigma : (singularSet X₀) _⦋n⦌) :
    simplexContinuous
      ((TopCat.toSSet.map (TopCat.ofHom f)).app (Opposite.op ⦋n⦌) sigma) =
      f.comp (simplexContinuous sigma) := by
  rfl

/-- The simplex-level product retains exact continuous postcomposition. -/
theorem productSimplex_postcompose {n p q : ℕ}
    (l : Fin (n + 1) → Fin (p + 1)) (r : Fin (n + 1) → Fin (q + 1))
    (sigma : (singularSet X₀) _⦋p⦌) (tau : (singularSet Y₀) _⦋q⦌)
    (f : C(X₀, X₁)) (g : C(Y₀, Y₁)) :
    (TopCat.toSSet.map (TopCat.ofHom (f.prodMap g))).app (Opposite.op ⦋n⦌)
        (productSimplex l r sigma tau) =
      productSimplex l r
        ((TopCat.toSSet.map (TopCat.ofHom f)).app (Opposite.op ⦋p⦌) sigma)
        ((TopCat.toSSet.map (TopCat.ofHom g)).app (Opposite.op ⦋q⦌) tau) := by
  apply (TopCat.toSSetObjEquiv (TopCat.of (X₁ × Y₁)) (Opposite.op ⦋n⦌)).injective
  change simplexContinuous _ = simplexContinuous _
  rw [simplexContinuous_postcompose]
  apply ContinuousMap.ext
  intro z
  simp only [ContinuousMap.comp_apply]
  rw [productSimplex_apply, productSimplex_apply]
  rw [simplexContinuous_postcompose, simplexContinuous_postcompose]
  rfl

end Postcomposition

/-- The original clock product is exactly the original B-minus-A integer chain. -/
theorem cross11_circle_eq_torus2ChainZ :
    cross11 literalCircleChain literalCircleChain =
      torus2ChainZ.hom (ULift.up (1 : ℤ)) := by
  rw [literalCircleChain, cross11_unit, genCross11_circle_eq_torus2ChainZ]

section ActualChainNaturality
variable {X₀ Y₀ X₁ Y₁ : Type u}
  [TopologicalSpace X₀] [TopologicalSpace Y₀]
  [TopologicalSpace X₁] [TopologicalSpace Y₁]

/-- The actual simplicial postcomposition on a singular generator. -/
def mapSimplex {n : ℕ} (f : C(X₀, X₁))
    (sigma : (singularSet X₀) _⦋n⦌) : (singularSet X₁) _⦋n⦌ :=
  (TopCat.toSSet.map (TopCat.ofHom f)).app (Opposite.op ⦋n⦌) sigma

/-- A degree of the original integral chainMapZ, not a replacement chain model. -/
def mapDegree (n : ℕ) (f : C(X₀, X₁)) :
    Chains X₀ n →ₗ[ℤ] Chains X₁ n := ((chainMapZ f).f n).hom

theorem mapDegree_unit {n : ℕ} (f : C(X₀, X₁))
    (sigma : (singularSet X₀) _⦋n⦌) :
    mapDegree n f (unitChain sigma) = unitChain (mapSimplex f sigma) := by
  have h := ConcreteCategory.congr_hom
    (SSet.ι_chainComplexMap_f
      (X := singularSet X₀) (Y := singularSet X₁)
      (f := TopCat.toSSet.map (TopCat.ofHom f))
      (R := integerCoefficient.{u}) sigma) (ULift.up (1 : ℤ))
  simpa only [mapDegree, chainMapZ, unitChain, mapSimplex,
    ModuleCat.hom_comp, LinearMap.comp_apply] using h

private theorem genCross11_naturality
    (sigma : (singularSet X₀) _⦋1⦌) (tau : (singularSet Y₀) _⦋1⦌)
    (f : C(X₀, X₁)) (g : C(Y₀, Y₁)) :
    mapDegree 2 (f.prodMap g) (genCross11 sigma tau) =
      genCross11 (mapSimplex f sigma) (mapSimplex g tau) := by
  simp only [genCross11, map_sum, map_zsmul, mapDegree_unit, mapSimplex,
    productSimplex_postcompose]

private theorem genCross12_naturality
    (sigma : (singularSet X₀) _⦋1⦌) (tau : (singularSet Y₀) _⦋2⦌)
    (f : C(X₀, X₁)) (g : C(Y₀, Y₁)) :
    mapDegree 3 (f.prodMap g) (genCross12 sigma tau) =
      genCross12 (mapSimplex f sigma) (mapSimplex g tau) := by
  simp only [genCross12, map_sum, map_zsmul, mapDegree_unit, mapSimplex,
    productSimplex_postcompose]

private theorem genCross21_naturality
    (sigma : (singularSet X₀) _⦋2⦌) (tau : (singularSet Y₀) _⦋1⦌)
    (f : C(X₀, X₁)) (g : C(Y₀, Y₁)) :
    mapDegree 3 (f.prodMap g) (genCross21 sigma tau) =
      genCross21 (mapSimplex f sigma) (mapSimplex g tau) := by
  simp only [genCross21, map_sum, map_zsmul, mapDegree_unit, mapSimplex,
    productSimplex_postcompose]

/-- Transport a proved generator-pair identity through the two actual coproducts. -/
private theorem bilinear_naturality {p q r : ℕ}
    (F : Chains X₀ p →ₗ[ℤ] Chains Y₀ q →ₗ[ℤ] Chains (X₀ × Y₀) r)
    (F' : Chains X₁ p →ₗ[ℤ] Chains Y₁ q →ₗ[ℤ] Chains (X₁ × Y₁) r)
    (f : C(X₀, X₁)) (g : C(Y₀, Y₁))
    (hgen : ∀ (sigma : (singularSet X₀) _⦋p⦌) (tau : (singularSet Y₀) _⦋q⦌),
      mapDegree r (f.prodMap g) (F (unitChain sigma) (unitChain tau)) =
        F' (unitChain (mapSimplex f sigma)) (unitChain (mapSimplex g tau)))
    (A : Chains X₀ p) (B : Chains Y₀ q) :
    mapDegree r (f.prodMap g) (F A B) = F' (mapDegree p f A) (mapDegree q g B) := by
  have hm : postBilinear F (mapDegree r (f.prodMap g)) =
      preRight (F'.comp (mapDegree p f)) (mapDegree q g) := by
    apply Coproduct.bilinear_ext_on_simplexUnits X₀ p Y₀ q
    intro sigma tau
    change mapDegree r (f.prodMap g) (F (unitChain sigma) (unitChain tau)) =
      F' (mapDegree p f (unitChain sigma)) (mapDegree q g (unitChain tau))
    rw [mapDegree_unit, mapDegree_unit]
    exact hgen sigma tau
  exact congrArg (fun H => H A B) hm

/-- Both exact loop clocks may be postcomposed without changing the cross11 chain. -/
theorem cross11_naturality (f : C(X₀, X₁)) (g : C(Y₀, Y₁))
    (A : Chains X₀ 1) (B : Chains Y₀ 1) :
    mapDegree 2 (f.prodMap g) (cross11 A B) =
      cross11 (mapDegree 1 f A) (mapDegree 1 g B) := by
  apply bilinear_naturality cross11 cross11 f g _ A B
  intro sigma tau
  simpa only [cross11_unit] using genCross11_naturality sigma tau f g

/-- This includes the FIRST-loop factorization needed for the upper hemisphere. -/
theorem cross12_naturality (f : C(X₀, X₁)) (g : C(Y₀, Y₁))
    (A : Chains X₀ 1) (B : Chains Y₀ 2) :
    mapDegree 3 (f.prodMap g) (cross12 A B) =
      cross12 (mapDegree 1 f A) (mapDegree 2 g B) := by
  apply bilinear_naturality cross12 cross12 f g _ A B
  intro sigma tau
  simpa only [cross12_unit] using genCross12_naturality sigma tau f g

/-- This includes the SECOND-loop factorization needed for the lower hemisphere. -/
theorem cross21_naturality (f : C(X₀, X₁)) (g : C(Y₀, Y₁))
    (A : Chains X₀ 2) (B : Chains Y₀ 1) :
    mapDegree 3 (f.prodMap g) (cross21 A B) =
      cross21 (mapDegree 2 f A) (mapDegree 1 g B) := by
  apply bilinear_naturality cross21 cross21 f g _ A B
  intro sigma tau
  simpa only [cross21_unit] using genCross21_naturality sigma tau f g
end ActualChainNaturality


/-- Full data types are kernel-checked as propositions without changing the maps. -/
theorem cross11_full_type :
  ((@cross11.{u} : ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y],
  Chains X 1 →ₗ[ℤ] Chains Y 1 →ₗ[ℤ] Chains (X × Y) 2) = @cross11.{u}) := rfl

theorem cross12_full_type :
  ((@cross12.{u} : ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y],
  Chains X 1 →ₗ[ℤ] Chains Y 2 →ₗ[ℤ] Chains (X × Y) 3) = @cross12.{u}) := rfl

theorem cross21_full_type :
  ((@cross21.{u} : ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y],
  Chains X 2 →ₗ[ℤ] Chains Y 1 →ₗ[ℤ] Chains (X × Y) 3) = @cross21.{u}) := rfl

theorem cross22_full_type :
  ((@cross22.{u} : ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y],
  Chains X 2 →ₗ[ℤ] Chains Y 2 →ₗ[ℤ] Chains (X × Y) 4) = @cross22.{u}) := rfl

end KnotHolonomy.ProofExecution20261021.Task0304IntegralLowDegreeShuffle
