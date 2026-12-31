import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.LocallyFinite
import KnotHolonomy.Geometry.SurfaceLocalGeometry
import ClassificationOfSurfaces.Moise.Brouwer
import KnotHolonomy.Geometry.SurfaceHomology
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Algebra.FreeAbelianGroup.Finsupp
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import ClassificationOfSurfaces.LeanEval.ChallengeDeps
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import KnotHolonomy.Topology.BasedVanKampen
import KnotHolonomy.Topology.RationalHurewiczEquiv
import KnotHolonomy.Topology.CircleFundamentalGroup
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Rational relation modules for surface polygon words

This module first computes genuine finite rational quotients. These are not
identified with the singular homology of the topological quotient merely by
naming them. The actual quotient-to-singular comparison is a separate proof
obligation. The existing H1Q and HasHomologicalGenus definitions are reused.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
universe u
namespace KnotHolonomy.Geometry.SurfaceClassificationHomology
open SurfaceHomology

/-- Coordinates obtained from an actual finite-dimensional module and its rank. -/
def finiteRankCoordinates (V : Type u) [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (r : ℕ) (hr : Module.finrank ℚ V = r) :
    V ≃ₗ[ℚ] (Fin r → ℚ) :=
  (Module.finBasisOfFinrankEq ℚ V hr).equivFun

/-- A finite even rank is equivalent to the existing actual singular genus relation. -/
theorem hasHomologicalGenus_iff_finite_even (X : Type u) [TopologicalSpace X] :
    (∃ g : ℕ, HasHomologicalGenus X g) ↔
      FiniteDimensional ℚ (H1Q X) ∧ Even (Module.finrank ℚ (H1Q X)) := by
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨finiteDimensional_of_hasHomologicalGenus hg,
      even_finrank_of_hasHomologicalGenus hg⟩
  · rintro ⟨hfinite, g, hg⟩
    let _ : FiniteDimensional ℚ (H1Q X) := hfinite
    refine ⟨g, ⟨finiteRankCoordinates (H1Q X) (2 * g) ?_⟩⟩
    omega

/-- The literal rational quotient by one signed exponent relation. -/
abbrev RelationModule (m : ℕ) (r : Fin m → ℚ) :=
  (Fin m → ℚ) ⧸ (Submodule.span ℚ {r})

/-- A nonzero relation removes exactly one rational generator. -/
theorem relationModule_finrank (m : ℕ) (r : Fin m → ℚ) (hr : r ≠ 0) :
    Module.finrank ℚ (RelationModule m r) = m - 1 := by
  have h := (Submodule.span ℚ {r}).finrank_quotient_add_finrank
  rw [finrank_span_singleton hr] at h
  have hm : Module.finrank ℚ (Fin m → ℚ) = m := by simp
  rw [hm] at h
  change Module.finrank ℚ (RelationModule m r) + 1 = m at h
  omega

def relationModuleCoordinates (m : ℕ) (r : Fin m → ℚ) (hr : r ≠ 0) :
    RelationModule m r ≃ₗ[ℚ] (Fin (m - 1) → ℚ) :=
  finiteRankCoordinates _ _ (relationModule_finrank m r hr)

/-- All commutator contributions cancel; each unpaired boundary edge contributes once. -/
def orientableRelationVector (p n : ℕ) : Fin (2 * p + n) → ℚ :=
  fun i => if i.val < 2 * p then 0 else 1

abbrev OrientableRelationModule (p n : ℕ) :=
  RelationModule (2 * p + n) (orientableRelationVector p n)

/-- There is no abelian relation for a closed commutator word. -/
theorem orientableRelationVector_closed (p : ℕ) :
    orientableRelationVector p 0 = 0 := by
  funext i
  simp only [orientableRelationVector, Pi.zero_apply]
  have hi : i.val < 2 * p := i.isLt
  simp [hi]

/-- A positive number of unpaired boundary edges gives a nonzero relation. -/
theorem orientableRelationVector_nonzero (p n : ℕ) (hn : 0 < n) :
    orientableRelationVector p n ≠ 0 := by
  intro h
  have hi : 2 * p < 2 * p + n := by omega
  have he := congrFun h (⟨2 * p, hi⟩ : Fin (2 * p + n))
  norm_num [orientableRelationVector] at he

def orientableClosedCoordinates (p : ℕ) :
    OrientableRelationModule p 0 ≃ₗ[ℚ] (Fin (2 * p) → ℚ) := by
  have hz : Submodule.span ℚ {orientableRelationVector p 0} = ⊥ := by
    simp [orientableRelationVector_closed]
  exact (Submodule.span ℚ {orientableRelationVector p 0}).quotEquivOfEqBot hz

theorem orientableBoundary_finrank (p n : ℕ) (hn : 0 < n) :
    Module.finrank ℚ (OrientableRelationModule p n) = 2 * p + n - 1 :=
  relationModule_finrank _ _ (orientableRelationVector_nonzero p n hn)

def orientableBoundaryCoordinates (p n : ℕ) (hn : 0 < n) :
    OrientableRelationModule p n ≃ₗ[ℚ] (Fin (2 * p + n - 1) → ℚ) :=
  relationModuleCoordinates _ _ (orientableRelationVector_nonzero p n hn)

/-- The one-boundary algebra yields the exact 2p-coordinate module. -/
def orientableOneBoundaryCoordinates (p : ℕ) :
    OrientableRelationModule p 1 ≃ₗ[ℚ] (Fin (2 * p) → ℚ) := by
  have hr : Module.finrank ℚ (OrientableRelationModule p 1) = 2 * p := by
    simpa using orientableBoundary_finrank p 1 (by omega)
  exact finiteRankCoordinates _ _ hr

/-- Each same-direction crosscap edge occurs twice; each boundary edge occurs once. -/
def nonOrientableRelationVector (p n : ℕ) : Fin (p + n) → ℚ :=
  fun i => if i.val < p then 2 else 1

abbrev NonOrientableRelationModule (p n : ℕ) :=
  RelationModule (p + n) (nonOrientableRelationVector p n)

theorem nonOrientableRelationVector_nonzero (p n : ℕ) (hp : 0 < p) :
    nonOrientableRelationVector p n ≠ 0 := by
  intro h
  have hi : 0 < p + n := by omega
  have he := congrFun h (⟨0, hi⟩ : Fin (p + n))
  norm_num [nonOrientableRelationVector, hp] at he

theorem nonOrientable_finrank (p n : ℕ) (hp : 0 < p) :
    Module.finrank ℚ (NonOrientableRelationModule p n) = p + n - 1 :=
  relationModule_finrank _ _ (nonOrientableRelationVector_nonzero p n hp)

def nonOrientableCoordinates (p n : ℕ) (hp : 0 < p) :
    NonOrientableRelationModule p n ≃ₗ[ℚ] (Fin (p + n - 1) → ℚ) :=
  relationModuleCoordinates _ _ (nonOrientableRelationVector_nonzero p n hp)

/-- Explicit conditional bridge: a proved actual singular comparison can be consumed.
The comparison is not supplied by the preceding finite algebra computation. -/
def actualH1CoordinatesOfOrientableComparison (X : Type u) [TopologicalSpace X]
    (p : ℕ) (e : H1Q X ≃ₗ[ℚ] OrientableRelationModule p 1) :
    H1Q X ≃ₗ[ℚ] (Fin (2 * p) → ℚ) :=
  e.trans (orientableOneBoundaryCoordinates p)


/-! ## Literal finite-word algebra and categorical homology
The following maps are genuine finite module chain maps. A geometric singular
comparison with the actual polygon quotient is still required separately.
-/

open CategoryTheory CategoryTheory.Limits

/-- Signed abelian coefficient of the four letters a b a^-1 b^-1. -/
def commutatorCoefficient {V : Type u} [AddCommGroup V] (a b : V) : V :=
  a + b - a - b

@[simp] theorem commutatorCoefficient_eq_zero {V : Type u} [AddCommGroup V]
    (a b : V) : commutatorCoefficient a b = 0 := by
  unfold commutatorCoefficient
  abel

/-- Signed abelian coefficient of the three letters c h c^-1. -/
def boundaryWordCoefficient {V : Type u} [AddCommGroup V] (c h : V) : V :=
  c + h - c

@[simp] theorem boundaryWordCoefficient_eq {V : Type u} [AddCommGroup V]
    (c h : V) : boundaryWordCoefficient c h = h := by
  unfold boundaryWordCoefficient
  abel

/-- This identity retains actual connectors before cancellation; they are not
mistakenly counted as homology generators. -/
theorem orientableWordCoefficients {V : Type u} [AddCommGroup V]
    (p n : ℕ) (a b : Fin p → V) (c h : Fin n → V) :
    (∑ i, commutatorCoefficient (a i) (b i)) +
        (∑ j, boundaryWordCoefficient (c j) (h j)) = ∑ j, h j := by
  simp

theorem nonOrientableWordCoefficients {V : Type u} [AddCommGroup V]
    (p n : ℕ) (a : Fin p → V) (c h : Fin n → V) :
    (∑ i, (a i + a i)) + (∑ j, boundaryWordCoefficient (c j) (h j)) =
        (∑ i, a i) + (∑ i, a i) + (∑ j, h j) := by
  simp [Finset.sum_add_distrib, add_comm]

/-- Reduced polygon short complex: one two-cell, the retained one-cell module,
and zero degree-one differential after contracting the connector tree. This
algebraic complex has not yet been compared with actual singular chains. -/
def relationShortComplex (m : ℕ) (r : Fin m → ℚ) :
    ShortComplex (ModuleCat ℚ) :=
  ShortComplex.mk
    (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ (Fin m → ℚ) r))
    (0 : ModuleCat.of ℚ (Fin m → ℚ) ⟶ ModuleCat.of ℚ ℚ)
    (by simp)

/-- Actual categorical homology of the finite chain complex equals the literal
quotient relation module, using the ModuleCat kernel/cokernel API. -/
def relationShortComplexHomology (m : ℕ) (r : Fin m → ℚ) :
    (relationShortComplex m r).homology ≃ₗ[ℚ] RelationModule m r := by
  let S := relationShortComplex m r
  let d : S.LeftHomologyData :=
    ShortComplex.LeftHomologyData.ofHasCokernel S (by rfl)
  let e := (d.homologyIso ≪≫ ModuleCat.cokernelIsoRangeQuotient S.f).toLinearEquiv
  have hrange : S.f.hom.range = Submodule.span ℚ {r} := by
    exact LinearMap.range_toSpanSingleton (R := ℚ) (M := Fin m → ℚ) r
  exact e.trans (Submodule.quotEquivOfEq _ _ hrange)

/-- The orientable one-boundary finite chain complex has actual categorical
homology coordinates of dimension 2p. This is not yet the singular model theorem. -/
def orientableOneBoundaryComplexHomology (p : ℕ) :
    (relationShortComplex (2 * p + 1) (orientableRelationVector p 1)).homology
      ≃ₗ[ℚ] (Fin (2 * p) → ℚ) :=
  (relationShortComplexHomology _ _).trans (orientableOneBoundaryCoordinates p)

def nonOrientableComplexHomology (p n : ℕ) (hp : 0 < p) :
    (relationShortComplex (p + n) (nonOrientableRelationVector p n)).homology
      ≃ₗ[ℚ] (Fin (p + n - 1) → ℚ) :=
  (relationShortComplexHomology _ _).trans (nonOrientableCoordinates p n hp)

/-! ## Full connector and vertex matrix
The n connector edges are retained. There are n+1 vertex coordinates, and
the connector differential is the actual difference v_j-v_0. Its kernel is
computed directly before passing to the reduced relation module. Identifying
this finite chain complex with the singular chains of the actual geometric
quotient remains OPEN.
-/

abbrev PolygonEdgeChains (m n : ℕ) :=
  (Fin m → ℚ) × ((Fin n → ℚ) × (Fin n → ℚ))

/-- Coordinates are (handle edges, connector edges, unpaired boundary edges). -/
def polygonVertexBoundary (m n : ℕ) :
    PolygonEdgeChains m n →ₗ[ℚ] (Fin (n + 1) → ℚ) where
  toFun x := Fin.cons (-∑ j, x.2.1 j) x.2.1
  map_add' x y := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Finset.sum_add_distrib, add_comm]
    · simp
  map_smul' t x := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Finset.mul_sum]
    · simp

/-- No connector coefficient can survive in a one-cycle. -/
theorem polygonVertexBoundary_eq_zero_iff (m n : ℕ) (x : PolygonEdgeChains m n) :
    polygonVertexBoundary m n x = 0 ↔ x.2.1 = 0 := by
  constructor
  · intro hx
    funext j
    have h := congrFun hx j.succ
    simpa [polygonVertexBoundary] using h
  · intro hx
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [polygonVertexBoundary, hx]
    · simp [polygonVertexBoundary, hx]

/-- Exact cycle coordinates, with the whole connector differential discharged. -/
def polygonCycleCoordinates (m n : ℕ) :
    LinearMap.ker (polygonVertexBoundary m n) ≃ₗ[ℚ]
      ((Fin m → ℚ) × (Fin n → ℚ)) where
  toFun x := (x.1.1, x.1.2.2)
  invFun x := ⟨(x.1, (0, x.2)),
    (polygonVertexBoundary_eq_zero_iff m n _).2 rfl⟩
  left_inv x := by
    apply Subtype.ext
    have hc : x.1.2.1 = 0 := (polygonVertexBoundary_eq_zero_iff m n x.1).1 x.2
    change (x.1.1, (0, x.1.2.2)) = x.1
    exact Prod.ext rfl (Prod.ext hc.symm rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The signed face coefficient has zero connector part and one copy of every
unpaired boundary edge. `a` retains the actual handle signed coefficients. -/
def polygonFaceCycle (m n : ℕ) (a : Fin m → ℚ) :
    LinearMap.ker (polygonVertexBoundary m n) :=
  ⟨(a, (0, fun _ => 1)),
    (polygonVertexBoundary_eq_zero_iff m n _).2 rfl⟩

@[simp] theorem polygonFaceCycle_coordinates (m n : ℕ) (a : Fin m → ℚ) :
    polygonCycleCoordinates m n (polygonFaceCycle m n a) = (a, fun _ => 1) := rfl

/-- Genuine full finite short complex, including all connector/vertex entries. -/
def fullPolygonShortComplex (m n : ℕ) (a : Fin m → ℚ) :
    ShortComplex (ModuleCat ℚ) :=
  ShortComplex.mk
    (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ (PolygonEdgeChains m n)
      (polygonFaceCycle m n a).1))
    (ModuleCat.ofHom (polygonVertexBoundary m n))
    (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro t
      change polygonVertexBoundary m n (t • (polygonFaceCycle m n a).1) = 0
      rw [map_smul, (polygonFaceCycle m n a).2, smul_zero])

/-- The true map to cycles is exactly the scalar-multiple relation map. -/
theorem fullPolygon_toCycles (m n : ℕ) (a : Fin m → ℚ) :
    (fullPolygonShortComplex m n a).moduleCatToCycles =
      LinearMap.toSpanSingleton ℚ (LinearMap.ker (polygonVertexBoundary m n))
        (polygonFaceCycle m n a) := by
  apply LinearMap.ext
  intro t
  apply Subtype.ext
  rfl

/-- The actual ModuleCat homology of the full vertex/edge/face complex, before
any geometric comparison, as the cycle-space quotient by its actual face. -/
def fullPolygonHomologyCycles (m n : ℕ) (a : Fin m → ℚ) :
    (fullPolygonShortComplex m n a).homology ≃ₗ[ℚ]
      ((LinearMap.ker (polygonVertexBoundary m n)) ⧸
        Submodule.span ℚ {polygonFaceCycle m n a}) := by
  let S := fullPolygonShortComplex m n a
  let e := S.moduleCatHomologyIso.toLinearEquiv
  have hr : S.moduleCatToCycles.range = Submodule.span ℚ {polygonFaceCycle m n a} := by
    rw [fullPolygon_toCycles]
    exact LinearMap.range_toSpanSingleton (R := ℚ)
      (M := LinearMap.ker (polygonVertexBoundary m n)) _
  exact e.trans (Submodule.quotEquivOfEq _ _ hr)

/-- Connector removal is a proved linear equivalence of actual finite-complex
homology, rather than an assumption about how many generators survive. -/
def fullPolygonHomologyReduced (m n : ℕ) (a : Fin m → ℚ) :
    (fullPolygonShortComplex m n a).homology ≃ₗ[ℚ]
      (((Fin m → ℚ) × (Fin n → ℚ)) ⧸
        Submodule.span ℚ {(a, fun _ : Fin n => (1 : ℚ))}) :=
  (fullPolygonHomologyCycles m n a).trans
    (Submodule.Quotient.equiv _ _ (polygonCycleCoordinates m n) (by
      rw [Submodule.map_span]
      simp))

/-- Actual concatenation of retained handle and boundary coordinates. -/
def polygonConcatenateCoordinates (m n : ℕ) :
    ((Fin m → ℚ) × (Fin n → ℚ)) ≃ₗ[ℚ] (Fin (m + n) → ℚ) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin n) ℚ ℚ).symm.trans
    (LinearEquiv.piCongrLeft' ℚ (fun _ : Fin m ⊕ Fin n => ℚ) finSumFinEquiv)

@[simp] theorem polygonConcatenate_left (m n : ℕ)
    (x : (Fin m → ℚ) × (Fin n → ℚ)) (i : Fin m) :
    polygonConcatenateCoordinates m n x (i.castAdd n) = x.1 i := by
  simp [polygonConcatenateCoordinates, LinearEquiv.piCongrLeft',
    LinearEquiv.sumArrowLequivProdArrow, Equiv.sumArrowEquivProdArrow]

@[simp] theorem polygonConcatenate_right (m n : ℕ)
    (x : (Fin m → ℚ) × (Fin n → ℚ)) (i : Fin n) :
    polygonConcatenateCoordinates m n x (i.natAdd m) = x.2 i := by
  simp [polygonConcatenateCoordinates, LinearEquiv.piCongrLeft',
    LinearEquiv.sumArrowLequivProdArrow, Equiv.sumArrowEquivProdArrow]

theorem polygonConcatenate_orientable (p n : ℕ) :
    polygonConcatenateCoordinates (2 * p) n (0, fun _ => 1) =
      orientableRelationVector p n := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have hj : (j.castAdd n).val < 2 * p := j.isLt
    simp [orientableRelationVector]
  · have hj : ¬(j.natAdd (2 * p)).val < 2 * p := by simp
    simp [orientableRelationVector]

theorem polygonConcatenate_nonOrientable (p n : ℕ) :
    polygonConcatenateCoordinates p n ((fun _ => 2), fun _ => 1) =
      nonOrientableRelationVector p n := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have hj : (j.castAdd n).val < p := j.isLt
    simp [nonOrientableRelationVector]
  · have hj : ¬(j.natAdd p).val < p := by simp
    simp [nonOrientableRelationVector]

/-- The full finite-complex homology is converted to the explicitly ordered
quotient relation, with the vertex/connector reduction actually proved above. -/
def fullPolygonHomologyRelation (m n : ℕ) (a : Fin m → ℚ) :
    (fullPolygonShortComplex m n a).homology ≃ₗ[ℚ]
      RelationModule (m + n) (polygonConcatenateCoordinates m n (a, fun _ => 1)) :=
  (fullPolygonHomologyReduced m n a).trans
    (Submodule.Quotient.equiv _ _ (polygonConcatenateCoordinates m n) (by
      rw [Submodule.map_span]
      simp))

def fullOrientableHomologyRelation (p n : ℕ) :
    (fullPolygonShortComplex (2 * p) n 0).homology ≃ₗ[ℚ]
      OrientableRelationModule p n := by
  have e := fullPolygonHomologyRelation (2 * p) n 0
  have hs : Submodule.span ℚ {polygonConcatenateCoordinates (2 * p) n (0, fun _ => 1)} =
      Submodule.span ℚ {orientableRelationVector p n} :=
    congrArg (fun v : Fin (2 * p + n) → ℚ => Submodule.span ℚ {v})
      (polygonConcatenate_orientable p n)
  exact e.trans (Submodule.quotEquivOfEq _ _ hs)

def fullNonOrientableHomologyRelation (p n : ℕ) :
    (fullPolygonShortComplex p n (fun _ => 2)).homology ≃ₗ[ℚ]
      NonOrientableRelationModule p n := by
  have e := fullPolygonHomologyRelation p n (fun _ => 2)
  have hs : Submodule.span ℚ {polygonConcatenateCoordinates p n ((fun _ => 2), fun _ => 1)} =
      Submodule.span ℚ {nonOrientableRelationVector p n} :=
    congrArg (fun v : Fin (p + n) → ℚ => Submodule.span ℚ {v})
      (polygonConcatenate_nonOrientable p n)
  exact e.trans (Submodule.quotEquivOfEq _ _ hs)

def fullOrientableOneBoundaryHomology (p : ℕ) :
    (fullPolygonShortComplex (2 * p) 1 0).homology ≃ₗ[ℚ] (Fin (2 * p) → ℚ) :=
  (fullOrientableHomologyRelation p 1).trans (orientableOneBoundaryCoordinates p)

def fullNonOrientableHomology (p n : ℕ) (hp : 0 < p) :
    (fullPolygonShortComplex p n (fun _ => 2)).homology
      ≃ₗ[ℚ] (Fin (p + n - 1) → ℚ) :=
  (fullNonOrientableHomologyRelation p n).trans (nonOrientableCoordinates p n hp)

/-! ## Genuine singular base calculation and literal quotient boundary loops
The original model definitions are imported from their immutable native-compiled
current-pin leaf closure. No mutable foreign proof environment is consumed.
-/

/-- Actual first singular homology vanishes for a contractible space, with the
original universe-lifted rational coefficients. -/
theorem contractible_H1_isZero (X : Type u) [TopologicalSpace X] [ContractibleSpace X] :
    IsZero (H1Object X) := by
  let e : ContinuousMap.HomotopyEquiv X PUnit.{u+1} :=
    (ContractibleSpace.hequiv X PUnit.{u+1}).some
  have hp : IsZero (H1Object PUnit.{u+1}) := by
    exact AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (C := ModuleCat.{u} ℚ) (n := 1) rationalCoefficient
      (TopCat.of PUnit.{u+1}) (by decide)
  exact hp.of_iso (homotopyEquivH1Iso e)

def contractibleH1Coordinates (X : Type u) [TopologicalSpace X] [ContractibleSpace X] :
    H1Q X ≃ₗ[ℚ] (Fin 0 → ℚ) := by
  let _ : Subsingleton (H1Q X) := ModuleCat.subsingleton_of_isZero (contractible_H1_isZero X)
  exact LinearEquiv.ofSubsingleton (R := ℚ) (H1Q X) (Fin 0 → ℚ)

/-- The actual complex closed unit disc used in the foreign relation has zero
singular H1. This alone does not calculate its nontrivial arc quotient. -/
def actualClosedUnitDiscH1Coordinates :
    H1Q Complex.ClosedUnitDisc ≃ₗ[ℚ] (Fin 0 → ℚ) := by
  let _ : ContractibleSpace Complex.ClosedUnitDisc :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  exact contractibleH1Coordinates Complex.ClosedUnitDisc

open LeanEval.Topology.ClassificationOfSurfaces

/-- The literal points on the original complex closed disc are continuous. -/
theorem continuous_actualDiscBoundaryPoints : Continuous Complex.ClosedUnitDisc.bdyPtOfReal := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.comp Real.continuous_fourierChar

/-- The written unpaired h_i edge as an actual continuous path in the actual quotient. -/
def orientableBoundaryPath (p n : ℕ) (i : Fin n) :
    C(Set.Icc (0 : ℝ) 1, Quot (OrientableRel p n)) where
  toFun x := Quot.mk _ (Complex.ClosedUnitDisc.bdyPtOfReal
    (-((3 : ℝ) * i + 1 + x) / ((4 : ℝ) * p + 3 * n)))
  continuous_toFun := by
    apply continuous_quot_mk.comp
    apply continuous_actualDiscBoundaryPoints.comp
    fun_prop

/-- Actual c-edge identification closes both endpoints of the written h edge. -/
theorem orientableBoundaryPath_endpoints (p n : ℕ) (i : Fin n) :
    orientableBoundaryPath p n i ⟨0, by simp⟩ =
      orientableBoundaryPath p n i ⟨1, by simp⟩ := by
  have h := Quot.sound (OrientableRel.c (p := p) (n := n) ⟨1, by simp⟩ i)
  change Quot.mk _ (Complex.ClosedUnitDisc.bdyPtOfReal
      (-((3 : ℝ) * i + 1 + 0) / ((4 : ℝ) * p + 3 * n))) =
    Quot.mk _ (Complex.ClosedUnitDisc.bdyPtOfReal
      (-((3 : ℝ) * i + 1 + 1) / ((4 : ℝ) * p + 3 * n)))
  convert h using 1 <;> congr 2 <;> ring

def nonOrientableBoundaryPath (p n : ℕ) (i : Fin n) :
    C(Set.Icc (0 : ℝ) 1, Quot (NonOrientableRel p n)) where
  toFun x := Quot.mk _ (Complex.ClosedUnitDisc.bdyPtOfReal
    (-((3 : ℝ) * i + 1 + x) / ((2 : ℝ) * p + 3 * n)))
  continuous_toFun := by
    apply continuous_quot_mk.comp
    apply continuous_actualDiscBoundaryPoints.comp
    fun_prop

theorem nonOrientableBoundaryPath_endpoints (p n : ℕ) (i : Fin n) :
    nonOrientableBoundaryPath p n i ⟨0, by simp⟩ =
      nonOrientableBoundaryPath p n i ⟨1, by simp⟩ := by
  have h := Quot.sound (NonOrientableRel.c (p := p) (n := n) ⟨1, by simp⟩ i)
  change Quot.mk _ (Complex.ClosedUnitDisc.bdyPtOfReal
      (-((3 : ℝ) * i + 1 + 0) / ((2 : ℝ) * p + 3 * n))) =
    Quot.mk _ (Complex.ClosedUnitDisc.bdyPtOfReal
      (-((3 : ℝ) * i + 1 + 1) / ((2 : ℝ) * p + 3 * n)))
  convert h using 1 <;> congr 2 <;> ring

/-- With no primitive identifications, the actual topological quotient is the
original space. This result is not applied to the nontrivial p=0,n=1 quotient. -/
def quotientNoRelationHomeomorph (X : Type u) [TopologicalSpace X]
    (r : X → X → Prop) (hr : ∀ x y, ¬r x y) : Quot r ≃ₜ X where
  toFun := Quot.lift id (fun x y h => False.elim (hr x y h))
  invFun := Quot.mk r
  left_inv q := by
    induction q using Quot.inductionOn with
    | h x => rfl
  right_inv _ := rfl
  continuous_toFun := continuous_quot_lift (fun x y h => False.elim (hr x y h)) continuous_id
  continuous_invFun := continuous_quot_mk

theorem orientableZeroZero_noRelations (x y : Complex.ClosedUnitDisc) :
    ¬OrientableRel 0 0 x y := by
  intro h
  cases h with
  | a t i => exact Fin.elim0 i
  | b t i => exact Fin.elim0 i
  | c t i => exact Fin.elim0 i

theorem nonOrientableZeroZero_noRelations (x y : Complex.ClosedUnitDisc) :
    ¬NonOrientableRel 0 0 x y := by
  intro h
  cases h with
  | a t i => exact Fin.elim0 i
  | c t i => exact Fin.elim0 i

/-- Genuine singular H1 of the literal degenerate relation quotient. This case
is excluded by the external orientable admissibility premise and has disc
boundary rather than zero boundary components. -/
def actualOrientableZeroZeroH1Coordinates :
    H1Q (Quot (OrientableRel 0 0)) ≃ₗ[ℚ] (Fin 0 → ℚ) :=
  (homotopyEquivH1LinearEquiv
    (quotientNoRelationHomeomorph Complex.ClosedUnitDisc (OrientableRel 0 0)
      orientableZeroZero_noRelations).toHomotopyEquiv).trans actualClosedUnitDiscH1Coordinates

def actualNonOrientableZeroZeroH1Coordinates :
    H1Q (Quot (NonOrientableRel 0 0)) ≃ₗ[ℚ] (Fin 0 → ℚ) :=
  (homotopyEquivH1LinearEquiv
    (quotientNoRelationHomeomorph Complex.ClosedUnitDisc (NonOrientableRel 0 0)
      nonOrientableZeroZero_noRelations).toHomotopyEquiv).trans actualClosedUnitDiscH1Coordinates

/-! ## Actual Circle boundary traces and their singular-H1 maps
These maps are produced from the literal relation, including full closed
parameter ranges. Embedding/disjointness/intrinsic-boundary equality remain
separate required geometric proofs.
-/

/-- A continuous real parameter with equal endpoints descends to the actual
circle. No arbitrary homeomorphic chart transport or smooth assertion is used. -/
def circleOfPeriodicParameter (X : Type u) [TopologicalSpace X]
    (f : C(ℝ, X)) (hf : f 0 = f 1) : C(Circle, X) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  let g : C(AddCircle (1 : ℝ), X) :=
    ⟨AddCircle.liftIco 1 0 f, AddCircle.liftIco_zero_continuous hf f.continuous.continuousOn⟩
  exact g.comp ⟨(AddCircle.homeomorphCircle (T := (1 : ℝ)) (by norm_num)).symm,
    (AddCircle.homeomorphCircle (T := (1 : ℝ)) (by norm_num)).symm.continuous⟩

/-- Literal parameter evaluation on the entire chosen half-open representative. -/
theorem circleOfPeriodicParameter_at (X : Type u) [TopologicalSpace X]
    (f : C(ℝ, X)) (hf : f 0 = f 1) (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    circleOfPeriodicParameter X f hf
        (AddCircle.homeomorphCircle (T := (1 : ℝ)) (by norm_num) (x : AddCircle (1 : ℝ))) =
      f x := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  simp only [circleOfPeriodicParameter, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, Homeomorph.symm_apply_apply]
  exact AddCircle.liftIco_zero_coe_apply hx

/-- The descended circle contains the whole closed path, including both
identified endpoints. This statement is not restricted to interior samples. -/
theorem circleOfPeriodicParameter_range (X : Type u) [TopologicalSpace X]
    (f : C(ℝ, X)) (hf : f 0 = f 1) :
    Set.range (circleOfPeriodicParameter X f hf) = f '' Set.Icc (0 : ℝ) 1 := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  ext y
  constructor
  · rintro ⟨z, hz⟩
    let r := AddCircle.equivIco (1 : ℝ) 0
      ((AddCircle.homeomorphCircle (T := (1 : ℝ)) (by norm_num)).symm z)
    refine ⟨r, ⟨r.2.1, ?_⟩, ?_⟩
    · exact le_of_lt (by simpa using r.2.2)
    · change AddCircle.liftIco 1 0 f _ = y at hz
      exact hz
  · rintro ⟨x, hx, hxy⟩
    by_cases hlt : x < 1
    · refine ⟨AddCircle.homeomorphCircle (T := (1 : ℝ)) (by norm_num)
        (x : AddCircle (1 : ℝ)), ?_⟩
      rw [circleOfPeriodicParameter_at X f hf x ⟨hx.1, hlt⟩]
      exact hxy
    · have he : x = 1 := by linarith [hx.2]
      subst x
      refine ⟨AddCircle.homeomorphCircle (T := (1 : ℝ)) (by norm_num)
        ((0 : ℝ) : AddCircle (1 : ℝ)), ?_⟩
      rw [circleOfPeriodicParameter_at X f hf 0 (by constructor <;> norm_num)]
      exact hf.trans hxy

def orientableBoundaryParameter (p n : ℕ) (i : Fin n) : C(ℝ, Quot (OrientableRel p n)) where
  toFun x := Quot.mk _ (Complex.ClosedUnitDisc.bdyPtOfReal
    (-((3 : ℝ) * i + 1 + x) / ((4 : ℝ) * p + 3 * n)))
  continuous_toFun := by
    apply continuous_quot_mk.comp
    apply continuous_actualDiscBoundaryPoints.comp
    fun_prop

theorem orientableBoundaryParameter_endpoints (p n : ℕ) (i : Fin n) :
    orientableBoundaryParameter p n i 0 = orientableBoundaryParameter p n i 1 :=
  orientableBoundaryPath_endpoints p n i

def orientableBoundaryCircle (p n : ℕ) (i : Fin n) : C(Circle, Quot (OrientableRel p n)) :=
  circleOfPeriodicParameter _ (orientableBoundaryParameter p n i)
    (orientableBoundaryParameter_endpoints p n i)

theorem orientableBoundaryCircle_range (p n : ℕ) (i : Fin n) :
    Set.range (orientableBoundaryCircle p n i) =
      (orientableBoundaryParameter p n i) '' Set.Icc (0 : ℝ) 1 :=
  circleOfPeriodicParameter_range _ _ _

theorem orientableBoundaryCircle_range_compact (p n : ℕ) (i : Fin n) :
    IsCompact (Set.range (orientableBoundaryCircle p n i)) :=
  isCompact_range (orientableBoundaryCircle p n i).continuous

theorem orientableBoundaryCircle_range_connected (p n : ℕ) (i : Fin n) :
    IsConnected (Set.range (orientableBoundaryCircle p n i)) :=
  isConnected_range (orientableBoundaryCircle p n i).continuous

/-- The actual singular H1 map of the generated literal boundary circle. Its
domain is the existing actual H1Q Circle, not an assumed rank-one substitute. -/
def orientableBoundaryH1Map (p n : ℕ) (i : Fin n) :
    H1Q Circle →ₗ[ℚ] H1Q (Quot (OrientableRel p n)) :=
  (H1Functor.map (TopCat.ofHom (orientableBoundaryCircle p n i))).hom

def nonOrientableBoundaryParameter (p n : ℕ) (i : Fin n) : C(ℝ, Quot (NonOrientableRel p n)) where
  toFun x := Quot.mk _ (Complex.ClosedUnitDisc.bdyPtOfReal
    (-((3 : ℝ) * i + 1 + x) / ((2 : ℝ) * p + 3 * n)))
  continuous_toFun := by
    apply continuous_quot_mk.comp
    apply continuous_actualDiscBoundaryPoints.comp
    fun_prop

theorem nonOrientableBoundaryParameter_endpoints (p n : ℕ) (i : Fin n) :
    nonOrientableBoundaryParameter p n i 0 = nonOrientableBoundaryParameter p n i 1 :=
  nonOrientableBoundaryPath_endpoints p n i

def nonOrientableBoundaryCircle (p n : ℕ) (i : Fin n) : C(Circle, Quot (NonOrientableRel p n)) :=
  circleOfPeriodicParameter _ (nonOrientableBoundaryParameter p n i)
    (nonOrientableBoundaryParameter_endpoints p n i)

theorem nonOrientableBoundaryCircle_range (p n : ℕ) (i : Fin n) :
    Set.range (nonOrientableBoundaryCircle p n i) =
      (nonOrientableBoundaryParameter p n i) '' Set.Icc (0 : ℝ) 1 :=
  circleOfPeriodicParameter_range _ _ _

theorem nonOrientableBoundaryCircle_range_compact (p n : ℕ) (i : Fin n) :
    IsCompact (Set.range (nonOrientableBoundaryCircle p n i)) :=
  isCompact_range (nonOrientableBoundaryCircle p n i).continuous

theorem nonOrientableBoundaryCircle_range_connected (p n : ℕ) (i : Fin n) :
    IsConnected (Set.range (nonOrientableBoundaryCircle p n i)) :=
  isConnected_range (nonOrientableBoundaryCircle p n i).continuous

def nonOrientableBoundaryH1Map (p n : ℕ) (i : Fin n) :
    H1Q Circle →ₗ[ℚ] H1Q (Quot (NonOrientableRel p n)) :=
  (H1Functor.map (TopCat.ofHom (nonOrientableBoundaryCircle p n i))).hom

/-- Actual written boundary images to be compared with the intrinsic manifold
boundary. No equality with that intrinsic boundary is assumed in this definition. -/
def orientableWrittenBoundary (p n : ℕ) : Set (Quot (OrientableRel p n)) :=
  ⋃ i : Fin n, Set.range (orientableBoundaryCircle p n i)

def nonOrientableWrittenBoundary (p n : ℕ) : Set (Quot (NonOrientableRel p n)) :=
  ⋃ i : Fin n, Set.range (nonOrientableBoundaryCircle p n i)

/-! The following calculation is for the actual singular H1 of Circle. The
positive generator comes from the literal counterclockwise loop, and both
inverse laws come from the existing genuine degree-one Hurewicz equivalence. -/
open scoped TensorProduct
open KnotHolonomy.Topology.RationalHurewicz
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Topology.SingularLoopClass

/-- Actual abelianized Circle loops have integer coordinates. -/
def circleAbelianCoordinates : AbelianLoopModule (1 : Circle) ≃ₗ[ℤ] ℤ :=
  (circlePi1EquivInt.abelianizationCongr.trans
    (Abelianization.equivOfComm (H := Multiplicative ℤ)).symm).toAdditiveLeft.toIntLinearEquiv

@[simp] theorem circleAbelianCoordinates_positive :
    circleAbelianCoordinates (Additive.ofMul (Abelianization.of positiveClass)) = 1 := by
  change Multiplicative.toAdd ((Abelianization.equivOfComm (H := Multiplicative ℤ)).symm
    (circlePi1EquivInt.abelianizationCongr (Abelianization.of positiveClass))) = 1
  rw [abelianizationCongr_of, positive_generator_normalization]
  rfl

/-- Rationalization of the actual abelianized Circle loop group. -/
def circleTensorCoordinates : (ℚ ⊗[ℤ] AbelianLoopModule (1 : Circle)) ≃ₗ[ℚ] ℚ :=
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ ℚ) circleAbelianCoordinates).trans
    (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ)

@[simp] theorem circleTensorCoordinates_positive (q : ℚ) :
    circleTensorCoordinates (q ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of positiveClass)) = q := by
  simp [circleTensorCoordinates]

/-- Genuine singular H1 of Circle, with its positive generator normalization. -/
def circleH1Coordinates : H1Q Circle ≃ₗ[ℚ] ℚ :=
  (degreeOneHurewiczQ (1 : Circle)).symm.trans circleTensorCoordinates

@[simp] theorem circleH1Coordinates_positive (q : ℚ) :
    circleH1Coordinates (q • loopClass positiveLoop) = q := by
  rw [← degreeOneHurewiczQ_loop]
  change circleTensorCoordinates ((degreeOneHurewiczQ (1 : Circle)).symm
    (degreeOneHurewiczQ (1 : Circle)
      (q ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of positiveClass)))) = q
  rw [LinearEquiv.symm_apply_apply, circleTensorCoordinates_positive]

@[simp] theorem circleH1Coordinates_symm (q : ℚ) :
    circleH1Coordinates.symm q = q • loopClass positiveLoop := by
  apply circleH1Coordinates.injective
  rw [LinearEquiv.apply_symm_apply, circleH1Coordinates_positive]

/-- Actual singular H1 of Circle is finite dimensional, proved through the
constructed linear equivalence rather than assumed as a dimension field. -/
theorem circleH1Finite : FiniteDimensional ℚ (H1Q Circle) :=
  LinearEquiv.finiteDimensional circleH1Coordinates.symm

theorem circleH1_rank : Module.finrank ℚ (H1Q Circle) = 1 := by
  rw [circleH1Coordinates.finrank_eq, Module.finrank_self]

/-- Actual boundary homology maps after identifying the source with Q by the
proved positive Circle generator. Target model coordinates remain a separate
singular-comparison proof obligation. -/
def orientableBoundaryCoefficientMap (p n : ℕ) (i : Fin n) :
    ℚ →ₗ[ℚ] H1Q (Quot (OrientableRel p n)) :=
  (orientableBoundaryH1Map p n i).comp circleH1Coordinates.symm.toLinearMap

def nonOrientableBoundaryCoefficientMap (p n : ℕ) (i : Fin n) :
    ℚ →ₗ[ℚ] H1Q (Quot (NonOrientableRel p n)) :=
  (nonOrientableBoundaryH1Map p n i).comp circleH1Coordinates.symm.toLinearMap

@[simp] theorem orientableBoundaryCoefficientMap_apply (p n : ℕ) (i : Fin n) (q : ℚ) :
    orientableBoundaryCoefficientMap p n i q =
      q • orientableBoundaryH1Map p n i (loopClass positiveLoop) := by
  simp [orientableBoundaryCoefficientMap, circleH1Coordinates_symm]

@[simp] theorem nonOrientableBoundaryCoefficientMap_apply (p n : ℕ) (i : Fin n) (q : ℚ) :
    nonOrientableBoundaryCoefficientMap p n i q =
      q • nonOrientableBoundaryH1Map p n i (loopClass positiveLoop) := by
  simp [nonOrientableBoundaryCoefficientMap, circleH1Coordinates_symm]

/-! Literal singular-loop naturality ties the actual Circle coefficient maps to
actual model loops. It does not identify written boundary with intrinsic
boundary and does not assume any polygon/singular comparison. -/
open CategoryTheory AlgebraicTopology

/-- Actual singular chain map induced by the supplied continuous map. -/
def actualSingularChainMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : chainComplexQ X ⟶ chainComplexQ Y :=
  SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) rationalCoefficient

theorem pathChain_natural {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x y : X} (γ : Path x y) :
    pathChain γ ≫ (actualSingularChainMap f).f 1 = pathChain (γ.map f.continuous) := by
  rw [pathChain, actualSingularChainMap, SSet.ι_chainComplexMap_f]
  rfl

theorem loopCycle_natural {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x : X} (γ : Path x x) :
    loopCycle γ ≫ HomologicalComplex.cyclesMap (actualSingularChainMap f) 1 =
      loopCycle (γ.map f.continuous) := by
  apply (cancel_mono ((chainComplexQ Y).iCycles 1)).1
  rw [Category.assoc, HomologicalComplex.cyclesMap_i, ← Category.assoc,
    loopCycle_iCycles, loopCycle_iCycles, pathChain_natural]

theorem loopClassMap_natural {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x : X} (γ : Path x x) :
    loopClassMap γ ≫ H1Functor.map (TopCat.ofHom f) =
      loopClassMap (γ.map f.continuous) := by
  change (loopCycle γ ≫ (chainComplexQ X).homologyπ 1) ≫
    HomologicalComplex.homologyMap (actualSingularChainMap f) 1 = _
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality,
    ← Category.assoc, loopCycle_natural]
  rfl

/-- Functoriality for the actual rational singular class of every actual loop. -/
theorem loopClass_natural {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x : X} (γ : Path x x) :
    (H1Functor.map (TopCat.ofHom f)).hom (loopClass γ) =
      loopClass (γ.map f.continuous) := by
  exact congrArg (fun F : rationalCoefficient ⟶ H1Object Y => F.hom (ULift.up (1 : ℚ)))
    (loopClassMap_natural f γ)

/-- Full closed-interval evaluation, including the identified final endpoint. -/
theorem circleOfPeriodicParameter_atClosed (X : Type u) [TopologicalSpace X]
    (f : C(ℝ, X)) (hf : f 0 = f 1) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    circleOfPeriodicParameter X f hf
        (AddCircle.homeomorphCircle (T := (1 : ℝ)) (by norm_num) (x : AddCircle (1 : ℝ))) =
      f x := by
  by_cases hlt : x < 1
  · exact circleOfPeriodicParameter_at X f hf x ⟨hx.1, hlt⟩
  · have he : x = 1 := by linarith [hx.2]
    subst x
    calc
      _ = circleOfPeriodicParameter X f hf
        (AddCircle.homeomorphCircle (T := (1 : ℝ)) (by norm_num) (0 : AddCircle (1 : ℝ))) := by
          rw [AddCircle.coe_period]
      _ = f 0 := circleOfPeriodicParameter_at X f hf 0 (by norm_num)
      _ = f 1 := hf

/-- The positive Circle loop traverses the actual full written boundary
parameter; its endpoints are included rather than omitted by Ico notation. -/
theorem circleOfPeriodicParameter_positiveLoop (X : Type u) [TopologicalSpace X]
    (f : C(ℝ, X)) (hf : f 0 = f 1) (t : unitInterval) :
    circleOfPeriodicParameter X f hf (positiveLoop t) = f (t : ℝ) := by
  have hp : positiveLoop t = AddCircle.homeomorphCircle (T := (1 : ℝ))
      (by norm_num) ((t : ℝ) : AddCircle (1 : ℝ)) := by
    rw [positiveLoop_apply, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
    simp
  rw [hp]
  exact circleOfPeriodicParameter_atClosed X f hf (t : ℝ) t.2

@[simp] theorem orientableBoundaryCircle_positiveLoop (p n : ℕ) (i : Fin n)
    (t : unitInterval) :
    orientableBoundaryCircle p n i (positiveLoop t) = orientableBoundaryParameter p n i (t : ℝ) :=
  circleOfPeriodicParameter_positiveLoop _ _ _ t

@[simp] theorem nonOrientableBoundaryCircle_positiveLoop (p n : ℕ) (i : Fin n)
    (t : unitInterval) :
    nonOrientableBoundaryCircle p n i (positiveLoop t) = nonOrientableBoundaryParameter p n i (t : ℝ) :=
  circleOfPeriodicParameter_positiveLoop _ _ _ t

/-- Exact actual singular H1 image, with the genuine positively normalized
source class and the full literal quotient boundary loop as target. -/
theorem orientableBoundaryCoefficientMap_loop (p n : ℕ) (i : Fin n) (q : ℚ) :
    orientableBoundaryCoefficientMap p n i q = q • loopClass
      (positiveLoop.map (orientableBoundaryCircle p n i).continuous) := by
  rw [orientableBoundaryCoefficientMap_apply]
  exact congrArg (fun z => q • z) (loopClass_natural (orientableBoundaryCircle p n i) positiveLoop)

theorem nonOrientableBoundaryCoefficientMap_loop (p n : ℕ) (i : Fin n) (q : ℚ) :
    nonOrientableBoundaryCoefficientMap p n i q = q • loopClass
      (positiveLoop.map (nonOrientableBoundaryCircle p n i).continuous) := by
  rw [nonOrientableBoundaryCoefficientMap_apply]
  exact congrArg (fun z => q • z) (loopClass_natural (nonOrientableBoundaryCircle p n i) positiveLoop)

/-! Every literal model quotient is path connected and carries the actual
Hurewicz equivalence. The disc face has zero singular class after passage to
its quotient. Identifying the quotient's complete fundamental-group
presentation remains a geometric theorem, not an input genus/H1 field. -/

/-- Surjectivity of the literal quotient of the actual disc proves path
connectedness without a classifier's connectedness certificate. -/
theorem actualDiscQuotientPathConnected
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop) : PathConnectedSpace (Quot r) := by
  let _ : ContractibleSpace Complex.ClosedUnitDisc :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have hsurj : Function.Surjective (Quot.mk r) := by
    intro q
    induction q using Quot.inductionOn with
    | h x => exact ⟨x, rfl⟩
  exact hsurj.pathConnectedSpace continuous_quot_mk

/-- Actual degree-one Hurewicz for each original quotient, supplied with proved
path connectedness. No graph/pi1 presentation is assumed by this factory. -/
def actualDiscQuotientHurewicz
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop) (x : Quot r) :
    (ℚ ⊗[ℤ] AbelianLoopModule x) ≃ₗ[ℚ] H1Q (Quot r) := by
  let _ : PathConnectedSpace (Quot r) := actualDiscQuotientPathConnected r
  exact degreeOneHurewiczQ x

/-- The actual whole boundary Circle inclusion in the original closed disc. -/
def actualDiscBoundaryCircle : C(Circle, Complex.ClosedUnitDisc) :=
  ⟨fun z => ⟨(z : ℂ), z.2.le⟩, continuous_subtype_val.subtype_mk _⟩

/-- Any actual H1 map from a contractible source is zero. -/
theorem actualH1Map_zero_of_contractible {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [ContractibleSpace X] (f : C(X, Y)) :
    (H1Functor.map (TopCat.ofHom f)).hom = 0 := by
  let _ : Subsingleton (H1Q X) := ModuleCat.subsingleton_of_isZero (contractible_H1_isZero X)
  ext h
  have hh : h = 0 := Subsingleton.elim _ _
  simp [hh]

/-- The actual map from the original closed disc to its literal quotient. -/
def actualDiscQuotientMap
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop) :
    C(Complex.ClosedUnitDisc, Quot r) := ⟨Quot.mk r, continuous_quot_mk⟩

/-- The entire original polygon face boundary, not merely its unpaired h arcs. -/
def actualQuotientFaceBoundaryCircle
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop) : C(Circle, Quot r) :=
  (actualDiscQuotientMap r).comp actualDiscBoundaryCircle

/-- The entire polygon face has zero actual singular H1 map because it extends
through the actual contractible disc; this supplies a genuine relation, without
claiming that it is the only relation in model H1. -/
theorem actualQuotientFaceBoundaryH1_zero
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop) :
    (H1Functor.map (TopCat.ofHom (actualQuotientFaceBoundaryCircle r))).hom = 0 := by
  let _ : ContractibleSpace Complex.ClosedUnitDisc :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  change (H1Functor.map (TopCat.ofHom actualDiscBoundaryCircle ≫
    TopCat.ofHom (actualDiscQuotientMap r))).hom = 0
  rw [H1Functor.map_comp, ModuleCat.hom_comp,
    actualH1Map_zero_of_contractible (actualDiscQuotientMap r), LinearMap.zero_comp]

/-- The literal full face boundary loop has zero actual singular class. -/
theorem actualQuotientFaceBoundaryLoop_zero
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop) :
    loopClass (positiveLoop.map (actualQuotientFaceBoundaryCircle r).continuous) = 0 := by
  rw [← loopClass_natural (actualQuotientFaceBoundaryCircle r) positiveLoop,
    actualQuotientFaceBoundaryH1_zero]
  rfl

/-! Literal primitive arcs retain the exact direction of every original gluing.
The orientable paired arc is reversed, while the nonorientable paired arc
retains direction. These statements concern all parameters and the actual
quotient, not an abstract signed word alone. -/

/-- An actual vertex on the boundary of the original disc, in its literal
quotient. The denominator and real written angle remain visible. -/
def actualModelVertex (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop)
    (d a : ℝ) : Quot r := Quot.mk r (Complex.ClosedUnitDisc.bdyPtOfReal (a / d))

/-- A whole actual oriented boundary arc in the original quotient. -/
def actualModelArc (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop)
    (d a b : ℝ) : Path (actualModelVertex r d a) (actualModelVertex r d b) where
  toFun t := Quot.mk r (Complex.ClosedUnitDisc.bdyPtOfReal ((a + (b - a) * (t : ℝ)) / d))
  continuous_toFun := continuous_quot_mk.comp
    (continuous_actualDiscBoundaryPoints.comp (by fun_prop))
  source' := by simp [actualModelVertex]
  target' := by simp [actualModelVertex]

/-- Both endpoints and every intermediate parameter of the original a gluing. -/
theorem orientable_a_whole (p n : ℕ) (i : Fin p) (t : unitInterval) :
    actualModelArc (OrientableRel p n) (4 * p + 3 * n)
      (4 * (i.val : ℝ)) (4 * (i.val : ℝ) + 1) t =
    actualModelArc (OrientableRel p n) (4 * p + 3 * n)
      (4 * (i.val : ℝ) + 3) (4 * (i.val : ℝ) + 2) t := by
  change Quot.mk _ _ = Quot.mk _ _
  convert Quot.sound (OrientableRel.a t i) using 1 <;> congr 2 <;> ring

/-- Both endpoints and every intermediate parameter of the original b gluing. -/
theorem orientable_b_whole (p n : ℕ) (i : Fin p) (t : unitInterval) :
    actualModelArc (OrientableRel p n) (4 * p + 3 * n)
      (4 * (i.val : ℝ) + 1) (4 * (i.val : ℝ) + 2) t =
    actualModelArc (OrientableRel p n) (4 * p + 3 * n)
      (4 * (i.val : ℝ) + 4) (4 * (i.val : ℝ) + 3) t := by
  change Quot.mk _ _ = Quot.mk _ _
  convert Quot.sound (OrientableRel.b t i) using 1 <;> congr 2 <;> ring

/-- The original nonorientable a gluing retains the written direction. -/
theorem nonOrientable_a_whole (p n : ℕ) (i : Fin p) (t : unitInterval) :
    actualModelArc (NonOrientableRel p n) (2 * p + 3 * n)
      (2 * (i.val : ℝ)) (2 * (i.val : ℝ) + 1) t =
    actualModelArc (NonOrientableRel p n) (2 * p + 3 * n)
      (2 * (i.val : ℝ) + 1) (2 * (i.val : ℝ) + 2) t := by
  change Quot.mk _ _ = Quot.mk _ _
  convert Quot.sound (NonOrientableRel.a t i) using 1 <;> congr 2 <;> ring

/-- The literal connector gluing reverses the second written connector. -/
theorem orientable_c_whole (p n : ℕ) (i : Fin n) (t : unitInterval) :
    actualModelArc (OrientableRel p n) (4 * p + 3 * n)
      (-(3 * (i.val : ℝ))) (-(3 * (i.val : ℝ) + 1)) t =
    actualModelArc (OrientableRel p n) (4 * p + 3 * n)
      (-(3 * (i.val : ℝ) + 3)) (-(3 * (i.val : ℝ) + 2)) t := by
  change Quot.mk _ _ = Quot.mk _ _
  convert Quot.sound (OrientableRel.c t i) using 1 <;> congr 2 <;> ring

theorem nonOrientable_c_whole (p n : ℕ) (i : Fin n) (t : unitInterval) :
    actualModelArc (NonOrientableRel p n) (2 * p + 3 * n)
      (-(3 * (i.val : ℝ))) (-(3 * (i.val : ℝ) + 1)) t =
    actualModelArc (NonOrientableRel p n) (2 * p + 3 * n)
      (-(3 * (i.val : ℝ) + 3)) (-(3 * (i.val : ℝ) + 2)) t := by
  change Quot.mk _ _ = Quot.mk _ _
  convert Quot.sound (NonOrientableRel.c t i) using 1 <;> congr 2 <;> ring

/-- All four handle-block corners are the same actual quotient vertex. -/
theorem orientableHandleCorners (p n : ℕ) (i : Fin p) :
    let r := OrientableRel p n
    let d : ℝ := 4 * p + 3 * n
    let a : ℝ := 4 * i.val
    actualModelVertex r d (a + 1) = actualModelVertex r d a ∧
    actualModelVertex r d (a + 2) = actualModelVertex r d a ∧
    actualModelVertex r d (a + 3) = actualModelVertex r d a ∧
    actualModelVertex r d (a + 4) = actualModelVertex r d a := by
  dsimp only
  have ha0 := orientable_a_whole p n i 0
  have ha1 := orientable_a_whole p n i 1
  have hb0 := orientable_b_whole p n i 0
  have hb1 := orientable_b_whole p n i 1
  simp only [Path.source, Path.target] at ha0 ha1 hb0 hb1
  exact ⟨ha1.trans (hb1.trans ha0.symm), hb1.trans ha0.symm, ha0.symm,
    hb0.symm.trans (ha1.trans (hb1.trans ha0.symm))⟩

/-- Both corners of each written nonorientable generator close in the actual
quotient; the second copy has the same direction, not the reverse direction. -/
theorem nonOrientableHandleCorners (p n : ℕ) (i : Fin p) :
    let r := NonOrientableRel p n
    let d : ℝ := 2 * p + 3 * n
    let a : ℝ := 2 * i.val
    actualModelVertex r d (a + 1) = actualModelVertex r d a ∧
    actualModelVertex r d (a + 2) = actualModelVertex r d a := by
  dsimp only
  have ha0 := nonOrientable_a_whole p n i 0
  have ha1 := nonOrientable_a_whole p n i 1
  simp only [Path.source, Path.target] at ha0 ha1
  exact ⟨ha0.symm, ha1.symm.trans ha0.symm⟩

/-- The actual a loop at its actual handle-block vertex. -/
def orientableHandleALoop (p n : ℕ) (i : Fin p) :
    Path (actualModelVertex (OrientableRel p n) (4 * p + 3 * n) (4 * i.val))
      (actualModelVertex (OrientableRel p n) (4 * p + 3 * n) (4 * i.val)) :=
  (actualModelArc (OrientableRel p n) (4 * p + 3 * n)
    (4 * i.val) (4 * i.val + 1)).cast rfl (orientableHandleCorners p n i).1.symm

/-- The actual b loop at the same actual handle-block vertex. -/
def orientableHandleBLoop (p n : ℕ) (i : Fin p) :
    Path (actualModelVertex (OrientableRel p n) (4 * p + 3 * n) (4 * i.val))
      (actualModelVertex (OrientableRel p n) (4 * p + 3 * n) (4 * i.val)) :=
  (actualModelArc (OrientableRel p n) (4 * p + 3 * n)
    (4 * i.val + 1) (4 * i.val + 2)).cast
      (orientableHandleCorners p n i).1.symm (orientableHandleCorners p n i).2.1.symm

/-- The actual nonorientable generator loop at its block vertex. -/
def nonOrientableHandleLoop (p n : ℕ) (i : Fin p) :
    Path (actualModelVertex (NonOrientableRel p n) (2 * p + 3 * n) (2 * i.val))
      (actualModelVertex (NonOrientableRel p n) (2 * p + 3 * n) (2 * i.val)) :=
  (actualModelArc (NonOrientableRel p n) (2 * p + 3 * n)
    (2 * i.val) (2 * i.val + 1)).cast rfl (nonOrientableHandleCorners p n i).1.symm

/-- Reversing an actual loop negates its actual singular H1 class. -/
theorem actualLoopClass_symm {X : Type u} [TopologicalSpace X] {x : X} (γ : Path x x) :
    loopClass γ.symm = - loopClass γ := by
  have hz := loopClass_homotopic (Path.Homotopic.trans_symm γ)
  rw [loopClass_trans, loopClass_refl] at hz
  exact eq_neg_iff_add_eq_zero.mpr (by simpa [add_comm] using hz)

/-- The actual third written edge in an orientable handle block. -/
def orientableHandleAInverseLoop (p n : ℕ) (i : Fin p) :
    Path (actualModelVertex (OrientableRel p n) (4 * p + 3 * n) (4 * i.val))
      (actualModelVertex (OrientableRel p n) (4 * p + 3 * n) (4 * i.val)) :=
  (actualModelArc (OrientableRel p n) (4 * p + 3 * n)
    (4 * i.val + 2) (4 * i.val + 3)).cast
      (orientableHandleCorners p n i).2.1.symm (orientableHandleCorners p n i).2.2.1.symm

/-- The actual fourth written edge in an orientable handle block. -/
def orientableHandleBInverseLoop (p n : ℕ) (i : Fin p) :
    Path (actualModelVertex (OrientableRel p n) (4 * p + 3 * n) (4 * i.val))
      (actualModelVertex (OrientableRel p n) (4 * p + 3 * n) (4 * i.val)) :=
  (actualModelArc (OrientableRel p n) (4 * p + 3 * n)
    (4 * i.val + 3) (4 * i.val + 4)).cast
      (orientableHandleCorners p n i).2.2.1.symm (orientableHandleCorners p n i).2.2.2.symm

/-- The original a identification proves equality of whole actual reversed
loops, including endpoints. The sign is derived from the literal relation. -/
theorem orientableHandleAInverseLoop_eq (p n : ℕ) (i : Fin p) :
    orientableHandleAInverseLoop p n i = (orientableHandleALoop p n i).symm := by
  apply Path.ext
  funext t
  let ts : unitInterval := ⟨1 - (t : ℝ), by constructor <;> linarith [t.2.1, t.2.2]⟩
  symm
  change Quot.mk _ _ = Quot.mk _ _
  convert Quot.sound (OrientableRel.a ts i) using 1 <;> congr 2 <;> dsimp [ts] <;> ring

theorem orientableHandleBInverseLoop_eq (p n : ℕ) (i : Fin p) :
    orientableHandleBInverseLoop p n i = (orientableHandleBLoop p n i).symm := by
  apply Path.ext
  funext t
  let ts : unitInterval := ⟨1 - (t : ℝ), by constructor <;> linarith [t.2.1, t.2.2]⟩
  symm
  change Quot.mk _ _ = Quot.mk _ _
  convert Quot.sound (OrientableRel.b ts i) using 1 <;> congr 2 <;> dsimp [ts] <;> ring

/-- The actual second written copy of a nonorientable generator. -/
def nonOrientableHandleCopyLoop (p n : ℕ) (i : Fin p) :
    Path (actualModelVertex (NonOrientableRel p n) (2 * p + 3 * n) (2 * i.val))
      (actualModelVertex (NonOrientableRel p n) (2 * p + 3 * n) (2 * i.val)) :=
  (actualModelArc (NonOrientableRel p n) (2 * p + 3 * n)
    (2 * i.val + 1) (2 * i.val + 2)).cast
      (nonOrientableHandleCorners p n i).1.symm (nonOrientableHandleCorners p n i).2.symm

/-- The nonorientable repeated edge has equal actual loop, rather than inverse.
This is a literal quotient relation theorem, not yet native OA exclusion. -/
theorem nonOrientableHandleCopyLoop_eq (p n : ℕ) (i : Fin p) :
    nonOrientableHandleCopyLoop p n i = nonOrientableHandleLoop p n i := by
  apply Path.ext
  funext t
  exact (nonOrientable_a_whole p n i t).symm

/-- The actual four-edge commutator block in its actual quotient. -/
def orientableHandleBlockLoop (p n : ℕ) (i : Fin p) :=
  (((orientableHandleALoop p n i).trans (orientableHandleBLoop p n i)).trans
    (orientableHandleAInverseLoop p n i)).trans (orientableHandleBInverseLoop p n i)

/-- Actual singular cancellation for each literal orientable handle block. -/
theorem orientableHandleBlock_class_zero (p n : ℕ) (i : Fin p) :
    loopClass (orientableHandleBlockLoop p n i) = 0 := by
  simp only [orientableHandleBlockLoop, loopClass_trans,
    orientableHandleAInverseLoop_eq, orientableHandleBInverseLoop_eq, actualLoopClass_symm]
  abel

/-- The actual two-edge nonorientable block in its actual quotient. -/
def nonOrientableHandleBlockLoop (p n : ℕ) (i : Fin p) :=
  (nonOrientableHandleLoop p n i).trans (nonOrientableHandleCopyLoop p n i)

/-- The coefficient2 is proved for the actual singular class of the physical
block, and is not only an exponent-sum calculation in a free module. -/
theorem nonOrientableHandleBlock_class_twice (p n : ℕ) (i : Fin p) :
    loopClass (nonOrientableHandleBlockLoop p n i) =
      (2 : ℚ) • loopClass (nonOrientableHandleLoop p n i) := by
  rw [nonOrientableHandleBlockLoop, loopClass_trans, nonOrientableHandleCopyLoop_eq, two_smul]

open KnotHolonomy.Topology.SingularPathOpcycles

/-- Singular path chains depend on the full actual continuous path, and not on
which equal endpoint expression was used in its Path type. -/
theorem pathChain_eq_of_coe_eq {X : Type u} [TopologicalSpace X]
    {a b c d : X} (p : Path a b) (q : Path c d) (h : ∀ t, p t = q t) :
    pathChain p = pathChain q := by
  have hc : p.toContinuousMap = q.toContinuousMap := ContinuousMap.ext h
  simp only [pathChain, pathSimplex, hc]

theorem pathOpclass_eq_of_coe_eq {X : Type u} [TopologicalSpace X]
    {a b c d : X} (p : Path a b) (q : Path c d) (h : ∀ t, p t = q t) :
    pathOpclass p = pathOpclass q := by
  rw [pathOpclass, pathOpclass, pathChain_eq_of_coe_eq p q h]

theorem pathOpclass_zero_of_loopClass_zero {X : Type u} [TopologicalSpace X]
    {x : X} (γ : Path x x) (h : loopClass γ = 0) : pathOpclass γ = 0 := by
  have hm : loopClassMap γ = 0 := by
    apply rationalCoefficient_hom_ext
    exact h
  rw [← loopClassMap_homologyι, hm, Limits.zero_comp]

/-- A real affine path is the literal angular lift before the disc quotient. -/
def actualRealAffinePath (a b : ℝ) : Path a b where
  toFun t := a + (b - a) * (t : ℝ)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

def actualModelAngleMap (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop)
    (d : ℝ) : C(ℝ, Quot r) :=
  ⟨fun a => actualModelVertex r d a, continuous_quot_mk.comp
    (continuous_actualDiscBoundaryPoints.comp (by fun_prop))⟩

theorem actualModelArc_eq_map (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop)
    (d a b : ℝ) : actualModelArc r d a b =
      (actualRealAffinePath a b).map (actualModelAngleMap r d).continuous := by
  apply Path.ext
  rfl

/-- Actual angular arcs concatenate additively in singular opcycles. This is
proved through a homotopy of their actual real lifts and the genuine singular
chain quotient, not an abstract edge-count identity. -/
theorem actualModelArc_opclass_add
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop) (d a b c : ℝ) :
    pathOpclass (actualModelArc r d a c) =
      pathOpclass (actualModelArc r d a b) + pathOpclass (actualModelArc r d b c) := by
  let l := ((actualRealAffinePath a b).trans (actualRealAffinePath b c)).trans
    (actualRealAffinePath a c).symm
  have hh := SimplyConnectedSpace.paths_homotopic l (Path.refl a)
  have hm := pathOpclass_homotopy (hh.map (actualModelAngleMap r d)).some
  have hr : pathOpclass ((Path.refl a).map (actualModelAngleMap r d).continuous) = 0 := by
    change pathOpclass (Path.refl ((actualModelAngleMap r d) a)) = 0
    exact pathOpclass_refl _
  rw [hr] at hm
  dsimp only [l] at hm
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm] at hm
  change pathOpclass (((actualModelArc r d a b).trans (actualModelArc r d b c)).trans
    (actualModelArc r d a c).symm) = 0 at hm
  rw [pathOpclass_trans, pathOpclass_trans, pathOpclass_symm] at hm
  apply Eq.symm
  apply sub_eq_zero.mp
  calc
    _ = pathOpclass (actualModelArc r d a b) + pathOpclass (actualModelArc r d b c) +
        -pathOpclass (actualModelArc r d a c) := by abel
    _ = 0 := hm

/-- The actual positive complete face arc, including its identified endpoints,
has zero singular opcycle class because of the genuine disc face extension. -/
theorem actualFullFaceArc_opclass_zero
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop) (d : ℝ) (hd : d ≠ 0) :
    pathOpclass (actualModelArc r d 0 d) = 0 := by
  let γ := positiveLoop.map (actualQuotientFaceBoundaryCircle r).continuous
  have hc : ∀ t, actualModelArc r d 0 d t = γ t := by
    intro t
    change Quot.mk r (Complex.ClosedUnitDisc.bdyPtOfReal
      ((0 + (d - 0) * (t : ℝ)) / d)) =
      Quot.mk r (Complex.ClosedUnitDisc.bdyPtOfReal (t : ℝ))
    congr 2
    field_simp [hd]
    ring
  rw [pathOpclass_eq_of_coe_eq _ γ hc]
  exact pathOpclass_zero_of_loopClass_zero γ (actualQuotientFaceBoundaryLoop_zero r)

/-- The literal original disc boundary parameter has period1. -/
theorem actualDiscBoundaryPoints_period (x : ℝ) :
    Complex.ClosedUnitDisc.bdyPtOfReal (x + 1) = Complex.ClosedUnitDisc.bdyPtOfReal x := by
  apply Subtype.ext
  have h1 : Real.fourierChar 1 = (1 : Circle) := by
    rw [Real.fourierChar_apply']
    simp
  have he : Real.fourierChar (x + 1) = Real.fourierChar x := by
    rw [Real.fourierChar.map_add_eq_mul, h1, mul_one]
  exact congrArg (fun z : Circle => (z : ℂ)) he

theorem actualModelVertex_period
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop) (d a : ℝ) (hd : d ≠ 0) :
    actualModelVertex r d (a + d) = actualModelVertex r d a := by
  unfold actualModelVertex
  have he : (a + d) / d = a / d + 1 := by field_simp [hd]
  rw [he, actualDiscBoundaryPoints_period]

/-- Whole actual arcs, not only their endpoints, are invariant under adding
the complete original polygon period to their two written angular endpoints. -/
theorem actualModelArc_opclass_period
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop)
    (d a b : ℝ) (hd : d ≠ 0) :
    pathOpclass (actualModelArc r d (a + d) (b + d)) =
      pathOpclass (actualModelArc r d a b) := by
  apply pathOpclass_eq_of_coe_eq
  intro t
  change actualModelVertex r d ((a + d) + ((b + d) - (a + d)) * (t : ℝ)) =
    actualModelVertex r d (a + (b - a) * (t : ℝ))
  convert actualModelVertex_period r d (a + (b - a) * (t : ℝ)) hd using 1
  congr 1
  ring

/-- Reversing the written angular endpoints reverses the full actual path. -/
theorem actualModelArc_symm
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop) (d a b : ℝ) :
    (actualModelArc r d a b).symm = actualModelArc r d b a := by
  apply Path.ext
  funext t
  change Quot.mk r (Complex.ClosedUnitDisc.bdyPtOfReal ((a + (b - a) * (1 - (t : ℝ))) / d)) =
    Quot.mk r (Complex.ClosedUnitDisc.bdyPtOfReal ((b + (a - b) * (t : ℝ)) / d))
  congr 2
  ring

theorem actualModelArc_opclass_reverse
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop) (d a b : ℝ) :
    pathOpclass (actualModelArc r d b a) = -pathOpclass (actualModelArc r d a b) := by
  rw [← actualModelArc_symm, pathOpclass_symm]

theorem actualModelArc_opclass_refl
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop) (d a : ℝ) :
    pathOpclass (actualModelArc r d a a) = 0 := by
  rw [pathOpclass_eq_of_coe_eq _ (Path.refl (actualModelVertex r d a))
    (by intro t; simp [actualModelArc, actualModelVertex])]
  exact pathOpclass_refl _

/-- Literal finite angular subdivision of the whole actual path, with the
actual singular quotient and every connector retained. -/
theorem actualModelArc_opclass_sum
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop) (d step : ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range k, pathOpclass (actualModelArc r d
      (step * (i : ℝ)) (step * ((i + 1 : ℕ) : ℝ))) =
      pathOpclass (actualModelArc r d 0 (step * (k : ℝ))) := by
  let P (a b : ℝ) := pathOpclass (actualModelArc r d a b)
  change ∑ i ∈ Finset.range k, P (step * (i : ℝ)) (step * ((i + 1 : ℕ) : ℝ)) =
    P 0 (step * (k : ℝ))
  induction k with
  | zero =>
    have hz : P 0 0 = 0 := actualModelArc_opclass_refl r d 0
    simpa only [Finset.sum_range_zero, Nat.cast_zero, mul_zero] using hz.symm
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    exact (actualModelArc_opclass_add r d 0 (step * (k : ℝ))
      (step * ((k + 1 : ℕ) : ℝ))).symm

/-- The true disc face relates the positively written handle segment to the
negatively written boundary segment. Thus a later relation-module comparison
must preserve this literal sign convention rather than guessing it from names. -/
theorem actualFace_opclass_balance
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop) (d s : ℝ) (hd : d ≠ 0) :
    pathOpclass (actualModelArc r d 0 s) =
      pathOpclass (actualModelArc r d 0 (s - d)) := by
  let P (a b : ℝ) := pathOpclass (actualModelArc r d a b)
  change P 0 s = P 0 (s - d)
  have hs : P s d = P (s - d) 0 := by
    have ht := actualModelArc_opclass_period r d (s - d) 0 hd
    change P (s - d + d) (0 + d) = P (s - d) 0 at ht
    simpa only [sub_add_cancel, zero_add] using ht
  have hz : P 0 d = 0 := actualFullFaceArc_opclass_zero r d hd
  have hadd : P 0 d = P 0 s + P s d := actualModelArc_opclass_add r d 0 s d
  have hrev : P (s - d) 0 = -P 0 (s - d) := actualModelArc_opclass_reverse r d 0 (s - d)
  rw [hadd, hs, hrev] at hz
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hz)

/-! Actual original model block calculations after full face balance.
These concrete original model relations will connect the physical face to
singular classes. No completeness, intrinsic boundary, or orientation
classification statement is assumed by this draft. -/

@[simp] theorem pathOpclass_cast {X : Type u} [TopologicalSpace X]
    {a b a' b' : X} (γ : Path a b) (ha : a' = a) (hb : b' = b) :
    pathOpclass (γ.cast ha hb) = pathOpclass γ := rfl

/-- The whole actual four-edge orientable block has zero singular opcycle,
proved from the original quotient arc directions and genuine loop cancellation. -/
theorem orientableHandleBlock_opclass_zero (p n : ℕ) (i : Fin p) :
    pathOpclass (actualModelArc (OrientableRel p n) (4 * p + 3 * n)
      (4 * i.val) (4 * i.val + 4)) = 0 := by
  let r := OrientableRel p n
  let d : ℝ := 4 * p + 3 * n
  let a : ℝ := 4 * i.val
  let P (x y : ℝ) := pathOpclass (actualModelArc r d x y)
  change P a (a + 4) = 0
  have h4 : P a (a + 4) = ((P a (a + 1) + P (a + 1) (a + 2)) +
      P (a + 2) (a + 3)) + P (a + 3) (a + 4) := by
    have h1 : P a (a + 2) = P a (a + 1) + P (a + 1) (a + 2) :=
      actualModelArc_opclass_add r d a (a + 1) (a + 2)
    have h2 : P a (a + 3) = P a (a + 2) + P (a + 2) (a + 3) :=
      actualModelArc_opclass_add r d a (a + 2) (a + 3)
    have h3 : P a (a + 4) = P a (a + 3) + P (a + 3) (a + 4) :=
      actualModelArc_opclass_add r d a (a + 3) (a + 4)
    rw [h3, h2, h1]
  have hb : pathOpclass (orientableHandleBlockLoop p n i) =
      ((P a (a + 1) + P (a + 1) (a + 2)) + P (a + 2) (a + 3)) + P (a + 3) (a + 4) := by
    simp only [orientableHandleBlockLoop, pathOpclass_trans]
    rfl
  have hz := pathOpclass_zero_of_loopClass_zero (orientableHandleBlockLoop p n i)
    (orientableHandleBlock_class_zero p n i)
  rw [hb] at hz
  exact h4.trans hz

/-- The two literal nonorientable written edges add the same actual singular
edge class twice. This is not an orientation obstruction theorem. -/
theorem nonOrientableHandleBlock_opclass_twice (p n : ℕ) (i : Fin p) :
    pathOpclass (actualModelArc (NonOrientableRel p n) (2 * p + 3 * n)
      (2 * i.val) (2 * i.val + 2)) =
    pathOpclass (actualModelArc (NonOrientableRel p n) (2 * p + 3 * n)
      (2 * i.val) (2 * i.val + 1)) +
    pathOpclass (actualModelArc (NonOrientableRel p n) (2 * p + 3 * n)
      (2 * i.val) (2 * i.val + 1)) := by
  let r := NonOrientableRel p n
  let d : ℝ := 2 * p + 3 * n
  let a : ℝ := 2 * i.val
  let P (x y : ℝ) := pathOpclass (actualModelArc r d x y)
  change P a (a + 2) = P a (a + 1) + P a (a + 1)
  have hs : P a (a + 1) = P (a + 1) (a + 2) :=
    pathOpclass_eq_of_coe_eq _ _ (nonOrientable_a_whole p n i)
  have ha : P a (a + 2) = P a (a + 1) + P (a + 1) (a + 2) :=
    actualModelArc_opclass_add r d a (a + 1) (a + 2)
  rw [ha, ← hs]

/-- The actual negatively written h loop supplied by the literal Circle map.
Equality with the intrinsic manifold boundary is a separate OPEN theorem. -/
def orientableWrittenHLoop (p n : ℕ) (i : Fin n) :=
  positiveLoop.map (orientableBoundaryCircle p n i).continuous

def nonOrientableWrittenHLoop (p n : ℕ) (i : Fin n) :=
  positiveLoop.map (nonOrientableBoundaryCircle p n i).continuous

/-- Actual connector cancellation leaves exactly the entire actual h loop.
This includes the identified endpoints and the negative original angle sign. -/
theorem orientableBoundaryBlock_opclass (p n : ℕ) (i : Fin n) :
    pathOpclass (actualModelArc (OrientableRel p n) (4 * p + 3 * n)
      (-(3 * (i.val : ℝ))) (-(3 * (i.val : ℝ) + 3))) =
      pathOpclass (orientableWrittenHLoop p n i) := by
  let r := OrientableRel p n
  let d : ℝ := 4 * p + 3 * n
  let v0 : ℝ := -(3 * i.val)
  let v1 : ℝ := -(3 * i.val + 1)
  let v2 : ℝ := -(3 * i.val + 2)
  let v3 : ℝ := -(3 * i.val + 3)
  let P (a b : ℝ) := pathOpclass (actualModelArc r d a b)
  change P v0 v3 = pathOpclass (orientableWrittenHLoop p n i)
  have hc : P v0 v1 = P v3 v2 :=
    pathOpclass_eq_of_coe_eq _ _ (orientable_c_whole p n i)
  have ha : P v0 v3 = P v0 v2 + P v2 v3 := actualModelArc_opclass_add r d v0 v2 v3
  have hb : P v0 v2 = P v0 v1 + P v1 v2 := actualModelArc_opclass_add r d v0 v1 v2
  have hr : P v2 v3 = -P v3 v2 := actualModelArc_opclass_reverse r d v3 v2
  have hred : P v0 v3 = P v1 v2 := by rw [ha, hb, hr, ← hc]; abel
  rw [hred]
  apply pathOpclass_eq_of_coe_eq
  intro t
  change actualModelArc r d v1 v2 t = orientableBoundaryCircle p n i (positiveLoop t)
  rw [orientableBoundaryCircle_positiveLoop]
  change Quot.mk r (Complex.ClosedUnitDisc.bdyPtOfReal ((v1 + (v2 - v1) * (t : ℝ)) / d)) =
    Quot.mk r (Complex.ClosedUnitDisc.bdyPtOfReal (-(3 * (i.val : ℝ) + 1 + (t : ℝ)) / d))
  congr 2
  dsimp [v1, v2]
  ring

theorem nonOrientableBoundaryBlock_opclass (p n : ℕ) (i : Fin n) :
    pathOpclass (actualModelArc (NonOrientableRel p n) (2 * p + 3 * n)
      (-(3 * (i.val : ℝ))) (-(3 * (i.val : ℝ) + 3))) =
      pathOpclass (nonOrientableWrittenHLoop p n i) := by
  let r := NonOrientableRel p n
  let d : ℝ := 2 * p + 3 * n
  let v0 : ℝ := -(3 * i.val)
  let v1 : ℝ := -(3 * i.val + 1)
  let v2 : ℝ := -(3 * i.val + 2)
  let v3 : ℝ := -(3 * i.val + 3)
  let P (a b : ℝ) := pathOpclass (actualModelArc r d a b)
  change P v0 v3 = pathOpclass (nonOrientableWrittenHLoop p n i)
  have hc : P v0 v1 = P v3 v2 :=
    pathOpclass_eq_of_coe_eq _ _ (nonOrientable_c_whole p n i)
  have ha : P v0 v3 = P v0 v2 + P v2 v3 := actualModelArc_opclass_add r d v0 v2 v3
  have hb : P v0 v2 = P v0 v1 + P v1 v2 := actualModelArc_opclass_add r d v0 v1 v2
  have hr : P v2 v3 = -P v3 v2 := actualModelArc_opclass_reverse r d v3 v2
  have hred : P v0 v3 = P v1 v2 := by rw [ha, hb, hr, ← hc]; abel
  rw [hred]
  apply pathOpclass_eq_of_coe_eq
  intro t
  change actualModelArc r d v1 v2 t = nonOrientableBoundaryCircle p n i (positiveLoop t)
  rw [nonOrientableBoundaryCircle_positiveLoop]
  change Quot.mk r (Complex.ClosedUnitDisc.bdyPtOfReal ((v1 + (v2 - v1) * (t : ℝ)) / d)) =
    Quot.mk r (Complex.ClosedUnitDisc.bdyPtOfReal (-(3 * (i.val : ℝ) + 1 + (t : ℝ)) / d))
  congr 2
  dsimp [v1, v2]
  ring

/-! Actual original quotient free-part geometry after25.
This physical quotient geometry is needed for model completeness and local
orientation, and does not supply desired H1 or global orientation fields. -/
open _root_.Topology

/-- A quotient relation outside an actual open subset cannot identify any
point of that subset with another point. The full equivalence closure is used. -/
theorem eqvGen_eq_of_freePart {X : Type u} (r : X → X → Prop) (A : Set X)
    (hr : ∀ x y, r x y → x ∉ A ∧ y ∉ A) {x y : X}
    (h : Relation.EqvGen r x y) (hm : x ∈ A ∨ y ∈ A) : x = y := by
  revert hm
  induction h with
  | rel x y h =>
    intro hm
    rcases hr x y h with ⟨hx, hy⟩
    exact False.elim (hm.elim hx hy)
  | refl x => intro _; rfl
  | symm x y h ih =>
    intro hm
    exact (ih (hm.elim (fun hy => Or.inr hy) (fun hx => Or.inl hx))).symm
  | trans x y z hxy hyz ihxy ihyz =>
    intro hm
    rcases hm with hx | hz
    · have he : x = y := ihxy (Or.inl hx)
      exact he.trans (ihyz (Or.inl (he ▸ hx)))
    · have he : y = z := ihyz (Or.inr hz)
      exact (ihxy (Or.inr (he.symm ▸ hz))).trans he

/-- Every subset of the actual free part is saturated for the full quotient. -/
theorem quotientFreePart_saturation {X : Type u} (r : X → X → Prop) (A U : Set X)
    (hr : ∀ x y, r x y → x ∉ A ∧ y ∉ A) (hU : U ⊆ A) :
    (Quot.mk r) ⁻¹' ((Quot.mk r) '' U) = U := by
  ext x
  constructor
  · rintro ⟨y, hy, he⟩
    have hxy : y = x := eqvGen_eq_of_freePart r A hr (Quot.eqvGen_exact he) (Or.inl (hU hy))
    exact hxy ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- The actual quotient restricted to an open free part is an open embedding.
Continuity, actual injectivity and all open images are proved, rather than
requesting a desired embedding as an input field. -/
theorem quotientFreePart_isOpenEmbedding {X : Type u} [TopologicalSpace X]
    (r : X → X → Prop) (A : Set X) (hA : IsOpen A)
    (hr : ∀ x y, r x y → x ∉ A ∧ y ∉ A) :
    IsOpenEmbedding (fun x : A => Quot.mk r x.val) := by
  have hinj : Function.Injective (fun x : A => Quot.mk r x.val) := by
    intro x y h
    apply Subtype.ext
    exact eqvGen_eq_of_freePart r A hr (Quot.eqvGen_exact h) (Or.inl x.property)
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_quot_mk.comp continuous_subtype_val) hinj
  intro U hU
  have hUV : IsOpen (Subtype.val '' U) := hA.isOpenEmbedding_subtypeVal.isOpenMap U hU
  have hsub : Subtype.val '' U ⊆ A := by
    rintro x ⟨a, ha, rfl⟩
    exact a.property
  have himage : (fun x : A => Quot.mk r x.val) '' U =
      Quot.mk r '' (Subtype.val '' U) := by
    exact (Set.image_image (Quot.mk r) Subtype.val U).symm
  apply isQuotientMap_quot_mk.isOpen_preimage.mp
  have hpre : (Quot.mk r) ⁻¹' ((fun x : A => Quot.mk r x.val) '' U) = Subtype.val '' U :=
    (congrArg (fun V : Set (Quot r) => (Quot.mk r) ⁻¹' V) himage).trans
      (quotientFreePart_saturation r A (Subtype.val '' U) hr hsub)
  exact hpre.symm ▸ hUV

/-- The literal open disc interior before passage to any classification model. -/
def actualDiscInterior : Set Complex.ClosedUnitDisc := {x | ‖x.val‖ < 1}

theorem actualDiscInterior_isOpen : IsOpen actualDiscInterior :=
  isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const

theorem actualDiscBoundaryPoint_not_interior (x : ℝ) :
    Complex.ClosedUnitDisc.bdyPtOfReal x ∉ actualDiscInterior := by
  change ¬‖(x.fourierChar : ℂ)‖ < 1
  simp only [Circle.norm_coe, lt_self_iff_false, not_false_eq_true]

theorem orientableRel_outside_discInterior (p n : ℕ) :
    ∀ x y, OrientableRel p n x y → x ∉ actualDiscInterior ∧ y ∉ actualDiscInterior := by
  intro x y h
  cases h <;> exact ⟨actualDiscBoundaryPoint_not_interior _, actualDiscBoundaryPoint_not_interior _⟩

theorem nonOrientableRel_outside_discInterior (p n : ℕ) :
    ∀ x y, NonOrientableRel p n x y → x ∉ actualDiscInterior ∧ y ∉ actualDiscInterior := by
  intro x y h
  cases h <;> exact ⟨actualDiscBoundaryPoint_not_interior _, actualDiscBoundaryPoint_not_interior _⟩

/-- The original disc's open interior is a genuine open embedded sheet in the
actual orientable quotient. No regularity/smoothness of a foreign homeomorphism
or equality with an intrinsic manifold interior is claimed here. -/
theorem orientable_actualDiscInterior_isOpenEmbedding (p n : ℕ) :
    IsOpenEmbedding (fun x : actualDiscInterior => Quot.mk (OrientableRel p n) x.val) :=
  quotientFreePart_isOpenEmbedding _ actualDiscInterior actualDiscInterior_isOpen
    (orientableRel_outside_discInterior p n)

theorem nonOrientable_actualDiscInterior_isOpenEmbedding (p n : ℕ) :
    IsOpenEmbedding (fun x : actualDiscInterior => Quot.mk (NonOrientableRel p n) x.val) :=
  quotientFreePart_isOpenEmbedding _ actualDiscInterior actualDiscInterior_isOpen
    (nonOrientableRel_outside_discInterior p n)


/-- Actual angular subdivision over every finite index, in singular opcycles. -/
theorem actualModelArc_opclass_sum_fin
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop) (d step : ℝ) (k : ℕ) :
    ∑ i : Fin k, pathOpclass (actualModelArc r d
      (step * (i.val : ℝ)) (step * ((i.val + 1 : ℕ) : ℝ))) =
      pathOpclass (actualModelArc r d 0 (step * (k : ℝ))) := by
  calc
    _ = ∑ i ∈ Finset.range k, pathOpclass (actualModelArc r d
        (step * (i : ℝ)) (step * ((i + 1 : ℕ) : ℝ))) :=
      (Finset.sum_range (fun i : ℕ => pathOpclass (actualModelArc r d
        (step * (i : ℝ)) (step * ((i + 1 : ℕ) : ℝ))))).symm
    _ = _ := actualModelArc_opclass_sum r d step k

/-! Complete actual face relations with the literal negative-angle h trace. -/
theorem orientableWrittenH_opclass_sum (p n : ℕ) :
    ∑ i : Fin n, pathOpclass (orientableWrittenHLoop p n i) =
    pathOpclass (actualModelArc (OrientableRel p n) (4 * p + 3 * n) 0 (-3 * n)) := by
  let r := OrientableRel p n
  let d : ℝ := 4 * p + 3 * n
  let P (a b : ℝ) := pathOpclass (actualModelArc r d a b)
  change ∑ i : Fin n, pathOpclass (orientableWrittenHLoop p n i) = P 0 (-3 * n)
  calc
    _ = ∑ i : Fin n, P (-3 * (i.val : ℝ)) (-3 * ((i.val + 1 : ℕ) : ℝ)) := by
      apply Finset.sum_congr rfl
      intro i _
      have hc := orientableBoundaryBlock_opclass p n i
      change P (-(3 * (i.val : ℝ))) (-(3 * (i.val : ℝ) + 3)) =
        pathOpclass (orientableWrittenHLoop p n i) at hc
      have h0 : -3 * (i.val : ℝ) = -(3 * (i.val : ℝ)) := by ring
      have h1 : -3 * ((i.val + 1 : ℕ) : ℝ) = -(3 * (i.val : ℝ) + 3) := by
        push_cast
        ring
      rw [h0, h1]
      exact hc.symm
    _ = _ := actualModelArc_opclass_sum_fin r d (-3) n

theorem nonOrientableWrittenH_opclass_sum (p n : ℕ) :
    ∑ i : Fin n, pathOpclass (nonOrientableWrittenHLoop p n i) =
    pathOpclass (actualModelArc (NonOrientableRel p n) (2 * p + 3 * n) 0 (-3 * n)) := by
  let r := NonOrientableRel p n
  let d : ℝ := 2 * p + 3 * n
  let P (a b : ℝ) := pathOpclass (actualModelArc r d a b)
  change ∑ i : Fin n, pathOpclass (nonOrientableWrittenHLoop p n i) = P 0 (-3 * n)
  calc
    _ = ∑ i : Fin n, P (-3 * (i.val : ℝ)) (-3 * ((i.val + 1 : ℕ) : ℝ)) := by
      apply Finset.sum_congr rfl
      intro i _
      have hc := nonOrientableBoundaryBlock_opclass p n i
      change P (-(3 * (i.val : ℝ))) (-(3 * (i.val : ℝ) + 3)) =
        pathOpclass (nonOrientableWrittenHLoop p n i) at hc
      have h0 : -3 * (i.val : ℝ) = -(3 * (i.val : ℝ)) := by ring
      have h1 : -3 * ((i.val + 1 : ℕ) : ℝ) = -(3 * (i.val : ℝ) + 3) := by
        push_cast
        ring
      rw [h0, h1]
      exact hc.symm
    _ = _ := actualModelArc_opclass_sum_fin r d (-3) n

/-- The sum of all actual orientable handle blocks vanishes. -/
theorem orientableHandleSegment_opclass_zero (p n : ℕ) :
    pathOpclass (actualModelArc (OrientableRel p n) (4 * p + 3 * n) 0 (4 * p)) = 0 := by
  let r := OrientableRel p n
  let d : ℝ := 4 * p + 3 * n
  let P (a b : ℝ) := pathOpclass (actualModelArc r d a b)
  change P 0 (4 * p) = 0
  have hs : (∑ i : Fin p, P (4 * (i.val : ℝ)) (4 * ((i.val + 1 : ℕ) : ℝ))) = P 0 (4 * p) :=
    actualModelArc_opclass_sum_fin r d 4 p
  have hz : (∑ i : Fin p, P (4 * (i.val : ℝ)) (4 * ((i.val + 1 : ℕ) : ℝ))) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have h1 : 4 * ((i.val + 1 : ℕ) : ℝ) = 4 * (i.val : ℝ) + 4 := by push_cast; ring
    rw [h1]
    exact orientableHandleBlock_opclass_zero p n i
  exact hs.symm.trans hz

/-- The entire literal face gives the actual singular boundary relation.
This proves a true relation, and does not assert that it is the only one. -/
theorem orientableActualFace_opcycle_relation (p n : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ n) :
    ∑ i : Fin n, pathOpclass (orientableWrittenHLoop p n i) = 0 := by
  let r := OrientableRel p n
  let d : ℝ := 4 * p + 3 * n
  let P (a b : ℝ) := pathOpclass (actualModelArc r d a b)
  have hd : d ≠ 0 := by
    have hp : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    rcases hvalid with h | h
    · have hp' : 0 < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      dsimp [d]
      positivity
    · have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      dsimp [d]
      positivity
  have hb := actualFace_opclass_balance r d (4 * p) hd
  change P 0 (4 * p) = P 0 (4 * p - d) at hb
  have he : 4 * (p : ℝ) - d = -3 * n := by dsimp [d]; ring
  rw [he] at hb
  exact (orientableWrittenH_opclass_sum p n).trans
    (hb.symm.trans (orientableHandleSegment_opclass_zero p n))

/-- All actual nonorientable handle blocks contribute twice each actual a edge. -/
theorem nonOrientableHandleSegment_opclass_twice (p n : ℕ) :
    pathOpclass (actualModelArc (NonOrientableRel p n) (2 * p + 3 * n) 0 (2 * p)) =
    ∑ i : Fin p,
      (pathOpclass (actualModelArc (NonOrientableRel p n) (2 * p + 3 * n)
        (2 * i.val) (2 * i.val + 1)) +
       pathOpclass (actualModelArc (NonOrientableRel p n) (2 * p + 3 * n)
        (2 * i.val) (2 * i.val + 1))) := by
  let r := NonOrientableRel p n
  let d : ℝ := 2 * p + 3 * n
  let P (a b : ℝ) := pathOpclass (actualModelArc r d a b)
  change P 0 (2 * p) = ∑ i : Fin p, (P (2 * i.val) (2 * i.val + 1) + P (2 * i.val) (2 * i.val + 1))
  calc
    _ = ∑ i : Fin p, P (2 * (i.val : ℝ)) (2 * ((i.val + 1 : ℕ) : ℝ)) :=
      (actualModelArc_opclass_sum_fin r d 2 p).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have h1 : 2 * ((i.val + 1 : ℕ) : ℝ) = 2 * (i.val : ℝ) + 2 := by push_cast; ring
      rw [h1]
      exact nonOrientableHandleBlock_opclass_twice p n i

/-- The actual nonorientable face satisfies 2 sum(a) = sum(h), where h is
negatively parametrized in the original model. The abstract algebraic +H
relation must therefore send H to the negative of these actual h curves. -/
theorem nonOrientableActualFace_opcycle_relation (p n : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ n) :
    ∑ i : Fin p,
      (pathOpclass (actualModelArc (NonOrientableRel p n) (2 * p + 3 * n)
        (2 * i.val) (2 * i.val + 1)) +
       pathOpclass (actualModelArc (NonOrientableRel p n) (2 * p + 3 * n)
        (2 * i.val) (2 * i.val + 1))) =
    ∑ i : Fin n, pathOpclass (nonOrientableWrittenHLoop p n i) := by
  let r := NonOrientableRel p n
  let d : ℝ := 2 * p + 3 * n
  let P (a b : ℝ) := pathOpclass (actualModelArc r d a b)
  have hd : d ≠ 0 := by
    have hp : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    rcases hvalid with h | h
    · have hp' : 0 < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      dsimp [d]
      positivity
    · have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      dsimp [d]
      positivity
  have hb := actualFace_opclass_balance r d (2 * p) hd
  change P 0 (2 * p) = P 0 (2 * p - d) at hb
  have he : 2 * (p : ℝ) - d = -3 * n := by dsimp [d]; ring
  rw [he] at hb
  exact (nonOrientableHandleSegment_opclass_twice p n).symm.trans
    (hb.trans (nonOrientableWrittenH_opclass_sum p n).symm)


/-- The canonical injection of actual singular H1 into actual singular opcycles. -/
def actualH1ToOpcycles (X : Type u) [TopologicalSpace X] :
    H1Q X →ₗ[ℚ] OpcyclesObject X := (chainComplexQ X).homologyι 1 |>.hom

theorem actualH1ToOpcycles_injective (X : Type u) [TopologicalSpace X] :
    Function.Injective (actualH1ToOpcycles X) :=
  (ModuleCat.mono_iff_injective ((chainComplexQ X).homologyι 1)).mp inferInstance

@[simp] theorem actualH1ToOpcycles_loopClass {X : Type u} [TopologicalSpace X]
    {x : X} (γ : Path x x) : actualH1ToOpcycles X (loopClass γ) =
      (pathOpclass γ).hom (ULift.up (1 : ℚ)) := by
  change (loopClassMap γ ≫ (chainComplexQ X).homologyι 1).hom (ULift.up (1 : ℚ)) = _
  rw [loopClassMap_homologyι]

/-- The entire physical orientable face relation in genuine singular H1. -/
theorem orientableActualFace_H1_relation (p n : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ n) :
    ∑ i : Fin n, loopClass (orientableWrittenHLoop p n i) = 0 := by
  apply actualH1ToOpcycles_injective (Quot (OrientableRel p n))
  simp only [map_sum, map_zero, actualH1ToOpcycles_loopClass]
  have hs := congrArg
    (fun f : rationalCoefficient ⟶ OpcyclesObject (Quot (OrientableRel p n)) =>
      f.hom (ULift.up (1 : ℚ))) (orientableActualFace_opcycle_relation p n hvalid)
  simpa only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] using hs

/-- The actual nonorientable physical face relation has its literal h sign. -/
theorem nonOrientableActualFace_H1_relation_add (p n : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ n) :
    ∑ i : Fin p,
      (loopClass (nonOrientableHandleLoop p n i) + loopClass (nonOrientableHandleLoop p n i)) =
    ∑ i : Fin n, loopClass (nonOrientableWrittenHLoop p n i) := by
  apply actualH1ToOpcycles_injective (Quot (NonOrientableRel p n))
  simp only [map_sum, map_add, actualH1ToOpcycles_loopClass]
  have hr := nonOrientableActualFace_opcycle_relation p n hvalid
  change ∑ i : Fin p,
    (pathOpclass (nonOrientableHandleLoop p n i) + pathOpclass (nonOrientableHandleLoop p n i)) =
    ∑ i : Fin n, pathOpclass (nonOrientableWrittenHLoop p n i) at hr
  have hs := congrArg
    (fun f : rationalCoefficient ⟶ OpcyclesObject (Quot (NonOrientableRel p n)) =>
      f.hom (ULift.up (1 : ℚ))) hr
  simpa only [ModuleCat.hom_sum, ModuleCat.hom_add, LinearMap.sum_apply,
    LinearMap.add_apply] using hs

theorem nonOrientableActualFace_H1_relation (p n : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ n) :
    (2 : ℚ) • (∑ i : Fin p, loopClass (nonOrientableHandleLoop p n i)) =
    ∑ i : Fin n, loopClass (nonOrientableWrittenHLoop p n i) := by
  simpa only [two_smul ℚ, Finset.sum_add_distrib] using
    nonOrientableActualFace_H1_relation_add p n hvalid

/-- Actual finite rational linear combinations of actual singular classes. -/
def finiteActualClassMap {X : Type u} [TopologicalSpace X] (k : ℕ) (v : Fin k → H1Q X) :
    (Fin k → ℚ) →ₗ[ℚ] H1Q X where
  toFun c := ∑ i : Fin k, c i • v i
  map_add' a b := by simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a c := by simp [Pi.smul_apply, Finset.smul_sum, smul_smul]

/-- A physically proved relation gives a map from its relation quotient.
This map is not declared bijective without geometric completeness. -/
def actualRelationModuleMap {X : Type u} [TopologicalSpace X]
    (k : ℕ) (r : Fin k → ℚ) (F : (Fin k → ℚ) →ₗ[ℚ] H1Q X) (hF : F r = 0) :
    RelationModule k r →ₗ[ℚ] H1Q X :=
  (Submodule.span ℚ {r}).liftQ F (by
    rw [Submodule.span_le]
    intro x hx
    have he : x = r := Set.mem_singleton_iff.mp hx
    rw [he]
    exact LinearMap.mem_ker.mpr hF)

/-! Actual signed finite relation maps; geometric bijectivity remains OPEN. -/
def orientableActualHandleClass (p n : ℕ) (i : Fin (2 * p)) : H1Q (Quot (OrientableRel p n)) :=
  if h : i.val < p then loopClass (orientableHandleALoop p n ⟨i.val, h⟩)
  else loopClass (orientableHandleBLoop p n ⟨i.val - p, by omega⟩)

def orientableActualCoordinateMap (p n : ℕ) :
    (Fin (2 * p + n) → ℚ) →ₗ[ℚ] H1Q (Quot (OrientableRel p n)) :=
  (((finiteActualClassMap (2 * p) (orientableActualHandleClass p n)).comp
      (LinearMap.fst ℚ (Fin (2 * p) → ℚ) (Fin n → ℚ))) -
    ((finiteActualClassMap n (fun i => loopClass (orientableWrittenHLoop p n i))).comp
      (LinearMap.snd ℚ (Fin (2 * p) → ℚ) (Fin n → ℚ)))).comp
    (polygonConcatenateCoordinates (2 * p) n).symm.toLinearMap

def nonOrientableActualCoordinateMap (p n : ℕ) :
    (Fin (p + n) → ℚ) →ₗ[ℚ] H1Q (Quot (NonOrientableRel p n)) :=
  (((finiteActualClassMap p (fun i => loopClass (nonOrientableHandleLoop p n i))).comp
      (LinearMap.fst ℚ (Fin p → ℚ) (Fin n → ℚ))) -
    ((finiteActualClassMap n (fun i => loopClass (nonOrientableWrittenHLoop p n i))).comp
      (LinearMap.snd ℚ (Fin p → ℚ) (Fin n → ℚ)))).comp
    (polygonConcatenateCoordinates p n).symm.toLinearMap

@[simp] theorem orientableActualCoordinateMap_concatenate (p n : ℕ)
    (a : Fin (2 * p) → ℚ) (b : Fin n → ℚ) :
    orientableActualCoordinateMap p n (polygonConcatenateCoordinates (2 * p) n (a, b)) =
      (∑ i : Fin (2 * p), a i • orientableActualHandleClass p n i) -
      (∑ i : Fin n, b i • loopClass (orientableWrittenHLoop p n i)) := by
  simp [orientableActualCoordinateMap, finiteActualClassMap]

@[simp] theorem nonOrientableActualCoordinateMap_concatenate (p n : ℕ)
    (a : Fin p → ℚ) (b : Fin n → ℚ) :
    nonOrientableActualCoordinateMap p n (polygonConcatenateCoordinates p n (a, b)) =
      (∑ i : Fin p, a i • loopClass (nonOrientableHandleLoop p n i)) -
      (∑ i : Fin n, b i • loopClass (nonOrientableWrittenHLoop p n i)) := by
  simp [nonOrientableActualCoordinateMap, finiteActualClassMap]

/-- The actual +H coordinate is the negative of the literal negative-angle h class. -/
theorem orientableActualCoordinateMap_relation_zero (p n : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ n) :
    orientableActualCoordinateMap p n (orientableRelationVector p n) = 0 := by
  rw [← polygonConcatenate_orientable, orientableActualCoordinateMap_concatenate]
  simp [orientableActualFace_H1_relation p n hvalid]

theorem nonOrientableActualCoordinateMap_relation_zero (p n : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ n) :
    nonOrientableActualCoordinateMap p n (nonOrientableRelationVector p n) = 0 := by
  rw [← polygonConcatenate_nonOrientable, nonOrientableActualCoordinateMap_concatenate]
  simp only [one_smul]
  simpa only [Finset.smul_sum] using
    sub_eq_zero.mpr (nonOrientableActualFace_H1_relation p n hvalid)

/-- This is an actual map from the previously computed finite relation quotient
into genuine singular H1, built from the actual physically proved face relation.
Its surjectivity and injectivity are not assumed and remain to be proved. -/
def orientableActualRelationMap (p n : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ n) :
    OrientableRelationModule p n →ₗ[ℚ] H1Q (Quot (OrientableRel p n)) :=
  actualRelationModuleMap _ _ (orientableActualCoordinateMap p n)
    (orientableActualCoordinateMap_relation_zero p n hvalid)

def nonOrientableActualRelationMap (p n : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ n) :
    NonOrientableRelationModule p n →ₗ[ℚ] H1Q (Quot (NonOrientableRel p n)) :=
  actualRelationModuleMap _ _ (nonOrientableActualCoordinateMap p n)
    (nonOrientableActualCoordinateMap_relation_zero p n hvalid)

@[simp] theorem orientableActualRelationMap_mk (p n : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ n)
    (c : Fin (2 * p + n) → ℚ) :
    orientableActualRelationMap p n hvalid ((Submodule.span ℚ {orientableRelationVector p n}).mkQ c) =
      orientableActualCoordinateMap p n c := rfl

@[simp] theorem nonOrientableActualRelationMap_mk (p n : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ n)
    (c : Fin (p + n) → ℚ) :
    nonOrientableActualRelationMap p n hvalid ((Submodule.span ℚ {nonOrientableRelationVector p n}).mkQ c) =
      nonOrientableActualCoordinateMap p n c := rfl

@[simp] theorem finiteActualClassMap_single {X : Type u} [TopologicalSpace X]
    (k : ℕ) (v : Fin k → H1Q X) (i : Fin k) (q : ℚ) :
    finiteActualClassMap k v (Pi.single i q) = q • v i := by
  classical
  simp [finiteActualClassMap, Pi.single_apply]

/-- Whole rational boundary coefficient commuting with the actual signed quotient map. -/
theorem orientableActualRelationMap_boundary (p n : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ n)
    (i : Fin n) (q : ℚ) :
    orientableActualRelationMap p n hvalid
      ((Submodule.span ℚ {orientableRelationVector p n}).mkQ
        (polygonConcatenateCoordinates (2 * p) n (0, Pi.single i q))) =
      -(orientableBoundaryCoefficientMap p n i q) := by
  rw [orientableActualRelationMap_mk, orientableActualCoordinateMap_concatenate]
  have hs := finiteActualClassMap_single n (fun j => loopClass (orientableWrittenHLoop p n j)) i q
  change (∑ j : Fin n, (Pi.single i q : Fin n → ℚ) j • loopClass (orientableWrittenHLoop p n j)) =
    q • loopClass (orientableWrittenHLoop p n i) at hs
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_sub]
  rw [hs, orientableBoundaryCoefficientMap_loop]
  rfl

theorem nonOrientableActualRelationMap_boundary (p n : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ n)
    (i : Fin n) (q : ℚ) :
    nonOrientableActualRelationMap p n hvalid
      ((Submodule.span ℚ {nonOrientableRelationVector p n}).mkQ
        (polygonConcatenateCoordinates p n (0, Pi.single i q))) =
      -(nonOrientableBoundaryCoefficientMap p n i q) := by
  rw [nonOrientableActualRelationMap_mk, nonOrientableActualCoordinateMap_concatenate]
  have hs := finiteActualClassMap_single n (fun j => loopClass (nonOrientableWrittenHLoop p n j)) i q
  change (∑ j : Fin n, (Pi.single i q : Fin n → ℚ) j • loopClass (nonOrientableWrittenHLoop p n j)) =
    q • loopClass (nonOrientableWrittenHLoop p n i) at hs
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_sub]
  rw [hs, nonOrientableBoundaryCoefficientMap_loop]
  rfl

/-! Actual open sheet and complete seam geometry. The seam includes glued
handle/connector arcs; it is not identified with the intrinsic boundary. -/
def actualDiscInteriorHomeomorph : actualDiscInterior ≃ₜ Metric.ball (0 : ℂ) 1 where
  toFun x := ⟨x.val.val, by
    simpa only [Metric.mem_ball, dist_zero_right, actualDiscInterior, Set.mem_ofPred_eq] using x.property⟩
  invFun z := ⟨⟨z.val, by
    have hz : ‖z.val‖ < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using z.property
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz.le⟩, by
    change ‖z.val‖ < 1
    simpa only [Metric.mem_ball, dist_zero_right] using z.property⟩
  left_inv x := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv z := by apply Subtype.ext; rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val

theorem actualDiscInteriorContractible : ContractibleSpace actualDiscInterior := by
  let _ : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  exact actualDiscInteriorHomeomorph.contractibleSpace

def actualModelInteriorSheet (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop) :
    Set (Quot r) := Quot.mk r '' actualDiscInterior

def actualModelFaceSeam (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop) :
    Set (Quot r) := Set.range (actualQuotientFaceBoundaryCircle r)

theorem actualModelInteriorSheet_eq_range
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop) :
    actualModelInteriorSheet r = Set.range (fun x : actualDiscInterior => Quot.mk r x.val) := by
  ext q
  constructor
  · rintro ⟨x, hx, he⟩
    exact ⟨⟨x, hx⟩, he⟩
  · rintro ⟨x, he⟩
    exact ⟨x.val, x.property, he⟩

theorem actualDiscBoundaryCircle_range : Set.range actualDiscBoundaryCircle = actualDiscInteriorᶜ := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    change ¬‖(z : ℂ)‖ < 1
    simp only [Circle.norm_coe, lt_self_iff_false, not_false_eq_true]
  · intro hx
    have hnorm : ‖x.val‖ = 1 := by
      have hle : ‖x.val‖ ≤ 1 := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using x.property
      exact le_antisymm hle (le_of_not_gt hx)
    refine ⟨⟨x.val, mem_sphere_zero_iff_norm.mpr hnorm⟩, ?_⟩
    apply Subtype.ext
    rfl

def actualModelInteriorSheetHomeomorph
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop)
    (hr : ∀ x y, r x y → x ∉ actualDiscInterior ∧ y ∉ actualDiscInterior) :
    actualDiscInterior ≃ₜ actualModelInteriorSheet r :=
  (quotientFreePart_isOpenEmbedding r actualDiscInterior actualDiscInterior_isOpen hr).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (actualModelInteriorSheet_eq_range r).symm)

theorem actualModelInteriorSheetContractible
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop)
    (hr : ∀ x y, r x y → x ∉ actualDiscInterior ∧ y ∉ actualDiscInterior) :
    ContractibleSpace (actualModelInteriorSheet r) := by
  let _ := actualDiscInteriorContractible
  exact (actualModelInteriorSheetHomeomorph r hr).symm.contractibleSpace

theorem actualModelInteriorSheet_isOpen
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop)
    (hr : ∀ x y, r x y → x ∉ actualDiscInterior ∧ y ∉ actualDiscInterior) :
    IsOpen (actualModelInteriorSheet r) := by
  rw [actualModelInteriorSheet_eq_range]
  exact (quotientFreePart_isOpenEmbedding r actualDiscInterior actualDiscInterior_isOpen hr).isOpen_range

/-- The complete original face boundary image is exactly the complement of
this open sheet, using the full equivalence closure and all original boundary points. -/
theorem actualModelFaceSeam_eq_compl_sheet
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop)
    (hr : ∀ x y, r x y → x ∉ actualDiscInterior ∧ y ∉ actualDiscInterior) :
    actualModelFaceSeam r = (actualModelInteriorSheet r)ᶜ := by
  have hmem (x : Complex.ClosedUnitDisc) :
      Quot.mk r x ∈ actualModelInteriorSheet r ↔ x ∈ actualDiscInterior := by
    change x ∈ (Quot.mk r) ⁻¹' ((Quot.mk r) '' actualDiscInterior) ↔ x ∈ actualDiscInterior
    rw [quotientFreePart_saturation r actualDiscInterior actualDiscInterior hr (Set.Subset.refl _)]
  ext q
  induction q using Quot.inductionOn with
  | h x =>
    constructor
    · rintro ⟨z, hz⟩ hi
      have hb : actualDiscBoundaryCircle z ∈ actualDiscInterior := (hmem _).mp (by
        change Quot.mk r (actualDiscBoundaryCircle z) = Quot.mk r x at hz
        rw [hz]
        exact hi)
      have hnot : actualDiscBoundaryCircle z ∉ actualDiscInterior := by
        change ¬‖(z : ℂ)‖ < 1
        simp only [Circle.norm_coe, lt_self_iff_false, not_false_eq_true]
      exact hnot hb
    · intro hi
      have hx : x ∈ actualDiscInteriorᶜ := fun h => hi ((hmem x).mpr h)
      rw [← actualDiscBoundaryCircle_range] at hx
      rcases hx with ⟨z, hz⟩
      refine ⟨z, ?_⟩
      change Quot.mk r (actualDiscBoundaryCircle z) = Quot.mk r x
      rw [hz]

theorem actualModelFaceSeam_isClosed
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop)
    (hr : ∀ x y, r x y → x ∉ actualDiscInterior ∧ y ∉ actualDiscInterior) :
    IsClosed (actualModelFaceSeam r) := by
  rw [actualModelFaceSeam_eq_compl_sheet r hr]
  exact (actualModelInteriorSheet_isOpen r hr).isClosed_compl

theorem actualModelFaceSeam_isCompact
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop) :
    IsCompact (actualModelFaceSeam r) :=
  isCompact_range (actualQuotientFaceBoundaryCircle r).continuous

theorem actualModelFaceSeam_isConnected
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop) :
    IsConnected (actualModelFaceSeam r) :=
  isConnected_range (actualQuotientFaceBoundaryCircle r).continuous

/-! Native topological interior and boundary invariance. The local extended-chart
argument below adapts ClassificationOfSurfaces/Topology/InvarianceOfDomain.lean
648–706 (ClassificationOfSurfaces contributors, 2026, Apache-2.0) and records
the interior-point conclusion, without a boundary-preservation premise. -/
section NativeTopologicalBoundary
open LeanEval.Topology.ClassificationOfSurfaces.InvarianceOfDomain
universe v
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type v} [TopologicalSpace N] [ChartedSpace H N]

/-- Every continuously and injectively embedded open Euclidean sheet lies in
native manifold interior. No desired boundary equivalence is an input. -/
theorem openEuclideanEmbedding_isInteriorPoint
    (I : ModelWithCorners 𝕜 E H) [HasInvarianceOfDomain E]
    {U : Set E} (hU : IsOpen U) (f : U → M)
    (hfcont : Continuous f) (hfinj : Function.Injective f) (u : U) :
    I.IsInteriorPoint (f u) := by
  let c : PartialEquiv M E := extChartAt I (f u)
  let f₀ : E → M := Function.extend ((↑) : U → E) f (fun _ => f u)
  have hf₀_eq (x : U) : f₀ x.val = f x :=
    Function.Injective.extend_apply Subtype.val_injective f (fun _ => f u) x
  have hf₀_cont : ContinuousOn f₀ U := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert hfcont using 1
    funext x
    exact hf₀_eq x
  let W : Set E := U ∩ f₀ ⁻¹' c.source
  have hWopen : IsOpen W :=
    hf₀_cont.isOpen_inter_preimage hU (isOpen_extChartAt_source (I := I) (f u))
  have huW : u.val ∈ W := by
    refine ⟨u.property, ?_⟩
    change f₀ u.val ∈ c.source
    rw [hf₀_eq u]
    exact mem_extChartAt_source (I := I) (f u)
  let g : E → E := fun x => c (f₀ x)
  have hgcont : ContinuousOn g W := by
    apply (continuousOn_extChartAt (I := I) (f u)).comp (hf₀_cont.mono Set.inter_subset_left)
    exact fun x hx => hx.2
  have hginj : Set.InjOn g W := by
    intro x hx y hy he
    have hxy : f₀ x = f₀ y := c.injOn hx.2 hy.2 he
    have hfxy : f (⟨x, hx.1⟩ : U) = f (⟨y, hy.1⟩ : U) := by
      rw [← hf₀_eq ⟨x, hx.1⟩, ← hf₀_eq ⟨y, hy.1⟩]
      exact hxy
    exact congrArg Subtype.val (hfinj hfxy)
  let φ : PartialEquiv E E := hginj.toPartialEquiv g W
  have hφ : ContinuousOn φ φ.source := hgcont
  have himage : g '' W ∈ nhds (g u.val) :=
    maps_nhds_to_nhds E hφ (hWopen.mem_nhds huW) (Set.Subset.refl W)
  have hsub : g '' W ⊆ Set.range I := by
    rintro y ⟨x, _, rfl⟩
    change I ((chartAt H (f u)) (f₀ x)) ∈ Set.range I
    exact Set.mem_range_self _
  have hpoint : g u.val ∈ interior (Set.range I) :=
    mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset himage hsub)
  have hg₀ : g u.val = extChartAt I (f u) (f u) := by
    change c (f₀ u.val) = c (f u)
    rw [hf₀_eq u]
  rw [hg₀] at hpoint
  exact hpoint

/-- Whole homeomorphisms preserve native interior in independently charted
manifolds on the same actual corner model, with planar invariance supplied. -/
theorem nativeHomeomorph_interior
    (I : ModelWithCorners 𝕜 E H) [HasInvarianceOfDomain E]
    (e : M ≃ₜ N) {x : M} (hx : I.IsInteriorPoint x) : I.IsInteriorPoint (e x) := by
  let c : PartialEquiv M E := extChartAt I x
  let U : Set E := interior c.target
  let f : U → N := fun z => e (c.symm z.val)
  have hfcont : Continuous f :=
    e.continuous.comp ((continuousOn_extChartAt_symm (I := I) x).mono interior_subset).domRestrict
  have hfinj : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    exact c.symm.injOn (interior_subset a.property) (interior_subset b.property) (e.injective he)
  have hcx : c x ∈ U := I.isInteriorPoint_iff.mp hx
  have hz : f (⟨c x, hcx⟩ : U) = e x := by
    change e (c.symm (c x)) = e x
    rw [c.left_inv (mem_extChartAt_source (I := I) x)]
  have hi := openEuclideanEmbedding_isInteriorPoint I isOpen_interior f hfcont hfinj ⟨c x, hcx⟩
  rw [hz] at hi
  exact hi

theorem nativeHomeomorph_isInteriorPoint_iff
    (I : ModelWithCorners 𝕜 E H) [HasInvarianceOfDomain E]
    (e : M ≃ₜ N) (x : M) : I.IsInteriorPoint (e x) ↔ I.IsInteriorPoint x := by
  constructor
  · intro hx
    simpa only [e.symm_apply_apply] using nativeHomeomorph_interior I e.symm hx
  · exact nativeHomeomorph_interior I e

theorem nativeHomeomorph_isBoundaryPoint_iff
    (I : ModelWithCorners 𝕜 E H) [HasInvarianceOfDomain E]
    (e : M ≃ₜ N) (x : M) : I.IsBoundaryPoint (e x) ↔ I.IsBoundaryPoint x := by
  apply not_iff_not.mp
  rw [← I.isInteriorPoint_iff_not_isBoundaryPoint, ← I.isInteriorPoint_iff_not_isBoundaryPoint]
  exact nativeHomeomorph_isInteriorPoint_iff I e x

end NativeTopologicalBoundary

/-! Actual raw interior sheet transported to the original native surface. -/
def complexModelPlaneHomeomorph : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
  ((Complex.equivRealProdCLM.trans
    (LinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearEquiv.symm).trans
    (EuclideanSpace.equiv (Fin 2) ℝ).symm).toHomeomorph

def actualDiscInteriorPlaneDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  complexModelPlaneHomeomorph '' Metric.ball (0 : ℂ) 1

def actualDiscInteriorPlaneHomeomorph : actualDiscInterior ≃ₜ actualDiscInteriorPlaneDomain :=
  actualDiscInteriorHomeomorph.trans (complexModelPlaneHomeomorph.sets (by
    simp [actualDiscInteriorPlaneDomain]))

theorem actualDiscInteriorPlaneDomain_isOpen : IsOpen actualDiscInteriorPlaneDomain :=
  complexModelPlaneHomeomorph.isOpenMap _ Metric.isOpen_ball

/-- A classified model's actual original open-disc sheet pulls back into the
original surface's native interior. The arbitrary homeomorphism is continuous,
not assumed smooth, and no boundary-preserving hypothesis is used. -/
theorem actualInteriorSheet_homeomorph_nativeInterior
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop)
    (hr : ∀ x y, r x y → x ∉ actualDiscInterior ∧ y ∉ actualDiscInterior)
    (e : M ≃ₜ Quot r) (x : actualDiscInterior) :
    (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint (e.symm (Quot.mk r x.val)) := by
  let a := actualDiscInteriorPlaneHomeomorph
  let f : actualDiscInteriorPlaneDomain → M := fun z => e.symm (Quot.mk r (a.symm z).val)
  have hfcont : Continuous f := e.symm.continuous.comp
    (continuous_quot_mk.comp (continuous_subtype_val.comp a.symm.continuous))
  have hfinj : Function.Injective f := by
    intro z w he
    apply a.symm.injective
    exact (quotientFreePart_isOpenEmbedding r actualDiscInterior actualDiscInterior_isOpen hr).injective
      (e.symm.injective he)
  have hpoint : f (a x) = e.symm (Quot.mk r x.val) := by
    change e.symm (Quot.mk r (a.symm (a x)).val) = _
    rw [a.symm_apply_apply]
  have hi := openEuclideanEmbedding_isInteriorPoint (modelWithCornersEuclideanHalfSpace 2)
    actualDiscInteriorPlaneDomain_isOpen f hfcont hfinj (a x)
  rw [hpoint] at hi
  exact hi

/-- The original native boundary can only map to the actual full face seam.
This is not the unpaired-h boundary equality: the seam also contains all
actual glued handle and connector edges and their vertices. -/
theorem nativeBoundary_homeomorph_image_subset_actualSeam
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop)
    (hr : ∀ x y, r x y → x ∉ actualDiscInterior ∧ y ∉ actualDiscInterior)
    (e : M ≃ₜ Quot r) :
    e '' ((modelWithCornersEuclideanHalfSpace 2).boundary M) ⊆ actualModelFaceSeam r := by
  rintro q ⟨x, hx, rfl⟩
  rw [actualModelFaceSeam_eq_compl_sheet r hr]
  rintro ⟨z, hz, he⟩
  have hi := actualInteriorSheet_homeomorph_nativeInterior r hr e (⟨z, hz⟩ : actualDiscInterior)
  have he' : e.symm (Quot.mk r z) = x := by rw [he, e.symm_apply_apply]
  rw [he'] at hi
  exact ((modelWithCornersEuclideanHalfSpace 2).isBoundaryPoint_iff_not_isInteriorPoint x).mp hx hi

/-! Native boundary invariance also compares different corner models with
same actual vector-space dimension, including boundaryless representatives. -/
section NativeBetweenModels
open LeanEval.Topology.ClassificationOfSurfaces.InvarianceOfDomain
universe w
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type w} [TopologicalSpace N] [ChartedSpace H' N]

/-- A whole homeomorphism from the native interior of one corner model enters
the native interior of the other model of the same dimension. -/
theorem nativeHomeomorph_between_models_interior
    (I : ModelWithCorners 𝕜 E H) (J : ModelWithCorners 𝕜 E H') [HasInvarianceOfDomain E]
    (e : M ≃ₜ N) {x : M} (hx : I.IsInteriorPoint x) : J.IsInteriorPoint (e x) := by
  let c : PartialEquiv M E := extChartAt I x
  let U : Set E := interior c.target
  let f : U → N := fun z => e (c.symm z.val)
  have hfcont : Continuous f :=
    e.continuous.comp ((continuousOn_extChartAt_symm (I := I) x).mono interior_subset).domRestrict
  have hfinj : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    exact c.symm.injOn (interior_subset a.property) (interior_subset b.property) (e.injective he)
  have hcx : c x ∈ U := I.isInteriorPoint_iff.mp hx
  have hz : f (⟨c x, hcx⟩ : U) = e x := by
    change e (c.symm (c x)) = e x
    rw [c.left_inv (mem_extChartAt_source (I := I) x)]
  have hi := openEuclideanEmbedding_isInteriorPoint J isOpen_interior f hfcont hfinj ⟨c x, hcx⟩
  rw [hz] at hi
  exact hi

theorem nativeHomeomorph_between_models_isInteriorPoint_iff
    (I : ModelWithCorners 𝕜 E H) (J : ModelWithCorners 𝕜 E H') [HasInvarianceOfDomain E]
    (e : M ≃ₜ N) (x : M) : J.IsInteriorPoint (e x) ↔ I.IsInteriorPoint x := by
  constructor
  · intro hx
    simpa only [e.symm_apply_apply] using nativeHomeomorph_between_models_interior J I e.symm hx
  · exact nativeHomeomorph_between_models_interior I J e

theorem nativeHomeomorph_between_models_isBoundaryPoint_iff
    (I : ModelWithCorners 𝕜 E H) (J : ModelWithCorners 𝕜 E H') [HasInvarianceOfDomain E]
    (e : M ≃ₜ N) (x : M) : J.IsBoundaryPoint (e x) ↔ I.IsBoundaryPoint x := by
  apply not_iff_not.mp
  rw [← J.isInteriorPoint_iff_not_isBoundaryPoint, ← I.isInteriorPoint_iff_not_isBoundaryPoint]
  exact nativeHomeomorph_between_models_isInteriorPoint_iff I J e x

end NativeBetweenModels
/-! An explicit whole-disc strong deformation onto a closed boundary arc.
The actual model descent still needs the chosen unpaired gap and the exact
primitive support comparison; no model H1 completeness is assumed here. -/

/-- A genuine closed upper semicircle in the original closed unit disc. -/
def actualDiscUpperArc : Set Complex.ClosedUnitDisc :=
  {z | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im}

theorem actualDisc_re_sq_le_one (z : Complex.ClosedUnitDisc) :
    (z : ℂ).re ^ 2 ≤ 1 := by
  have hn : ‖(z : ℂ)‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using z.2
  have hs : ‖(z : ℂ)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (z : ℂ)]
  nlinarith [Complex.sq_norm_sub_sq_re (z : ℂ), sq_nonneg (z : ℂ).im]

/-- The far endpoint of the vertical chord through the actual point. -/
def actualDiscUpperProjectionPoint (z : Complex.ClosedUnitDisc) : ℂ :=
  ⟨(z : ℂ).re, Real.sqrt (1 - (z : ℂ).re ^ 2)⟩

theorem actualDiscUpperProjectionPoint_norm (z : Complex.ClosedUnitDisc) :
    ‖actualDiscUpperProjectionPoint z‖ = 1 := by
  have hs := Real.sq_sqrt (sub_nonneg.mpr (actualDisc_re_sq_le_one z))
  have hn : ‖actualDiscUpperProjectionPoint z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change (z : ℂ).re * (z : ℂ).re +
      Real.sqrt (1 - (z : ℂ).re ^ 2) * Real.sqrt (1 - (z : ℂ).re ^ 2) = 1
    nlinarith
  nlinarith [norm_nonneg (actualDiscUpperProjectionPoint z)]

/-- Actual continuous retraction map on the entire closed disc. -/
def actualDiscUpperProjection : C(Complex.ClosedUnitDisc, Complex.ClosedUnitDisc) where
  toFun z := ⟨actualDiscUpperProjectionPoint z, by
    simpa only [Metric.mem_closedBall, dist_zero_right, actualDiscUpperProjectionPoint_norm] using
      (le_refl (1 : ℝ))⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    change Continuous (fun z : Complex.ClosedUnitDisc =>
      Complex.mk (z : ℂ).re (Real.sqrt (1 - (z : ℂ).re ^ 2)))
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop

theorem actualDiscUpperProjection_mem (z : Complex.ClosedUnitDisc) :
    actualDiscUpperProjection z ∈ actualDiscUpperArc :=
  ⟨actualDiscUpperProjectionPoint_norm z, Real.sqrt_nonneg _⟩

theorem actualDiscUpperProjection_fix (z : Complex.ClosedUnitDisc)
    (hz : z ∈ actualDiscUpperArc) : actualDiscUpperProjection z = z := by
  apply Subtype.ext
  apply Complex.ext
  · rfl
  · change Real.sqrt (1 - (z : ℂ).re ^ 2) = (z : ℂ).im
    have hs : 1 - (z : ℂ).re ^ 2 = (z : ℂ).im ^ 2 := by
      nlinarith [Complex.sq_norm_sub_sq_re (z : ℂ), hz.1]
    rw [hs, Real.sqrt_sq hz.2]

/-- Strong deformation on the full closed interval, fixed on the entire
retained arc. It is only continuous; no smoothness at the endpoints is claimed. -/
def actualDiscUpperStrongHomotopy :
    ContinuousMap.HomotopyRel (ContinuousMap.id Complex.ClosedUnitDisc)
      actualDiscUpperProjection actualDiscUpperArc where
  toFun tz := ⟨(1 - (tz.1 : ℝ)) • (tz.2 : ℂ) +
    (tz.1 : ℝ) • (actualDiscUpperProjection tz.2 : ℂ), by
      exact (convex_closedBall (0 : ℂ) 1) tz.2.2
        (actualDiscUpperProjection tz.2).2
        (sub_nonneg.mpr tz.1.2.2) tz.1.2.1 (by ring)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((continuous_const.sub continuous_fst.subtype_val).smul
      continuous_snd.subtype_val).add
      (continuous_fst.subtype_val.smul (continuous_subtype_val.comp
        (actualDiscUpperProjection.continuous.comp continuous_snd)))
  map_zero_left z := by apply Subtype.ext; simp
  map_one_left z := by apply Subtype.ext; simp
  prop' t := by
    intro z hz
    apply Subtype.ext
    change (1 - (t : ℝ)) • (z : ℂ) +
      (t : ℝ) • (actualDiscUpperProjection z : ℂ) = (z : ℂ)
    rw [actualDiscUpperProjection_fix z hz, ← add_smul]
    simp

/-- The actual retained arc, including both end points, is a real interval. -/
def actualDiscUpperArcHomeomorph : actualDiscUpperArc ≃ₜ Set.Icc (-1 : ℝ) 1 where
  toFun z := ⟨(z.val : ℂ).re, by
    have h := actualDisc_re_sq_le_one z.val
    constructor <;> nlinarith [sq_nonneg ((z.val : ℂ).re + 1),
      sq_nonneg ((z.val : ℂ).re - 1)]⟩
  invFun x := ⟨actualDiscUpperProjection ⟨(x : ℝ), by
    rw [Metric.mem_closedBall, dist_zero_right]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr x.2⟩, actualDiscUpperProjection_mem _⟩
  left_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    apply Complex.ext
    · rfl
    · change Real.sqrt (1 - (z.val : ℂ).re ^ 2) = (z.val : ℂ).im
      have hs : 1 - (z.val : ℂ).re ^ 2 = (z.val : ℂ).im ^ 2 := by
        nlinarith [Complex.sq_norm_sub_sq_re (z.val : ℂ), z.2.1]
      rw [hs, Real.sqrt_sq z.2.2]
  right_inv x := by apply Subtype.ext; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply actualDiscUpperProjection.continuous.comp
    apply Continuous.subtype_mk
    fun_prop

/-- Homotopy equivalence supplied with actual maps and the full strong homotopy. -/
def actualDiscUpperArcHomotopyEquiv : ContinuousMap.HomotopyEquiv Complex.ClosedUnitDisc actualDiscUpperArc where
  toFun := ⟨fun z => ⟨actualDiscUpperProjection z, actualDiscUpperProjection_mem z⟩,
    actualDiscUpperProjection.continuous.subtype_mk _⟩
  invFun := ⟨Subtype.val, continuous_subtype_val⟩
  left_inv := by
    exact ⟨actualDiscUpperStrongHomotopy.toHomotopy.symm⟩
  right_inv := by
    have he : (⟨fun z : actualDiscUpperArc =>
        ⟨actualDiscUpperProjection z.val, actualDiscUpperProjection_mem z.val⟩,
        actualDiscUpperProjection.continuous.comp continuous_subtype_val |>.subtype_mk _⟩ :
        C(actualDiscUpperArc, actualDiscUpperArc)) = ContinuousMap.id _ := by
      apply ContinuousMap.ext
      intro z
      exact Subtype.ext (actualDiscUpperProjection_fix z.val z.2)
    change ContinuousMap.Homotopic
      (⟨fun z : actualDiscUpperArc =>
        ⟨actualDiscUpperProjection z.val, actualDiscUpperProjection_mem z.val⟩,
        actualDiscUpperProjection.continuous.comp continuous_subtype_val |>.subtype_mk _⟩ :
        C(actualDiscUpperArc, actualDiscUpperArc)) (ContinuousMap.id _)
    rw [he]

/-- Retained physical arc after an actual homeomorphism of the original disc. -/
def actualDiscRetainedArc (e : Complex.ClosedUnitDisc ≃ₜ Complex.ClosedUnitDisc) :
    Set Complex.ClosedUnitDisc := e ⁻¹' actualDiscUpperArc

/-- The whole retraction uses the same original disc and the supplied actual map. -/
def actualDiscArcProjection (e : Complex.ClosedUnitDisc ≃ₜ Complex.ClosedUnitDisc) :
    C(Complex.ClosedUnitDisc, Complex.ClosedUnitDisc) :=
  (e.symm : C(Complex.ClosedUnitDisc, Complex.ClosedUnitDisc)).comp
    (actualDiscUpperProjection.comp (e : C(Complex.ClosedUnitDisc, Complex.ClosedUnitDisc)))

theorem actualDiscArcProjection_mem (e : Complex.ClosedUnitDisc ≃ₜ Complex.ClosedUnitDisc)
    (z : Complex.ClosedUnitDisc) : actualDiscArcProjection e z ∈ actualDiscRetainedArc e := by
  change e (e.symm (actualDiscUpperProjection (e z))) ∈ actualDiscUpperArc
  rw [e.apply_symm_apply]
  exact actualDiscUpperProjection_mem _

theorem actualDiscArcProjection_fix (e : Complex.ClosedUnitDisc ≃ₜ Complex.ClosedUnitDisc)
    (z : Complex.ClosedUnitDisc) (hz : z ∈ actualDiscRetainedArc e) :
    actualDiscArcProjection e z = z := by
  change e.symm (actualDiscUpperProjection (e z)) = z
  rw [actualDiscUpperProjection_fix (e z) hz, e.symm_apply_apply]

/-- Conjugation keeps the time parameter, all retained points, and both end times. -/
def actualDiscArcStrongHomotopy (e : Complex.ClosedUnitDisc ≃ₜ Complex.ClosedUnitDisc) :
    ContinuousMap.HomotopyRel (ContinuousMap.id Complex.ClosedUnitDisc)
      (actualDiscArcProjection e) (actualDiscRetainedArc e) where
  toFun tz := e.symm (actualDiscUpperStrongHomotopy (tz.1, e tz.2))
  continuous_toFun := e.symm.continuous.comp
    (actualDiscUpperStrongHomotopy.continuous.comp
      (continuous_fst.prodMk (e.continuous.comp continuous_snd)))
  map_zero_left z := by
    change e.symm (actualDiscUpperStrongHomotopy (0, e z)) = z
    rw [actualDiscUpperStrongHomotopy.apply_zero]
    exact e.symm_apply_apply z
  map_one_left z := by
    change e.symm (actualDiscUpperStrongHomotopy (1, e z)) = _
    rw [actualDiscUpperStrongHomotopy.apply_one]
    rfl
  prop' t := by
    intro z hz
    change e.symm (actualDiscUpperStrongHomotopy (t, e z)) = z
    rw [actualDiscUpperStrongHomotopy.eq_fst t hz]
    exact e.symm_apply_apply z

/-- Actual quotient endpoint map. The support condition is explicit and remains
an obligation for the literal models; it is not an assumed rank or basis. -/
def actualDiscArcQuotientProjection
    (e : Complex.ClosedUnitDisc ≃ₜ Complex.ClosedUnitDisc)
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop)
    (hr : ∀ a b, r a b → a ∈ actualDiscRetainedArc e ∧ b ∈ actualDiscRetainedArc e) :
    C(Quot r, Quot r) where
  toFun := Quot.lift (fun z => Quot.mk r (actualDiscArcProjection e z)) (by
    intro a b hab
    rw [actualDiscArcProjection_fix e a (hr a b hab).1,
      actualDiscArcProjection_fix e b (hr a b hab).2]
    exact Quot.sound hab)
  continuous_toFun := continuous_quot_lift _
    (continuous_quot_mk.comp (actualDiscArcProjection e).continuous)

/-- A continuous family of actual paths in the same physical quotient. -/
def actualDiscArcQuotientRawPaths
    (e : Complex.ClosedUnitDisc ≃ₜ Complex.ClosedUnitDisc)
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop) :
    C(Complex.ClosedUnitDisc, C(unitInterval, Quot r)) :=
  (⟨fun zt => Quot.mk r (actualDiscArcStrongHomotopy e (zt.2, zt.1)),
    continuous_quot_mk.comp ((actualDiscArcStrongHomotopy e).continuous.comp
      (continuous_snd.prodMk continuous_fst))⟩ :
      C(Complex.ClosedUnitDisc × unitInterval, Quot r)).curry

/-- Descent is proved for the entire time family, not just its two endpoints. -/
def actualDiscArcQuotientPaths
    (e : Complex.ClosedUnitDisc ≃ₜ Complex.ClosedUnitDisc)
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop)
    (hr : ∀ a b, r a b → a ∈ actualDiscRetainedArc e ∧ b ∈ actualDiscRetainedArc e) :
    C(Quot r, C(unitInterval, Quot r)) where
  toFun := Quot.lift (actualDiscArcQuotientRawPaths e r) (by
    intro a b hab
    apply ContinuousMap.ext
    intro t
    change Quot.mk r (actualDiscArcStrongHomotopy e (t, a)) =
      Quot.mk r (actualDiscArcStrongHomotopy e (t, b))
    rw [(actualDiscArcStrongHomotopy e).eq_fst t (hr a b hab).1,
      (actualDiscArcStrongHomotopy e).eq_fst t (hr a b hab).2]
    exact Quot.sound hab)
  continuous_toFun := continuous_quot_lift _ (actualDiscArcQuotientRawPaths e r).continuous

/-- Whole time-product homotopy on the same literal quotient, fixed on the
actual image of the retained arc. Compact-open currying provides descent
without any unproved product-quotient or Hausdorff assumption. -/
def actualDiscArcQuotientStrongHomotopy
    (e : Complex.ClosedUnitDisc ≃ₜ Complex.ClosedUnitDisc)
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop)
    (hr : ∀ a b, r a b → a ∈ actualDiscRetainedArc e ∧ b ∈ actualDiscRetainedArc e) :
    ContinuousMap.HomotopyRel (ContinuousMap.id (Quot r))
      (actualDiscArcQuotientProjection e r hr) ((Quot.mk r) '' actualDiscRetainedArc e) where
  toContinuousMap := (actualDiscArcQuotientPaths e r hr).uncurry.comp
    (Homeomorph.prodComm unitInterval (Quot r) : C(unitInterval × Quot r, Quot r × unitInterval))
  map_zero_left q := by
    induction q using Quot.inductionOn with
    | h z =>
      change Quot.mk r (actualDiscArcStrongHomotopy e (0, z)) = Quot.mk r z
      rw [(actualDiscArcStrongHomotopy e).apply_zero]
      rfl
  map_one_left q := by
    induction q using Quot.inductionOn with
    | h z =>
      change Quot.mk r (actualDiscArcStrongHomotopy e (1, z)) =
        Quot.mk r (actualDiscArcProjection e z)
      rw [(actualDiscArcStrongHomotopy e).apply_one]
  prop' t := by
    intro q hq
    obtain ⟨z, hz, rfl⟩ := hq
    change Quot.mk r (actualDiscArcStrongHomotopy e (t, z)) = Quot.mk r z
    rw [(actualDiscArcStrongHomotopy e).eq_fst t hz]
    rfl

/-! The retained arc is supplied directly from the actual parameter interval.
Tietze extension supplies its retraction from the original metric disc; an
extra homeomorphism of the disc is not required as a model input. -/

/-- Literal original circle parameter on a closed real interval. -/
def actualDiscBoundaryArcParameter (a b : ℝ) :
    C(Set.Icc a b, Complex.ClosedUnitDisc) :=
  ⟨fun t => Complex.ClosedUnitDisc.bdyPtOfReal (t : ℝ),
    continuous_actualDiscBoundaryPoints.comp continuous_subtype_val⟩

/-- A genuine closed arc of the original face circle. -/
def actualDiscBoundaryArc (a b : ℝ) : Set Complex.ClosedUnitDisc :=
  Set.range (actualDiscBoundaryArcParameter a b)

theorem actualDiscBoundaryArcParameter_injective (a b : ℝ) (hlt : b - a < 1) :
    Function.Injective (actualDiscBoundaryArcParameter a b) := by
  intro x y hxy
  apply Subtype.ext
  have hcircle : (x : ℝ).fourierChar = (y : ℝ).fourierChar :=
    Circle.coe_injective (congrArg (fun z : Complex.ClosedUnitDisc => (z : ℂ)) hxy)
  have hang : Circle.exp (2 * Real.pi * (x : ℝ)) =
      Circle.exp (2 * Real.pi * (y : ℝ)) := by
    simpa only [Real.fourierChar_apply'] using hcircle
  have hh : 2 * Real.pi * b - 2 * Real.pi * a < 2 * Real.pi := by
    nlinarith [Real.pi_pos]
  have hx : 2 * Real.pi * (x : ℝ) ∈ Set.Icc (2 * Real.pi * a) (2 * Real.pi * b) := by
    constructor <;> nlinarith [Real.pi_pos, x.2.1, x.2.2]
  have hy : 2 * Real.pi * (y : ℝ) ∈ Set.Icc (2 * Real.pi * a) (2 * Real.pi * b) := by
    constructor <;> nlinarith [Real.pi_pos, y.2.1, y.2.2]
  have he := Circle.exp_injOn_Icc hh hx hy hang
  nlinarith [Real.pi_pos]

theorem actualDiscBoundaryArc_isClosed (a b : ℝ) : IsClosed (actualDiscBoundaryArc a b) :=
  (isCompact_range (actualDiscBoundaryArcParameter a b).continuous).isClosed

/-- Both actual endpoints are kept, and the inverse is the original real
parameter. The strict period bound prevents accidental endpoint gluing. -/
def actualDiscBoundaryArcHomeomorph (a b : ℝ) (hlt : b - a < 1) :
    actualDiscBoundaryArc a b ≃ₜ Set.Icc a b :=
  ((actualDiscBoundaryArcParameter a b).continuous.isClosedEmbedding
    (actualDiscBoundaryArcParameter_injective a b hlt)).isEmbedding.toHomeomorph.symm

theorem actualDiscBoundaryArc_mem (a b t : ℝ) (ht : t ∈ Set.Icc a b) :
    Complex.ClosedUnitDisc.bdyPtOfReal t ∈ actualDiscBoundaryArc a b :=
  ⟨⟨t, ht⟩, rfl⟩

/-- Every actual closed interval arc in the metric disc has a whole continuous
retraction. Its map is constructed from proved Tietze extension, not supplied
as a desired-output field. -/
theorem actualDiscClosedArc_exists_retraction (s : Set Complex.ClosedUnitDisc)
    (hs : IsClosed s) (a b : ℝ) (hab : a ≤ b) (e : s ≃ₜ Set.Icc a b) :
    ∃ R : C(Complex.ClosedUnitDisc, Complex.ClosedUnitDisc),
      (∀ z, R z ∈ s) ∧ (∀ z ∈ s, R z = z) := by
  let f : C(s, ℝ) := ⟨fun z => (e z : ℝ), continuous_subtype_val.comp e.continuous⟩
  obtain ⟨g, hg, hgf⟩ := f.exists_extension_forall_mem_of_isClosedEmbedding
    (fun z => (e z).2) (show (Set.Icc a b).Nonempty from ⟨a, le_rfl, hab⟩)
    hs.isClosedEmbedding_subtypeVal
  let G : C(Complex.ClosedUnitDisc, Set.Icc a b) :=
    ⟨fun z => ⟨g z, hg z⟩, g.continuous.subtype_mk _⟩
  let R : C(Complex.ClosedUnitDisc, Complex.ClosedUnitDisc) :=
    ⟨fun z => (e.symm (G z)).val,
      continuous_subtype_val.comp (e.symm.continuous.comp G.continuous)⟩
  refine ⟨R, fun z => (e.symm (G z)).2, ?_⟩
  intro z hz
  have hcoord : G z = e ⟨z, hz⟩ := by
    apply Subtype.ext
    exact congrFun hgf ⟨z, hz⟩
  change (e.symm (G z)).val = z
  rw [hcoord, e.symm_apply_apply]

/-- Whole original-disc strong homotopy from any proved retraction onto an
actual retained arc, with both endpoint times and all retained points fixed. -/
def actualDiscRetractionStrongHomotopy
    (R : C(Complex.ClosedUnitDisc, Complex.ClosedUnitDisc))
    (s : Set Complex.ClosedUnitDisc) (hfix : ∀ z ∈ s, R z = z) :
    ContinuousMap.HomotopyRel (ContinuousMap.id Complex.ClosedUnitDisc) R s where
  toFun tz := ⟨(1 - (tz.1 : ℝ)) • (tz.2 : ℂ) + (tz.1 : ℝ) • (R tz.2 : ℂ), by
    exact (convex_closedBall (0 : ℂ) 1) tz.2.2 (R tz.2).2
      (sub_nonneg.mpr tz.1.2.2) tz.1.2.1 (by ring)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((continuous_const.sub continuous_fst.subtype_val).smul
      continuous_snd.subtype_val).add
      (continuous_fst.subtype_val.smul (continuous_subtype_val.comp
        (R.continuous.comp continuous_snd)))
  map_zero_left z := by apply Subtype.ext; simp
  map_one_left z := by apply Subtype.ext; simp
  prop' t := by
    intro z hz
    apply Subtype.ext
    change (1 - (t : ℝ)) • (z : ℂ) + (t : ℝ) • (R z : ℂ) = (z : ℂ)
    rw [hfix z hz, ← add_smul]
    simp

/-- Genuine supplied arc retraction and strong homotopy for every shorter
closed parameter interval; it has no topology/H1/classification conclusion. -/
theorem actualDiscBoundaryArc_exists_strongHomotopy (a b : ℝ) (hab : a ≤ b)
    (hlt : b - a < 1) :
    ∃ R : C(Complex.ClosedUnitDisc, Complex.ClosedUnitDisc),
      (∀ z, R z ∈ actualDiscBoundaryArc a b) ∧
      Nonempty (ContinuousMap.HomotopyRel (ContinuousMap.id Complex.ClosedUnitDisc)
        R (actualDiscBoundaryArc a b)) := by
  obtain ⟨R, hmem, hfix⟩ := actualDiscClosedArc_exists_retraction
    (actualDiscBoundaryArc a b) (actualDiscBoundaryArc_isClosed a b) a b hab
    (actualDiscBoundaryArcHomeomorph a b hlt)
  exact ⟨R, hmem, ⟨actualDiscRetractionStrongHomotopy R _ hfix⟩⟩

/-! Actual primitive support in the complement of the first unpaired h arc.
The literal negative-angle h0 open interval is (-2/d,-1/d). Its retained
complement has one real parameter interval of length strictly less than1. -/

def actualDiscUnpairedGapArc (d : ℝ) : Set Complex.ClosedUnitDisc :=
  actualDiscBoundaryArc (-1 / d) (1 - 2 / d)

theorem actualDiscUnpairedGapArc_bounds (d : ℝ) (hd : 3 ≤ d) :
    -1 / d ≤ 1 - 2 / d ∧ (1 - 2 / d) - (-1 / d) < 1 := by
  have hp : 0 < d := by linarith
  have hi : 0 < 1 / d := one_div_pos.mpr hp
  have hle : 1 / d ≤ 1 := (div_le_one₀ hp).mpr (by linarith)
  have hneg : -1 / d = -(1 / d) := by ring
  have htwo : 2 / d = 2 * (1 / d) := by ring
  rw [hneg, htwo]
  constructor <;> linarith

theorem actualDiscUnpairedGapArc_positive (d : ℝ) (hd : 3 ≤ d) (u : ℝ)
    (hu : 0 ≤ u ∧ u ≤ d - 2) :
    Complex.ClosedUnitDisc.bdyPtOfReal (u / d) ∈ actualDiscUnpairedGapArc d := by
  have hp : 0 < d := by linarith
  apply actualDiscBoundaryArc_mem
  constructor
  · exact (div_nonpos_of_nonpos_of_nonneg (by norm_num) hp.le).trans
      (div_nonneg hu.1 hp.le)
  · have he : 1 - 2 / d = (d - 2) / d := by field_simp
    rw [he]
    exact div_le_div_of_nonneg_right hu.2 hp.le

theorem actualDiscUnpairedGapArc_negative_inner (d : ℝ) (hd : 3 ≤ d) (u : ℝ)
    (hu : 0 ≤ u ∧ u ≤ 1) :
    Complex.ClosedUnitDisc.bdyPtOfReal (-u / d) ∈ actualDiscUnpairedGapArc d := by
  have hp : 0 < d := by linarith
  apply actualDiscBoundaryArc_mem
  constructor
  · exact div_le_div_of_nonneg_right (neg_le_neg hu.2) hp.le
  · have hh : 2 / d ≤ 1 := (div_le_one₀ hp).mpr (by linarith)
    exact (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.1) hp.le).trans
      (sub_nonneg.mpr hh)

theorem actualDiscUnpairedGapArc_negative_outer (d : ℝ) (hd : 3 ≤ d) (u : ℝ)
    (hu : 2 ≤ u ∧ u ≤ d) :
    Complex.ClosedUnitDisc.bdyPtOfReal (-u / d) ∈ actualDiscUnpairedGapArc d := by
  have hp : 0 < d := by linarith
  rw [← actualDiscBoundaryPoints_period (-u / d)]
  apply actualDiscBoundaryArc_mem
  constructor
  · have hh : u / d ≤ 1 := (div_le_one₀ hp).mpr hu.2
    have he : -u / d + 1 = 1 - u / d := by ring
    rw [he]
    exact (div_nonpos_of_nonpos_of_nonneg (by norm_num) hp.le).trans (sub_nonneg.mpr hh)
  · have hh : 2 / d ≤ u / d := div_le_div_of_nonneg_right hu.1 hp.le
    rw [neg_div]
    linarith

/-- Retained original face arc for the orientable model, not a genus field. -/
def orientableActualGapArc (p n : ℕ) : Set Complex.ClosedUnitDisc :=
  actualDiscUnpairedGapArc (4 * (p : ℝ) + 3 * (n : ℝ))

def nonOrientableActualGapArc (p n : ℕ) : Set Complex.ClosedUnitDisc :=
  actualDiscUnpairedGapArc (2 * (p : ℝ) + 3 * (n : ℝ))

/-- All actual a/b/c paired points, including every vertex, lie in the retained
arc. The missing open segment is an unpaired h arc and nothing is assumed
about the intrinsic boundary of its quotient image. -/
theorem orientableRel_in_actualGapArc (p n : ℕ) (hn : 0 < n) :
    ∀ a b, OrientableRel p n a b →
      a ∈ orientableActualGapArc p n ∧ b ∈ orientableActualGapArc p n := by
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hpR : 0 ≤ (p : ℝ) := Nat.cast_nonneg _
  let d : ℝ := 4 * (p : ℝ) + 3 * (n : ℝ)
  have hd : 3 ≤ d := by dsimp [d]; nlinarith
  intro a b hab
  cases hab with
  | a x i =>
    have hi0 : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
    have hi1 : (i.val : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    exact ⟨actualDiscUnpairedGapArc_positive d hd _ (by dsimp [d]; constructor <;> linarith [x.2.1, x.2.2]),
      actualDiscUnpairedGapArc_positive d hd _ (by dsimp [d]; constructor <;> linarith [x.2.1, x.2.2])⟩
  | b x i =>
    have hi0 : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
    have hi1 : (i.val : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    exact ⟨actualDiscUnpairedGapArc_positive d hd _ (by dsimp [d]; constructor <;> linarith [x.2.1, x.2.2]),
      actualDiscUnpairedGapArc_positive d hd _ (by dsimp [d]; constructor <;> linarith [x.2.1, x.2.2])⟩
  | c x i =>
    have hi0 : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
    have hi1 : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    constructor
    · by_cases hz : i.val = 0
      · apply actualDiscUnpairedGapArc_negative_inner d hd
        simpa only [hz, Nat.cast_zero, mul_zero, zero_add] using
          (show 0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 1 from ⟨x.2.1, x.2.2⟩)
      · have hige : 1 ≤ (i.val : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
        apply actualDiscUnpairedGapArc_negative_outer d hd
        dsimp [d]
        constructor <;> linarith [x.2.1, x.2.2]
    · apply actualDiscUnpairedGapArc_negative_outer d hd
      dsimp [d]
      constructor <;> linarith [x.2.1, x.2.2]

theorem nonOrientableRel_in_actualGapArc (p n : ℕ) (hn : 0 < n) :
    ∀ a b, NonOrientableRel p n a b →
      a ∈ nonOrientableActualGapArc p n ∧ b ∈ nonOrientableActualGapArc p n := by
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hpR : 0 ≤ (p : ℝ) := Nat.cast_nonneg _
  let d : ℝ := 2 * (p : ℝ) + 3 * (n : ℝ)
  have hd : 3 ≤ d := by dsimp [d]; nlinarith
  intro a b hab
  cases hab with
  | a x i =>
    have hi0 : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
    have hi1 : (i.val : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    exact ⟨actualDiscUnpairedGapArc_positive d hd _ (by dsimp [d]; constructor <;> linarith [x.2.1, x.2.2]),
      actualDiscUnpairedGapArc_positive d hd _ (by dsimp [d]; constructor <;> linarith [x.2.1, x.2.2])⟩
  | c x i =>
    have hi0 : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
    have hi1 : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    constructor
    · by_cases hz : i.val = 0
      · apply actualDiscUnpairedGapArc_negative_inner d hd
        simpa only [hz, Nat.cast_zero, mul_zero, zero_add] using
          (show 0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 1 from ⟨x.2.1, x.2.2⟩)
      · have hige : 1 ≤ (i.val : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
        apply actualDiscUnpairedGapArc_negative_outer d hd
        dsimp [d]
        constructor <;> linarith [x.2.1, x.2.2]
    · apply actualDiscUnpairedGapArc_negative_outer d hd
      dsimp [d]
      constructor <;> linarith [x.2.1, x.2.2]

/-- Literal primitive relation restricted to an actual retained subset. -/
def actualDiscRestrictedRelation
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop)
    (s : Set Complex.ClosedUnitDisc) : s → s → Prop := fun a b => r a.val b.val

section ActualFixedRetractionDescent
variable (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop)
  (s : Set Complex.ClosedUnitDisc)
  (R : C(Complex.ClosedUnitDisc, Complex.ClosedUnitDisc))
  (hfix : ∀ z ∈ s, R z = z)
  (hr : ∀ a b, r a b → a ∈ s ∧ b ∈ s)

/-- The physical endpoint on the same original quotient. -/
def actualDiscRetractionQuotientProjection : C(Quot r, Quot r) where
  toFun := Quot.lift (fun z => Quot.mk r (R z)) (by
    intro a b hab
    rw [hfix a (hr a b hab).1, hfix b (hr a b hab).2]
    exact Quot.sound hab)
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp R.continuous)

def actualDiscRetractionQuotientRawPaths :
    C(Complex.ClosedUnitDisc, C(unitInterval, Quot r)) :=
  (⟨fun zt => Quot.mk r (actualDiscRetractionStrongHomotopy R s hfix (zt.2, zt.1)),
    continuous_quot_mk.comp ((actualDiscRetractionStrongHomotopy R s hfix).continuous.comp
      (continuous_snd.prodMk continuous_fst))⟩ :
      C(Complex.ClosedUnitDisc × unitInterval, Quot r)).curry

/-- A whole-time descent derived from all literal primitive pairs being fixed. -/
def actualDiscRetractionQuotientPaths : C(Quot r, C(unitInterval, Quot r)) where
  toFun := Quot.lift (actualDiscRetractionQuotientRawPaths r s R hfix) (by
    intro a b hab
    apply ContinuousMap.ext
    intro t
    change Quot.mk r (actualDiscRetractionStrongHomotopy R s hfix (t, a)) =
      Quot.mk r (actualDiscRetractionStrongHomotopy R s hfix (t, b))
    rw [(actualDiscRetractionStrongHomotopy R s hfix).eq_fst t (hr a b hab).1,
      (actualDiscRetractionStrongHomotopy R s hfix).eq_fst t (hr a b hab).2]
    exact Quot.sound hab)
  continuous_toFun := continuous_quot_lift _ (actualDiscRetractionQuotientRawPaths r s R hfix).continuous

/-- Actual full time-product quotient homotopy, fixed on the whole retained
image. No endpoint-only or raw-image map is substituted for this descent. -/
def actualDiscRetractionQuotientStrongHomotopy :
    ContinuousMap.HomotopyRel (ContinuousMap.id (Quot r))
      (actualDiscRetractionQuotientProjection r s R hfix hr) ((Quot.mk r) '' s) where
  toContinuousMap := (actualDiscRetractionQuotientPaths r s R hfix hr).uncurry.comp
    (Homeomorph.prodComm unitInterval (Quot r) : C(unitInterval × Quot r, Quot r × unitInterval))
  map_zero_left q := by
    induction q using Quot.inductionOn with
    | h z =>
      change Quot.mk r (actualDiscRetractionStrongHomotopy R s hfix (0, z)) = Quot.mk r z
      rw [(actualDiscRetractionStrongHomotopy R s hfix).apply_zero]
      rfl
  map_one_left q := by
    induction q using Quot.inductionOn with
    | h z =>
      change Quot.mk r (actualDiscRetractionStrongHomotopy R s hfix (1, z)) = Quot.mk r (R z)
      rw [(actualDiscRetractionStrongHomotopy R s hfix).apply_one]
  prop' t := by
    intro q hq
    obtain ⟨z, hz, rfl⟩ := hq
    change Quot.mk r (actualDiscRetractionStrongHomotopy R s hfix (t, z)) = Quot.mk r z
    rw [(actualDiscRetractionStrongHomotopy R s hfix).eq_fst t hz]
    rfl

end ActualFixedRetractionDescent

/-- Literal inclusion of the retained-arc quotient into the original quotient. -/
def actualDiscRestrictedQuotientInclusion
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop)
    (s : Set Complex.ClosedUnitDisc) : C(Quot (actualDiscRestrictedRelation r s), Quot r) where
  toFun := Quot.lift (fun z : s => Quot.mk r z.val) (by intro a b hab; exact Quot.sound hab)
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp continuous_subtype_val)

/-- The actual retraction takes values in the restricted physical quotient. -/
def actualDiscRetractionToRestrictedQuotient
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop)
    (s : Set Complex.ClosedUnitDisc)
    (R : C(Complex.ClosedUnitDisc, Complex.ClosedUnitDisc))
    (hmem : ∀ z, R z ∈ s) (hfix : ∀ z ∈ s, R z = z)
    (hr : ∀ a b, r a b → a ∈ s ∧ b ∈ s) :
    C(Quot r, Quot (actualDiscRestrictedRelation r s)) where
  toFun := Quot.lift (fun z => Quot.mk (actualDiscRestrictedRelation r s) ⟨R z, hmem z⟩) (by
    intro a b hab
    apply Quot.sound
    change r (R a) (R b)
    rw [hfix a (hr a b hab).1, hfix b (hr a b hab).2]
    exact hab)
  continuous_toFun := continuous_quot_lift _
    (continuous_quot_mk.comp (R.continuous.subtype_mk hmem))

/-- The actual literal quotient is homotopy equivalent to the quotient of its
retained physical arc. These are actual maps with a full quotient homotopy;
a graph rank or a completeness claim is not part of the input. -/
def actualDiscRetractionQuotientHomotopyEquiv
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop)
    (s : Set Complex.ClosedUnitDisc)
    (R : C(Complex.ClosedUnitDisc, Complex.ClosedUnitDisc))
    (hmem : ∀ z, R z ∈ s) (hfix : ∀ z ∈ s, R z = z)
    (hr : ∀ a b, r a b → a ∈ s ∧ b ∈ s) :
    ContinuousMap.HomotopyEquiv (Quot r) (Quot (actualDiscRestrictedRelation r s)) where
  toFun := actualDiscRetractionToRestrictedQuotient r s R hmem hfix hr
  invFun := actualDiscRestrictedQuotientInclusion r s
  left_inv := by
    refine ⟨(actualDiscRetractionQuotientStrongHomotopy r s R hfix hr).toHomotopy.symm.cast ?_ rfl⟩
    apply ContinuousMap.ext
    intro q
    induction q using Quot.inductionOn with
    | h z => rfl
  right_inv := by
    have he : (actualDiscRetractionToRestrictedQuotient r s R hmem hfix hr).comp
        (actualDiscRestrictedQuotientInclusion r s) = ContinuousMap.id _ := by
      apply ContinuousMap.ext
      intro q
      induction q using Quot.inductionOn with
      | h z =>
        change Quot.mk (actualDiscRestrictedRelation r s) ⟨R z.val, hmem z.val⟩ =
          Quot.mk (actualDiscRestrictedRelation r s) z
        exact congrArg (Quot.mk _) (Subtype.ext (hfix z.val z.2))
    rw [he]

/-- All retraction data is actually generated by the closed-arc interval,
then all primitive support is used for the full same-quotient descent. -/
theorem actualDiscBoundaryArcQuotient_exists_spineEquiv (a b : ℝ)
    (hab : a ≤ b) (hlt : b - a < 1)
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop)
    (hr : ∀ x y, r x y → x ∈ actualDiscBoundaryArc a b ∧ y ∈ actualDiscBoundaryArc a b) :
    Nonempty (ContinuousMap.HomotopyEquiv (Quot r)
      (Quot (actualDiscRestrictedRelation r (actualDiscBoundaryArc a b)))) := by
  obtain ⟨R, hmem, hfix⟩ := actualDiscClosedArc_exists_retraction
    (actualDiscBoundaryArc a b) (actualDiscBoundaryArc_isClosed a b) a b hab
    (actualDiscBoundaryArcHomeomorph a b hlt)
  exact ⟨actualDiscRetractionQuotientHomotopyEquiv r _ R hmem hfix hr⟩

/-- First actual model spine theorem: same original orientable quotient and
literal restricted relation on the retained face arc, generated without
extra geometric or homology fields. -/
theorem orientableActualGapSpineEquiv (p n : ℕ) (hn : 0 < n) :
    Nonempty (ContinuousMap.HomotopyEquiv (Quot (OrientableRel p n))
      (Quot (actualDiscRestrictedRelation (OrientableRel p n) (orientableActualGapArc p n)))) := by
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hd : 3 ≤ 4 * (p : ℝ) + 3 * (n : ℝ) := by nlinarith [(Nat.cast_nonneg p : 0 ≤ (p : ℝ))]
  have hb := actualDiscUnpairedGapArc_bounds _ hd
  exact actualDiscBoundaryArcQuotient_exists_spineEquiv _ _ hb.1 hb.2 _
    (orientableRel_in_actualGapArc p n hn)

theorem nonOrientableActualGapSpineEquiv (p n : ℕ) (hn : 0 < n) :
    Nonempty (ContinuousMap.HomotopyEquiv (Quot (NonOrientableRel p n))
      (Quot (actualDiscRestrictedRelation (NonOrientableRel p n) (nonOrientableActualGapArc p n)))) := by
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hd : 3 ≤ 2 * (p : ℝ) + 3 * (n : ℝ) := by nlinarith [(Nat.cast_nonneg p : 0 ≤ (p : ℝ))]
  have hb := actualDiscUnpairedGapArc_bounds _ hd
  exact actualDiscBoundaryArcQuotient_exists_spineEquiv _ _ hb.1 hb.2 _
    (nonOrientableRel_in_actualGapArc p n hn)

/-- Genuine singular homology is transported to the actual retained-arc
quotient. Computing that quotient's full finite graph basis remains open. -/
theorem orientableActualGapSpineH1 (p n : ℕ) (hn : 0 < n) :
    Nonempty (H1Q (Quot (OrientableRel p n)) ≃ₗ[ℚ]
      H1Q (Quot (actualDiscRestrictedRelation (OrientableRel p n) (orientableActualGapArc p n)))) :=
  (orientableActualGapSpineEquiv p n hn).map homotopyEquivH1LinearEquiv

theorem nonOrientableActualGapSpineH1 (p n : ℕ) (hn : 0 < n) :
    Nonempty (H1Q (Quot (NonOrientableRel p n)) ≃ₗ[ℚ]
      H1Q (Quot (actualDiscRestrictedRelation (NonOrientableRel p n) (nonOrientableActualGapArc p n)))) :=
  (nonOrientableActualGapSpineEquiv p n hn).map homotopyEquivH1LinearEquiv

/-- Exact physical point represented by the inverse arc coordinate. -/
theorem actualDiscBoundaryArcHomeomorph_symm_val (a b : ℝ) (hlt : b - a < 1)
    (t : Set.Icc a b) :
    ((actualDiscBoundaryArcHomeomorph a b hlt).symm t).val =
      Complex.ClosedUnitDisc.bdyPtOfReal (t : ℝ) := rfl

theorem actualDiscBoundaryArcHomeomorph_parameter (a b : ℝ) (hlt : b - a < 1)
    (t : ℝ) (ht : t ∈ Set.Icc a b) :
    (actualDiscBoundaryArcHomeomorph a b hlt
      ⟨Complex.ClosedUnitDisc.bdyPtOfReal t, actualDiscBoundaryArc_mem a b t ht⟩ : ℝ) = t := by
  let e := actualDiscBoundaryArcHomeomorph a b hlt
  have he : e.symm ⟨t, ht⟩ =
      ⟨Complex.ClosedUnitDisc.bdyPtOfReal t, actualDiscBoundaryArc_mem a b t ht⟩ := by
    apply Subtype.ext
    rfl
  change (e _ : ℝ) = t
  rw [← he, e.apply_symm_apply]

/-- Actual zero-handle one-boundary retained arc; the original c identification
is retained and must not be replaced by the identity quotient. -/
def actualZeroHandleOneBoundaryArc : Set Complex.ClosedUnitDisc :=
  actualDiscBoundaryArc (-1 / 3) (1 / 3)

def actualZeroHandleOneBoundaryArcCoordinates :
    actualZeroHandleOneBoundaryArc ≃ₜ Set.Icc (-1 / 3 : ℝ) (1 / 3) :=
  actualDiscBoundaryArcHomeomorph _ _ (by norm_num)

theorem orientableZeroHandleOneBoundary_support :
    ∀ a b, OrientableRel 0 1 a b →
      a ∈ actualZeroHandleOneBoundaryArc ∧ b ∈ actualZeroHandleOneBoundaryArc := by
  intro a b hab
  change a ∈ actualDiscBoundaryArc (-1 / 3) (1 / 3) ∧
    b ∈ actualDiscBoundaryArc (-1 / 3) (1 / 3)
  have h := orientableRel_in_actualGapArc 0 1 (by norm_num) a b hab
  norm_num [orientableActualGapArc, actualDiscUnpairedGapArc] at h
  simpa only [neg_div] using h

/-- The primitive c pair is exactly reflection of the retained real parameter.
The original negative-angle parameter and its period1 shift are used. -/
theorem orientableZeroHandleOneBoundary_coordinates (a b : Complex.ClosedUnitDisc)
    (ha : a ∈ actualZeroHandleOneBoundaryArc) (hb : b ∈ actualZeroHandleOneBoundaryArc)
    (h : OrientableRel 0 1 a b) :
    (actualZeroHandleOneBoundaryArcCoordinates ⟨b, hb⟩ : ℝ) =
      -(actualZeroHandleOneBoundaryArcCoordinates ⟨a, ha⟩ : ℝ) := by
  cases h with
  | a t i => exact Fin.elim0 i
  | b t i => exact Fin.elim0 i
  | c t i =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    norm_num only [Fin.val_zero, Nat.cast_zero, Nat.cast_one, mul_zero, zero_add, mul_one] at ha hb ⊢
    have hta : -(t : ℝ) / 3 ∈ Set.Icc (-1 / 3 : ℝ) (1 / 3) := by
      constructor <;> linarith [t.2.1, t.2.2]
    have htb : (t : ℝ) / 3 ∈ Set.Icc (-1 / 3 : ℝ) (1 / 3) := by
      constructor <;> linarith [t.2.1, t.2.2]
    have hperiod : Complex.ClosedUnitDisc.bdyPtOfReal (-(3 - (t : ℝ)) / 3) =
        Complex.ClosedUnitDisc.bdyPtOfReal ((t : ℝ) / 3) := by
      have he : -(3 - (t : ℝ)) / 3 = (t : ℝ) / 3 - 1 := by ring
      rw [he]
      convert (actualDiscBoundaryPoints_period ((t : ℝ) / 3 - 1)).symm using 1; congr 1; ring
    have hepoint : (⟨Complex.ClosedUnitDisc.bdyPtOfReal (-(3 - (t : ℝ)) / 3), hb⟩ :
        actualZeroHandleOneBoundaryArc) =
        ⟨Complex.ClosedUnitDisc.bdyPtOfReal ((t : ℝ) / 3), actualDiscBoundaryArc_mem _ _ _ htb⟩ :=
      Subtype.ext hperiod
    rw [hepoint]
    change (actualDiscBoundaryArcHomeomorph _ _ _ _ : ℝ) =
      -(actualDiscBoundaryArcHomeomorph _ _ _ _ : ℝ)
    rw [actualDiscBoundaryArcHomeomorph_parameter _ _ _ _ htb,
      actualDiscBoundaryArcHomeomorph_parameter _ _ _ _ hta]
    ring

/-- Every retained point is identified with its nonnegative reflected point by
an actual original c generator when reflection is needed. -/
theorem orientableZeroHandleOneBoundary_fold_identifies (t : ℝ)
    (ht : t ∈ Set.Icc (-1 / 3 : ℝ) (1 / 3)) :
    Quot.mk (actualDiscRestrictedRelation (OrientableRel 0 1) actualZeroHandleOneBoundaryArc)
      ⟨Complex.ClosedUnitDisc.bdyPtOfReal t, actualDiscBoundaryArc_mem _ _ _ ht⟩ =
    Quot.mk (actualDiscRestrictedRelation (OrientableRel 0 1) actualZeroHandleOneBoundaryArc)
      ⟨Complex.ClosedUnitDisc.bdyPtOfReal |t|,
        actualDiscBoundaryArc_mem _ _ _ (by
          constructor
          · exact (by norm_num : (-1 / 3 : ℝ) ≤ 0).trans (abs_nonneg t)
          · exact abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)⟩ := by
  by_cases hpos : 0 ≤ t
  · simp only [abs_of_nonneg hpos]
  · have hneg : t < 0 := lt_of_not_ge hpos
    have hu : 3 * (-t) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> linarith [ht.1]
    have hc := OrientableRel.c (p := 0) (n := 1) ⟨3 * (-t), hu⟩ (0 : Fin 1)
    norm_num only [Fin.val_zero, Nat.cast_zero, Nat.cast_one, mul_zero, zero_add, mul_one] at hc
    have hfirst : -(3 * (-t)) / 3 = t := by ring
    have hsecond : -(3 - 3 * (-t)) / 3 = -t - 1 := by ring
    have hperiod : Complex.ClosedUnitDisc.bdyPtOfReal (-t - 1) =
        Complex.ClosedUnitDisc.bdyPtOfReal (-t) := by
      convert (actualDiscBoundaryPoints_period (-t - 1)).symm using 1; congr 1; ring
    rw [hfirst, hsecond, hperiod] at hc
    have htneg : -t ∈ Set.Icc (-1 / 3 : ℝ) (1 / 3) := by
      constructor <;> linarith [ht.1, ht.2]
    apply Eq.trans (show
      Quot.mk (actualDiscRestrictedRelation (OrientableRel 0 1) actualZeroHandleOneBoundaryArc)
        ⟨Complex.ClosedUnitDisc.bdyPtOfReal t, actualDiscBoundaryArc_mem _ _ _ ht⟩ =
      Quot.mk (actualDiscRestrictedRelation (OrientableRel 0 1) actualZeroHandleOneBoundaryArc)
        ⟨Complex.ClosedUnitDisc.bdyPtOfReal (-t), actualDiscBoundaryArc_mem _ _ _ htneg⟩
      from Quot.sound hc)
    apply congrArg (Quot.mk _)
    exact Subtype.ext (congrArg Complex.ClosedUnitDisc.bdyPtOfReal (abs_of_neg hneg).symm)

/-- The actual restricted c quotient is a closed interval, with its complete
inverse and continuity proved. This is an actual model, not its word homology. -/
def orientableZeroHandleOneBoundaryArcQuotientHomeomorph :
    Quot (actualDiscRestrictedRelation (OrientableRel 0 1) actualZeroHandleOneBoundaryArc) ≃ₜ
      Set.Icc (0 : ℝ) (1 / 3) where
  toFun := Quot.lift (fun z : actualZeroHandleOneBoundaryArc =>
    (⟨|(actualZeroHandleOneBoundaryArcCoordinates z : ℝ)|,
      abs_nonneg _, abs_le.mpr ⟨by linarith [(actualZeroHandleOneBoundaryArcCoordinates z).2.1],
        (actualZeroHandleOneBoundaryArcCoordinates z).2.2⟩⟩ : Set.Icc (0 : ℝ) (1 / 3))) (by
    intro a b hab
    apply Subtype.ext
    change |(actualZeroHandleOneBoundaryArcCoordinates a : ℝ)| =
      |(actualZeroHandleOneBoundaryArcCoordinates b : ℝ)|
    rw [orientableZeroHandleOneBoundary_coordinates a.val b.val a.2 b.2 hab, abs_neg])
  invFun t := Quot.mk _
    ((actualZeroHandleOneBoundaryArcCoordinates).symm
      ⟨(t : ℝ), (by norm_num : (-1 / 3 : ℝ) ≤ 0).trans t.2.1, t.2.2⟩)
  left_inv q := by
    induction q using Quot.inductionOn with
    | h z =>
      let e := actualZeroHandleOneBoundaryArcCoordinates
      have habs : |(e z : ℝ)| ∈ Set.Icc (-1 / 3 : ℝ) (1 / 3) := by
        constructor
        · exact (by norm_num : (-1 / 3 : ℝ) ≤ 0).trans (abs_nonneg _)
        · exact abs_le.mpr ⟨by linarith [(e z).2.1], (e z).2.2⟩
      have hz : z = ⟨Complex.ClosedUnitDisc.bdyPtOfReal (e z : ℝ),
          actualDiscBoundaryArc_mem _ _ _ (e z).2⟩ := by
        apply Subtype.ext
        calc
          z.val = (e.symm (e z)).val := by rw [e.symm_apply_apply]
          _ = Complex.ClosedUnitDisc.bdyPtOfReal (e z : ℝ) := rfl
      change Quot.mk _ (e.symm ⟨|(e z : ℝ)|, habs⟩) = Quot.mk _ z
      calc
        _ = Quot.mk _ ⟨Complex.ClosedUnitDisc.bdyPtOfReal |(e z : ℝ)|,
          actualDiscBoundaryArc_mem _ _ _ habs⟩ := rfl
        _ = Quot.mk _ ⟨Complex.ClosedUnitDisc.bdyPtOfReal (e z : ℝ),
          actualDiscBoundaryArc_mem _ _ _ (e z).2⟩ :=
          (orientableZeroHandleOneBoundary_fold_identifies (e z : ℝ) (e z).2).symm
        _ = Quot.mk _ z := congrArg (Quot.mk _) hz.symm
  right_inv t := by
    apply Subtype.ext
    change |(actualZeroHandleOneBoundaryArcCoordinates
      (actualZeroHandleOneBoundaryArcCoordinates.symm _) : ℝ)| = (t : ℝ)
    rw [actualZeroHandleOneBoundaryArcCoordinates.apply_symm_apply, abs_of_nonneg t.2.1]
  continuous_toFun := continuous_quot_lift _ (by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp actualZeroHandleOneBoundaryArcCoordinates.continuous).abs)
  continuous_invFun := continuous_quot_mk.comp
    (actualZeroHandleOneBoundaryArcCoordinates.symm.continuous.comp
      (continuous_subtype_val.subtype_mk _))

/-- The original nontrivial c-glued disc is actually homotopy equivalent to an
interval. No topological/smooth Disk recognition is inferred. -/
theorem orientableZeroHandleOneBoundary_intervalHomotopyEquiv :
    Nonempty (ContinuousMap.HomotopyEquiv (Quot (OrientableRel 0 1))
      (Set.Icc (0 : ℝ) (1 / 3))) := by
  obtain ⟨e⟩ := actualDiscBoundaryArcQuotient_exists_spineEquiv (-1 / 3) (1 / 3)
    (by norm_num) (by norm_num) (OrientableRel 0 1) orientableZeroHandleOneBoundary_support
  exact ⟨e.trans orientableZeroHandleOneBoundaryArcQuotientHomeomorph.toHomotopyEquiv⟩

theorem orientableZeroHandleOneBoundary_contractible :
    ContractibleSpace (Quot (OrientableRel 0 1)) := by
  let _ : ContractibleSpace (Set.Icc (0 : ℝ) (1 / 3)) :=
    (convex_Icc (0 : ℝ) (1 / 3)).contractibleSpace ⟨0, by norm_num⟩
  obtain ⟨e⟩ := orientableZeroHandleOneBoundary_intervalHomotopyEquiv
  exact e.contractibleSpace

/-- Genuine singular rational H1 vanishes in the actual p0/n1 model. -/
def orientableZeroHandleOneBoundaryH1Coordinates :
    H1Q (Quot (OrientableRel 0 1)) ≃ₗ[ℚ] (Fin 0 → ℚ) := by
  let _ := orientableZeroHandleOneBoundary_contractible
  exact contractibleH1Coordinates _

/-! Actual finite bouquets for the retained graph calculation. These are
literal topological quotients with genuine Circle components. Their all-m
fundamental group/singular basis and the retained-arc comparison are separate
proof obligations; no graph rank is placed in a principal field. -/

abbrev ActualCircleBouquetRaw (m : ℕ) := Unit ⊕ (Fin m × Circle)

/-- The only primitive identifications glue each actual component point1 to
one literal vertex. Nothing about fundamental groups or H1 is in this relation. -/
inductive ActualCircleBouquetRel (m : ℕ) : ActualCircleBouquetRaw m → ActualCircleBouquetRaw m → Prop
  | root (i : Fin m) : ActualCircleBouquetRel m (.inr (i, 1)) (.inl ())

abbrev ActualCircleBouquet (m : ℕ) := Quot (ActualCircleBouquetRel m)

def actualCircleBouquetVertex (m : ℕ) : ActualCircleBouquet m :=
  Quot.mk _ (.inl ())

/-- Actual continuous Circle component inclusion in the literal finite graph. -/
def actualCircleBouquetComponent (m : ℕ) (i : Fin m) : C(Circle, ActualCircleBouquet m) :=
  ⟨fun z => Quot.mk _ (.inr (i, z)),
    continuous_quot_mk.comp (continuous_inr.comp (continuous_const.prodMk continuous_id))⟩

@[simp] theorem actualCircleBouquetComponent_vertex (m : ℕ) (i : Fin m) :
    actualCircleBouquetComponent m i 1 = actualCircleBouquetVertex m :=
  Quot.sound (ActualCircleBouquetRel.root i)

/-- Every literal point is joined to the same actual vertex by an actual
Circle path. This supplies path-connectedness, rather than assumes it. -/
theorem actualCircleBouquet_joined_vertex (m : ℕ) (q : ActualCircleBouquet m) :
    Joined (actualCircleBouquetVertex m) q := by
  induction q using Quot.inductionOn with
  | h z =>
    cases z with
    | inl a =>
      have ha : a = () := Subsingleton.elim _ _
      subst a
      exact Joined.refl _
    | inr iz =>
      have hj : Joined (actualCircleBouquetComponent m iz.1 1)
          (actualCircleBouquetComponent m iz.1 iz.2) :=
        (show Joined (1 : Circle) iz.2 from ⟨Circle.path 1 iz.2⟩).map
          (actualCircleBouquetComponent m iz.1).continuous
      change Joined (actualCircleBouquetVertex m) (actualCircleBouquetComponent m iz.1 iz.2)
      simpa only [actualCircleBouquetComponent_vertex] using hj

theorem actualCircleBouquet_pathConnected (m : ℕ) : PathConnectedSpace (ActualCircleBouquet m) :=
  ⟨⟨actualCircleBouquetVertex m⟩,
    fun x y => (actualCircleBouquet_joined_vertex m x).symm.trans
      (actualCircleBouquet_joined_vertex m y)⟩

/-- The zero-component graph is actually one point. -/
def actualCircleBouquetZeroHomeomorph : ActualCircleBouquet 0 ≃ₜ Unit where
  toFun _ := ()
  invFun _ := actualCircleBouquetVertex 0
  left_inv q := by
    induction q using Quot.inductionOn with
    | h z =>
      cases z with
      | inl a => have ha : a = () := Subsingleton.elim _ _; subst a; rfl
      | inr iz => exact Fin.elim0 iz.1
  right_inv a := Subsingleton.elim _ _
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

/-- The one-component graph is exactly the genuine Circle, with whole inverse
including the common vertex. -/
def actualCircleBouquetOneHomeomorph : ActualCircleBouquet 1 ≃ₜ Circle where
  toFun := Quot.lift (Sum.elim (fun _ : Unit => (1 : Circle)) (fun iz : Fin 1 × Circle => iz.2))
    (by intro a b hab; cases hab; rfl)
  invFun z := actualCircleBouquetComponent 1 0 z
  left_inv q := by
    induction q using Quot.inductionOn with
    | h z =>
      cases z with
      | inl a =>
        have ha : a = () := Subsingleton.elim _ _
        subst a
        exact actualCircleBouquetComponent_vertex 1 0
      | inr iz =>
        have hi : iz.1 = 0 := Subsingleton.elim _ _
        cases iz with
        | mk i z => dsimp at hi; subst i; rfl
  right_inv z := rfl
  continuous_toFun := continuous_quot_lift _ (continuous_const.sumElim continuous_snd)
  continuous_invFun := (actualCircleBouquetComponent 1 0).continuous

/-- Genuine degree-one Hurewicz on every actual bouquet, with proved actual
path-connectedness. The all-m free group presentation is not supplied yet. -/
def actualCircleBouquetHurewicz (m : ℕ) :
    (ℚ ⊗[ℤ] AbelianLoopModule (actualCircleBouquetVertex m)) ≃ₗ[ℚ]
      H1Q (ActualCircleBouquet m) := by
  let _ := actualCircleBouquet_pathConnected m
  exact degreeOneHurewiczQ _

def actualCircleBouquetZeroH1Coordinates : H1Q (ActualCircleBouquet 0) ≃ₗ[ℚ] (Fin 0 → ℚ) := by
  let _ : ContractibleSpace Unit := inferInstance
  let _ : ContractibleSpace (ActualCircleBouquet 0) :=
    actualCircleBouquetZeroHomeomorph.contractibleSpace_iff.mpr inferInstance
  exact contractibleH1Coordinates _

def actualCircleBouquetOneH1Coordinates : H1Q (ActualCircleBouquet 1) ≃ₗ[ℚ] ℚ :=
  (homotopyEquivH1LinearEquiv actualCircleBouquetOneHomeomorph.toHomotopyEquiv).trans circleH1Coordinates

/-- Actual singular H1 coefficient map of each actual graph Circle component,
using the already proved Circle positive-coordinate basis. -/
def actualCircleBouquetComponentH1 (m : ℕ) (i : Fin m) : ℚ →ₗ[ℚ] H1Q (ActualCircleBouquet m) :=
  (H1Functor.map (TopCat.ofHom (actualCircleBouquetComponent m i))).hom.comp circleH1Coordinates.symm.toLinearMap

@[simp] theorem actualCircleBouquetComponentH1_apply (m : ℕ) (i : Fin m) (q : ℚ) :
    actualCircleBouquetComponentH1 m i q = q •
      loopClass (positiveLoop.map (actualCircleBouquetComponent m i).continuous) := by
  change (H1Functor.map (TopCat.ofHom (actualCircleBouquetComponent m i))).hom
      (circleH1Coordinates.symm q) = _
  rw [circleH1Coordinates_symm, map_smul, loopClass_natural]

/-! Saturated open pieces of the actual quotient. Primitive saturation is the
only relation hypothesis. It is propagated through the entire equivalence
closure, so the restricted physical quotient really has the subspace topology. -/

def actualSaturatedRestrictedRelation {X : Type u} (r : X → X → Prop) (s : Set X)
    (x y : s) : Prop := r x.val y.val

theorem actualSaturatedEqvGen_mem_iff {X : Type u} (r : X → X → Prop) (s : Set X)
    (hr : ∀ x y, r x y → (x ∈ s ↔ y ∈ s)) {x y : X}
    (hxy : Relation.EqvGen r x y) : x ∈ s ↔ y ∈ s := by
  induction hxy with
  | rel x y h => exact hr x y h
  | refl x => rfl
  | symm x y h ih => exact ih.symm
  | trans x y z hxy hyz ihxy ihyz => exact ihxy.trans ihyz

theorem actualSaturatedEqvGen_restrict {X : Type u} (r : X → X → Prop) (s : Set X)
    (hr : ∀ x y, r x y → (x ∈ s ↔ y ∈ s)) {x y : X}
    (hxy : Relation.EqvGen r x y) : ∀ (hx : x ∈ s) (hy : y ∈ s),
      Relation.EqvGen (actualSaturatedRestrictedRelation r s) ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction hxy with
  | rel x y h =>
      intro hx hy
      exact .rel _ _ h
  | refl x =>
      intro hx hy
      exact .refl _
  | symm x y h ih =>
      intro hy hx
      exact .symm _ _ (ih hx hy)
  | trans x y z hxy hyz ihxy ihyz =>
      intro hx hz
      have hy : y ∈ s := (actualSaturatedEqvGen_mem_iff r s hr hxy).mp hx
      exact .trans _ _ _ (ihxy hx hy) (ihyz hy hz)

theorem actualSaturatedQuotient_preimage_image {X : Type u} (r : X → X → Prop)
    (s : Set X) (hr : ∀ x y, r x y → (x ∈ s ↔ y ∈ s)) :
    Quot.mk r ⁻¹' (Quot.mk r '' s) = s := by
  ext x
  constructor
  · rintro ⟨y, hy, heq⟩
    exact (actualSaturatedEqvGen_mem_iff r s hr (Quot.eqvGen_exact heq)).mp hy
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem actualSaturatedQuotient_image_isOpen {X : Type u} [TopologicalSpace X]
    (r : X → X → Prop) (s : Set X) (hs : IsOpen s)
    (hr : ∀ x y, r x y → (x ∈ s ↔ y ∈ s)) : IsOpen (Quot.mk r '' s) := by
  rw [← isQuotientMap_quot_mk.isOpen_preimage,
    actualSaturatedQuotient_preimage_image r s hr]
  exact hs

def actualSaturatedQuotientRawMap {X : Type u} (r : X → X → Prop) (s : Set X) :
    s → (Quot.mk r '' s) := fun x => ⟨Quot.mk r x.val, ⟨x.val, x.property, rfl⟩⟩

theorem actualSaturatedQuotientRawMap_isQuotientMap {X : Type u} [TopologicalSpace X]
    (r : X → X → Prop) (s : Set X) (hs : IsOpen s)
    (hr : ∀ x y, r x y → (x ∈ s ↔ y ∈ s)) :
    _root_.Topology.IsQuotientMap (actualSaturatedQuotientRawMap r s) := by
  let e : s ≃ₜ (Quot.mk r ⁻¹' (Quot.mk r '' s)) :=
    Homeomorph.setCongr (actualSaturatedQuotient_preimage_image r s hr).symm
  have hq := isQuotientMap_quot_mk.restrictPreimage_isOpen
    (actualSaturatedQuotient_image_isOpen r s hs hr)
  change _root_.Topology.IsQuotientMap (((Quot.mk r '' s).restrictPreimage (Quot.mk r)) ∘ e)
  exact hq.comp e.isQuotientMap

def actualSaturatedQuotientMap {X : Type u} (r : X → X → Prop) (s : Set X) :
    Quot (actualSaturatedRestrictedRelation r s) → (Quot.mk r '' s) :=
  Quot.lift (actualSaturatedQuotientRawMap r s)
    (by intro x y hxy; apply Subtype.ext; exact Quot.sound hxy)

theorem actualSaturatedQuotientMap_injective {X : Type u} (r : X → X → Prop)
    (s : Set X) (hr : ∀ x y, r x y → (x ∈ s ↔ y ∈ s)) :
    Function.Injective (actualSaturatedQuotientMap r s) := by
  intro x y
  induction x using Quot.inductionOn with
  | h x =>
      induction y using Quot.inductionOn with
      | h y =>
          intro hxy
          have heq : Quot.mk r x.val = Quot.mk r y.val := congrArg Subtype.val hxy
          exact Quot.eqvGen_sound (actualSaturatedEqvGen_restrict r s hr
            (Quot.eqvGen_exact heq) x.property y.property)

theorem actualSaturatedQuotientMap_isQuotientMap {X : Type u} [TopologicalSpace X]
    (r : X → X → Prop) (s : Set X) (hs : IsOpen s)
    (hr : ∀ x y, r x y → (x ∈ s ↔ y ∈ s)) :
    _root_.Topology.IsQuotientMap (actualSaturatedQuotientMap r s) := by
  apply _root_.Topology.IsQuotientMap.of_comp_isQuotientMap isQuotientMap_quot_mk
  change _root_.Topology.IsQuotientMap (actualSaturatedQuotientRawMap r s)
  exact actualSaturatedQuotientRawMap_isQuotientMap r s hs hr

/-- Literal restricted quotient and its actual ambient open piece, with both
continuous inverses. No separation or group/H1 hypothesis is introduced. -/
def actualSaturatedOpenQuotientHomeomorph {X : Type u} [TopologicalSpace X]
    (r : X → X → Prop) (s : Set X) (hs : IsOpen s)
    (hr : ∀ x y, r x y → (x ∈ s ↔ y ∈ s)) :
    Quot (actualSaturatedRestrictedRelation r s) ≃ₜ (Quot.mk r '' s) :=
  (isHomeomorph_iff_isQuotientMap_injective.mpr
    ⟨actualSaturatedQuotientMap_isQuotientMap r s hs hr,
      actualSaturatedQuotientMap_injective r s hr⟩).homeomorph _

@[simp] theorem actualSaturatedOpenQuotientHomeomorph_mk {X : Type u} [TopologicalSpace X]
    (r : X → X → Prop) (s : Set X) (hs : IsOpen s)
    (hr : ∀ x y, r x y → (x ∈ s ↔ y ∈ s)) (x : s) :
    (actualSaturatedOpenQuotientHomeomorph r s hs hr (Quot.mk _ x)).val = Quot.mk r x.val := rfl

/-- A genuine small open Circle star at the gluing vertex. -/
def actualCircleStar : Set Circle := Circle.centeredArc (Real.pi / 2)

theorem actualCircleStar_isOpen : IsOpen actualCircleStar :=
  Circle.isOpen_centeredArc _

theorem actualCircleStar_vertex : (1 : Circle) ∈ actualCircleStar := by
  exact ⟨0, by dsimp; rw [abs_zero]; positivity, Circle.exp_zero⟩

def actualCircleStarParameter : C(Set.Ioo (-Real.pi / 2) (Real.pi / 2), Circle) :=
  ⟨fun t => Circle.exp t.val, Circle.exp.continuous.comp continuous_subtype_val⟩

theorem actualCircleStarParameter_range : Set.range actualCircleStarParameter = actualCircleStar := by
  ext z
  simp only [Set.mem_range, actualCircleStar, Circle.centeredArc, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t.val, abs_lt.mpr ⟨by linarith [t.2.1], t.2.2⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, by constructor <;> linarith [abs_lt.mp ht]⟩, rfl⟩

def actualCircleStarHomeomorph : Set.Ioo (-Real.pi / 2) (Real.pi / 2) ≃ₜ actualCircleStar := by
  have hinj : Function.Injective actualCircleStarParameter := by
    intro x y heq
    apply Subtype.ext
    exact Circle.exp_injOn_Icc (by linarith [Real.pi_pos])
      ⟨le_of_lt x.2.1, le_of_lt x.2.2⟩ ⟨le_of_lt y.2.1, le_of_lt y.2.2⟩ heq
  have hopen : IsOpenMap actualCircleStarParameter :=
    isLocalHomeomorph_circleExp.isOpenMap.domRestrict isOpen_Ioo
  exact (IsOpenEmbedding.of_continuous_injective_isOpenMap
    actualCircleStarParameter.continuous hinj hopen).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr actualCircleStarParameter_range)

@[simp] theorem actualCircleStarHomeomorph_val
    (t : Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    (actualCircleStarHomeomorph t).val = Circle.exp t.val := rfl

def actualCircleStarIntervalZero : Set.Ioo (-Real.pi / 2) (Real.pi / 2) :=
  ⟨0, by constructor <;> linarith [Real.pi_pos]⟩

@[simp] theorem actualCircleStarHomeomorph_zero :
    actualCircleStarHomeomorph actualCircleStarIntervalZero =
      (⟨1, actualCircleStar_vertex⟩ : actualCircleStar) := by
  apply Subtype.ext
  exact Circle.exp_zero

/-- The entire open interval contracts to zero and fixes zero at every time. -/
def actualCircleStarIntervalStrongHomotopy :
    ContinuousMap.HomotopyRel
      (ContinuousMap.id (Set.Ioo (-Real.pi / 2) (Real.pi / 2)))
      (ContinuousMap.const _ actualCircleStarIntervalZero)
      {actualCircleStarIntervalZero} where
  toFun p := ⟨(p.1 : ℝ) • (0 : ℝ) + (1 - (p.1 : ℝ)) • (p.2 : ℝ),
    ((convex_Ioo (-Real.pi / 2) (Real.pi / 2)).starConvex
      actualCircleStarIntervalZero.property) p.2.property p.1.property.1
      (sub_nonneg.mpr p.1.property.2) (add_sub_cancel _ _)⟩
  continuous_toFun := by fun_prop
  map_zero_left x := by apply Subtype.ext; simp
  map_one_left x := by apply Subtype.ext; simp [actualCircleStarIntervalZero]
  prop' t := by
    intro x hx
    have hx' : x = actualCircleStarIntervalZero := Set.mem_singleton_iff.mp hx
    subst x
    apply Subtype.ext
    simp [actualCircleStarIntervalZero]

/-- Whole genuine Circle-star contraction, including its literal root point. -/
def actualCircleStarStrongHomotopy :
    ContinuousMap.HomotopyRel (ContinuousMap.id actualCircleStar)
      (ContinuousMap.const _ (⟨1, actualCircleStar_vertex⟩ : actualCircleStar))
      {(⟨1, actualCircleStar_vertex⟩ : actualCircleStar)} where
  toFun p := actualCircleStarHomeomorph
    (actualCircleStarIntervalStrongHomotopy (p.1, actualCircleStarHomeomorph.symm p.2))
  continuous_toFun := actualCircleStarHomeomorph.continuous.comp
    (actualCircleStarIntervalStrongHomotopy.continuous.comp
      (continuous_fst.prodMk (actualCircleStarHomeomorph.symm.continuous.comp continuous_snd)))
  map_zero_left x := by
    change actualCircleStarHomeomorph (actualCircleStarIntervalStrongHomotopy
      (0, actualCircleStarHomeomorph.symm x)) = x
    rw [actualCircleStarIntervalStrongHomotopy.apply_zero]
    exact actualCircleStarHomeomorph.apply_symm_apply x
  map_one_left x := by
    change actualCircleStarHomeomorph (actualCircleStarIntervalStrongHomotopy
      (1, actualCircleStarHomeomorph.symm x)) = ⟨1, actualCircleStar_vertex⟩
    rw [actualCircleStarIntervalStrongHomotopy.apply_one]
    exact actualCircleStarHomeomorph_zero
  prop' t := by
    intro x hx
    have hx' : x = (⟨1, actualCircleStar_vertex⟩ : actualCircleStar) :=
      Set.mem_singleton_iff.mp hx
    subst x
    have hzero : actualCircleStarHomeomorph.symm
        (⟨1, actualCircleStar_vertex⟩ : actualCircleStar) = actualCircleStarIntervalZero :=
      actualCircleStarHomeomorph.symm_apply_eq.mpr actualCircleStarHomeomorph_zero.symm
    change actualCircleStarHomeomorph (actualCircleStarIntervalStrongHomotopy
      (t, actualCircleStarHomeomorph.symm ⟨1, actualCircleStar_vertex⟩)) =
        ⟨1, actualCircleStar_vertex⟩
    rw [hzero, actualCircleStarIntervalStrongHomotopy.eq_fst t (Set.mem_singleton _)]
    exact actualCircleStarHomeomorph_zero

theorem actualCircleStar_contractible : ContractibleSpace actualCircleStar := by
  let _ : ContractibleSpace (Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :=
    (convex_Ioo (-Real.pi / 2) (Real.pi / 2)).contractibleSpace
      ⟨0, actualCircleStarIntervalZero.property⟩
  exact actualCircleStarHomeomorph.contractibleSpace_iff.mp inferInstance

/-! Every actual open graph piece below is generated by actual component
sets. Root inclusion and openness are proved on the raw spaces, then the
saturated quotient theorem supplies the actual quotient topology. -/

def actualCircleBouquetRawProfile (m : ℕ) (S : Fin m → Set Circle) :
    Set (ActualCircleBouquetRaw m) :=
  {x | Sum.elim (fun _ : Unit => True) (fun iz : Fin m × Circle => iz.2 ∈ S iz.1) x}

theorem actualCircleBouquetRawProfile_isOpen (m : ℕ) (S : Fin m → Set Circle)
    (hS : ∀ i, IsOpen (S i)) : IsOpen (actualCircleBouquetRawProfile m S) := by
  apply isOpen_sum_iff.mpr
  change IsOpen (Set.univ : Set Unit) ∧ IsOpen {iz : Fin m × Circle | iz.2 ∈ S iz.1}
  refine ⟨isOpen_univ, isOpen_prod_iff.mpr ?_⟩
  intro i z hz
  refine ⟨{i}, S i, isOpen_discrete _, hS i, Set.mem_singleton i, hz, ?_⟩
  rintro ⟨j, w⟩ ⟨hj, hw⟩
  have hji : j = i := Set.mem_singleton_iff.mp hj
  subst j
  exact hw

theorem actualCircleBouquetRawProfile_saturated (m : ℕ) (S : Fin m → Set Circle)
    (h1 : ∀ i, (1 : Circle) ∈ S i) :
    ∀ x y, ActualCircleBouquetRel m x y →
      (x ∈ actualCircleBouquetRawProfile m S ↔ y ∈ actualCircleBouquetRawProfile m S) := by
  intro x y hxy
  cases hxy with
  | root i =>
      change (1 : Circle) ∈ S i ↔ True
      exact ⟨fun _ => trivial, fun _ => h1 i⟩

def actualCircleBouquetPiece (m : ℕ) (S : Fin m → Set Circle) : Set (ActualCircleBouquet m) :=
  Quot.mk (ActualCircleBouquetRel m) '' actualCircleBouquetRawProfile m S

theorem actualCircleBouquetPiece_isOpen (m : ℕ) (S : Fin m → Set Circle)
    (hS : ∀ i, IsOpen (S i)) (h1 : ∀ i, (1 : Circle) ∈ S i) :
    IsOpen (actualCircleBouquetPiece m S) :=
  actualSaturatedQuotient_image_isOpen _ _ (actualCircleBouquetRawProfile_isOpen m S hS)
    (actualCircleBouquetRawProfile_saturated m S h1)

/-- The piece has precisely the topology of its literal restricted root relation. -/
def actualCircleBouquetPieceHomeomorph (m : ℕ) (S : Fin m → Set Circle)
    (hS : ∀ i, IsOpen (S i)) (h1 : ∀ i, (1 : Circle) ∈ S i) :
    Quot (actualSaturatedRestrictedRelation (ActualCircleBouquetRel m)
      (actualCircleBouquetRawProfile m S)) ≃ₜ actualCircleBouquetPiece m S :=
  actualSaturatedOpenQuotientHomeomorph _ _ (actualCircleBouquetRawProfile_isOpen m S hS)
    (actualCircleBouquetRawProfile_saturated m S h1)

theorem actualCircleBouquetPiece_mk_iff (m : ℕ) (S : Fin m → Set Circle)
    (h1 : ∀ i, (1 : Circle) ∈ S i) (x : ActualCircleBouquetRaw m) :
    Quot.mk (ActualCircleBouquetRel m) x ∈ actualCircleBouquetPiece m S ↔
      x ∈ actualCircleBouquetRawProfile m S := by
  change x ∈ Quot.mk (ActualCircleBouquetRel m) ⁻¹'
      (Quot.mk (ActualCircleBouquetRel m) '' actualCircleBouquetRawProfile m S) ↔ _
  rw [actualSaturatedQuotient_preimage_image _ _
    (actualCircleBouquetRawProfile_saturated m S h1)]

@[simp] theorem actualCircleBouquetPiece_vertex (m : ℕ) (S : Fin m → Set Circle) :
    actualCircleBouquetVertex m ∈ actualCircleBouquetPiece m S :=
  ⟨.inl (), trivial, rfl⟩

def actualCircleBouquetLeftProfile (m : ℕ) (j : Fin m) (i : Fin m) : Set Circle :=
  if i = j then actualCircleStar else Set.univ

def actualCircleBouquetRightProfile (m : ℕ) (j : Fin m) (i : Fin m) : Set Circle :=
  if i = j then Set.univ else actualCircleStar

def actualCircleBouquetOpenLeft (m : ℕ) (j : Fin m) : Set (ActualCircleBouquet m) :=
  actualCircleBouquetPiece m (actualCircleBouquetLeftProfile m j)

def actualCircleBouquetOpenRight (m : ℕ) (j : Fin m) : Set (ActualCircleBouquet m) :=
  actualCircleBouquetPiece m (actualCircleBouquetRightProfile m j)

def actualCircleBouquetOpenStar (m : ℕ) : Set (ActualCircleBouquet m) :=
  actualCircleBouquetPiece m (fun _ => actualCircleStar)

theorem actualCircleBouquetLeftProfile_vertex (m : ℕ) (j i : Fin m) :
    (1 : Circle) ∈ actualCircleBouquetLeftProfile m j i := by
  by_cases hi : i = j <;> simp [actualCircleBouquetLeftProfile, hi, actualCircleStar_vertex]

theorem actualCircleBouquetRightProfile_vertex (m : ℕ) (j i : Fin m) :
    (1 : Circle) ∈ actualCircleBouquetRightProfile m j i := by
  by_cases hi : i = j <;> simp [actualCircleBouquetRightProfile, hi, actualCircleStar_vertex]

theorem actualCircleBouquetOpenLeft_isOpen (m : ℕ) (j : Fin m) :
    IsOpen (actualCircleBouquetOpenLeft m j) :=
  actualCircleBouquetPiece_isOpen m _
    (fun i => by by_cases hi : i = j <;>
      simp [actualCircleBouquetLeftProfile, hi, actualCircleStar_isOpen])
    (actualCircleBouquetLeftProfile_vertex m j)

theorem actualCircleBouquetOpenRight_isOpen (m : ℕ) (j : Fin m) :
    IsOpen (actualCircleBouquetOpenRight m j) :=
  actualCircleBouquetPiece_isOpen m _
    (fun i => by by_cases hi : i = j <;>
      simp [actualCircleBouquetRightProfile, hi, actualCircleStar_isOpen])
    (actualCircleBouquetRightProfile_vertex m j)

/-- Actual open cover of every literal quotient point, including the vertex. -/
theorem actualCircleBouquet_openCover (m : ℕ) (j : Fin m) :
    actualCircleBouquetOpenLeft m j ∪ actualCircleBouquetOpenRight m j = Set.univ := by
  apply Set.eq_univ_of_forall
  intro q
  induction q using Quot.inductionOn with
  | h x =>
      cases x with
      | inl a =>
          have ha : a = () := Subsingleton.elim _ _
          subst a
          exact Or.inl (actualCircleBouquetPiece_vertex m _)
      | inr iz =>
          by_cases hi : iz.1 = j
          · apply Or.inr
            change Quot.mk _ (.inr iz) ∈ actualCircleBouquetPiece m
              (actualCircleBouquetRightProfile m j)
            rw [actualCircleBouquetPiece_mk_iff m _ (actualCircleBouquetRightProfile_vertex m j)]
            simp [actualCircleBouquetRawProfile, actualCircleBouquetRightProfile, hi]
          · apply Or.inl
            change Quot.mk _ (.inr iz) ∈ actualCircleBouquetPiece m
              (actualCircleBouquetLeftProfile m j)
            rw [actualCircleBouquetPiece_mk_iff m _ (actualCircleBouquetLeftProfile_vertex m j)]
            simp [actualCircleBouquetRawProfile, actualCircleBouquetLeftProfile, hi]

/-- The actual overlap is exactly the common open star, not a presumed point. -/
theorem actualCircleBouquet_openOverlap (m : ℕ) (j : Fin m) :
    actualCircleBouquetOpenLeft m j ∩ actualCircleBouquetOpenRight m j =
      actualCircleBouquetOpenStar m := by
  ext q
  induction q using Quot.inductionOn with
  | h x =>
      change (Quot.mk _ x ∈ actualCircleBouquetPiece m _ ∧
        Quot.mk _ x ∈ actualCircleBouquetPiece m _) ↔
        Quot.mk _ x ∈ actualCircleBouquetPiece m _
      rw [actualCircleBouquetPiece_mk_iff m _ (actualCircleBouquetLeftProfile_vertex m j),
        actualCircleBouquetPiece_mk_iff m _ (actualCircleBouquetRightProfile_vertex m j),
        actualCircleBouquetPiece_mk_iff m _ (fun _ => actualCircleStar_vertex)]
      cases x with
      | inl a => simp [actualCircleBouquetRawProfile]
      | inr iz =>
          by_cases hi : iz.1 = j <;>
            simp [actualCircleBouquetRawProfile, actualCircleBouquetLeftProfile,
              actualCircleBouquetRightProfile, hi]

/-! The overlap contraction is carried by an actual quotient of genuine open
Circle stars. Its comparison to the ambient open piece is a whole homeomorphism. -/

abbrev ActualCircleStarBouquetRaw (m : ℕ) := Unit ⊕ (Fin m × actualCircleStar)

inductive ActualCircleStarBouquetRel (m : ℕ) :
    ActualCircleStarBouquetRaw m → ActualCircleStarBouquetRaw m → Prop
  | root (i : Fin m) : ActualCircleStarBouquetRel m
      (.inr (i, ⟨1, actualCircleStar_vertex⟩)) (.inl ())

abbrev ActualCircleStarBouquet (m : ℕ) := Quot (ActualCircleStarBouquetRel m)

def actualCircleStarBouquetVertex (m : ℕ) : ActualCircleStarBouquet m := Quot.mk _ (.inl ())

def actualCircleStarBouquetRawMap (m : ℕ) :
    ActualCircleStarBouquetRaw m → ActualCircleBouquetRaw m :=
  Sum.map id (Prod.map id Subtype.val)

theorem actualCircleStarBouquetRawMap_injective (m : ℕ) :
    Function.Injective (actualCircleStarBouquetRawMap m) := by
  apply Sum.map_injective.mpr
  refine ⟨Function.injective_id, ?_⟩
  intro x y hxy
  apply Prod.ext
  · exact congrArg (fun z : Fin m × Circle => z.1) hxy
  · apply Subtype.ext
    exact congrArg (fun z : Fin m × Circle => z.2) hxy

theorem actualCircleStarBouquetRawMap_range (m : ℕ) :
    Set.range (actualCircleStarBouquetRawMap m) =
      actualCircleBouquetRawProfile m (fun _ => actualCircleStar) := by
  ext x
  cases x with
  | inl a =>
      constructor
      · intro _; trivial
      · intro _; exact ⟨.inl a, rfl⟩
  | inr iz =>
      constructor
      · rintro ⟨x, hx⟩
        cases x with
        | inl a => cases hx
        | inr jw =>
            have hjw : (jw.1, jw.2.val) = iz := Sum.inr_injective hx
            have hz : iz.2 = jw.2.val := (congrArg Prod.snd hjw).symm
            change iz.2 ∈ actualCircleStar
            exact hz ▸ jw.2.property
      · intro hx
        exact ⟨.inr (iz.1, ⟨iz.2, hx⟩), rfl⟩

def actualCircleStarBouquetRawHomeomorph (m : ℕ) :
    ActualCircleStarBouquetRaw m ≃ₜ actualCircleBouquetRawProfile m (fun _ => actualCircleStar) := by
  have hc : Continuous (actualCircleStarBouquetRawMap m) :=
    continuous_id.sumMap (continuous_id.prodMap continuous_subtype_val)
  have ho : IsOpenMap (actualCircleStarBouquetRawMap m) :=
    IsOpenMap.id.sumMap (IsOpenMap.id.prodMap actualCircleStar_isOpen.isOpenEmbedding_subtypeVal.isOpenMap)
  exact (IsOpenEmbedding.of_continuous_injective_isOpenMap hc
    (actualCircleStarBouquetRawMap_injective m) ho).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (actualCircleStarBouquetRawMap_range m))

@[simp] theorem actualCircleStarBouquetRawHomeomorph_val (m : ℕ)
    (x : ActualCircleStarBouquetRaw m) :
    (actualCircleStarBouquetRawHomeomorph m x).val = actualCircleStarBouquetRawMap m x := rfl

theorem actualCircleBouquetRel_iff (m : ℕ) (x y : ActualCircleBouquetRaw m) :
    ActualCircleBouquetRel m x y ↔ ∃ i : Fin m, x = .inr (i, 1) ∧ y = .inl () := by
  constructor
  · intro hxy
    cases hxy with
    | root i => exact ⟨i, rfl, rfl⟩
  · rintro ⟨i, rfl, rfl⟩
    exact ActualCircleBouquetRel.root i

theorem actualCircleStarBouquetRel_compare (m : ℕ)
    (x y : ActualCircleStarBouquetRaw m) :
    ActualCircleStarBouquetRel m x y ↔
      actualSaturatedRestrictedRelation (ActualCircleBouquetRel m)
        (actualCircleBouquetRawProfile m (fun _ => actualCircleStar))
        (actualCircleStarBouquetRawHomeomorph m x) (actualCircleStarBouquetRawHomeomorph m y) := by
  constructor
  · intro hxy
    cases hxy with
    | root i => exact ActualCircleBouquetRel.root i
  · intro hxy
    change ActualCircleBouquetRel m (actualCircleStarBouquetRawMap m x)
      (actualCircleStarBouquetRawMap m y) at hxy
    obtain ⟨i, hx, hy⟩ := (actualCircleBouquetRel_iff m _ _).mp hxy
    have hx' : x = .inr (i, (⟨1, actualCircleStar_vertex⟩ : actualCircleStar)) :=
      actualCircleStarBouquetRawMap_injective m hx
    have hy' : y = .inl () := actualCircleStarBouquetRawMap_injective m hy
    subst x
    subst y
    exact ActualCircleStarBouquetRel.root i

/-- Literal open-star graph and actual ambient bouquet overlap have exactly
commuting quotient maps and both continuous inverses. -/
def actualCircleStarBouquetHomeomorph (m : ℕ) :
    ActualCircleStarBouquet m ≃ₜ actualCircleBouquetOpenStar m :=
  (Homeomorph.Quot.congr (actualCircleStarBouquetRawHomeomorph m)
    (actualCircleStarBouquetRel_compare m)).trans
      (actualCircleBouquetPieceHomeomorph m (fun _ => actualCircleStar)
        (fun _ => actualCircleStar_isOpen) (fun _ => actualCircleStar_vertex))

@[simp] theorem actualCircleStarBouquetHomeomorph_mk_val (m : ℕ)
    (x : ActualCircleStarBouquetRaw m) :
    (actualCircleStarBouquetHomeomorph m (Quot.mk _ x)).val =
      Quot.mk (ActualCircleBouquetRel m) (actualCircleStarBouquetRawMap m x) := rfl

def actualCircleStarBouquetComponentPaths (m : ℕ) (i : Fin m) :
    C(actualCircleStar, C(unitInterval, ActualCircleStarBouquet m)) :=
  (⟨fun zt => Quot.mk (ActualCircleStarBouquetRel m)
      (.inr (i, actualCircleStarStrongHomotopy (zt.2, zt.1))),
    continuous_quot_mk.comp (continuous_inr.comp (continuous_const.prodMk
      (actualCircleStarStrongHomotopy.continuous.comp (continuous_snd.prodMk continuous_fst))))⟩ :
      C(actualCircleStar × unitInterval, ActualCircleStarBouquet m)).curry

def actualCircleStarBouquetRawPaths (m : ℕ) :
    C(ActualCircleStarBouquetRaw m, C(unitInterval, ActualCircleStarBouquet m)) where
  toFun := Sum.elim
    (fun _ : Unit => ContinuousMap.const unitInterval (actualCircleStarBouquetVertex m))
    (fun iz : Fin m × actualCircleStar => actualCircleStarBouquetComponentPaths m iz.1 iz.2)
  continuous_toFun := continuous_const.sumElim
    (continuous_prod_of_discrete_left.mpr (fun i => (actualCircleStarBouquetComponentPaths m i).continuous))

def actualCircleStarBouquetPaths (m : ℕ) :
    C(ActualCircleStarBouquet m, C(unitInterval, ActualCircleStarBouquet m)) where
  toFun := Quot.lift (actualCircleStarBouquetRawPaths m) (by
    intro x y hxy
    cases hxy with
    | root i =>
        apply ContinuousMap.ext
        intro t
        change Quot.mk _ (.inr (i, actualCircleStarStrongHomotopy
          (t, (⟨1, actualCircleStar_vertex⟩ : actualCircleStar)))) = actualCircleStarBouquetVertex m
        rw [actualCircleStarStrongHomotopy.eq_fst t (Set.mem_singleton _)]
        exact Quot.sound (ActualCircleStarBouquetRel.root i))
  continuous_toFun := continuous_quot_lift _ (actualCircleStarBouquetRawPaths m).continuous

/-- All-time actual overlap contraction, supplied by paths that respect every
literal root identification at every time; no product-quotient assumption. -/
def actualCircleStarBouquetStrongHomotopy (m : ℕ) :
    ContinuousMap.HomotopyRel (ContinuousMap.id (ActualCircleStarBouquet m))
      (ContinuousMap.const _ (actualCircleStarBouquetVertex m)) {actualCircleStarBouquetVertex m} where
  toContinuousMap := (actualCircleStarBouquetPaths m).uncurry.comp
    (Homeomorph.prodComm unitInterval (ActualCircleStarBouquet m) :
      C(unitInterval × ActualCircleStarBouquet m, ActualCircleStarBouquet m × unitInterval))
  map_zero_left q := by
    induction q using Quot.inductionOn with
    | h x =>
        cases x with
        | inl a =>
            have ha : a = () := Subsingleton.elim _ _
            subst a
            rfl
        | inr iz =>
            change Quot.mk (ActualCircleStarBouquetRel m) (.inr (iz.1, actualCircleStarStrongHomotopy (0, iz.2))) =
              Quot.mk (ActualCircleStarBouquetRel m) (.inr iz)
            rw [actualCircleStarStrongHomotopy.apply_zero]
            rfl
  map_one_left q := by
    induction q using Quot.inductionOn with
    | h x =>
        cases x with
        | inl a => rfl
        | inr iz =>
            change Quot.mk _ (.inr (iz.1, actualCircleStarStrongHomotopy (1, iz.2))) =
              actualCircleStarBouquetVertex m
            rw [actualCircleStarStrongHomotopy.apply_one]
            exact Quot.sound (ActualCircleStarBouquetRel.root iz.1)
  prop' t := by
    intro q hq
    have hq' : q = actualCircleStarBouquetVertex m := Set.mem_singleton_iff.mp hq
    subst q
    rfl

theorem actualCircleStarBouquet_contractible (m : ℕ) :
    ContractibleSpace (ActualCircleStarBouquet m) :=
  (contractible_iff_id_nullhomotopic _).mpr
    ⟨actualCircleStarBouquetVertex m, ⟨(actualCircleStarBouquetStrongHomotopy m).toHomotopy⟩⟩

theorem actualCircleBouquetOpenStar_contractible (m : ℕ) :
    ContractibleSpace (actualCircleBouquetOpenStar m) := by
  let _ := actualCircleStarBouquet_contractible m
  exact (actualCircleStarBouquetHomeomorph m).contractibleSpace_iff.mp inferInstance

/-- Van Kampen's actual overlap path-connectedness is now supplied from the
proved whole contraction and literal equality of the actual open sets. -/
theorem actualCircleBouquetOpenOverlap_contractible (m : ℕ) (j : Fin m) :
    ContractibleSpace (actualCircleBouquetOpenLeft m j ∩ actualCircleBouquetOpenRight m j :
      Set (ActualCircleBouquet m)) := by
  rw [actualCircleBouquet_openOverlap m j]
  exact actualCircleBouquetOpenStar_contractible m

/-! Arbitrary actual component profiles, with their genuine dependent topology.
These provide the two different van Kampen pieces without extending an open-star
contraction across the rest of a Circle. -/

abbrev ActualCircleBouquetProfileRaw (m : ℕ) (S : Fin m → Set Circle) := Unit ⊕ (Σ i : Fin m, S i)

inductive ActualCircleBouquetProfileRel (m : ℕ) (S : Fin m → Set Circle)
    (h1 : ∀ i, (1 : Circle) ∈ S i) :
    ActualCircleBouquetProfileRaw m S → ActualCircleBouquetProfileRaw m S → Prop
  | root (i : Fin m) : ActualCircleBouquetProfileRel m S h1
      (.inr ⟨i, ⟨1, h1 i⟩⟩) (.inl ())

abbrev ActualCircleBouquetProfile (m : ℕ) (S : Fin m → Set Circle)
    (h1 : ∀ i, (1 : Circle) ∈ S i) := Quot (ActualCircleBouquetProfileRel m S h1)

def actualCircleBouquetProfileVertex (m : ℕ) (S : Fin m → Set Circle)
    (h1 : ∀ i, (1 : Circle) ∈ S i) : ActualCircleBouquetProfile m S h1 := Quot.mk _ (.inl ())

def actualCircleBouquetProfileRawMap (m : ℕ) (S : Fin m → Set Circle) :
    ActualCircleBouquetProfileRaw m S → ActualCircleBouquetRaw m :=
  Sum.map id (fun iz : Σ i : Fin m, S i => (iz.1, iz.2.val))

theorem actualCircleBouquetProfileRawMap_injective (m : ℕ) (S : Fin m → Set Circle) :
    Function.Injective (actualCircleBouquetProfileRawMap m S) := by
  apply Sum.map_injective.mpr
  refine ⟨Function.injective_id, ?_⟩
  rintro ⟨i, z⟩ ⟨j, w⟩ hzw
  have hij : i = j := congrArg (fun x : Fin m × Circle => x.1) hzw
  subst j
  have hzw' : z = w := Subtype.ext (congrArg (fun x : Fin m × Circle => x.2) hzw)
  subst w
  rfl

theorem actualCircleBouquetProfileRawMap_range (m : ℕ) (S : Fin m → Set Circle) :
    Set.range (actualCircleBouquetProfileRawMap m S) = actualCircleBouquetRawProfile m S := by
  ext x
  cases x with
  | inl a =>
      constructor
      · intro _; trivial
      · intro _; exact ⟨.inl a, rfl⟩
  | inr iz =>
      constructor
      · rintro ⟨x, hx⟩
        cases x with
        | inl a => cases hx
        | inr jw =>
            have hjw : (jw.1, jw.2.val) = iz := Sum.inr_injective hx
            change iz.2 ∈ S iz.1
            rw [← hjw]
            exact jw.2.property
      · intro hx
        exact ⟨.inr ⟨iz.1, ⟨iz.2, hx⟩⟩, rfl⟩

def actualCircleBouquetProfileRawHomeomorph (m : ℕ) (S : Fin m → Set Circle)
    (hS : ∀ i, IsOpen (S i)) :
    ActualCircleBouquetProfileRaw m S ≃ₜ actualCircleBouquetRawProfile m S := by
  have hc : Continuous (actualCircleBouquetProfileRawMap m S) :=
    continuous_id.sumMap (continuous_sigma (fun _ => continuous_const.prodMk continuous_subtype_val))
  have ho : IsOpenMap (actualCircleBouquetProfileRawMap m S) := by
    apply IsOpenMap.id.sumMap
    apply isOpenMap_sigma.mpr
    intro i
    have hi : IsOpenMap (fun z : Circle => (i, z)) :=
      isOpenMap_prod_of_discrete_left.mp (show IsOpenMap (@id (Fin m × Circle)) from IsOpenMap.id) i
    exact hi.comp (hS i).isOpenEmbedding_subtypeVal.isOpenMap
  exact (IsOpenEmbedding.of_continuous_injective_isOpenMap hc
    (actualCircleBouquetProfileRawMap_injective m S) ho).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (actualCircleBouquetProfileRawMap_range m S))

@[simp] theorem actualCircleBouquetProfileRawHomeomorph_val (m : ℕ)
    (S : Fin m → Set Circle) (hS : ∀ i, IsOpen (S i)) (x : ActualCircleBouquetProfileRaw m S) :
    (actualCircleBouquetProfileRawHomeomorph m S hS x).val = actualCircleBouquetProfileRawMap m S x := rfl

theorem actualCircleBouquetProfileRel_compare (m : ℕ) (S : Fin m → Set Circle)
    (hS : ∀ i, IsOpen (S i)) (h1 : ∀ i, (1 : Circle) ∈ S i)
    (x y : ActualCircleBouquetProfileRaw m S) :
    ActualCircleBouquetProfileRel m S h1 x y ↔
      actualSaturatedRestrictedRelation (ActualCircleBouquetRel m) (actualCircleBouquetRawProfile m S)
        (actualCircleBouquetProfileRawHomeomorph m S hS x)
        (actualCircleBouquetProfileRawHomeomorph m S hS y) := by
  constructor
  · intro hxy
    cases hxy with
    | root i => exact ActualCircleBouquetRel.root i
  · intro hxy
    change ActualCircleBouquetRel m (actualCircleBouquetProfileRawMap m S x)
      (actualCircleBouquetProfileRawMap m S y) at hxy
    obtain ⟨i, hx, hy⟩ := (actualCircleBouquetRel_iff m _ _).mp hxy
    have hx' : x = .inr ⟨i, (⟨1, h1 i⟩ : S i)⟩ :=
      actualCircleBouquetProfileRawMap_injective m S hx
    have hy' : y = .inl () := actualCircleBouquetProfileRawMap_injective m S hy
    subst x
    subst y
    exact ActualCircleBouquetProfileRel.root i

/-- Every actual open piece is exactly its based component-family quotient,
with both continuous inverses and the same literal ambient Quot.mk map. -/
def actualCircleBouquetProfileHomeomorph (m : ℕ) (S : Fin m → Set Circle)
    (hS : ∀ i, IsOpen (S i)) (h1 : ∀ i, (1 : Circle) ∈ S i) :
    ActualCircleBouquetProfile m S h1 ≃ₜ actualCircleBouquetPiece m S :=
  (Homeomorph.Quot.congr (actualCircleBouquetProfileRawHomeomorph m S hS)
    (actualCircleBouquetProfileRel_compare m S hS h1)).trans
      (actualCircleBouquetPieceHomeomorph m S hS h1)

@[simp] theorem actualCircleBouquetProfileHomeomorph_mk_val (m : ℕ)
    (S : Fin m → Set Circle) (hS : ∀ i, IsOpen (S i)) (h1 : ∀ i, (1 : Circle) ∈ S i)
    (x : ActualCircleBouquetProfileRaw m S) :
    (actualCircleBouquetProfileHomeomorph m S hS h1 (Quot.mk _ x)).val =
      Quot.mk (ActualCircleBouquetRel m) (actualCircleBouquetProfileRawMap m S x) := rfl

theorem actualCircleBouquetProfile_pathConnected (m : ℕ) (S : Fin m → Set Circle)
    (h1 : ∀ i, (1 : Circle) ∈ S i) [∀ i, PathConnectedSpace (S i)] :
    PathConnectedSpace (ActualCircleBouquetProfile m S h1) := by
  have hj : ∀ q : ActualCircleBouquetProfile m S h1,
      Joined (actualCircleBouquetProfileVertex m S h1) q := by
    intro q
    induction q using Quot.inductionOn with
    | h x =>
        cases x with
        | inl a =>
            have ha : a = () := Subsingleton.elim _ _
            subst a
            exact Joined.refl _
        | inr iz =>
            let f : C(S iz.1, ActualCircleBouquetProfile m S h1) :=
              ⟨fun z => Quot.mk _ (.inr ⟨iz.1, z⟩), continuous_quot_mk.comp
                (continuous_inr.comp continuous_sigmaMk)⟩
            have hpath : Joined (f (⟨1, h1 iz.1⟩ : S iz.1)) (f iz.2) :=
              (PathConnectedSpace.joined _ _).map f.continuous
            have hroot : f (⟨1, h1 iz.1⟩ : S iz.1) = actualCircleBouquetProfileVertex m S h1 :=
              Quot.sound (ActualCircleBouquetProfileRel.root iz.1)
            change Joined (actualCircleBouquetProfileVertex m S h1) (f iz.2)
            rw [← hroot]
            exact hpath
  exact ⟨⟨actualCircleBouquetProfileVertex m S h1⟩, fun x y => (hj x).symm.trans (hj y)⟩

theorem actualCircleBouquetPiece_pathConnected (m : ℕ) (S : Fin m → Set Circle)
    (hS : ∀ i, IsOpen (S i)) (h1 : ∀ i, (1 : Circle) ∈ S i)
    [∀ i, PathConnectedSpace (S i)] : PathConnectedSpace (actualCircleBouquetPiece m S) := by
  let _ := actualCircleBouquetProfile_pathConnected m S h1
  exact (actualCircleBouquetProfileHomeomorph m S hS h1).surjective.pathConnectedSpace
    (actualCircleBouquetProfileHomeomorph m S hS h1).continuous

theorem actualCircleBouquetOpenLeft_pathConnected (m : ℕ) (j : Fin m) :
    PathConnectedSpace (actualCircleBouquetOpenLeft m j) := by
  let _ (i : Fin m) : PathConnectedSpace (actualCircleBouquetLeftProfile m j i) := by
    by_cases hi : i = j
    · rw [actualCircleBouquetLeftProfile, ite_eq_left hi]
      let _ := actualCircleStar_contractible
      infer_instance
    · rw [actualCircleBouquetLeftProfile, ite_eq_right hi]
      exact (Homeomorph.Set.univ Circle).symm.surjective.pathConnectedSpace
        (Homeomorph.Set.univ Circle).symm.continuous
  exact actualCircleBouquetPiece_pathConnected m _
    (fun i => by by_cases hi : i = j <;>
      simp [actualCircleBouquetLeftProfile, hi, actualCircleStar_isOpen])
    (actualCircleBouquetLeftProfile_vertex m j)

theorem actualCircleBouquetOpenRight_pathConnected (m : ℕ) (j : Fin m) :
    PathConnectedSpace (actualCircleBouquetOpenRight m j) := by
  let _ (i : Fin m) : PathConnectedSpace (actualCircleBouquetRightProfile m j i) := by
    by_cases hi : i = j
    · rw [actualCircleBouquetRightProfile, ite_eq_left hi]
      exact (Homeomorph.Set.univ Circle).symm.surjective.pathConnectedSpace
        (Homeomorph.Set.univ Circle).symm.continuous
    · rw [actualCircleBouquetRightProfile, ite_eq_right hi]
      let _ := actualCircleStar_contractible
      infer_instance
  exact actualCircleBouquetPiece_pathConnected m _
    (fun i => by by_cases hi : i = j <;>
      simp [actualCircleBouquetRightProfile, hi, actualCircleStar_isOpen])
    (actualCircleBouquetRightProfile_vertex m j)

/-- Actual based van Kampen on the literal finite Circle bouquet. Every open,
cover and path-connectedness hypothesis is supplied by the actual geometry. -/
theorem actualCircleBouquet_basedOpenCoverUniversal (m : ℕ) (j : Fin m)
    (G : Type) [Group G]
    (fL : FundamentalGroup (actualCircleBouquetOpenLeft m j)
      (⟨actualCircleBouquetVertex m, actualCircleBouquetPiece_vertex m _⟩ : actualCircleBouquetOpenLeft m j) →* G)
    (fR : FundamentalGroup (actualCircleBouquetOpenRight m j)
      (⟨actualCircleBouquetVertex m, actualCircleBouquetPiece_vertex m _⟩ : actualCircleBouquetOpenRight m j) →* G)
    (hf : fL.comp (FundamentalGroup.map
        (KnotHolonomy.Topology.BasedVanKampen.leftMap (actualCircleBouquetOpenLeft m j)
          (actualCircleBouquetOpenRight m j))
        (⟨actualCircleBouquetVertex m, actualCircleBouquetPiece_vertex m _,
          actualCircleBouquetPiece_vertex m _⟩ :
          (actualCircleBouquetOpenLeft m j ∩ actualCircleBouquetOpenRight m j : Set (ActualCircleBouquet m)))) =
      fR.comp (FundamentalGroup.map
        (KnotHolonomy.Topology.BasedVanKampen.rightMap (actualCircleBouquetOpenLeft m j)
          (actualCircleBouquetOpenRight m j))
        (⟨actualCircleBouquetVertex m, actualCircleBouquetPiece_vertex m _,
          actualCircleBouquetPiece_vertex m _⟩ :
          (actualCircleBouquetOpenLeft m j ∩ actualCircleBouquetOpenRight m j : Set (ActualCircleBouquet m))))) :
    ∃! h : FundamentalGroup (ActualCircleBouquet m) (actualCircleBouquetVertex m) →* G,
      h.comp (FundamentalGroup.map
        (KnotHolonomy.Topology.BasedVanKampen.ambientMap (actualCircleBouquetOpenLeft m j))
        (⟨actualCircleBouquetVertex m, actualCircleBouquetPiece_vertex m _⟩ : actualCircleBouquetOpenLeft m j)) = fL ∧
      h.comp (FundamentalGroup.map
        (KnotHolonomy.Topology.BasedVanKampen.ambientMap (actualCircleBouquetOpenRight m j))
        (⟨actualCircleBouquetVertex m, actualCircleBouquetPiece_vertex m _⟩ : actualCircleBouquetOpenRight m j)) = fR := by
  let _ := actualCircleBouquetOpenLeft_pathConnected m j
  let _ := actualCircleBouquetOpenRight_pathConnected m j
  let _ := actualCircleBouquetOpenOverlap_contractible m j
  exact KnotHolonomy.Topology.BasedVanKampen.basedOpenCoverUniversal
    (actualCircleBouquetOpenLeft m j) (actualCircleBouquetOpenRight m j) (actualCircleBouquetVertex m)
    ⟨actualCircleBouquetPiece_vertex m _, actualCircleBouquetPiece_vertex m _⟩
    (actualCircleBouquetOpenLeft_isOpen m j) (actualCircleBouquetOpenRight_isOpen m j)
    (actualCircleBouquet_openCover m j) G fL fR hf

/-! Based maps and full-time homotopies on the actual dependent-profile
quotients. These are transport lemmas with explicit maps; no basis or rank is
assumed. Actual component contractions supply the later instances. -/

def actualCircleBouquetProfileComponent (m : ℕ) (S : Fin m → Set Circle)
    (h1 : ∀ i, (1 : Circle) ∈ S i) (i : Fin m) : C(S i, ActualCircleBouquetProfile m S h1) :=
  ⟨fun z => Quot.mk _ (.inr ⟨i, z⟩),
    continuous_quot_mk.comp (continuous_inr.comp continuous_sigmaMk)⟩

@[simp] theorem actualCircleBouquetProfileComponent_vertex (m : ℕ) (S : Fin m → Set Circle)
    (h1 : ∀ i, (1 : Circle) ∈ S i) (i : Fin m) :
    actualCircleBouquetProfileComponent m S h1 i (⟨1, h1 i⟩ : S i) =
      actualCircleBouquetProfileVertex m S h1 :=
  Quot.sound (ActualCircleBouquetProfileRel.root i)

def actualCircleBouquetProfileBasedMap (m : ℕ) (S : Fin m → Set Circle)
    (h1 : ∀ i, (1 : Circle) ∈ S i) {Y : Type u} [TopologicalSpace Y] (y0 : Y)
    (F : ∀ i, C(S i, Y)) (hF : ∀ i, F i (⟨1, h1 i⟩ : S i) = y0) :
    C(ActualCircleBouquetProfile m S h1, Y) where
  toFun := Quot.lift (Sum.elim (fun _ : Unit => y0) (fun iz : Σ i : Fin m, S i => F iz.1 iz.2))
    (by intro x y hxy; cases hxy with | root i => exact hF i)
  continuous_toFun := continuous_quot_lift _
    (continuous_const.sumElim (continuous_sigma (fun i => (F i).continuous)))

@[simp] theorem actualCircleBouquetProfileBasedMap_vertex (m : ℕ) (S : Fin m → Set Circle)
    (h1 : ∀ i, (1 : Circle) ∈ S i) {Y : Type u} [TopologicalSpace Y] (y0 : Y)
    (F : ∀ i, C(S i, Y)) (hF : ∀ i, F i (⟨1, h1 i⟩ : S i) = y0) :
    actualCircleBouquetProfileBasedMap m S h1 y0 F hF (actualCircleBouquetProfileVertex m S h1) = y0 := rfl

@[simp] theorem actualCircleBouquetProfileBasedMap_component (m : ℕ) (S : Fin m → Set Circle)
    (h1 : ∀ i, (1 : Circle) ∈ S i) {Y : Type u} [TopologicalSpace Y] (y0 : Y)
    (F : ∀ i, C(S i, Y)) (hF : ∀ i, F i (⟨1, h1 i⟩ : S i) = y0)
    (i : Fin m) (z : S i) :
    actualCircleBouquetProfileBasedMap m S h1 y0 F hF
      (actualCircleBouquetProfileComponent m S h1 i z) = F i z := rfl

theorem actualCircleBouquetProfileBasedMap_components_id (m : ℕ) (S : Fin m → Set Circle)
    (h1 : ∀ i, (1 : Circle) ∈ S i) :
    actualCircleBouquetProfileBasedMap m S h1 (actualCircleBouquetProfileVertex m S h1)
      (actualCircleBouquetProfileComponent m S h1)
      (actualCircleBouquetProfileComponent_vertex m S h1) =
      ContinuousMap.id (ActualCircleBouquetProfile m S h1) := by
  apply ContinuousMap.ext
  intro q
  induction q using Quot.inductionOn with
  | h x =>
      cases x with
      | inl a =>
          have ha : a = () := Subsingleton.elim _ _
          subst a
          rfl
      | inr iz => rfl

section ActualProfileHomotopy
variable (m : ℕ) (S : Fin m → Set Circle) (h1 : ∀ i, (1 : Circle) ∈ S i)
  {Y : Type u} [TopologicalSpace Y] (y0 : Y)
  (F G : ∀ i, C(S i, Y))
  (hF : ∀ i, F i (⟨1, h1 i⟩ : S i) = y0)
  (hG : ∀ i, G i (⟨1, h1 i⟩ : S i) = y0)
  (H : ∀ i, ContinuousMap.HomotopyRel (F i) (G i) {(⟨1, h1 i⟩ : S i)})

def actualCircleBouquetProfileComponentHomotopyPaths (i : Fin m) : C(S i, C(unitInterval, Y)) :=
  ((H i).toHomotopy.toContinuousMap.comp (Homeomorph.prodComm (S i) unitInterval :
    C(S i × unitInterval, unitInterval × S i))).curry

def actualCircleBouquetProfileRawHomotopyPaths :
    C(ActualCircleBouquetProfileRaw m S, C(unitInterval, Y)) where
  toFun := Sum.elim (fun _ : Unit => ContinuousMap.const unitInterval y0)
    (fun iz : Σ i : Fin m, S i => actualCircleBouquetProfileComponentHomotopyPaths m S h1 F G H iz.1 iz.2)
  continuous_toFun := continuous_const.sumElim (continuous_sigma (fun i =>
    (actualCircleBouquetProfileComponentHomotopyPaths m S h1 F G H i).continuous))

def actualCircleBouquetProfileHomotopyPaths :
    C(ActualCircleBouquetProfile m S h1, C(unitInterval, Y)) where
  toFun := Quot.lift (actualCircleBouquetProfileRawHomotopyPaths m S h1 y0 F G H) (by
    intro x y hxy
    cases hxy with
    | root i =>
        apply ContinuousMap.ext
        intro t
        change H i (t, (⟨1, h1 i⟩ : S i)) = y0
        rw [(H i).eq_fst t (Set.mem_singleton _)]
        exact hF i)
  continuous_toFun := continuous_quot_lift _
    (actualCircleBouquetProfileRawHomotopyPaths m S h1 y0 F G H).continuous

/-- Whole quotient time-product descent from actual root-fixed component
homotopies, with the literal common vertex fixed throughout. -/
def actualCircleBouquetProfileBasedHomotopy :
    ContinuousMap.HomotopyRel (actualCircleBouquetProfileBasedMap m S h1 y0 F hF)
      (actualCircleBouquetProfileBasedMap m S h1 y0 G hG) {actualCircleBouquetProfileVertex m S h1} where
  toContinuousMap := (actualCircleBouquetProfileHomotopyPaths m S h1 y0 F G hF H).uncurry.comp
    (Homeomorph.prodComm unitInterval (ActualCircleBouquetProfile m S h1) :
      C(unitInterval × ActualCircleBouquetProfile m S h1, ActualCircleBouquetProfile m S h1 × unitInterval))
  map_zero_left q := by
    induction q using Quot.inductionOn with
    | h x =>
        cases x with
        | inl a => rfl
        | inr iz =>
            change H iz.1 (0, iz.2) = F iz.1 iz.2
            exact (H iz.1).apply_zero iz.2
  map_one_left q := by
    induction q using Quot.inductionOn with
    | h x =>
        cases x with
        | inl a => rfl
        | inr iz =>
            change H iz.1 (1, iz.2) = G iz.1 iz.2
            exact (H iz.1).apply_one iz.2
  prop' t := by
    intro q hq
    have hq' : q = actualCircleBouquetProfileVertex m S h1 := Set.mem_singleton_iff.mp hq
    subst q
    rfl
end ActualProfileHomotopy

/-- The actual overlap is contractible, so every pair of based group maps
agrees there. No additional compatibility field is required. -/
theorem actualCircleBouquet_basedOpenCoverUniversal_unconditional (m : ℕ) (j : Fin m)
    (G : Type) [Group G]
    (fL : FundamentalGroup (actualCircleBouquetOpenLeft m j)
      (⟨actualCircleBouquetVertex m, actualCircleBouquetPiece_vertex m _⟩ : actualCircleBouquetOpenLeft m j) →* G)
    (fR : FundamentalGroup (actualCircleBouquetOpenRight m j)
      (⟨actualCircleBouquetVertex m, actualCircleBouquetPiece_vertex m _⟩ : actualCircleBouquetOpenRight m j) →* G) :
    ∃! h : FundamentalGroup (ActualCircleBouquet m) (actualCircleBouquetVertex m) →* G,
      h.comp (FundamentalGroup.map
        (KnotHolonomy.Topology.BasedVanKampen.ambientMap (actualCircleBouquetOpenLeft m j))
        (⟨actualCircleBouquetVertex m, actualCircleBouquetPiece_vertex m _⟩ : actualCircleBouquetOpenLeft m j)) = fL ∧
      h.comp (FundamentalGroup.map
        (KnotHolonomy.Topology.BasedVanKampen.ambientMap (actualCircleBouquetOpenRight m j))
        (⟨actualCircleBouquetVertex m, actualCircleBouquetPiece_vertex m _⟩ : actualCircleBouquetOpenRight m j)) = fR := by
  let _ := actualCircleBouquetOpenOverlap_contractible m j
  apply actualCircleBouquet_basedOpenCoverUniversal m j G fL fR
  exact Subsingleton.elim _ _

/-! Actual two-side component contractions. Full Circle components remain
literal identity maps; each actual short-star component uses its proved
root-fixed homotopy. These are generated maps, not supplied geometry fields. -/

def actualCircleBouquetLeftComponentRetraction (m : ℕ) (j i : Fin m) :
    C(actualCircleBouquetLeftProfile m j i, actualCircleBouquetLeftProfile m j i) :=
  if i = j then ContinuousMap.const _ ⟨1, actualCircleBouquetLeftProfile_vertex m j i⟩
  else ContinuousMap.id _

def actualCircleBouquetRightComponentRetraction (m : ℕ) (j i : Fin m) :
    C(actualCircleBouquetRightProfile m j i, actualCircleBouquetRightProfile m j i) :=
  if i = j then ContinuousMap.id _
  else ContinuousMap.const _ ⟨1, actualCircleBouquetRightProfile_vertex m j i⟩

@[simp] theorem actualCircleBouquetLeftComponentRetraction_vertex (m : ℕ) (j i : Fin m) :
    actualCircleBouquetLeftComponentRetraction m j i
      (⟨1, actualCircleBouquetLeftProfile_vertex m j i⟩ : actualCircleBouquetLeftProfile m j i) =
        ⟨1, actualCircleBouquetLeftProfile_vertex m j i⟩ := by
  by_cases hi : i = j <;> simp [actualCircleBouquetLeftComponentRetraction, hi]

@[simp] theorem actualCircleBouquetRightComponentRetraction_vertex (m : ℕ) (j i : Fin m) :
    actualCircleBouquetRightComponentRetraction m j i
      (⟨1, actualCircleBouquetRightProfile_vertex m j i⟩ : actualCircleBouquetRightProfile m j i) =
        ⟨1, actualCircleBouquetRightProfile_vertex m j i⟩ := by
  by_cases hi : i = j <;> simp [actualCircleBouquetRightComponentRetraction, hi]

/-- Dependent subtype transport is justified by actual equality of the physical
sets; the root proof is transported with the subtype, rather than rewritten
inside a partially elaborated homotopy type. -/
def actualCircleSubsetStarStrongHomotopy (s : Set Circle) (hs : s = actualCircleStar)
    (h1 : (1 : Circle) ∈ s) : ContinuousMap.HomotopyRel (ContinuousMap.id s)
      (ContinuousMap.const s (⟨1, h1⟩ : s)) {(⟨1, h1⟩ : s)} := by
  subst s
  exact actualCircleStarStrongHomotopy
def actualCircleBouquetLeftComponentStrongHomotopy (m : ℕ) (j i : Fin m) :
    ContinuousMap.HomotopyRel (ContinuousMap.id (actualCircleBouquetLeftProfile m j i))
      (actualCircleBouquetLeftComponentRetraction m j i)
      {(⟨1, actualCircleBouquetLeftProfile_vertex m j i⟩ : actualCircleBouquetLeftProfile m j i)} := by
  by_cases hi : i = j
  · rw [actualCircleBouquetLeftComponentRetraction, ite_eq_left hi]
    exact actualCircleSubsetStarStrongHomotopy _
      (by simp [actualCircleBouquetLeftProfile, hi]) _
  · simp only [actualCircleBouquetLeftComponentRetraction, ite_eq_right hi]
    exact ContinuousMap.HomotopyRel.refl _ _

def actualCircleBouquetRightComponentStrongHomotopy (m : ℕ) (j i : Fin m) :
    ContinuousMap.HomotopyRel (ContinuousMap.id (actualCircleBouquetRightProfile m j i))
      (actualCircleBouquetRightComponentRetraction m j i)
      {(⟨1, actualCircleBouquetRightProfile_vertex m j i⟩ : actualCircleBouquetRightProfile m j i)} := by
  by_cases hi : i = j
  · simp only [actualCircleBouquetRightComponentRetraction, ite_eq_left hi]
    exact ContinuousMap.HomotopyRel.refl _ _
  · rw [actualCircleBouquetRightComponentRetraction, ite_eq_right hi]
    exact actualCircleSubsetStarStrongHomotopy _
      (by simp [actualCircleBouquetRightProfile, hi]) _

def actualCircleBouquetLeftProfileRetraction (m : ℕ) (j : Fin m) :
    C(ActualCircleBouquetProfile m (actualCircleBouquetLeftProfile m j)
      (actualCircleBouquetLeftProfile_vertex m j),
      ActualCircleBouquetProfile m (actualCircleBouquetLeftProfile m j)
        (actualCircleBouquetLeftProfile_vertex m j)) :=
  actualCircleBouquetProfileBasedMap m _ _ (actualCircleBouquetProfileVertex m _ _)
    (fun i => (actualCircleBouquetProfileComponent m _ _ i).comp
      (actualCircleBouquetLeftComponentRetraction m j i))
    (by intro i; rw [ContinuousMap.comp_apply, actualCircleBouquetLeftComponentRetraction_vertex,
      actualCircleBouquetProfileComponent_vertex])

def actualCircleBouquetRightProfileRetraction (m : ℕ) (j : Fin m) :
    C(ActualCircleBouquetProfile m (actualCircleBouquetRightProfile m j)
      (actualCircleBouquetRightProfile_vertex m j),
      ActualCircleBouquetProfile m (actualCircleBouquetRightProfile m j)
        (actualCircleBouquetRightProfile_vertex m j)) :=
  actualCircleBouquetProfileBasedMap m _ _ (actualCircleBouquetProfileVertex m _ _)
    (fun i => (actualCircleBouquetProfileComponent m _ _ i).comp
      (actualCircleBouquetRightComponentRetraction m j i))
    (by intro i; rw [ContinuousMap.comp_apply, actualCircleBouquetRightComponentRetraction_vertex,
      actualCircleBouquetProfileComponent_vertex])

/-- Actual left piece retracts through whole quotient time to its retained
full Circle components; the common vertex remains fixed. -/
def actualCircleBouquetLeftProfileStrongHomotopy (m : ℕ) (j : Fin m) :
    ContinuousMap.HomotopyRel
      (ContinuousMap.id (ActualCircleBouquetProfile m (actualCircleBouquetLeftProfile m j)
        (actualCircleBouquetLeftProfile_vertex m j)))
      (actualCircleBouquetLeftProfileRetraction m j) {actualCircleBouquetProfileVertex m _ _} := by
  let S := actualCircleBouquetLeftProfile m j
  let h1 := actualCircleBouquetLeftProfile_vertex m j
  have H (i : Fin m) : ContinuousMap.HomotopyRel (actualCircleBouquetProfileComponent m S h1 i)
      ((actualCircleBouquetProfileComponent m S h1 i).comp
        (actualCircleBouquetLeftComponentRetraction m j i)) {(⟨1, h1 i⟩ : S i)} := by
    simpa only [ContinuousMap.comp_id] using (actualCircleBouquetLeftComponentStrongHomotopy m j i).compContinuousMap
      (actualCircleBouquetProfileComponent m S h1 i)
  exact (actualCircleBouquetProfileBasedHomotopy m S h1 (actualCircleBouquetProfileVertex m S h1)
    (actualCircleBouquetProfileComponent m S h1)
    (fun i => (actualCircleBouquetProfileComponent m S h1 i).comp
      (actualCircleBouquetLeftComponentRetraction m j i))
    (actualCircleBouquetProfileComponent_vertex m S h1)
    (by intro i; rw [ContinuousMap.comp_apply, actualCircleBouquetLeftComponentRetraction_vertex,
      actualCircleBouquetProfileComponent_vertex]) H).cast
      (actualCircleBouquetProfileBasedMap_components_id m S h1) rfl

/-- Actual right piece retracts through whole quotient time to the one retained
full Circle component; the common vertex remains fixed. -/
def actualCircleBouquetRightProfileStrongHomotopy (m : ℕ) (j : Fin m) :
    ContinuousMap.HomotopyRel
      (ContinuousMap.id (ActualCircleBouquetProfile m (actualCircleBouquetRightProfile m j)
        (actualCircleBouquetRightProfile_vertex m j)))
      (actualCircleBouquetRightProfileRetraction m j) {actualCircleBouquetProfileVertex m _ _} := by
  let S := actualCircleBouquetRightProfile m j
  let h1 := actualCircleBouquetRightProfile_vertex m j
  have H (i : Fin m) : ContinuousMap.HomotopyRel (actualCircleBouquetProfileComponent m S h1 i)
      ((actualCircleBouquetProfileComponent m S h1 i).comp
        (actualCircleBouquetRightComponentRetraction m j i)) {(⟨1, h1 i⟩ : S i)} := by
    simpa only [ContinuousMap.comp_id] using (actualCircleBouquetRightComponentStrongHomotopy m j i).compContinuousMap
      (actualCircleBouquetProfileComponent m S h1 i)
  exact (actualCircleBouquetProfileBasedHomotopy m S h1 (actualCircleBouquetProfileVertex m S h1)
    (actualCircleBouquetProfileComponent m S h1)
    (fun i => (actualCircleBouquetProfileComponent m S h1 i).comp
      (actualCircleBouquetRightComponentRetraction m j i))
    (actualCircleBouquetProfileComponent_vertex m S h1)
    (by intro i; rw [ContinuousMap.comp_apply, actualCircleBouquetRightComponentRetraction_vertex,
      actualCircleBouquetProfileComponent_vertex]) H).cast
      (actualCircleBouquetProfileBasedMap_components_id m S h1) rfl

/-! The actual right van Kampen piece has one full Circle and only open
stars otherwise. Its Circle equivalence is generated from the actual profile
projection/inclusion and the preceding whole root-fixed contraction. -/

abbrev ActualCircleBouquetRightProfileSpace (m : ℕ) (j : Fin m) :=
  ActualCircleBouquetProfile m (actualCircleBouquetRightProfile m j)
    (actualCircleBouquetRightProfile_vertex m j)

def actualCircleBouquetRightCircleProjectionComponent (m : ℕ) (j i : Fin m) :
    C(actualCircleBouquetRightProfile m j i, Circle) :=
  if i = j then ⟨Subtype.val, continuous_subtype_val⟩ else ContinuousMap.const _ 1

@[simp] theorem actualCircleBouquetRightCircleProjectionComponent_vertex (m : ℕ) (j i : Fin m) :
    actualCircleBouquetRightCircleProjectionComponent m j i
      (⟨1, actualCircleBouquetRightProfile_vertex m j i⟩ : actualCircleBouquetRightProfile m j i) = 1 := by
  by_cases hi : i = j <;> simp [actualCircleBouquetRightCircleProjectionComponent, hi]

def actualCircleBouquetRightCircleProjection (m : ℕ) (j : Fin m) :
    C(ActualCircleBouquetRightProfileSpace m j, Circle) :=
  actualCircleBouquetProfileBasedMap m _ _ 1
    (actualCircleBouquetRightCircleProjectionComponent m j)
    (actualCircleBouquetRightCircleProjectionComponent_vertex m j)

def actualCircleBouquetRightCircleInclusion (m : ℕ) (j : Fin m) :
    C(Circle, ActualCircleBouquetRightProfileSpace m j) :=
  (actualCircleBouquetProfileComponent m _ _ j).comp
    (⟨fun z => ⟨z, by simp [actualCircleBouquetRightProfile]⟩,
      continuous_id.subtype_mk _⟩ : C(Circle, actualCircleBouquetRightProfile m j j))

@[simp] theorem actualCircleBouquetRightCircleProjection_vertex (m : ℕ) (j : Fin m) :
    actualCircleBouquetRightCircleProjection m j
      (actualCircleBouquetProfileVertex m (actualCircleBouquetRightProfile m j)
        (actualCircleBouquetRightProfile_vertex m j)) = 1 := rfl

@[simp] theorem actualCircleBouquetRightCircleInclusion_one (m : ℕ) (j : Fin m) :
    actualCircleBouquetRightCircleInclusion m j 1 =
      actualCircleBouquetProfileVertex m (actualCircleBouquetRightProfile m j)
        (actualCircleBouquetRightProfile_vertex m j) := by
  change actualCircleBouquetProfileComponent m _ _ j ⟨1, _⟩ = _
  exact actualCircleBouquetProfileComponent_vertex m _ _ j

theorem actualCircleBouquetRightCircleProjection_comp_inclusion (m : ℕ) (j : Fin m) :
    (actualCircleBouquetRightCircleProjection m j).comp (actualCircleBouquetRightCircleInclusion m j) =
      ContinuousMap.id Circle := by
  apply ContinuousMap.ext
  intro z
  change actualCircleBouquetRightCircleProjectionComponent m j j ⟨z, _⟩ = z
  simp [actualCircleBouquetRightCircleProjectionComponent]

theorem actualCircleBouquetRightCircleInclusion_comp_projection (m : ℕ) (j : Fin m) :
    (actualCircleBouquetRightCircleInclusion m j).comp (actualCircleBouquetRightCircleProjection m j) =
      actualCircleBouquetRightProfileRetraction m j := by
  apply ContinuousMap.ext
  intro q
  induction q using Quot.inductionOn with
  | h x =>
      cases x with
      | inl a => exact actualCircleBouquetRightCircleInclusion_one m j
      | inr iz =>
          change actualCircleBouquetRightCircleInclusion m j
            (actualCircleBouquetRightCircleProjectionComponent m j iz.1 iz.2) =
              actualCircleBouquetProfileComponent m _ _ iz.1
                (actualCircleBouquetRightComponentRetraction m j iz.1 iz.2)
          by_cases hi : iz.1 = j
          · cases iz with
            | mk i z =>
                dsimp at hi
                subst i
                simp only [actualCircleBouquetRightCircleProjectionComponent,
                  actualCircleBouquetRightComponentRetraction]
                rfl
          · rw [actualCircleBouquetRightCircleProjectionComponent, ite_eq_right hi,
              actualCircleBouquetRightComponentRetraction, ite_eq_right hi]
            change actualCircleBouquetRightCircleInclusion m j 1 =
              actualCircleBouquetProfileComponent m _ _ iz.1 ⟨1, _⟩
            rw [actualCircleBouquetRightCircleInclusion_one, actualCircleBouquetProfileComponent_vertex]

/-- Whole actual right profile quotient is homotopy equivalent to its genuine
retained Circle, with explicit maps and both endpoint inverse homotopies. -/
def actualCircleBouquetRightProfileCircleHomotopyEquiv (m : ℕ) (j : Fin m) :
    ContinuousMap.HomotopyEquiv (ActualCircleBouquetRightProfileSpace m j) Circle where
  toFun := actualCircleBouquetRightCircleProjection m j
  invFun := actualCircleBouquetRightCircleInclusion m j
  left_inv := ⟨(actualCircleBouquetRightProfileStrongHomotopy m j).toHomotopy.symm.cast
    (actualCircleBouquetRightCircleInclusion_comp_projection m j).symm rfl⟩
  right_inv := ⟨(ContinuousMap.Homotopy.refl (ContinuousMap.id Circle)).cast
    (actualCircleBouquetRightCircleProjection_comp_inclusion m j).symm rfl⟩

/-- Actual ambient right open piece, not merely the raw component family. -/
def actualCircleBouquetOpenRightCircleHomotopyEquiv (m : ℕ) (j : Fin m) :
    ContinuousMap.HomotopyEquiv (actualCircleBouquetOpenRight m j) Circle :=
  (actualCircleBouquetProfileHomeomorph m (actualCircleBouquetRightProfile m j)
    (fun i => by by_cases hi : i = j <;>
      simp [actualCircleBouquetRightProfile, hi, actualCircleStar_isOpen])
    (actualCircleBouquetRightProfile_vertex m j)).symm.toHomotopyEquiv.trans
      (actualCircleBouquetRightProfileCircleHomotopyEquiv m j)

/-- Genuine singular H1 coordinates of the actual right van Kampen piece. -/
def actualCircleBouquetOpenRightH1Coordinates (m : ℕ) (j : Fin m) :
    H1Q (actualCircleBouquetOpenRight m j) ≃ₗ[ℚ] ℚ :=
  (homotopyEquivH1LinearEquiv (actualCircleBouquetOpenRightCircleHomotopyEquiv m j)).trans circleH1Coordinates

/-! For the induction cover with the last component singled out, the left
piece retains precisely the first m full Circles and contracts its last open
star. All maps below act on the same actual physical quotient. -/

abbrev ActualCircleBouquetLeftLastProfileSpace (m : ℕ) :=
  ActualCircleBouquetProfile (m + 1) (actualCircleBouquetLeftProfile (m + 1) (Fin.last m))
    (actualCircleBouquetLeftProfile_vertex (m + 1) (Fin.last m))

theorem actualCircleBouquet_oldIndex_ne_last (m : ℕ) (i : Fin m) :
    i.castSucc ≠ Fin.last m := by
  intro hi
  have hval := congrArg Fin.val hi
  dsimp at hval
  omega

def actualCircleBouquetLeftOldComponent (m : ℕ) (i : Fin m) :
    C(Circle, ActualCircleBouquetLeftLastProfileSpace m) :=
  (actualCircleBouquetProfileComponent (m + 1) _ _ i.castSucc).comp
    (⟨fun z => ⟨z, by simp [actualCircleBouquetLeftProfile]⟩,
      continuous_id.subtype_mk _⟩ :
        C(Circle, actualCircleBouquetLeftProfile (m + 1) (Fin.last m) i.castSucc))

@[simp] theorem actualCircleBouquetLeftOldComponent_one (m : ℕ) (i : Fin m) :
    actualCircleBouquetLeftOldComponent m i 1 =
      actualCircleBouquetProfileVertex (m + 1) (actualCircleBouquetLeftProfile (m + 1) (Fin.last m))
        (actualCircleBouquetLeftProfile_vertex (m + 1) (Fin.last m)) := by
  change actualCircleBouquetProfileComponent (m + 1) _ _ i.castSucc ⟨1, _⟩ = _
  exact actualCircleBouquetProfileComponent_vertex _ _ _ _

def actualCircleBouquetLeftOldInclusion (m : ℕ) :
    C(ActualCircleBouquet m, ActualCircleBouquetLeftLastProfileSpace m) where
  toFun := Quot.lift
    (Sum.elim (fun _ : Unit => actualCircleBouquetProfileVertex (m + 1) _ _)
      (fun iz : Fin m × Circle => actualCircleBouquetLeftOldComponent m iz.1 iz.2))
    (by intro x y hxy; cases hxy with | root i => exact actualCircleBouquetLeftOldComponent_one m i)
  continuous_toFun := continuous_quot_lift _ (continuous_const.sumElim
    (continuous_prod_of_discrete_left.mpr (fun i => (actualCircleBouquetLeftOldComponent m i).continuous)))

@[simp] theorem actualCircleBouquetLeftOldInclusion_vertex (m : ℕ) :
    actualCircleBouquetLeftOldInclusion m (actualCircleBouquetVertex m) =
      actualCircleBouquetProfileVertex (m + 1) (actualCircleBouquetLeftProfile (m + 1) (Fin.last m))
        (actualCircleBouquetLeftProfile_vertex (m + 1) (Fin.last m)) := rfl

@[simp] theorem actualCircleBouquetLeftOldInclusion_component (m : ℕ) (i : Fin m) (z : Circle) :
    actualCircleBouquetLeftOldInclusion m (actualCircleBouquetComponent m i z) =
      actualCircleBouquetLeftOldComponent m i z := rfl

def actualCircleBouquetLeftOldProjectionComponent (m : ℕ) (i : Fin (m + 1)) :
    C(actualCircleBouquetLeftProfile (m + 1) (Fin.last m) i, ActualCircleBouquet m) :=
  if h : i.val < m then
    ⟨fun z => actualCircleBouquetComponent m ⟨i.val, h⟩ z.val,
      (actualCircleBouquetComponent m ⟨i.val, h⟩).continuous.comp continuous_subtype_val⟩
  else ContinuousMap.const _ (actualCircleBouquetVertex m)

@[simp] theorem actualCircleBouquetLeftOldProjectionComponent_vertex (m : ℕ) (i : Fin (m + 1)) :
    actualCircleBouquetLeftOldProjectionComponent m i
      (⟨1, actualCircleBouquetLeftProfile_vertex (m + 1) (Fin.last m) i⟩ :
        actualCircleBouquetLeftProfile (m + 1) (Fin.last m) i) = actualCircleBouquetVertex m := by
  by_cases hi : i.val < m <;>
    simp [actualCircleBouquetLeftOldProjectionComponent, hi, actualCircleBouquetComponent_vertex]

def actualCircleBouquetLeftOldProjection (m : ℕ) :
    C(ActualCircleBouquetLeftLastProfileSpace m, ActualCircleBouquet m) :=
  actualCircleBouquetProfileBasedMap (m + 1) _ _ (actualCircleBouquetVertex m)
    (actualCircleBouquetLeftOldProjectionComponent m)
    (actualCircleBouquetLeftOldProjectionComponent_vertex m)

@[simp] theorem actualCircleBouquetLeftOldProjection_vertex (m : ℕ) :
    actualCircleBouquetLeftOldProjection m
      (actualCircleBouquetProfileVertex (m + 1) (actualCircleBouquetLeftProfile (m + 1) (Fin.last m))
        (actualCircleBouquetLeftProfile_vertex (m + 1) (Fin.last m))) = actualCircleBouquetVertex m := rfl

@[simp] theorem actualCircleBouquetLeftOldProjection_oldComponent (m : ℕ) (i : Fin m) (z : Circle) :
    actualCircleBouquetLeftOldProjection m (actualCircleBouquetLeftOldComponent m i z) =
      actualCircleBouquetComponent m i z := by
  change actualCircleBouquetLeftOldProjectionComponent m i.castSucc ⟨z, _⟩ = _
  have hi : i.castSucc.val < m := i.isLt
  rw [actualCircleBouquetLeftOldProjectionComponent, dite_eq_left hi]
  rfl

theorem actualCircleBouquetLeftOldProjection_comp_inclusion (m : ℕ) :
    (actualCircleBouquetLeftOldProjection m).comp (actualCircleBouquetLeftOldInclusion m) =
      ContinuousMap.id (ActualCircleBouquet m) := by
  apply ContinuousMap.ext
  intro q
  induction q using Quot.inductionOn with
  | h x =>
      cases x with
      | inl a =>
          have ha : a = () := Subsingleton.elim _ _
          subst a
          rfl
      | inr iz => exact actualCircleBouquetLeftOldProjection_oldComponent m iz.1 iz.2

theorem actualCircleBouquetLeftOldInclusion_comp_projection (m : ℕ) :
    (actualCircleBouquetLeftOldInclusion m).comp (actualCircleBouquetLeftOldProjection m) =
      actualCircleBouquetLeftProfileRetraction (m + 1) (Fin.last m) := by
  apply ContinuousMap.ext
  intro q
  induction q using Quot.inductionOn with
  | h x =>
      cases x with
      | inl a => rfl
      | inr iz =>
          change actualCircleBouquetLeftOldInclusion m
            (actualCircleBouquetLeftOldProjectionComponent m iz.1 iz.2) =
              actualCircleBouquetProfileComponent (m + 1) _ _ iz.1
                (actualCircleBouquetLeftComponentRetraction (m + 1) (Fin.last m) iz.1 iz.2)
          by_cases hi : iz.1.val < m
          · have hne : iz.1 ≠ Fin.last m := by
              intro heq
              have hval := congrArg Fin.val heq
              dsimp at hval
              omega
            rw [actualCircleBouquetLeftOldProjectionComponent, dite_eq_left hi,
              actualCircleBouquetLeftComponentRetraction, ite_eq_right hne]
            change actualCircleBouquetLeftOldInclusion m
              (actualCircleBouquetComponent m ⟨iz.1.val, hi⟩ iz.2.val) =
                actualCircleBouquetProfileComponent (m + 1) _ _ iz.1 iz.2
            rw [actualCircleBouquetLeftOldInclusion_component]
            rfl
          · have hlast : iz.1 = Fin.last m := by
              apply Fin.ext
              dsimp
              omega
            rw [actualCircleBouquetLeftOldProjectionComponent, dite_eq_right hi,
              actualCircleBouquetLeftComponentRetraction, ite_eq_left hlast]
            change actualCircleBouquetLeftOldInclusion m (actualCircleBouquetVertex m) =
              actualCircleBouquetProfileComponent (m + 1) _ _ iz.1 ⟨1, _⟩
            rw [actualCircleBouquetLeftOldInclusion_vertex, actualCircleBouquetProfileComponent_vertex]

/-- Whole actual left profile quotient retracts to the actual smaller bouquet.
Both maps and both endpoint inverse homotopies are supplied on literal quotients. -/
def actualCircleBouquetLeftLastProfileHomotopyEquiv (m : ℕ) :
    ContinuousMap.HomotopyEquiv (ActualCircleBouquetLeftLastProfileSpace m) (ActualCircleBouquet m) where
  toFun := actualCircleBouquetLeftOldProjection m
  invFun := actualCircleBouquetLeftOldInclusion m
  left_inv := ⟨(actualCircleBouquetLeftProfileStrongHomotopy (m + 1) (Fin.last m)).toHomotopy.symm.cast
    (actualCircleBouquetLeftOldInclusion_comp_projection m).symm rfl⟩
  right_inv := ⟨(ContinuousMap.Homotopy.refl (ContinuousMap.id (ActualCircleBouquet m))).cast
    (actualCircleBouquetLeftOldProjection_comp_inclusion m).symm rfl⟩

def actualCircleBouquetOpenLeftLastHomotopyEquiv (m : ℕ) :
    ContinuousMap.HomotopyEquiv (actualCircleBouquetOpenLeft (m + 1) (Fin.last m)) (ActualCircleBouquet m) :=
  (actualCircleBouquetProfileHomeomorph (m + 1) (actualCircleBouquetLeftProfile (m + 1) (Fin.last m))
    (fun i => by by_cases hi : i = Fin.last m <;>
      simp [actualCircleBouquetLeftProfile, hi, actualCircleStar_isOpen])
    (actualCircleBouquetLeftProfile_vertex (m + 1) (Fin.last m))).symm.toHomotopyEquiv.trans
      (actualCircleBouquetLeftLastProfileHomotopyEquiv m)

/-- Genuine singular H1 transport on the actual induction left piece. This is
an isomorphism to actual H1 of the smaller bouquet, not a presumed rank formula. -/
def actualCircleBouquetOpenLeftLastH1 (m : ℕ) :
    H1Q (actualCircleBouquetOpenLeft (m + 1) (Fin.last m)) ≃ₗ[ℚ] H1Q (ActualCircleBouquet m) :=
  homotopyEquivH1LinearEquiv (actualCircleBouquetOpenLeftLastHomotopyEquiv m)

/-! Actual based fundamental-group transport for the two generated factor
homotopy equivalences. The underlying map is exactly the existing functor map,
including the proved root equality. -/

def actualHomotopyEquivFundamentalGroup {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (x : X) :
    FundamentalGroup X x ≃* FundamentalGroup Y (e.toFun x) :=
  (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).fullyFaithfulFunctor.mulEquivEnd
    (FundamentalGroupoid.mk x)

@[simp] theorem actualHomotopyEquivFundamentalGroup_apply {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y)
    (x : X) (q : FundamentalGroup X x) :
    actualHomotopyEquivFundamentalGroup e x q = FundamentalGroup.map e.toFun x q := rfl

def actualHomotopyEquivBasedFundamentalGroup {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (x : X) (y : Y) (hy : e.toFun x = y) :
    FundamentalGroup X x ≃* FundamentalGroup Y y :=
  (actualHomotopyEquivFundamentalGroup e x).trans
    (CategoryTheory.eqToIso (congrArg FundamentalGroupoid.mk hy)).conj

@[simp] theorem actualHomotopyEquivBasedFundamentalGroup_apply {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y)
    (x : X) (y : Y) (hy : e.toFun x = y) (q : FundamentalGroup X x) :
    actualHomotopyEquivBasedFundamentalGroup e x y hy q = FundamentalGroup.mapOfEq e.toFun hy q := rfl

@[simp] theorem actualCircleBouquetProfileHomeomorph_vertex (m : ℕ)
    (S : Fin m → Set Circle) (hS : ∀ i, IsOpen (S i)) (h1 : ∀ i, (1 : Circle) ∈ S i) :
    actualCircleBouquetProfileHomeomorph m S hS h1 (actualCircleBouquetProfileVertex m S h1) =
      (⟨actualCircleBouquetVertex m, actualCircleBouquetPiece_vertex m S⟩ : actualCircleBouquetPiece m S) := by
  apply Subtype.ext
  rfl

@[simp] theorem actualCircleBouquetProfileHomeomorph_symm_vertex (m : ℕ)
    (S : Fin m → Set Circle) (hS : ∀ i, IsOpen (S i)) (h1 : ∀ i, (1 : Circle) ∈ S i) :
    (actualCircleBouquetProfileHomeomorph m S hS h1).symm
      (⟨actualCircleBouquetVertex m, actualCircleBouquetPiece_vertex m S⟩ : actualCircleBouquetPiece m S) =
      actualCircleBouquetProfileVertex m S h1 :=
  (actualCircleBouquetProfileHomeomorph m S hS h1).symm_apply_eq.mpr
    (actualCircleBouquetProfileHomeomorph_vertex m S hS h1).symm

@[simp] theorem actualCircleBouquetOpenRightCircleHomotopyEquiv_vertex (m : ℕ) (j : Fin m) :
    (actualCircleBouquetOpenRightCircleHomotopyEquiv m j).toFun
      (⟨actualCircleBouquetVertex m, actualCircleBouquetPiece_vertex m _⟩ :
        actualCircleBouquetOpenRight m j) = 1 := by
  change actualCircleBouquetRightCircleProjection m j
    ((actualCircleBouquetProfileHomeomorph m (actualCircleBouquetRightProfile m j) _ _).symm
      (⟨actualCircleBouquetVertex m, actualCircleBouquetPiece_vertex m _⟩ : actualCircleBouquetOpenRight m j)) = 1
  rw [actualCircleBouquetProfileHomeomorph_symm_vertex]
  exact actualCircleBouquetRightCircleProjection_vertex m j

@[simp] theorem actualCircleBouquetOpenLeftLastHomotopyEquiv_vertex (m : ℕ) :
    (actualCircleBouquetOpenLeftLastHomotopyEquiv m).toFun
      (⟨actualCircleBouquetVertex (m + 1), actualCircleBouquetPiece_vertex (m + 1) _⟩ :
        actualCircleBouquetOpenLeft (m + 1) (Fin.last m)) = actualCircleBouquetVertex m := by
  change actualCircleBouquetLeftOldProjection m
    ((actualCircleBouquetProfileHomeomorph (m + 1)
      (actualCircleBouquetLeftProfile (m + 1) (Fin.last m)) _ _).symm
      (⟨actualCircleBouquetVertex (m + 1), actualCircleBouquetPiece_vertex (m + 1) _⟩ :
        actualCircleBouquetOpenLeft (m + 1) (Fin.last m))) = actualCircleBouquetVertex m
  rw [actualCircleBouquetProfileHomeomorph_symm_vertex]
  exact actualCircleBouquetLeftOldProjection_vertex m

/-- Actual left factor based group, induced by its generated physical map. -/
def actualCircleBouquetOpenLeftLastFundamentalGroup (m : ℕ) :
    FundamentalGroup (actualCircleBouquetOpenLeft (m + 1) (Fin.last m))
      (⟨actualCircleBouquetVertex (m + 1), actualCircleBouquetPiece_vertex (m + 1) _⟩ :
        actualCircleBouquetOpenLeft (m + 1) (Fin.last m)) ≃*
      FundamentalGroup (ActualCircleBouquet m) (actualCircleBouquetVertex m) :=
  actualHomotopyEquivBasedFundamentalGroup (actualCircleBouquetOpenLeftLastHomotopyEquiv m) _ _
    (actualCircleBouquetOpenLeftLastHomotopyEquiv_vertex m)

/-- Actual right factor based group, induced by its generated physical map. -/
def actualCircleBouquetOpenRightFundamentalGroup (m : ℕ) (j : Fin m) :
    FundamentalGroup (actualCircleBouquetOpenRight m j)
      (⟨actualCircleBouquetVertex m, actualCircleBouquetPiece_vertex m _⟩ : actualCircleBouquetOpenRight m j) ≃*
      FundamentalGroup Circle (1 : Circle) :=
  actualHomotopyEquivBasedFundamentalGroup (actualCircleBouquetOpenRightCircleHomotopyEquiv m j) _ _
    (actualCircleBouquetOpenRightCircleHomotopyEquiv_vertex m j)

/-- The actual right factor has the genuine integer based group. -/
def actualCircleBouquetOpenRightPi1Coordinates (m : ℕ) (j : Fin m) :
    FundamentalGroup (actualCircleBouquetOpenRight m j)
      (⟨actualCircleBouquetVertex m, actualCircleBouquetPiece_vertex m _⟩ : actualCircleBouquetOpenRight m j) ≃*
      Multiplicative ℤ :=
  (actualCircleBouquetOpenRightFundamentalGroup m j).trans
    KnotHolonomy.Topology.CircleFundamentalGroup.circlePi1EquivInt

theorem actualCircleBouquetZeroFundamentalSubsingleton :
    Subsingleton (FundamentalGroup (ActualCircleBouquet 0) (actualCircleBouquetVertex 0)) := by
  let _ : ContractibleSpace (ActualCircleBouquet 0) :=
    actualCircleBouquetZeroHomeomorph.contractibleSpace_iff.mpr inferInstance
  infer_instance

def actualCircleBouquetOnePi1Coordinates :
    FundamentalGroup (ActualCircleBouquet 1) (actualCircleBouquetVertex 1) ≃* Multiplicative ℤ :=
  (actualHomotopyEquivBasedFundamentalGroup actualCircleBouquetOneHomeomorph.toHomotopyEquiv
    (actualCircleBouquetVertex 1) 1 rfl).trans
      KnotHolonomy.Topology.CircleFundamentalGroup.circlePi1EquivInt

/-! Algebraic uniqueness is applied to the PROVED actual van Kampen maps.
It supplies free coordinates from the actual coproduct universal property;
this property is discharged on the actual bouquet below, not a principal input. -/

def actualFreeGroupRelabel {A B : Type} (e : A ≃ B) : FreeGroup A ≃* FreeGroup B where
  toFun := FreeGroup.map e
  invFun := FreeGroup.map e.symm
  left_inv q := by
    rw [FreeGroup.map.comp]
    simpa only [Function.comp_def, e.symm_apply_apply] using FreeGroup.map.id' q
  right_inv q := by
    rw [FreeGroup.map.comp]
    simpa only [Function.comp_def, e.apply_symm_apply] using FreeGroup.map.id' q
  map_mul' := (FreeGroup.map e).map_mul

theorem actualFreeCoproduct_exists_coordinates (A B G : Type) [Group G]
    (iL : FreeGroup A →* G) (iR : FreeGroup B →* G)
    (hUniversal : ∀ (T : Type) [Group T], ∀ (fL : FreeGroup A →* T) (fR : FreeGroup B →* T),
      ∃! h : G →* T, h.comp iL = fL ∧ h.comp iR = fR) :
    Nonempty (G ≃* FreeGroup (A ⊕ B)) := by
  obtain ⟨phi, hphi, _⟩ := hUniversal (FreeGroup (A ⊕ B))
    (FreeGroup.map Sum.inl) (FreeGroup.map Sum.inr)
  let psi : FreeGroup (A ⊕ B) →* G := FreeGroup.lift
    (Sum.elim (fun a => iL (FreeGroup.of a)) (fun b => iR (FreeGroup.of b)))
  have hpsiL : psi.comp (FreeGroup.map Sum.inl) = iL := by
    apply (FreeGroup.lift (α := A) (β := G)).symm.injective
    funext a
    change psi (FreeGroup.of (.inl a)) = iL (FreeGroup.of a)
    simp [psi]
  have hpsiR : psi.comp (FreeGroup.map Sum.inr) = iR := by
    apply (FreeGroup.lift (α := B) (β := G)).symm.injective
    funext b
    change psi (FreeGroup.of (.inr b)) = iR (FreeGroup.of b)
    simp [psi]
  have hphiPsi : phi.comp psi = MonoidHom.id (FreeGroup (A ⊕ B)) := by
    apply (FreeGroup.lift (α := A ⊕ B) (β := FreeGroup (A ⊕ B))).symm.injective
    funext ab
    change phi (psi (FreeGroup.of ab)) = FreeGroup.of ab
    cases ab with
    | inl a =>
        simp only [psi, FreeGroup.lift_apply_of, Sum.elim_inl]
        simpa only [MonoidHom.comp_apply, FreeGroup.map.of] using
          DFunLike.congr_fun hphi.1 (FreeGroup.of a)
    | inr b =>
        simp only [psi, FreeGroup.lift_apply_of, Sum.elim_inr]
        simpa only [MonoidHom.comp_apply, FreeGroup.map.of] using
          DFunLike.congr_fun hphi.2 (FreeGroup.of b)
  have hL : (psi.comp phi).comp iL = iL := by
    rw [MonoidHom.comp_assoc, hphi.1, hpsiL]
  have hR : (psi.comp phi).comp iR = iR := by
    rw [MonoidHom.comp_assoc, hphi.2, hpsiR]
  obtain ⟨h, _, huniq⟩ := hUniversal G iL iR
  have hid : (MonoidHom.id G).comp iL = iL ∧ (MonoidHom.id G).comp iR = iR := by
    constructor <;> ext q <;> rfl
  have hpsiPhi : psi.comp phi = MonoidHom.id G :=
    (huniq (psi.comp phi) ⟨hL, hR⟩).trans (huniq (MonoidHom.id G) hid).symm
  exact ⟨{
    toFun := phi
    invFun := psi
    left_inv := fun q => DFunLike.congr_fun hpsiPhi q
    right_inv := fun q => DFunLike.congr_fun hphiPsi q
    map_mul' := phi.map_mul }⟩

/-- One actual geometric induction step. The input is only the preceding
proved actual group coordinate map, supplied by induction in the next theorem. -/
theorem actualCircleBouquet_freeCoordinates_step (m : ℕ)
    (eOld : FundamentalGroup (ActualCircleBouquet m) (actualCircleBouquetVertex m) ≃* FreeGroup (Fin m)) :
    Nonempty (FundamentalGroup (ActualCircleBouquet (m + 1)) (actualCircleBouquetVertex (m + 1)) ≃*
      FreeGroup (Fin (m + 1))) := by
  let U := actualCircleBouquetOpenLeft (m + 1) (Fin.last m)
  let V := actualCircleBouquetOpenRight (m + 1) (Fin.last m)
  let pU : U := ⟨actualCircleBouquetVertex (m + 1), actualCircleBouquetPiece_vertex (m + 1) _⟩
  let pV : V := ⟨actualCircleBouquetVertex (m + 1), actualCircleBouquetPiece_vertex (m + 1) _⟩
  let eL : FundamentalGroup U pU ≃* FreeGroup (Fin m) :=
    (actualCircleBouquetOpenLeftLastFundamentalGroup m).trans eOld
  let eR : FundamentalGroup V pV ≃* FreeGroup (Fin 1) :=
    (actualCircleBouquetOpenRightPi1Coordinates (m + 1) (Fin.last m)).trans
      (FreeGroup.mulEquivIntOfUnique (α := Fin 1)).symm
  let aL : FundamentalGroup U pU →*
      FundamentalGroup (ActualCircleBouquet (m + 1)) (actualCircleBouquetVertex (m + 1)) :=
    FundamentalGroup.map (KnotHolonomy.Topology.BasedVanKampen.ambientMap U) pU
  let aR : FundamentalGroup V pV →*
      FundamentalGroup (ActualCircleBouquet (m + 1)) (actualCircleBouquetVertex (m + 1)) :=
    FundamentalGroup.map (KnotHolonomy.Topology.BasedVanKampen.ambientMap V) pV
  let iL := aL.comp eL.symm.toMonoidHom
  let iR := aR.comp eR.symm.toMonoidHom
  have hUniversal : ∀ (T : Type) [Group T], ∀ (fL : FreeGroup (Fin m) →* T) (fR : FreeGroup (Fin 1) →* T),
      ∃! h : FundamentalGroup (ActualCircleBouquet (m + 1)) (actualCircleBouquetVertex (m + 1)) →* T,
        h.comp iL = fL ∧ h.comp iR = fR := by
    intro T instT fL fR
    obtain ⟨h, hh, huniq⟩ := actualCircleBouquet_basedOpenCoverUniversal_unconditional (m + 1) (Fin.last m)
      T (fL.comp eL.toMonoidHom) (fR.comp eR.toMonoidHom)
    refine ⟨h, ⟨?_, ?_⟩, ?_⟩
    · apply MonoidHom.ext
      intro q
      change h (aL (eL.symm q)) = fL q
      have heq : h (aL (eL.symm q)) = fL (eL (eL.symm q)) :=
        DFunLike.congr_fun hh.1 (eL.symm q)
      rw [eL.apply_symm_apply] at heq
      exact heq
    · apply MonoidHom.ext
      intro q
      change h (aR (eR.symm q)) = fR q
      have heq : h (aR (eR.symm q)) = fR (eR (eR.symm q)) :=
        DFunLike.congr_fun hh.2 (eR.symm q)
      rw [eR.apply_symm_apply] at heq
      exact heq
    · intro k hk
      apply huniq k
      constructor
      · apply MonoidHom.ext
        intro q
        change k (aL q) = fL (eL q)
        have heq : k (aL (eL.symm (eL q))) = fL (eL q) :=
          DFunLike.congr_fun hk.1 (eL q)
        rw [eL.symm_apply_apply] at heq
        exact heq
      · apply MonoidHom.ext
        intro q
        change k (aR q) = fR (eR q)
        have heq : k (aR (eR.symm (eR q))) = fR (eR q) :=
          DFunLike.congr_fun hk.2 (eR q)
        rw [eR.symm_apply_apply] at heq
        exact heq
  obtain ⟨e⟩ := actualFreeCoproduct_exists_coordinates (Fin m) (Fin 1)
    (FundamentalGroup (ActualCircleBouquet (m + 1)) (actualCircleBouquetVertex (m + 1))) iL iR hUniversal
  exact ⟨e.trans (actualFreeGroupRelabel (finSumFinEquiv (m := m) (n := 1)))⟩

/-- Genuine free fundamental group of every actual finite Circle bouquet.
The only geometry supplier is the proved actual open cover, whole component
homotopies and actual based van Kampen. No free/rank/basis certificate is input. -/
theorem actualCircleBouquet_exists_freeCoordinates (m : ℕ) :
    Nonempty (FundamentalGroup (ActualCircleBouquet m) (actualCircleBouquetVertex m) ≃* FreeGroup (Fin m)) := by
  induction m with
  | zero =>
      let _ := actualCircleBouquetZeroFundamentalSubsingleton
      exact ⟨{
        toFun := fun _ => 1
        invFun := fun _ => 1
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _
        map_mul' := fun _ _ => by simp }⟩
  | succ m ih =>
      obtain ⟨eOld⟩ := ih
      exact actualCircleBouquet_freeCoordinates_step m eOld

def actualCircleBouquetPi1Coordinates (m : ℕ) :
    FundamentalGroup (ActualCircleBouquet m) (actualCircleBouquetVertex m) ≃* FreeGroup (Fin m) :=
  Classical.choice (actualCircleBouquet_exists_freeCoordinates m)

/-! Actual singular degree-one basis: abelianize the proved actual free based
fundamental group and base-change its integer basis through genuine Hurewicz.
No singular basis, rank or presentation certificate is supplied as a field. -/

def actualCircleBouquetAbelianCoordinates (m : ℕ) :
    AbelianLoopModule (actualCircleBouquetVertex m) ≃ₗ[ℤ] (Fin m → ℤ) := by
  let e : AbelianLoopModule (actualCircleBouquetVertex m) ≃+ FreeAbelianGroup (Fin m) :=
    (actualCircleBouquetPi1Coordinates m).abelianizationCongr.toAdditive
  let eZ : AbelianLoopModule (actualCircleBouquetVertex m) ≃ₗ[ℤ] FreeAbelianGroup (Fin m) :=
    e.toIntLinearEquiv
  let eF : FreeAbelianGroup (Fin m) ≃ₗ[ℤ] (Fin m →₀ ℤ) :=
    (FreeAbelianGroup.equivFinsupp (Fin m)).toIntLinearEquiv
  exact eZ.trans (eF.trans (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin m)))

/-- Generated integer basis of the abelianization of the actual bouquet. -/
def actualCircleBouquetIntegralBasis (m : ℕ) :
    Module.Basis (Fin m) ℤ (AbelianLoopModule (actualCircleBouquetVertex m)) :=
  Module.Basis.ofEquivFun (actualCircleBouquetAbelianCoordinates m)

/-- Generated basis of genuine singular H1, supplied by the actual Hurewicz
isomorphism, not by the cardinality of an abstract graph. -/
def actualCircleBouquetH1Basis (m : ℕ) : Module.Basis (Fin m) ℚ (H1Q (ActualCircleBouquet m)) :=
  ((actualCircleBouquetIntegralBasis m).baseChange ℚ).map (actualCircleBouquetHurewicz m)

@[simp] theorem actualCircleBouquetH1Basis_apply (m : ℕ) (i : Fin m) :
    actualCircleBouquetH1Basis m i =
      actualCircleBouquetHurewicz m (1 ⊗ₜ[ℤ] actualCircleBouquetIntegralBasis m i) := by
  simp [actualCircleBouquetH1Basis]

def actualCircleBouquetH1Coordinates (m : ℕ) : H1Q (ActualCircleBouquet m) ≃ₗ[ℚ] (Fin m → ℚ) :=
  (actualCircleBouquetH1Basis m).equivFun

/-- All actual finite Circle bouquets have finite-dimensional singular H1. -/
theorem actualCircleBouquetH1_finiteDimensional (m : ℕ) :
    FiniteDimensional ℚ (H1Q (ActualCircleBouquet m)) :=
  (actualCircleBouquetH1Coordinates m).symm.finiteDimensional

/-- Genuine singular rank, following the proved actual geometric van Kampen
calculation and Hurewicz, including the actual zero-component quotient. -/
theorem actualCircleBouquetH1_finrank (m : ℕ) :
    Module.finrank ℚ (H1Q (ActualCircleBouquet m)) = m := by
  simpa using Module.finrank_eq_card_basis (actualCircleBouquetH1Basis m)

/-- A genuine homological-genus output for an actual even-sized bouquet.
The surface-model-to-bouquet comparison remains a separate geometric duty. -/
theorem actualCircleBouquet_hasHomologicalGenus (g : ℕ) :
    HasHomologicalGenus (ActualCircleBouquet (2 * g)) g :=
  ⟨actualCircleBouquetH1Coordinates (2 * g)⟩

/-! Actual retained physical arc in a scaled real word interval. Both maps
and every literal quotient class commute with the original disc point.
The interval relation is the actual primitive relation, not an abstract rank. -/

abbrev ActualModelWordInterval (d : ℝ) := Set.Icc (-1 : ℝ) (d - 2)

def actualModelWordScaling (d : ℝ) (hd : 3 ≤ d) :
    Set.Icc (-1 / d) (1 - 2 / d) ≃ₜ ActualModelWordInterval d where
  toFun t := ⟨d * (t : ℝ), by
    have hp : 0 < d := by linarith
    have hf : 1 - 2 / d = (d - 2) / d := by field_simp
    constructor
    · simpa only [mul_comm] using (div_le_iff₀ hp).mp t.2.1
    · have ht : (t : ℝ) ≤ (d - 2) / d := by rw [← hf]; exact t.2.2
      simpa only [mul_comm] using (le_div_iff₀ hp).mp ht⟩
  invFun t := ⟨(t : ℝ) / d, by
    have hp : 0 < d := by linarith
    have hf : 1 - 2 / d = (d - 2) / d := by field_simp
    constructor
    · exact (div_le_div_iff_of_pos_right hp).mpr t.2.1
    · rw [hf]
      exact (div_le_div_iff_of_pos_right hp).mpr t.2.2⟩
  left_inv t := by
    apply Subtype.ext
    dsimp
    have hne : d ≠ 0 := by linarith
    field_simp
  right_inv t := by
    apply Subtype.ext
    dsimp
    have hne : d ≠ 0 := by linarith
    field_simp
  continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.div_const d).subtype_mk _

def actualGapArcWordCoordinates (d : ℝ) (hd : 3 ≤ d) :
    actualDiscUnpairedGapArc d ≃ₜ ActualModelWordInterval d :=
  (actualDiscBoundaryArcHomeomorph (-1 / d) (1 - 2 / d)
    (actualDiscUnpairedGapArc_bounds d hd).2).trans (actualModelWordScaling d hd)

def actualModelWordPoint (d : ℝ) (t : ActualModelWordInterval d) : Complex.ClosedUnitDisc :=
  Complex.ClosedUnitDisc.bdyPtOfReal ((t : ℝ) / d)

@[simp] theorem actualGapArcWordCoordinates_symm_val (d : ℝ) (hd : 3 ≤ d)
    (t : ActualModelWordInterval d) :
    ((actualGapArcWordCoordinates d hd).symm t).val = actualModelWordPoint d t := rfl

@[simp] theorem actualGapArcWordCoordinates_point (d : ℝ) (hd : 3 ≤ d)
    (x : actualDiscUnpairedGapArc d) :
    actualModelWordPoint d (actualGapArcWordCoordinates d hd x) = x.val := by
  have h := actualGapArcWordCoordinates_symm_val d hd (actualGapArcWordCoordinates d hd x)
  rw [(actualGapArcWordCoordinates d hd).symm_apply_apply] at h
  exact h.symm

def ActualOrientableWordRel (p n : ℕ) :
    ActualModelWordInterval (4 * (p : ℝ) + 3 * (n : ℝ)) →
      ActualModelWordInterval (4 * (p : ℝ) + 3 * (n : ℝ)) → Prop :=
  fun x y => OrientableRel p n (actualModelWordPoint _ x) (actualModelWordPoint _ y)

def ActualNonOrientableWordRel (p n : ℕ) :
    ActualModelWordInterval (2 * (p : ℝ) + 3 * (n : ℝ)) →
      ActualModelWordInterval (2 * (p : ℝ) + 3 * (n : ℝ)) → Prop :=
  fun x y => NonOrientableRel p n (actualModelWordPoint _ x) (actualModelWordPoint _ y)

/-- Both continuous inverses of the actual retained-arc quotient coordinates.
No abstract finite-edge or desired homology comparison is used. -/
def orientableActualWordQuotientHomeomorph (p n : ℕ) (hn : 0 < n) :
    Quot (actualDiscRestrictedRelation (OrientableRel p n) (orientableActualGapArc p n)) ≃ₜ
      Quot (ActualOrientableWordRel p n) := by
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hd : 3 ≤ 4 * (p : ℝ) + 3 * (n : ℝ) := by nlinarith [(Nat.cast_nonneg p : 0 ≤ (p : ℝ))]
  exact Homeomorph.Quot.congr (actualGapArcWordCoordinates _ hd) (by
    intro x y
    change OrientableRel p n x.val y.val ↔
      OrientableRel p n (actualModelWordPoint _ (actualGapArcWordCoordinates _ hd x))
        (actualModelWordPoint _ (actualGapArcWordCoordinates _ hd y))
    rw [actualGapArcWordCoordinates_point, actualGapArcWordCoordinates_point])

def nonOrientableActualWordQuotientHomeomorph (p n : ℕ) (hn : 0 < n) :
    Quot (actualDiscRestrictedRelation (NonOrientableRel p n) (nonOrientableActualGapArc p n)) ≃ₜ
      Quot (ActualNonOrientableWordRel p n) := by
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hd : 3 ≤ 2 * (p : ℝ) + 3 * (n : ℝ) := by nlinarith [(Nat.cast_nonneg p : 0 ≤ (p : ℝ))]
  exact Homeomorph.Quot.congr (actualGapArcWordCoordinates _ hd) (by
    intro x y
    change NonOrientableRel p n x.val y.val ↔
      NonOrientableRel p n (actualModelWordPoint _ (actualGapArcWordCoordinates _ hd x))
        (actualModelWordPoint _ (actualGapArcWordCoordinates _ hd y))
    rw [actualGapArcWordCoordinates_point, actualGapArcWordCoordinates_point])

/-- Literal class commuting, for every physical point of the retained arc. -/
theorem orientableActualWordQuotientHomeomorph_mk (p n : ℕ) (hn : 0 < n)
    (x : orientableActualGapArc p n) :
    orientableActualWordQuotientHomeomorph p n hn (Quot.mk _ x) =
      Quot.mk (ActualOrientableWordRel p n)
        (actualGapArcWordCoordinates _ (by
          have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith [(Nat.cast_nonneg p : 0 ≤ (p : ℝ))]) x) := rfl

theorem nonOrientableActualWordQuotientHomeomorph_mk (p n : ℕ) (hn : 0 < n)
    (x : nonOrientableActualGapArc p n) :
    nonOrientableActualWordQuotientHomeomorph p n hn (Quot.mk _ x) =
      Quot.mk (ActualNonOrientableWordRel p n)
        (actualGapArcWordCoordinates _ (by
          have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith [(Nat.cast_nonneg p : 0 ≤ (p : ℝ))]) x) := rfl

theorem orientableActualWordSpineEquiv (p n : ℕ) (hn : 0 < n) :
    Nonempty (ContinuousMap.HomotopyEquiv (Quot (OrientableRel p n))
      (Quot (ActualOrientableWordRel p n))) :=
  (orientableActualGapSpineEquiv p n hn).map fun e =>
    e.trans (orientableActualWordQuotientHomeomorph p n hn).toHomotopyEquiv

theorem nonOrientableActualWordSpineEquiv (p n : ℕ) (hn : 0 < n) :
    Nonempty (ContinuousMap.HomotopyEquiv (Quot (NonOrientableRel p n))
      (Quot (ActualNonOrientableWordRel p n))) :=
  (nonOrientableActualGapSpineEquiv p n hn).map fun e =>
    e.trans (nonOrientableActualWordQuotientHomeomorph p n hn).toHomotopyEquiv

theorem orientableActualWordSpineH1 (p n : ℕ) (hn : 0 < n) :
    Nonempty (H1Q (Quot (OrientableRel p n)) ≃ₗ[ℚ] H1Q (Quot (ActualOrientableWordRel p n))) :=
  (orientableActualWordSpineEquiv p n hn).map homotopyEquivH1LinearEquiv

theorem nonOrientableActualWordSpineH1 (p n : ℕ) (hn : 0 < n) :
    Nonempty (H1Q (Quot (NonOrientableRel p n)) ≃ₗ[ℚ] H1Q (Quot (ActualNonOrientableWordRel p n))) :=
  (nonOrientableActualWordSpineEquiv p n hn).map homotopyEquivH1LinearEquiv

/-! Literal primitive-edge coordinates of the actual retained word. The
negative-angle c edges are moved by period1 only when required; endpoints
and reversal are retained. No true intrinsic boundary assertion is made. -/

theorem actualModelWordPoint_injective (d : ℝ) (hd : 3 ≤ d) :
    Function.Injective (actualModelWordPoint d) := by
  intro x y h
  apply (actualGapArcWordCoordinates d hd).symm.injective
  apply Subtype.ext
  simpa only [actualGapArcWordCoordinates_symm_val] using h

/-- Actual full handle-block coordinate, including its two end corners. -/
def actualModelHandleWordCoordinate (k p n : ℕ) (hn : 0 < n)
    (i : Fin p) (t : Set.Icc (0 : ℝ) (k : ℝ)) :
    ActualModelWordInterval ((k : ℝ) * p + 3 * n) :=
  ⟨(k : ℝ) * i.val + (t : ℝ), by
    have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hi : (i.val : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    have hiK := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
    have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    constructor <;> nlinarith [t.2.1, t.2.2, mul_nonneg hk0 hi0]⟩

def actualModelWordCFirst (d : ℝ) (n : ℕ) (hnd : 3 * (n : ℝ) ≤ d)
    (hn : 0 < n) (i : Fin n) (t : unitInterval) : ActualModelWordInterval d :=
  ⟨if i.val = 0 then -(t : ℝ) else d - 3 * i.val - (t : ℝ), by
    have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hi : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    split_ifs with hz
    · constructor <;> nlinarith [t.2.1, t.2.2]
    · have hi1 : 1 ≤ (i.val : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
      constructor <;> nlinarith [t.2.1, t.2.2]⟩

def actualModelWordCSecond (d : ℝ) (n : ℕ) (hnd : 3 * (n : ℝ) ≤ d)
    (hn : 0 < n) (i : Fin n) (t : unitInterval) : ActualModelWordInterval d :=
  ⟨d - 3 * i.val - 3 + (t : ℝ), by
    have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hi : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    constructor <;> nlinarith [t.2.1, t.2.2]⟩

theorem actualModelWordCFirst_point (d : ℝ) (n : ℕ) (hnd : 3 * (n : ℝ) ≤ d)
    (hn : 0 < n) (i : Fin n) (t : unitInterval) :
    actualModelWordPoint d (actualModelWordCFirst d n hnd hn i t) =
      Complex.ClosedUnitDisc.bdyPtOfReal (-(3 * (i.val : ℝ) + (t : ℝ)) / d) := by
  have hp : 0 < d := by
    have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hne := ne_of_gt hp
  by_cases hz : i.val = 0
  · simp [actualModelWordPoint, actualModelWordCFirst, hz]
  · change Complex.ClosedUnitDisc.bdyPtOfReal
      ((if i.val = 0 then -(t : ℝ) else d - 3 * i.val - (t : ℝ)) / d) = _
    rw [ite_eq_right hz]
    have he : (d - 3 * (i.val : ℝ) - (t : ℝ)) / d =
        -(3 * (i.val : ℝ) + (t : ℝ)) / d + 1 := by field_simp [hne]; ring
    rw [he, actualDiscBoundaryPoints_period]

theorem actualModelWordCSecond_point (d : ℝ) (n : ℕ) (hnd : 3 * (n : ℝ) ≤ d)
    (hn : 0 < n) (i : Fin n) (t : unitInterval) :
    actualModelWordPoint d (actualModelWordCSecond d n hnd hn i t) =
      Complex.ClosedUnitDisc.bdyPtOfReal (-(3 * (i.val : ℝ) + 3 - (t : ℝ)) / d) := by
  have hp : 0 < d := by
    have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hne := ne_of_gt hp
  change Complex.ClosedUnitDisc.bdyPtOfReal ((d - 3 * (i.val : ℝ) - 3 + (t : ℝ)) / d) = _
  have he : (d - 3 * (i.val : ℝ) - 3 + (t : ℝ)) / d =
      -(3 * (i.val : ℝ) + 3 - (t : ℝ)) / d + 1 := by field_simp [hne]; ring
  rw [he, actualDiscBoundaryPoints_period]

/-- Every c primitive is preserved on the whole closed parameter interval,
including the c0 points at the two ends of the retained interval. -/
theorem actualOrientableWord_c (p n : ℕ) (hn : 0 < n) (i : Fin n) (t : unitInterval) :
    ActualOrientableWordRel p n
      (actualModelWordCFirst _ n (by nlinarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]) hn i t)
      (actualModelWordCSecond _ n (by nlinarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]) hn i t) := by
  unfold ActualOrientableWordRel
  rw [actualModelWordCFirst_point, actualModelWordCSecond_point]
  exact OrientableRel.c t i

theorem actualNonOrientableWord_c (p n : ℕ) (hn : 0 < n) (i : Fin n) (t : unitInterval) :
    ActualNonOrientableWordRel p n
      (actualModelWordCFirst _ n (by nlinarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]) hn i t)
      (actualModelWordCSecond _ n (by nlinarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]) hn i t) := by
  unfold ActualNonOrientableWordRel
  rw [actualModelWordCFirst_point, actualModelWordCSecond_point]
  exact NonOrientableRel.c t i

/-- Actual positive-angle a primitive, retaining both end corners. -/
theorem actualOrientableWord_a (p n : ℕ) (hn : 0 < n) (i : Fin p) (t : unitInterval) :
    ActualOrientableWordRel p n
      (actualModelHandleWordCoordinate 4 p n hn i
        ⟨(t : ℝ), ⟨t.2.1, by norm_num only [Nat.cast_ofNat]; linarith [t.2.2]⟩⟩)
      (actualModelHandleWordCoordinate 4 p n hn i
        ⟨3 - (t : ℝ), by constructor <;> (norm_num only [Nat.cast_ofNat]; linarith [t.2.1, t.2.2])⟩) := by
  unfold ActualOrientableWordRel actualModelWordPoint actualModelHandleWordCoordinate
  norm_num only [Nat.cast_ofNat]
  convert OrientableRel.a t i using 1 <;> congr 1 <;> ring

/-- Actual positive-angle b primitive on the same retained word. -/
theorem actualOrientableWord_b (p n : ℕ) (hn : 0 < n) (i : Fin p) (t : unitInterval) :
    ActualOrientableWordRel p n
      (actualModelHandleWordCoordinate 4 p n hn i
        ⟨1 + (t : ℝ), by constructor <;> (norm_num only [Nat.cast_ofNat]; linarith [t.2.1, t.2.2])⟩)
      (actualModelHandleWordCoordinate 4 p n hn i
        ⟨4 - (t : ℝ), by constructor <;> (norm_num only [Nat.cast_ofNat]; linarith [t.2.1, t.2.2])⟩) := by
  unfold ActualOrientableWordRel actualModelWordPoint actualModelHandleWordCoordinate
  norm_num only [Nat.cast_ofNat]
  convert OrientableRel.b t i using 1 <;> congr 1 <;> ring

/-- Both literal copies of the nonorientable positive a edge have the SAME
parameter direction. This is not an oriented-atlas exclusion proof. -/
theorem actualNonOrientableWord_a (p n : ℕ) (hn : 0 < n) (i : Fin p) (t : unitInterval) :
    ActualNonOrientableWordRel p n
      (actualModelHandleWordCoordinate 2 p n hn i
        ⟨(t : ℝ), ⟨t.2.1, by norm_num only [Nat.cast_ofNat]; linarith [t.2.2]⟩⟩)
      (actualModelHandleWordCoordinate 2 p n hn i
        ⟨1 + (t : ℝ), by constructor <;> (norm_num only [Nat.cast_ofNat]; linarith [t.2.1, t.2.2])⟩) := by
  unfold ActualNonOrientableWordRel actualModelWordPoint actualModelHandleWordCoordinate
  norm_num only [Nat.cast_ofNat]
  convert NonOrientableRel.a t i using 1 <;> congr 1 <;> ring

/-! Exact primitive relation of the physical retained real word. This
normalizes only actual original a/b/c identifications, with all closed
parameters and corners. Equivalence-generated fibers are transported by
Quot.congrRight; no abstract polygon presentation is substituted. -/

def actualOrientableWordAFirst (p n : ℕ) (hn : 0 < n) (i : Fin p) (t : unitInterval) :=
  actualModelHandleWordCoordinate 4 p n hn i ⟨(t : ℝ), ⟨t.2.1, by norm_num only [Nat.cast_ofNat]; linarith [t.2.2]⟩⟩
def actualOrientableWordASecond (p n : ℕ) (hn : 0 < n) (i : Fin p) (t : unitInterval) :=
  actualModelHandleWordCoordinate 4 p n hn i
    ⟨3 - (t : ℝ), by constructor <;> (norm_num only [Nat.cast_ofNat]; linarith [t.2.1, t.2.2])⟩
def actualOrientableWordBFirst (p n : ℕ) (hn : 0 < n) (i : Fin p) (t : unitInterval) :=
  actualModelHandleWordCoordinate 4 p n hn i
    ⟨1 + (t : ℝ), by constructor <;> (norm_num only [Nat.cast_ofNat]; linarith [t.2.1, t.2.2])⟩
def actualOrientableWordBSecond (p n : ℕ) (hn : 0 < n) (i : Fin p) (t : unitInterval) :=
  actualModelHandleWordCoordinate 4 p n hn i
    ⟨4 - (t : ℝ), by constructor <;> (norm_num only [Nat.cast_ofNat]; linarith [t.2.1, t.2.2])⟩
def actualNonOrientableWordAFirst (p n : ℕ) (hn : 0 < n) (i : Fin p) (t : unitInterval) :=
  actualModelHandleWordCoordinate 2 p n hn i ⟨(t : ℝ), ⟨t.2.1, by norm_num only [Nat.cast_ofNat]; linarith [t.2.2]⟩⟩
def actualNonOrientableWordASecond (p n : ℕ) (hn : 0 < n) (i : Fin p) (t : unitInterval) :=
  actualModelHandleWordCoordinate 2 p n hn i
    ⟨1 + (t : ℝ), by constructor <;> (norm_num only [Nat.cast_ofNat]; linarith [t.2.1, t.2.2])⟩

def actualModelWordCFirstAt (k p n : ℕ) (hn : 0 < n) (i : Fin n) (t : unitInterval) :=
  actualModelWordCFirst ((k : ℝ) * p + 3 * n) n (by
    have hp := mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (Nat.cast_nonneg p : (0 : ℝ) ≤ p)
    linarith) hn i t
def actualModelWordCSecondAt (k p n : ℕ) (hn : 0 < n) (i : Fin n) (t : unitInterval) :=
  actualModelWordCSecond ((k : ℝ) * p + 3 * n) n (by
    have hp := mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (Nat.cast_nonneg p : (0 : ℝ) ≤ p)
    linarith) hn i t

def ActualOrientableLinearWordRel (p n : ℕ) (hn : 0 < n)
    (x y : ActualModelWordInterval (4 * (p : ℝ) + 3 * n)) : Prop :=
  (∃ (t : unitInterval) (i : Fin p), x = actualOrientableWordAFirst p n hn i t ∧
    y = actualOrientableWordASecond p n hn i t) ∨
  (∃ (t : unitInterval) (i : Fin p), x = actualOrientableWordBFirst p n hn i t ∧
    y = actualOrientableWordBSecond p n hn i t) ∨
  (∃ (t : unitInterval) (i : Fin n), x = actualModelWordCFirstAt 4 p n hn i t ∧
    y = actualModelWordCSecondAt 4 p n hn i t)

def ActualNonOrientableLinearWordRel (p n : ℕ) (hn : 0 < n)
    (x y : ActualModelWordInterval (2 * (p : ℝ) + 3 * n)) : Prop :=
  (∃ (t : unitInterval) (i : Fin p), x = actualNonOrientableWordAFirst p n hn i t ∧
    y = actualNonOrientableWordASecond p n hn i t) ∨
  (∃ (t : unitInterval) (i : Fin n), x = actualModelWordCFirstAt 2 p n hn i t ∧
    y = actualModelWordCSecondAt 2 p n hn i t)

theorem actualOrientableRel_iff_primitive (p n : ℕ) (x y : Complex.ClosedUnitDisc) :
    OrientableRel p n x y ↔
    (∃ (t : unitInterval) (i : Fin p),
      x = Complex.ClosedUnitDisc.bdyPtOfReal ((4 * (i.val : ℝ) + (t : ℝ)) / (4 * p + 3 * n)) ∧
      y = Complex.ClosedUnitDisc.bdyPtOfReal ((4 * (i.val : ℝ) + 3 - (t : ℝ)) / (4 * p + 3 * n))) ∨
    (∃ (t : unitInterval) (i : Fin p),
      x = Complex.ClosedUnitDisc.bdyPtOfReal ((4 * (i.val : ℝ) + 1 + (t : ℝ)) / (4 * p + 3 * n)) ∧
      y = Complex.ClosedUnitDisc.bdyPtOfReal ((4 * (i.val : ℝ) + 4 - (t : ℝ)) / (4 * p + 3 * n))) ∨
    (∃ (t : unitInterval) (i : Fin n),
      x = Complex.ClosedUnitDisc.bdyPtOfReal (-(3 * (i.val : ℝ) + (t : ℝ)) / (4 * p + 3 * n)) ∧
      y = Complex.ClosedUnitDisc.bdyPtOfReal (-(3 * (i.val : ℝ) + 3 - (t : ℝ)) / (4 * p + 3 * n))) := by
  constructor
  · intro h
    cases h with
    | a t i => exact Or.inl ⟨t, i, rfl, rfl⟩
    | b t i => exact Or.inr (Or.inl ⟨t, i, rfl, rfl⟩)
    | c t i => exact Or.inr (Or.inr ⟨t, i, rfl, rfl⟩)
  · rintro (⟨t, i, rfl, rfl⟩ | ⟨t, i, rfl, rfl⟩ | ⟨t, i, rfl, rfl⟩)
    · exact OrientableRel.a t i
    · exact OrientableRel.b t i
    · exact OrientableRel.c t i

theorem actualNonOrientableRel_iff_primitive (p n : ℕ) (x y : Complex.ClosedUnitDisc) :
    NonOrientableRel p n x y ↔
    (∃ (t : unitInterval) (i : Fin p),
      x = Complex.ClosedUnitDisc.bdyPtOfReal ((2 * (i.val : ℝ) + (t : ℝ)) / (2 * p + 3 * n)) ∧
      y = Complex.ClosedUnitDisc.bdyPtOfReal ((2 * (i.val : ℝ) + 1 + (t : ℝ)) / (2 * p + 3 * n))) ∨
    (∃ (t : unitInterval) (i : Fin n),
      x = Complex.ClosedUnitDisc.bdyPtOfReal (-(3 * (i.val : ℝ) + (t : ℝ)) / (2 * p + 3 * n)) ∧
      y = Complex.ClosedUnitDisc.bdyPtOfReal (-(3 * (i.val : ℝ) + 3 - (t : ℝ)) / (2 * p + 3 * n))) := by
  constructor
  · intro h
    cases h with
    | a t i => exact Or.inl ⟨t, i, rfl, rfl⟩
    | c t i => exact Or.inr ⟨t, i, rfl, rfl⟩
  · rintro (⟨t, i, rfl, rfl⟩ | ⟨t, i, rfl, rfl⟩)
    · exact NonOrientableRel.a t i
    · exact NonOrientableRel.c t i

theorem actualOrientableWordRel_iff_linear (p n : ℕ) (hn : 0 < n)
    (x y : ActualModelWordInterval (4 * (p : ℝ) + 3 * n)) :
    ActualOrientableWordRel p n x y ↔ ActualOrientableLinearWordRel p n hn x y := by
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hd : 3 ≤ 4 * (p : ℝ) + 3 * n := by nlinarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  have inj := actualModelWordPoint_injective _ hd
  constructor
  · intro h
    have hr := (actualOrientableRel_iff_primitive p n _ _).mp h
    rcases hr with ⟨t, i, hx, hy⟩ | ⟨t, i, hx, hy⟩ | ⟨t, i, hx, hy⟩
    · apply Or.inl
      refine ⟨t, i, inj ?_, inj ?_⟩
      · simpa only [actualModelWordPoint, actualModelHandleWordCoordinate,
          actualOrientableWordAFirst, actualNonOrientableWordAFirst, Nat.cast_ofNat] using hx
      · simpa only [actualModelWordPoint, actualModelHandleWordCoordinate,
          actualOrientableWordASecond, actualNonOrientableWordASecond, Nat.cast_ofNat, add_assoc, add_sub_assoc] using hy
    · apply Or.inr; apply Or.inl
      refine ⟨t, i, inj ?_, inj ?_⟩
      · simpa only [actualModelWordPoint, actualModelHandleWordCoordinate,
          actualOrientableWordBFirst, Nat.cast_ofNat, add_assoc] using hx
      · simpa only [actualModelWordPoint, actualModelHandleWordCoordinate,
          actualOrientableWordBSecond, Nat.cast_ofNat, add_sub_assoc] using hy
    · apply Or.inr; apply Or.inr
      refine ⟨t, i, inj ?_, inj ?_⟩
      · simpa only [actualModelWordCFirstAt, Nat.cast_ofNat, actualModelWordCFirst_point] using hx
      · simpa only [actualModelWordCSecondAt, Nat.cast_ofNat, actualModelWordCSecond_point] using hy
  · rintro (⟨t, i, rfl, rfl⟩ | ⟨t, i, rfl, rfl⟩ | ⟨t, i, rfl, rfl⟩)
    · exact actualOrientableWord_a p n hn i t
    · exact actualOrientableWord_b p n hn i t
    · exact actualOrientableWord_c p n hn i t

theorem actualNonOrientableWordRel_iff_linear (p n : ℕ) (hn : 0 < n)
    (x y : ActualModelWordInterval (2 * (p : ℝ) + 3 * n)) :
    ActualNonOrientableWordRel p n x y ↔ ActualNonOrientableLinearWordRel p n hn x y := by
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hd : 3 ≤ 2 * (p : ℝ) + 3 * n := by nlinarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  have inj := actualModelWordPoint_injective _ hd
  constructor
  · intro h
    have hr := (actualNonOrientableRel_iff_primitive p n _ _).mp h
    rcases hr with ⟨t, i, hx, hy⟩ | ⟨t, i, hx, hy⟩
    · apply Or.inl
      refine ⟨t, i, inj ?_, inj ?_⟩
      · simpa only [actualModelWordPoint, actualModelHandleWordCoordinate,
          actualOrientableWordAFirst, actualNonOrientableWordAFirst, Nat.cast_ofNat] using hx
      · simpa only [actualModelWordPoint, actualModelHandleWordCoordinate,
          actualOrientableWordASecond, actualNonOrientableWordASecond, Nat.cast_ofNat, add_assoc, add_sub_assoc] using hy
    · apply Or.inr
      refine ⟨t, i, inj ?_, inj ?_⟩
      · simpa only [actualModelWordCFirstAt, Nat.cast_ofNat, actualModelWordCFirst_point] using hx
      · simpa only [actualModelWordCSecondAt, Nat.cast_ofNat, actualModelWordCSecond_point] using hy
  · rintro (⟨t, i, rfl, rfl⟩ | ⟨t, i, rfl, rfl⟩)
    · exact actualNonOrientableWord_a p n hn i t
    · exact actualNonOrientableWord_c p n hn i t

def actualOrientableLinearWordQuotientHomeomorph (p n : ℕ) (hn : 0 < n) :
    Quot (ActualOrientableWordRel p n) ≃ₜ Quot (ActualOrientableLinearWordRel p n hn) :=
  Homeomorph.Quot.congrRight (actualOrientableWordRel_iff_linear p n hn)

def actualNonOrientableLinearWordQuotientHomeomorph (p n : ℕ) (hn : 0 < n) :
    Quot (ActualNonOrientableWordRel p n) ≃ₜ Quot (ActualNonOrientableLinearWordRel p n hn) :=
  Homeomorph.Quot.congrRight (actualNonOrientableWordRel_iff_linear p n hn)

/-! The concrete star graph retained after the first unpaired h gap. Its
actual Circle loops and actual interval c tree carry no rank/presentation
certificate. The normalized-word→graph comparison is a later output duty. -/

abbrev ActualSurfaceStarGraphRaw (h b : ℕ) :=
  Unit ⊕ ((Fin h × Circle) ⊕ ((Fin (b + 1) × unitInterval) ⊕ (Fin b × Circle)))

inductive ActualSurfaceStarGraphRel (h b : ℕ) :
    ActualSurfaceStarGraphRaw h b → ActualSurfaceStarGraphRaw h b → Prop
  | handleRoot (i : Fin h) : ActualSurfaceStarGraphRel h b (.inr (.inl (i, 1))) (.inl ())
  | treeRoot (i : Fin (b + 1)) :
      ActualSurfaceStarGraphRel h b (.inr (.inr (.inl (i, 0)))) (.inl ())
  | boundaryTip (i : Fin b) :
      ActualSurfaceStarGraphRel h b (.inr (.inr (.inr (i, 1))))
        (.inr (.inr (.inl (i.succ, 1))))

abbrev ActualSurfaceStarGraph (h b : ℕ) := Quot (ActualSurfaceStarGraphRel h b)

def actualSurfaceStarGraphVertex (h b : ℕ) : ActualSurfaceStarGraph h b := Quot.mk _ (.inl ())

def actualSurfaceStarGraphHandle (h b : ℕ) (i : Fin h) : C(Circle, ActualSurfaceStarGraph h b) :=
  ⟨fun z => Quot.mk _ (.inr (.inl (i, z))), continuous_quot_mk.comp
    (continuous_inr.comp (continuous_inl.comp (continuous_const.prodMk continuous_id)))⟩

def actualSurfaceStarGraphTree (h b : ℕ) (i : Fin (b + 1)) :
    C(unitInterval, ActualSurfaceStarGraph h b) :=
  ⟨fun t => Quot.mk _ (.inr (.inr (.inl (i, t)))), continuous_quot_mk.comp
    (continuous_inr.comp (continuous_inr.comp (continuous_inl.comp
      (continuous_const.prodMk continuous_id))))⟩

def actualSurfaceStarGraphBoundary (h b : ℕ) (i : Fin b) : C(Circle, ActualSurfaceStarGraph h b) :=
  ⟨fun z => Quot.mk _ (.inr (.inr (.inr (i, z)))), continuous_quot_mk.comp
    (continuous_inr.comp (continuous_inr.comp (continuous_inr.comp
      (continuous_const.prodMk continuous_id))))⟩

@[simp] theorem actualSurfaceStarGraphHandle_root (h b : ℕ) (i : Fin h) :
    actualSurfaceStarGraphHandle h b i 1 = actualSurfaceStarGraphVertex h b :=
  Quot.sound (ActualSurfaceStarGraphRel.handleRoot i)

@[simp] theorem actualSurfaceStarGraphTree_root (h b : ℕ) (i : Fin (b + 1)) :
    actualSurfaceStarGraphTree h b i 0 = actualSurfaceStarGraphVertex h b :=
  Quot.sound (ActualSurfaceStarGraphRel.treeRoot i)

@[simp] theorem actualSurfaceStarGraphBoundary_tip (h b : ℕ) (i : Fin b) :
    actualSurfaceStarGraphBoundary h b i 1 = actualSurfaceStarGraphTree h b i.succ 1 :=
  Quot.sound (ActualSurfaceStarGraphRel.boundaryTip i)

theorem actualSurfaceStarGraphTree_joined (h b : ℕ) (i : Fin (b + 1)) (t : unitInterval) :
    Joined (actualSurfaceStarGraphVertex h b) (actualSurfaceStarGraphTree h b i t) := by
  let _ : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have hj : Joined (actualSurfaceStarGraphTree h b i 0) (actualSurfaceStarGraphTree h b i t) :=
    (PathConnectedSpace.joined (0 : unitInterval) t).map (actualSurfaceStarGraphTree h b i).continuous
  simpa only [actualSurfaceStarGraphTree_root] using hj

/-- Actual Circle and interval paths join every graph point to the same root. -/
theorem actualSurfaceStarGraph_joined_vertex (h b : ℕ) (q : ActualSurfaceStarGraph h b) :
    Joined (actualSurfaceStarGraphVertex h b) q := by
  induction q using Quot.inductionOn with
  | h z =>
    cases z with
    | inl a =>
        have ha : a = () := Subsingleton.elim _ _
        subst a
        exact Joined.refl _
    | inr z =>
      cases z with
      | inl iz =>
          have hj := (show Joined (1 : Circle) iz.2 from ⟨Circle.path 1 iz.2⟩).map
            (actualSurfaceStarGraphHandle h b iz.1).continuous
          change Joined (actualSurfaceStarGraphVertex h b) (actualSurfaceStarGraphHandle h b iz.1 iz.2)
          simpa only [actualSurfaceStarGraphHandle_root] using hj
      | inr z =>
        cases z with
        | inl it => exact actualSurfaceStarGraphTree_joined h b it.1 it.2
        | inr iz =>
            have hj := (show Joined (1 : Circle) iz.2 from ⟨Circle.path 1 iz.2⟩).map
              (actualSurfaceStarGraphBoundary h b iz.1).continuous
            rw [actualSurfaceStarGraphBoundary_tip] at hj
            exact (actualSurfaceStarGraphTree_joined h b iz.1.succ 1).trans hj

theorem actualSurfaceStarGraph_pathConnected (h b : ℕ) : PathConnectedSpace (ActualSurfaceStarGraph h b) :=
  ⟨⟨actualSurfaceStarGraphVertex h b⟩,
    fun x y => (actualSurfaceStarGraph_joined_vertex h b x).symm.trans
      (actualSurfaceStarGraph_joined_vertex h b y)⟩

theorem actualSurfaceStarGraph_compact (h b : ℕ) : CompactSpace (ActualSurfaceStarGraph h b) :=
  inferInstance

/-- Genuine degree-one Hurewicz of this actual graph, using its PROVED
actual pathconnectedness. No free group, rank or basis of this graph is input. -/
def actualSurfaceStarGraphHurewicz (h b : ℕ) :
    (ℚ ⊗[ℤ] AbelianLoopModule (actualSurfaceStarGraphVertex h b)) ≃ₗ[ℚ]
      H1Q (ActualSurfaceStarGraph h b) := by
  let _ := actualSurfaceStarGraph_pathConnected h b
  exact degreeOneHurewiczQ _

/-! Whole contraction of the actual c0 tree when n=1 (b=0). This
specialized graph-to-bouquet map suffices for the final one-boundary branch
only AFTER the still-required trueboundary→n1 and word→graph suppliers. -/

def actualSurfaceStarGraphZeroBoundaryCollapseRaw (h : ℕ) :
    C(ActualSurfaceStarGraphRaw h 0, ActualCircleBouquet h) where
  toFun := Sum.elim (fun _ => actualCircleBouquetVertex h)
    (Sum.elim (fun iz => Quot.mk _ (.inr iz))
      (Sum.elim (fun _ => actualCircleBouquetVertex h) (fun _ => actualCircleBouquetVertex h)))
  continuous_toFun := continuous_const.sumElim
    ((continuous_quot_mk.comp continuous_inr).sumElim (continuous_const.sumElim continuous_const))

def actualSurfaceStarGraphZeroBoundaryCollapse (h : ℕ) :
    C(ActualSurfaceStarGraph h 0, ActualCircleBouquet h) where
  toFun := Quot.lift (actualSurfaceStarGraphZeroBoundaryCollapseRaw h) (by
    intro x y hxy
    cases hxy with
    | handleRoot i => exact actualCircleBouquetComponent_vertex h i
    | treeRoot i => rfl
    | boundaryTip i => exact Fin.elim0 i)
  continuous_toFun := continuous_quot_lift _ (actualSurfaceStarGraphZeroBoundaryCollapseRaw h).continuous

def actualSurfaceStarGraphZeroBoundaryInclusion (h : ℕ) :
    C(ActualCircleBouquet h, ActualSurfaceStarGraph h 0) where
  toFun := Quot.lift (Sum.elim (fun _ => actualSurfaceStarGraphVertex h 0)
    (fun iz => Quot.mk _ (.inr (.inl iz)))) (by
      intro x y hxy
      cases hxy with
      | root i => exact actualSurfaceStarGraphHandle_root h 0 i)
  continuous_toFun := continuous_quot_lift _ (continuous_const.sumElim
    (continuous_quot_mk.comp (continuous_inr.comp continuous_inl)))

theorem actualSurfaceStarGraphZeroBoundaryCollapse_comp_inclusion (h : ℕ) :
    (actualSurfaceStarGraphZeroBoundaryCollapse h).comp
      (actualSurfaceStarGraphZeroBoundaryInclusion h) = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro q
  induction q using Quot.inductionOn with
  | h z => cases z <;> rfl

def actualSurfaceStarGraphHandleStationary (h : ℕ) :
    C((Fin h × Circle) × unitInterval, ActualSurfaceStarGraph h 0) :=
  ⟨fun q => Quot.mk _ (.inr (.inl q.1)),
    continuous_quot_mk.comp (continuous_inr.comp (continuous_inl.comp continuous_fst))⟩

/-- Polynomial closed-time shrink of the actual c0 interval, with both ends
kept in the actual graph. No native smooth clamp assertion is made. -/
def actualSurfaceStarGraphTreeShrink (h : ℕ) :
    C((Fin 1 × unitInterval) × unitInterval, ActualSurfaceStarGraph h 0) where
  toFun q := Quot.mk _ (.inr (.inr (.inl (q.1.1,
    ⟨(1 - (q.2 : ℝ)) * (q.1.2 : ℝ), by
      constructor
      · exact mul_nonneg (sub_nonneg.mpr q.2.2.2) q.1.2.2.1
      · nlinarith [q.2.2.1, q.2.2.2, q.1.2.2.1, q.1.2.2.2]⟩))))
  continuous_toFun := by
    apply continuous_quot_mk.comp
    apply continuous_inr.comp
    apply continuous_inr.comp
    apply continuous_inl.comp
    apply Continuous.prodMk
    · exact continuous_fst.comp continuous_fst
    · apply Continuous.subtype_mk
      exact (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))

def actualSurfaceStarGraphZeroBoundaryRawPaths (h : ℕ) :
    C(ActualSurfaceStarGraphRaw h 0, C(unitInterval, ActualSurfaceStarGraph h 0)) where
  toFun := Sum.elim (fun _ => ContinuousMap.const unitInterval (actualSurfaceStarGraphVertex h 0))
    (Sum.elim (actualSurfaceStarGraphHandleStationary h).curry
      (Sum.elim (actualSurfaceStarGraphTreeShrink h).curry
        (fun _ => ContinuousMap.const unitInterval (actualSurfaceStarGraphVertex h 0))))
  continuous_toFun := continuous_const.sumElim
    ((actualSurfaceStarGraphHandleStationary h).curry.continuous.sumElim
      ((actualSurfaceStarGraphTreeShrink h).curry.continuous.sumElim continuous_const))

/-- Actual whole time-product quotient descent via compact-open curry. -/
def actualSurfaceStarGraphZeroBoundaryPaths (h : ℕ) :
    C(ActualSurfaceStarGraph h 0, C(unitInterval, ActualSurfaceStarGraph h 0)) where
  toFun := Quot.lift (actualSurfaceStarGraphZeroBoundaryRawPaths h) (by
    intro x y hxy
    apply ContinuousMap.ext
    intro t
    cases hxy with
    | handleRoot i => exact actualSurfaceStarGraphHandle_root h 0 i
    | treeRoot i =>
        change actualSurfaceStarGraphTree h 0 i ⟨(1 - (t : ℝ)) * 0, _⟩ = actualSurfaceStarGraphVertex h 0
        have hzero : (⟨(1 - (t : ℝ)) * 0, by simp⟩ : unitInterval) = 0 := by
          apply Subtype.ext
          simp
        rw [hzero]
        exact actualSurfaceStarGraphTree_root h 0 i
    | boundaryTip i => exact Fin.elim0 i)
  continuous_toFun := continuous_quot_lift _ (actualSurfaceStarGraphZeroBoundaryRawPaths h).continuous

def actualSurfaceStarGraphZeroBoundaryHomotopy (h : ℕ) :
    ContinuousMap.Homotopy (ContinuousMap.id (ActualSurfaceStarGraph h 0))
      ((actualSurfaceStarGraphZeroBoundaryInclusion h).comp
        (actualSurfaceStarGraphZeroBoundaryCollapse h)) where
  toContinuousMap := (actualSurfaceStarGraphZeroBoundaryPaths h).uncurry.comp
    (Homeomorph.prodComm unitInterval (ActualSurfaceStarGraph h 0) :
      C(unitInterval × ActualSurfaceStarGraph h 0, ActualSurfaceStarGraph h 0 × unitInterval))
  map_zero_left q := by
    induction q using Quot.inductionOn with
    | h z =>
      cases z with
      | inl a => rfl
      | inr z =>
        cases z with
        | inl iz => rfl
        | inr z =>
          cases z with
          | inl it =>
              change actualSurfaceStarGraphTree h 0 it.1 ⟨(1 - (0 : ℝ)) * (it.2 : ℝ), _⟩ =
                actualSurfaceStarGraphTree h 0 it.1 it.2
              simp only [sub_zero, one_mul]
          | inr iz => exact Fin.elim0 iz.1
  map_one_left q := by
    induction q using Quot.inductionOn with
    | h z =>
      cases z with
      | inl a => rfl
      | inr z =>
        cases z with
        | inl iz => rfl
        | inr z =>
          cases z with
          | inl it =>
              change actualSurfaceStarGraphTree h 0 it.1 ⟨(1 - (1 : ℝ)) * (it.2 : ℝ), _⟩ =
                actualSurfaceStarGraphVertex h 0
              have hzero : (⟨(1 - (1 : ℝ)) * (it.2 : ℝ), by simp⟩ : unitInterval) = 0 := by
                apply Subtype.ext
                simp
              rw [hzero]
              exact actualSurfaceStarGraphTree_root h 0 it.1
          | inr iz => exact Fin.elim0 iz.1

@[simp] theorem actualSurfaceStarGraphZeroBoundaryHomotopy_vertex (h : ℕ) (t : unitInterval) :
    actualSurfaceStarGraphZeroBoundaryHomotopy h (t, actualSurfaceStarGraphVertex h 0) =
      actualSurfaceStarGraphVertex h 0 := rfl

@[simp] theorem actualSurfaceStarGraphZeroBoundaryHomotopy_handle (h : ℕ) (t : unitInterval)
    (i : Fin h) (z : Circle) :
    actualSurfaceStarGraphZeroBoundaryHomotopy h (t, actualSurfaceStarGraphHandle h 0 i z) =
      actualSurfaceStarGraphHandle h 0 i z := rfl

def actualSurfaceStarGraphZeroBoundaryBouquetEquiv (h : ℕ) :
    ContinuousMap.HomotopyEquiv (ActualSurfaceStarGraph h 0) (ActualCircleBouquet h) where
  toFun := actualSurfaceStarGraphZeroBoundaryCollapse h
  invFun := actualSurfaceStarGraphZeroBoundaryInclusion h
  left_inv := ⟨(actualSurfaceStarGraphZeroBoundaryHomotopy h).symm⟩
  right_inv := ⟨(ContinuousMap.Homotopy.refl (ContinuousMap.id (ActualCircleBouquet h))).cast
    (actualSurfaceStarGraphZeroBoundaryCollapse_comp_inclusion h).symm rfl⟩

def actualSurfaceStarGraphZeroBoundaryH1Coordinates (h : ℕ) :
    H1Q (ActualSurfaceStarGraph h 0) ≃ₗ[ℚ] (Fin h → ℚ) :=
  (homotopyEquivH1LinearEquiv (actualSurfaceStarGraphZeroBoundaryBouquetEquiv h)).trans
    (actualCircleBouquetH1Coordinates h)

theorem actualSurfaceStarGraphZeroBoundaryH1_finrank (h : ℕ) :
    Module.finrank ℚ (H1Q (ActualSurfaceStarGraph h 0)) = h := by
  let e := actualSurfaceStarGraphZeroBoundaryH1Coordinates h
  simpa using e.finrank_eq

theorem actualSurfaceStarGraphZeroBoundary_hasGenus (g : ℕ) :
    HasHomologicalGenus (ActualSurfaceStarGraph (2 * g) 0) g :=
  ⟨actualSurfaceStarGraphZeroBoundaryH1Coordinates (2 * g)⟩


/-! Literal embedding of the retained quotient into the SAME original model.
The retraction already constructed from the physical closed arc supplies an
actual left inverse, not a postulated quotient injectivity certificate. -/

theorem actualDiscRetractionToRestrictedQuotient_comp_inclusion
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop)
    (s : Set Complex.ClosedUnitDisc)
    (R : C(Complex.ClosedUnitDisc, Complex.ClosedUnitDisc))
    (hmem : ∀ z, R z ∈ s) (hfix : ∀ z ∈ s, R z = z)
    (hr : ∀ a b, r a b → a ∈ s ∧ b ∈ s) :
    (actualDiscRetractionToRestrictedQuotient r s R hmem hfix hr).comp
      (actualDiscRestrictedQuotientInclusion r s) = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro q
  induction q using Quot.inductionOn with
  | h z =>
    change Quot.mk (actualDiscRestrictedRelation r s) ⟨R z.val, hmem z.val⟩ =
      Quot.mk (actualDiscRestrictedRelation r s) z
    exact congrArg (Quot.mk _) (Subtype.ext (hfix z.val z.2))

theorem actualDiscBoundaryArcRestrictedInclusion_injective (a b : ℝ)
    (hab : a ≤ b) (hlt : b - a < 1)
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop)
    (hr : ∀ x y, r x y → x ∈ actualDiscBoundaryArc a b ∧ y ∈ actualDiscBoundaryArc a b) :
    Function.Injective (actualDiscRestrictedQuotientInclusion r (actualDiscBoundaryArc a b)) := by
  obtain ⟨R, hmem, hfix⟩ := actualDiscClosedArc_exists_retraction
    (actualDiscBoundaryArc a b) (actualDiscBoundaryArc_isClosed a b) a b hab
    (actualDiscBoundaryArcHomeomorph a b hlt)
  apply Function.LeftInverse.injective (g := actualDiscRetractionToRestrictedQuotient r _ R hmem hfix hr)
  intro q
  exact congrArg (fun f => f q)
    (actualDiscRetractionToRestrictedQuotient_comp_inclusion r _ R hmem hfix hr)

def orientableActualWordInclusion (p n : ℕ) (hn : 0 < n) :
    C(Quot (ActualOrientableWordRel p n), Quot (OrientableRel p n)) :=
  (actualDiscRestrictedQuotientInclusion (OrientableRel p n) (orientableActualGapArc p n)).comp
    ⟨(orientableActualWordQuotientHomeomorph p n hn).symm,
      (orientableActualWordQuotientHomeomorph p n hn).symm.continuous⟩

def nonOrientableActualWordInclusion (p n : ℕ) (hn : 0 < n) :
    C(Quot (ActualNonOrientableWordRel p n), Quot (NonOrientableRel p n)) :=
  (actualDiscRestrictedQuotientInclusion (NonOrientableRel p n) (nonOrientableActualGapArc p n)).comp
    ⟨(nonOrientableActualWordQuotientHomeomorph p n hn).symm,
      (nonOrientableActualWordQuotientHomeomorph p n hn).symm.continuous⟩

@[simp] theorem orientableActualWordInclusion_mk (p n : ℕ) (hn : 0 < n)
    (x : ActualModelWordInterval (4 * (p : ℝ) + 3 * n)) :
    orientableActualWordInclusion p n hn (Quot.mk _ x) =
      Quot.mk (OrientableRel p n) (actualModelWordPoint _ x) := rfl

@[simp] theorem nonOrientableActualWordInclusion_mk (p n : ℕ) (hn : 0 < n)
    (x : ActualModelWordInterval (2 * (p : ℝ) + 3 * n)) :
    nonOrientableActualWordInclusion p n hn (Quot.mk _ x) =
      Quot.mk (NonOrientableRel p n) (actualModelWordPoint _ x) := rfl

theorem orientableActualWordInclusion_injective (p n : ℕ) (hn : 0 < n) :
    Function.Injective (orientableActualWordInclusion p n hn) := by
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hd : 3 ≤ 4 * (p : ℝ) + 3 * n := by nlinarith [(Nat.cast_nonneg p : 0 ≤ (p : ℝ))]
  have hb := actualDiscUnpairedGapArc_bounds _ hd
  exact (actualDiscBoundaryArcRestrictedInclusion_injective _ _ hb.1 hb.2 _
    (orientableRel_in_actualGapArc p n hn)).comp
      (orientableActualWordQuotientHomeomorph p n hn).symm.injective

theorem nonOrientableActualWordInclusion_injective (p n : ℕ) (hn : 0 < n) :
    Function.Injective (nonOrientableActualWordInclusion p n hn) := by
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hd : 3 ≤ 2 * (p : ℝ) + 3 * n := by nlinarith [(Nat.cast_nonneg p : 0 ≤ (p : ℝ))]
  have hb := actualDiscUnpairedGapArc_bounds _ hd
  exact (actualDiscBoundaryArcRestrictedInclusion_injective _ _ hb.1 hb.2 _
    (nonOrientableRel_in_actualGapArc p n hn)).comp
      (nonOrientableActualWordQuotientHomeomorph p n hn).symm.injective

/-! Actual finite closed-interval pasting for the retained physical word.
Closed segments include both corners; a neighbourhood-cover assumption would
be false here, so continuity uses the finite closed-cover theorem. -/

def actualFiniteClosedGlue {X : Type*} {Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {ι : Type*} [Finite ι]
    (S : ι → Set X) (φ : ∀ i, C(S i, Y))
    (hφ : ∀ i j x (hi : x ∈ S i) (hj : x ∈ S j), φ i ⟨x, hi⟩ = φ j ⟨x, hj⟩)
    (hcover : ⋃ i, S i = Set.univ) (hclosed : ∀ i, IsClosed (S i)) : C(X, Y) where
  toFun := Set.liftCover S (fun i => φ i) hφ hcover
  continuous_toFun := by
    apply (locallyFinite_of_finite S).continuous hcover hclosed
    intro i
    rw [continuousOn_iff_continuous_domRestrict]
    have he : (S i).domRestrict (Set.liftCover S (fun i => φ i) hφ hcover) = φ i := by
      funext x
      exact Set.liftCover_coe (f := fun i => φ i) (hf := hφ) (hS := hcover) x
    rw [he]
    exact (φ i).continuous

@[simp] theorem actualFiniteClosedGlue_at {X : Type*} {Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {ι : Type*} [Finite ι]
    (S : ι → Set X) (φ : ∀ i, C(S i, Y))
    (hφ : ∀ i j x (hi : x ∈ S i) (hj : x ∈ S j), φ i ⟨x, hi⟩ = φ j ⟨x, hj⟩)
    (hcover : ⋃ i, S i = Set.univ) (hclosed : ∀ i, IsClosed (S i))
    (i : ι) (x : S i) : actualFiniteClosedGlue S φ hφ hcover hclosed x.val = φ i x :=
  show Set.liftCover S (fun i => φ i) hφ hcover x.val = φ i x from
    Set.liftCover_coe (f := fun i => φ i) (hf := hφ) (hS := hcover) x

abbrev ActualClosedWordInterval (N : ℕ) := Set.Icc (-1 : ℝ) (N : ℝ)

def actualClosedWordSegment (N : ℕ) (i : Fin (N + 1)) : Set (ActualClosedWordInterval N) :=
  {x | (x : ℝ) ∈ Set.Icc ((i.val : ℝ) - 1) (i.val : ℝ)}

theorem actualClosedWordSegment_isClosed (N : ℕ) (i : Fin (N + 1)) :
    IsClosed (actualClosedWordSegment N i) :=
  isClosed_Icc.preimage continuous_subtype_val

theorem actualClosedWordSegment_cover (N : ℕ) :
    ⋃ i, actualClosedWordSegment N i = Set.univ := by
  have h : ∀ (N : ℕ) (x : ℝ), -1 ≤ x → x ≤ (N : ℝ) →
      ∃ i : ℕ, i ≤ N ∧ (i : ℝ) - 1 ≤ x ∧ x ≤ (i : ℝ) := by
    intro N
    induction N with
    | zero => intro x hlo hhi; exact ⟨0, le_rfl, by simpa using hlo, by simpa using hhi⟩
    | succ N ih =>
      intro x hlo hhi
      by_cases hx : x ≤ (N : ℝ)
      · obtain ⟨i, hi, hl, hu⟩ := ih x hlo hx
        exact ⟨i, Nat.le_succ_of_le hi, hl, hu⟩
      · refine ⟨N + 1, le_rfl, ?_, hhi⟩
        norm_num only [Nat.cast_add, Nat.cast_one]
        linarith
  apply Set.iUnion_eq_univ_iff.mpr
  intro x
  obtain ⟨i, hi, hl, hu⟩ := h N x x.2.1 x.2.2
  exact ⟨⟨i, by omega⟩, hl, hu⟩

def actualClosedWordSegmentCoordinates (N : ℕ) (i : Fin (N + 1)) :
    C(actualClosedWordSegment N i, unitInterval) where
  toFun x := ⟨(x.val : ℝ) - (i.val : ℝ) + 1, by
    have hx := x.2
    change (i.val : ℝ) - 1 ≤ (x.val : ℝ) ∧ (x.val : ℝ) ≤ (i.val : ℝ) at hx
    constructor <;> linarith⟩
  continuous_toFun :=
    ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const).add_const 1 |>.subtype_mk _

@[simp] theorem actualClosedWordSegmentCoordinates_val (N : ℕ) (i : Fin (N + 1))
    (x : actualClosedWordSegment N i) :
    ((actualClosedWordSegmentCoordinates N i x : unitInterval) : ℝ) =
      (x.val : ℝ) - (i.val : ℝ) + 1 := rfl


/-- Literal adjacent closed segments glue by their actual endpoint values. -/
theorem actualClosedWordSegments_compatible {X : Type*} [TopologicalSpace X]
    (N : ℕ) (P : Fin (N + 1) → C(unitInterval, X))
    (hlink : ∀ i j : Fin (N + 1), i.val + 1 = j.val → P i 1 = P j 0)
    (i j : Fin (N + 1)) (x : ActualClosedWordInterval N)
    (hi : x ∈ actualClosedWordSegment N i) (hj : x ∈ actualClosedWordSegment N j) :
    P i (actualClosedWordSegmentCoordinates N i ⟨x, hi⟩) =
      P j (actualClosedWordSegmentCoordinates N j ⟨x, hj⟩) := by
  change (i.val : ℝ) - 1 ≤ (x : ℝ) ∧ (x : ℝ) ≤ (i.val : ℝ) at hi
  change (j.val : ℝ) - 1 ≤ (x : ℝ) ∧ (x : ℝ) ≤ (j.val : ℝ) at hj
  by_cases he : i = j
  · subst j; rfl
  have hne : i.val ≠ j.val := fun h => he (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hleR : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hij
    have hleR' : (j.val : ℝ) ≤ (i.val : ℝ) + 1 := by linarith
    have hle : j.val ≤ i.val + 1 := by exact_mod_cast hleR'
    have he : i.val + 1 = j.val := by omega
    have hex : (x : ℝ) = i.val := by linarith
    have heR : (j.val : ℝ) = (i.val : ℝ) + 1 := by exact_mod_cast he.symm
    have hui : actualClosedWordSegmentCoordinates N i ⟨x, hi⟩ = 1 := by
      apply Subtype.ext; change (x : ℝ) - (i.val : ℝ) + 1 = 1; linarith
    have huj : actualClosedWordSegmentCoordinates N j ⟨x, hj⟩ = 0 := by
      apply Subtype.ext; change (x : ℝ) - (j.val : ℝ) + 1 = 0; linarith
    rw [hui, huj]
    exact hlink i j he
  · have hleR : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hji
    have hleR' : (i.val : ℝ) ≤ (j.val : ℝ) + 1 := by linarith
    have hle : i.val ≤ j.val + 1 := by exact_mod_cast hleR'
    have he : j.val + 1 = i.val := by omega
    have hex : (x : ℝ) = j.val := by linarith
    have heR : (i.val : ℝ) = (j.val : ℝ) + 1 := by exact_mod_cast he.symm
    have hui : actualClosedWordSegmentCoordinates N i ⟨x, hi⟩ = 0 := by
      apply Subtype.ext; change (x : ℝ) - (i.val : ℝ) + 1 = 0; linarith
    have huj : actualClosedWordSegmentCoordinates N j ⟨x, hj⟩ = 1 := by
      apply Subtype.ext; change (x : ℝ) - (j.val : ℝ) + 1 = 1; linarith
    rw [hui, huj]
    exact (hlink j i he).symm

def actualClosedWordConcatenation {X : Type*} [TopologicalSpace X]
    (N : ℕ) (P : Fin (N + 1) → C(unitInterval, X))
    (hlink : ∀ i j : Fin (N + 1), i.val + 1 = j.val → P i 1 = P j 0) :
    C(ActualClosedWordInterval N, X) :=
  actualFiniteClosedGlue (actualClosedWordSegment N)
    (fun i => (P i).comp (actualClosedWordSegmentCoordinates N i))
    (actualClosedWordSegments_compatible N P hlink)
    (actualClosedWordSegment_cover N) (actualClosedWordSegment_isClosed N)

def actualClosedWordSegmentPoint (N : ℕ) (i : Fin (N + 1)) (t : unitInterval) :
    ActualClosedWordInterval N :=
  ⟨(i.val : ℝ) - 1 + (t : ℝ), by
    have hi : (i.val : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have h0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    constructor <;> linarith [t.2.1, t.2.2]⟩

@[simp] theorem actualClosedWordConcatenation_segment {X : Type*} [TopologicalSpace X]
    (N : ℕ) (P : Fin (N + 1) → C(unitInterval, X))
    (hlink : ∀ i j : Fin (N + 1), i.val + 1 = j.val → P i 1 = P j 0)
    (i : Fin (N + 1)) (t : unitInterval) :
    actualClosedWordConcatenation N P hlink (actualClosedWordSegmentPoint N i t) = P i t := by
  have hm : actualClosedWordSegmentPoint N i t ∈ actualClosedWordSegment N i := by
    change (i.val : ℝ) - 1 ≤ (i.val : ℝ) - 1 + (t : ℝ) ∧
      (i.val : ℝ) - 1 + (t : ℝ) ≤ (i.val : ℝ)
    constructor <;> linarith [t.2.1, t.2.2]
  change actualFiniteClosedGlue _ _ _ _ _ _ = _
  rw [actualFiniteClosedGlue_at (i := i) (x := ⟨_, hm⟩)]
  change P i (actualClosedWordSegmentCoordinates N i ⟨_, hm⟩) = P i t
  congr 1
  apply Subtype.ext
  change (i.val : ℝ) - 1 + (t : ℝ) - (i.val : ℝ) + 1 = (t : ℝ)
  ring

/-- The actual closed unit path, with its equal endpoints, supplies a Circle map. -/
def actualClosedUnitClamp : C(ℝ, unitInterval) :=
  ⟨Set.projIcc 0 1 zero_le_one, continuous_projIcc⟩

@[simp] theorem actualClosedUnitClamp_zero : actualClosedUnitClamp 0 = (0 : unitInterval) := by
  apply Subtype.ext
  change max (0 : ℝ) (min 1 0) = 0
  norm_num

@[simp] theorem actualClosedUnitClamp_one : actualClosedUnitClamp 1 = (1 : unitInterval) := by
  apply Subtype.ext
  change max (0 : ℝ) (min 1 1) = 1
  norm_num

def circleOfClosedUnitParameter {X : Type*} [TopologicalSpace X]
    (P : C(unitInterval, X)) (hP : P 0 = P 1) : C(Circle, X) :=
  circleOfPeriodicParameter X (P.comp actualClosedUnitClamp) (by
    change P (actualClosedUnitClamp 0) = P (actualClosedUnitClamp 1)
    rw [actualClosedUnitClamp_zero, actualClosedUnitClamp_one]
    exact hP)

theorem positiveLoop_periodicCircle (t : unitInterval) :
    positiveLoop t = AddCircle.homeomorphCircle (T := (1 : ℝ)) (by norm_num)
      ((t : ℝ) : AddCircle (1 : ℝ)) := by
  rw [positiveLoop_apply, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
  congr 1
  ring

@[simp] theorem circleOfClosedUnitParameter_at {X : Type*} [TopologicalSpace X]
    (P : C(unitInterval, X)) (hP : P 0 = P 1) (t : unitInterval) :
    circleOfClosedUnitParameter P hP (positiveLoop t) = P t := by
  by_cases ht : (t : ℝ) < 1
  · unfold circleOfClosedUnitParameter
    rw [positiveLoop_periodicCircle, circleOfPeriodicParameter_at _ _ _ _ ⟨t.2.1, ht⟩]
    change P (Set.projIcc 0 1 zero_le_one t.val) = P t
    rw [Set.projIcc_val]
  · have he : t = 1 := by apply Subtype.ext; change (t : ℝ) = 1; linarith [t.2.2]
    subst t
    have he0 : positiveLoop (1 : unitInterval) = positiveLoop (0 : unitInterval) := by simp
    rw [he0]
    unfold circleOfClosedUnitParameter
    rw [positiveLoop_periodicCircle, circleOfPeriodicParameter_at _ _ _ _ (by norm_num)]
    change P (actualClosedUnitClamp 0) = P 1
    rw [actualClosedUnitClamp_zero]
    exact hP

theorem actualPositiveLoop_surjective : Function.Surjective positiveLoop := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  intro z
  let θ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) (by norm_num)).symm z
  let r := AddCircle.equivIco (1 : ℝ) 0 θ
  let t : unitInterval := ⟨(r : ℝ), r.2.1, by simpa using le_of_lt r.2.2⟩
  refine ⟨t, ?_⟩
  rw [positiveLoop_periodicCircle]
  have he : ((t : ℝ) : AddCircle (1 : ℝ)) = θ := by
    change ((AddCircle.equivIco (1 : ℝ) 0 θ : ℝ) : AddCircle (1 : ℝ)) = θ
    exact AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := θ)
  rw [he]
  exact (AddCircle.homeomorphCircle (T := (1 : ℝ)) (by norm_num)).apply_symm_apply z

/-- Actual consecutive handle blocks share the SAME original quotient root. -/
theorem orientableActualModelBlockStarts (p n i : ℕ) (hi : i ≤ p) :
    actualModelVertex (OrientableRel p n) (4 * p + 3 * n) (4 * (i : ℝ)) =
      actualModelVertex (OrientableRel p n) (4 * p + 3 * n) 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hi' : i < p := by omega
    have hc := (orientableHandleCorners p n ⟨i, hi'⟩).2.2.2
    have hr := ih (by omega)
    convert hc.trans hr using 1 <;> push_cast <;> congr 1 <;> ring

theorem nonOrientableActualModelBlockStarts (p n i : ℕ) (hi : i ≤ p) :
    actualModelVertex (NonOrientableRel p n) (2 * p + 3 * n) (2 * (i : ℝ)) =
      actualModelVertex (NonOrientableRel p n) (2 * p + 3 * n) 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hi' : i < p := by omega
    have hc := (nonOrientableHandleCorners p n ⟨i, hi'⟩).2
    have hr := ih (by omega)
    convert hc.trans hr using 1 <;> push_cast <;> congr 1 <;> ring


/-! The literal one-boundary word traverses c0 backwards, every original
handle edge with its written direction, then c0 forwards. This constructs the
actual continuous map on every closed segment; quotient descent is separate. -/

def actualSingleBoundaryWordCoordinates (k p : ℕ) :
    ActualModelWordInterval ((k : ℝ) * p + 3 * ((1 : ℕ) : ℝ)) ≃ₜ ActualClosedWordInterval (k * p + 1) :=
  Homeomorph.setCongr (by
    unfold ActualModelWordInterval ActualClosedWordInterval
    congr 1
    push_cast
    ring)

@[simp] theorem actualSingleBoundaryWordCoordinates_val (k p : ℕ)
    (x : ActualModelWordInterval ((k : ℝ) * p + 3 * ((1 : ℕ) : ℝ))) :
    ((actualSingleBoundaryWordCoordinates k p x : ActualClosedWordInterval (k * p + 1)) : ℝ) = x := rfl

@[simp] theorem actualSingleBoundaryWordCoordinates_symm_val (k p : ℕ)
    (x : ActualClosedWordInterval (k * p + 1)) :
    (((actualSingleBoundaryWordCoordinates k p).symm x :
      ActualModelWordInterval ((k : ℝ) * p + 3 * ((1 : ℕ) : ℝ))) : ℝ) = x := by
  have h := actualSingleBoundaryWordCoordinates_val k p
    ((actualSingleBoundaryWordCoordinates k p).symm x)
  rw [(actualSingleBoundaryWordCoordinates k p).apply_symm_apply] at h
  exact h.symm

def actualUnitIntervalReverse : C(unitInterval, unitInterval) :=
  ⟨unitInterval.symm, unitInterval.continuous_symm⟩

def actualOrientableSingleBoundaryWordPiece (p : ℕ) (j : Fin (4 * p + 1 + 1)) :
    C(unitInterval, ActualSurfaceStarGraph (2 * p) 0) :=
  if hz : j.val = 0 then
    (actualSurfaceStarGraphTree (2 * p) 0 0).comp actualUnitIntervalReverse
  else if ht : j.val = 4 * p + 1 then
    actualSurfaceStarGraphTree (2 * p) 0 0
  else
    let i : Fin (2 * p) := ⟨2 * ((j.val - 1) / 4) + (j.val - 1) % 2, by
      have hj : j.val - 1 < 4 * p := by omega
      have hm : (j.val - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
      omega⟩
    (actualSurfaceStarGraphHandle (2 * p) 0 i).comp
      (if (j.val - 1) % 4 < 2 then positiveLoop.toContinuousMap
       else positiveLoop.symm.toContinuousMap)

def actualNonOrientableSingleBoundaryWordPiece (p : ℕ) (j : Fin (2 * p + 1 + 1)) :
    C(unitInterval, ActualSurfaceStarGraph p 0) :=
  if hz : j.val = 0 then
    (actualSurfaceStarGraphTree p 0 0).comp actualUnitIntervalReverse
  else if ht : j.val = 2 * p + 1 then
    actualSurfaceStarGraphTree p 0 0
  else
    let i : Fin p := ⟨(j.val - 1) / 2, by
      have hj : j.val - 1 < 2 * p := by omega
      omega⟩
    (actualSurfaceStarGraphHandle p 0 i).comp positiveLoop.toContinuousMap

/-- Every nonfinal orientable piece ends at the generated actual graph root. -/
theorem actualOrientableSingleBoundaryWordPiece_target (p : ℕ) (j : Fin (4 * p + 1 + 1))
    (hj : j.val ≠ 4 * p + 1) :
    actualOrientableSingleBoundaryWordPiece p j 1 = actualSurfaceStarGraphVertex (2 * p) 0 := by
  by_cases hz : j.val = 0
  · simp [actualOrientableSingleBoundaryWordPiece, hz, ContinuousMap.comp_apply,
      actualUnitIntervalReverse, unitInterval.symm_one]
  · simp only [actualOrientableSingleBoundaryWordPiece, dif_neg hz, dif_neg hj]
    split_ifs <;> simp [ContinuousMap.comp_apply]

/-- Every noninitial orientable piece starts at that SAME root. -/
theorem actualOrientableSingleBoundaryWordPiece_source (p : ℕ) (j : Fin (4 * p + 1 + 1))
    (hj : j.val ≠ 0) :
    actualOrientableSingleBoundaryWordPiece p j 0 = actualSurfaceStarGraphVertex (2 * p) 0 := by
  unfold actualOrientableSingleBoundaryWordPiece
  split_ifs with hz ht hdir
  · exact (hj hz).elim
  · simp
  · simp [ContinuousMap.comp_apply]
  · simp [ContinuousMap.comp_apply]

theorem actualNonOrientableSingleBoundaryWordPiece_target (p : ℕ) (j : Fin (2 * p + 1 + 1))
    (hj : j.val ≠ 2 * p + 1) :
    actualNonOrientableSingleBoundaryWordPiece p j 1 = actualSurfaceStarGraphVertex p 0 := by
  by_cases hz : j.val = 0
  · simp [actualNonOrientableSingleBoundaryWordPiece, hz, ContinuousMap.comp_apply,
      actualUnitIntervalReverse, unitInterval.symm_one]
  · simp [actualNonOrientableSingleBoundaryWordPiece, hz, hj, ContinuousMap.comp_apply]

theorem actualNonOrientableSingleBoundaryWordPiece_source (p : ℕ) (j : Fin (2 * p + 1 + 1))
    (hj : j.val ≠ 0) :
    actualNonOrientableSingleBoundaryWordPiece p j 0 = actualSurfaceStarGraphVertex p 0 := by
  unfold actualNonOrientableSingleBoundaryWordPiece
  split_ifs with hz ht
  · exact (hj hz).elim
  · simp
  · simp [ContinuousMap.comp_apply]

theorem actualOrientableSingleBoundaryWordPiece_link (p : ℕ)
    (i j : Fin (4 * p + 1 + 1)) (hij : i.val + 1 = j.val) :
    actualOrientableSingleBoundaryWordPiece p i 1 = actualOrientableSingleBoundaryWordPiece p j 0 := by
  rw [actualOrientableSingleBoundaryWordPiece_target p i (by omega),
    actualOrientableSingleBoundaryWordPiece_source p j (by omega)]

theorem actualNonOrientableSingleBoundaryWordPiece_link (p : ℕ)
    (i j : Fin (2 * p + 1 + 1)) (hij : i.val + 1 = j.val) :
    actualNonOrientableSingleBoundaryWordPiece p i 1 = actualNonOrientableSingleBoundaryWordPiece p j 0 := by
  rw [actualNonOrientableSingleBoundaryWordPiece_target p i (by omega),
    actualNonOrientableSingleBoundaryWordPiece_source p j (by omega)]

def actualOrientableSingleBoundaryWordMap (p : ℕ) :
    C(ActualModelWordInterval (4 * (p : ℝ) + 3 * ((1 : ℕ) : ℝ)), ActualSurfaceStarGraph (2 * p) 0) :=
  (actualClosedWordConcatenation (4 * p + 1)
    (actualOrientableSingleBoundaryWordPiece p) (actualOrientableSingleBoundaryWordPiece_link p)).comp
    ⟨actualSingleBoundaryWordCoordinates 4 p, (actualSingleBoundaryWordCoordinates 4 p).continuous⟩

def actualNonOrientableSingleBoundaryWordMap (p : ℕ) :
    C(ActualModelWordInterval (2 * (p : ℝ) + 3 * ((1 : ℕ) : ℝ)), ActualSurfaceStarGraph p 0) :=
  (actualClosedWordConcatenation (2 * p + 1)
    (actualNonOrientableSingleBoundaryWordPiece p) (actualNonOrientableSingleBoundaryWordPiece_link p)).comp
    ⟨actualSingleBoundaryWordCoordinates 2 p, (actualSingleBoundaryWordCoordinates 2 p).continuous⟩

/-- Every closed segment, including both corners, obeys the actual path formula. -/
@[simp] theorem actualOrientableSingleBoundaryWordMap_segment (p : ℕ)
    (j : Fin (4 * p + 1 + 1)) (t : unitInterval) :
    actualOrientableSingleBoundaryWordMap p
      ((actualSingleBoundaryWordCoordinates 4 p).symm (actualClosedWordSegmentPoint _ j t)) =
      actualOrientableSingleBoundaryWordPiece p j t := by
  simp [actualOrientableSingleBoundaryWordMap]

@[simp] theorem actualNonOrientableSingleBoundaryWordMap_segment (p : ℕ)
    (j : Fin (2 * p + 1 + 1)) (t : unitInterval) :
    actualNonOrientableSingleBoundaryWordMap p
      ((actualSingleBoundaryWordCoordinates 2 p).symm (actualClosedWordSegmentPoint _ j t)) =
      actualNonOrientableSingleBoundaryWordPiece p j t := by
  simp [actualNonOrientableSingleBoundaryWordMap]


/-- Literal orientable handle block values retain both reversed paired copies. -/
theorem actualOrientableSingleBoundaryWordPiece_handle (p : ℕ) (i : Fin p)
    (q : Fin 4) (t : unitInterval) :
    actualOrientableSingleBoundaryWordPiece p ⟨4 * i.val + q.val + 1, by omega⟩ t =
      actualSurfaceStarGraphHandle (2 * p) 0 ⟨2 * i.val + q.val % 2, by
        have hm : q.val % 2 < 2 := Nat.mod_lt _ (by omega)
        omega⟩ (if q.val < 2 then positiveLoop t else positiveLoop.symm t) := by
  have hz : 4 * i.val + q.val + 1 ≠ 0 := by omega
  have ht : 4 * i.val + q.val + 1 ≠ 4 * p + 1 := by omega
  have hm : (4 * i.val + q.val + 1 - 1) % 4 = q.val := by omega
  unfold actualOrientableSingleBoundaryWordPiece
  simp only [Fin.val_mk, dif_neg hz, dif_neg ht, ContinuousMap.comp_apply]
  rw [hm]
  have he : 2 * ((4 * i.val + q.val + 1 - 1) / 4) +
      (4 * i.val + q.val + 1 - 1) % 2 = 2 * i.val + q.val % 2 := by omega
  simp only [he]
  split_ifs <;> rfl

/-- Both nonorientable handle copies have the SAME parameter direction. -/
theorem actualNonOrientableSingleBoundaryWordPiece_handle (p : ℕ) (i : Fin p)
    (q : Fin 2) (t : unitInterval) :
    actualNonOrientableSingleBoundaryWordPiece p ⟨2 * i.val + q.val + 1, by omega⟩ t =
      actualSurfaceStarGraphHandle p 0 i (positiveLoop t) := by
  have hz : 2 * i.val + q.val + 1 ≠ 0 := by omega
  have ht : 2 * i.val + q.val + 1 ≠ 2 * p + 1 := by omega
  have he : (2 * i.val + q.val + 1 - 1) / 2 = i.val := by omega
  unfold actualNonOrientableSingleBoundaryWordPiece
  simp only [Fin.val_mk, dif_neg hz, dif_neg ht, ContinuousMap.comp_apply, he]
  rfl

theorem actualOrientableSingleBoundaryWordMap_aFirst (p : ℕ) (i : Fin p) (t : unitInterval) :
    actualOrientableSingleBoundaryWordMap p (actualOrientableWordAFirst p 1 (by omega) i t) =
      actualSurfaceStarGraphHandle (2 * p) 0 ⟨2 * i.val, by omega⟩ (positiveLoop t) := by
  have he : actualOrientableWordAFirst p 1 (by omega) i t =
      (actualSingleBoundaryWordCoordinates 4 p).symm
        (actualClosedWordSegmentPoint _ ⟨4 * i.val + 1, by omega⟩ t) := by
    apply Subtype.ext
    change 4 * (i.val : ℝ) + (t : ℝ) = ((4 * i.val + 1 : ℕ) : ℝ) - 1 + (t : ℝ)
    push_cast; ring
  rw [he, actualOrientableSingleBoundaryWordMap_segment]
  simpa using actualOrientableSingleBoundaryWordPiece_handle p i ⟨0, by omega⟩ t

theorem actualOrientableSingleBoundaryWordMap_aSecond (p : ℕ) (i : Fin p) (t : unitInterval) :
    actualOrientableSingleBoundaryWordMap p (actualOrientableWordASecond p 1 (by omega) i t) =
      actualSurfaceStarGraphHandle (2 * p) 0 ⟨2 * i.val, by omega⟩ (positiveLoop t) := by
  have he : actualOrientableWordASecond p 1 (by omega) i t =
      (actualSingleBoundaryWordCoordinates 4 p).symm
        (actualClosedWordSegmentPoint _ ⟨4 * i.val + 3, by omega⟩ (unitInterval.symm t)) := by
    apply Subtype.ext
    change 4 * (i.val : ℝ) + (3 - (t : ℝ)) =
      ((4 * i.val + 3 : ℕ) : ℝ) - 1 + (1 - (t : ℝ))
    push_cast; ring
  rw [he, actualOrientableSingleBoundaryWordMap_segment]
  simpa [Nat.add_assoc, Path.symm_apply] using
    actualOrientableSingleBoundaryWordPiece_handle p i ⟨2, by omega⟩ (unitInterval.symm t)

theorem actualOrientableSingleBoundaryWordMap_bFirst (p : ℕ) (i : Fin p) (t : unitInterval) :
    actualOrientableSingleBoundaryWordMap p (actualOrientableWordBFirst p 1 (by omega) i t) =
      actualSurfaceStarGraphHandle (2 * p) 0 ⟨2 * i.val + 1, by omega⟩ (positiveLoop t) := by
  have he : actualOrientableWordBFirst p 1 (by omega) i t =
      (actualSingleBoundaryWordCoordinates 4 p).symm
        (actualClosedWordSegmentPoint _ ⟨4 * i.val + 2, by omega⟩ t) := by
    apply Subtype.ext
    change 4 * (i.val : ℝ) + (1 + (t : ℝ)) = ((4 * i.val + 2 : ℕ) : ℝ) - 1 + (t : ℝ)
    push_cast; ring
  rw [he, actualOrientableSingleBoundaryWordMap_segment]
  simpa [Nat.add_assoc] using actualOrientableSingleBoundaryWordPiece_handle p i ⟨1, by omega⟩ t

theorem actualOrientableSingleBoundaryWordMap_bSecond (p : ℕ) (i : Fin p) (t : unitInterval) :
    actualOrientableSingleBoundaryWordMap p (actualOrientableWordBSecond p 1 (by omega) i t) =
      actualSurfaceStarGraphHandle (2 * p) 0 ⟨2 * i.val + 1, by omega⟩ (positiveLoop t) := by
  have he : actualOrientableWordBSecond p 1 (by omega) i t =
      (actualSingleBoundaryWordCoordinates 4 p).symm
        (actualClosedWordSegmentPoint _ ⟨4 * i.val + 4, by omega⟩ (unitInterval.symm t)) := by
    apply Subtype.ext
    change 4 * (i.val : ℝ) + (4 - (t : ℝ)) =
      ((4 * i.val + 4 : ℕ) : ℝ) - 1 + (1 - (t : ℝ))
    push_cast; ring
  rw [he, actualOrientableSingleBoundaryWordMap_segment]
  simpa [Nat.add_assoc, Path.symm_apply] using
    actualOrientableSingleBoundaryWordPiece_handle p i ⟨3, by omega⟩ (unitInterval.symm t)

theorem actualNonOrientableSingleBoundaryWordMap_aFirst (p : ℕ) (i : Fin p) (t : unitInterval) :
    actualNonOrientableSingleBoundaryWordMap p (actualNonOrientableWordAFirst p 1 (by omega) i t) =
      actualSurfaceStarGraphHandle p 0 i (positiveLoop t) := by
  have he : actualNonOrientableWordAFirst p 1 (by omega) i t =
      (actualSingleBoundaryWordCoordinates 2 p).symm
        (actualClosedWordSegmentPoint _ ⟨2 * i.val + 1, by omega⟩ t) := by
    apply Subtype.ext
    change 2 * (i.val : ℝ) + (t : ℝ) = ((2 * i.val + 1 : ℕ) : ℝ) - 1 + (t : ℝ)
    push_cast; ring
  rw [he, actualNonOrientableSingleBoundaryWordMap_segment]
  simpa using actualNonOrientableSingleBoundaryWordPiece_handle p i ⟨0, by omega⟩ t

theorem actualNonOrientableSingleBoundaryWordMap_aSecond (p : ℕ) (i : Fin p) (t : unitInterval) :
    actualNonOrientableSingleBoundaryWordMap p (actualNonOrientableWordASecond p 1 (by omega) i t) =
      actualSurfaceStarGraphHandle p 0 i (positiveLoop t) := by
  have he : actualNonOrientableWordASecond p 1 (by omega) i t =
      (actualSingleBoundaryWordCoordinates 2 p).symm
        (actualClosedWordSegmentPoint _ ⟨2 * i.val + 2, by omega⟩ t) := by
    apply Subtype.ext
    change 2 * (i.val : ℝ) + (1 + (t : ℝ)) = ((2 * i.val + 2 : ℕ) : ℝ) - 1 + (t : ℝ)
    push_cast; ring
  rw [he, actualNonOrientableSingleBoundaryWordMap_segment]
  simpa [Nat.add_assoc] using actualNonOrientableSingleBoundaryWordPiece_handle p i ⟨1, by omega⟩ t

theorem actualOrientableSingleBoundaryWordMap_cFirst (p : ℕ) (t : unitInterval) :
    actualOrientableSingleBoundaryWordMap p (actualModelWordCFirstAt 4 p 1 (by omega) 0 t) =
      actualSurfaceStarGraphTree (2 * p) 0 0 t := by
  have he : actualModelWordCFirstAt 4 p 1 (by omega) 0 t =
      (actualSingleBoundaryWordCoordinates 4 p).symm
        (actualClosedWordSegmentPoint _ 0 (unitInterval.symm t)) := by
    apply Subtype.ext
    rw [actualSingleBoundaryWordCoordinates_symm_val]
    norm_num [actualModelWordCFirstAt, actualModelWordCFirst,
      actualClosedWordSegmentPoint, unitInterval.symm] <;> ring
  rw [he, actualOrientableSingleBoundaryWordMap_segment]
  simp [actualOrientableSingleBoundaryWordPiece, ContinuousMap.comp_apply, actualUnitIntervalReverse]

theorem actualOrientableSingleBoundaryWordMap_cSecond (p : ℕ) (t : unitInterval) :
    actualOrientableSingleBoundaryWordMap p (actualModelWordCSecondAt 4 p 1 (by omega) 0 t) =
      actualSurfaceStarGraphTree (2 * p) 0 0 t := by
  have he : actualModelWordCSecondAt 4 p 1 (by omega) 0 t =
      (actualSingleBoundaryWordCoordinates 4 p).symm
        (actualClosedWordSegmentPoint _ ⟨4 * p + 1, by omega⟩ t) := by
    apply Subtype.ext
    rw [actualSingleBoundaryWordCoordinates_symm_val]
    norm_num [actualModelWordCSecondAt, actualModelWordCSecond,
      actualClosedWordSegmentPoint] <;> ring
  rw [he, actualOrientableSingleBoundaryWordMap_segment]
  simp [actualOrientableSingleBoundaryWordPiece, show 4 * p + 1 ≠ 0 by omega]

theorem actualNonOrientableSingleBoundaryWordMap_cFirst (p : ℕ) (t : unitInterval) :
    actualNonOrientableSingleBoundaryWordMap p (actualModelWordCFirstAt 2 p 1 (by omega) 0 t) =
      actualSurfaceStarGraphTree p 0 0 t := by
  have he : actualModelWordCFirstAt 2 p 1 (by omega) 0 t =
      (actualSingleBoundaryWordCoordinates 2 p).symm
        (actualClosedWordSegmentPoint _ 0 (unitInterval.symm t)) := by
    apply Subtype.ext
    rw [actualSingleBoundaryWordCoordinates_symm_val]
    norm_num [actualModelWordCFirstAt, actualModelWordCFirst,
      actualClosedWordSegmentPoint, unitInterval.symm] <;> ring
  rw [he, actualNonOrientableSingleBoundaryWordMap_segment]
  simp [actualNonOrientableSingleBoundaryWordPiece, ContinuousMap.comp_apply, actualUnitIntervalReverse]

theorem actualNonOrientableSingleBoundaryWordMap_cSecond (p : ℕ) (t : unitInterval) :
    actualNonOrientableSingleBoundaryWordMap p (actualModelWordCSecondAt 2 p 1 (by omega) 0 t) =
      actualSurfaceStarGraphTree p 0 0 t := by
  have he : actualModelWordCSecondAt 2 p 1 (by omega) 0 t =
      (actualSingleBoundaryWordCoordinates 2 p).symm
        (actualClosedWordSegmentPoint _ ⟨2 * p + 1, by omega⟩ t) := by
    apply Subtype.ext
    rw [actualSingleBoundaryWordCoordinates_symm_val]
    norm_num [actualModelWordCSecondAt, actualModelWordCSecond,
      actualClosedWordSegmentPoint] <;> ring
  rw [he, actualNonOrientableSingleBoundaryWordMap_segment]
  simp [actualNonOrientableSingleBoundaryWordPiece, show 2 * p + 1 ≠ 0 by omega]

/-- ALL original one-boundary primitives, including endpoints, are discharged. -/
theorem actualOrientableSingleBoundaryWordMap_respects (p : ℕ)
    (x y : ActualModelWordInterval (4 * (p : ℝ) + 3 * ((1 : ℕ) : ℝ))) (h : ActualOrientableWordRel p 1 x y) :
    actualOrientableSingleBoundaryWordMap p x = actualOrientableSingleBoundaryWordMap p y := by
  rcases (actualOrientableWordRel_iff_linear p 1 (by omega) x y).mp h with h | h | h
  · rcases h with ⟨t, i, rfl, rfl⟩
    rw [actualOrientableSingleBoundaryWordMap_aFirst, actualOrientableSingleBoundaryWordMap_aSecond]
  · rcases h with ⟨t, i, rfl, rfl⟩
    rw [actualOrientableSingleBoundaryWordMap_bFirst, actualOrientableSingleBoundaryWordMap_bSecond]
  · rcases h with ⟨t, i, rfl, rfl⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rw [actualOrientableSingleBoundaryWordMap_cFirst, actualOrientableSingleBoundaryWordMap_cSecond]

theorem actualNonOrientableSingleBoundaryWordMap_respects (p : ℕ)
    (x y : ActualModelWordInterval (2 * (p : ℝ) + 3 * ((1 : ℕ) : ℝ))) (h : ActualNonOrientableWordRel p 1 x y) :
    actualNonOrientableSingleBoundaryWordMap p x = actualNonOrientableSingleBoundaryWordMap p y := by
  rcases (actualNonOrientableWordRel_iff_linear p 1 (by omega) x y).mp h with h | h
  · rcases h with ⟨t, i, rfl, rfl⟩
    rw [actualNonOrientableSingleBoundaryWordMap_aFirst, actualNonOrientableSingleBoundaryWordMap_aSecond]
  · rcases h with ⟨t, i, rfl, rfl⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rw [actualNonOrientableSingleBoundaryWordMap_cFirst, actualNonOrientableSingleBoundaryWordMap_cSecond]

def actualOrientableSingleBoundaryWordQuotientMap (p : ℕ) :
    C(Quot (ActualOrientableWordRel p 1), ActualSurfaceStarGraph (2 * p) 0) where
  toFun := Quot.lift (actualOrientableSingleBoundaryWordMap p)
    (actualOrientableSingleBoundaryWordMap_respects p)
  continuous_toFun := continuous_quot_lift _ (actualOrientableSingleBoundaryWordMap p).continuous

def actualNonOrientableSingleBoundaryWordQuotientMap (p : ℕ) :
    C(Quot (ActualNonOrientableWordRel p 1), ActualSurfaceStarGraph p 0) where
  toFun := Quot.lift (actualNonOrientableSingleBoundaryWordMap p)
    (actualNonOrientableSingleBoundaryWordMap_respects p)
  continuous_toFun := continuous_quot_lift _ (actualNonOrientableSingleBoundaryWordMap p).continuous

@[simp] theorem actualOrientableSingleBoundaryWordQuotientMap_mk (p : ℕ)
    (x : ActualModelWordInterval (4 * (p : ℝ) + 3 * ((1 : ℕ) : ℝ))) :
    actualOrientableSingleBoundaryWordQuotientMap p (Quot.mk _ x) =
      actualOrientableSingleBoundaryWordMap p x := rfl

@[simp] theorem actualNonOrientableSingleBoundaryWordQuotientMap_mk (p : ℕ)
    (x : ActualModelWordInterval (2 * (p : ℝ) + 3 * ((1 : ℕ) : ℝ))) :
    actualNonOrientableSingleBoundaryWordQuotientMap p (Quot.mk _ x) =
      actualNonOrientableSingleBoundaryWordMap p x := rfl


/-! Actual maps back from the star graph are generated from the original
closed word curves. The generic quotient map-out uses only the universal
property; each endpoint condition is proved for these particular curves. -/

def actualStarGraphZeroBoundaryMapOut {X : Type*} [TopologicalSpace X] (h : ℕ)
    (v : X) (H : Fin h → C(Circle, X)) (T : C(unitInterval, X))
    (hH : ∀ i, H i 1 = v) (hT : T 0 = v) : C(ActualSurfaceStarGraph h 0, X) where
  toFun := Quot.lift (Sum.elim (fun _ => v)
    (Sum.elim (fun iz => H iz.1 iz.2) (Sum.elim (fun jt => T jt.2) (fun _ => v)))) (by
      intro x y hxy
      cases hxy with
      | handleRoot i => exact hH i
      | treeRoot i => exact hT
      | boundaryTip i => exact Fin.elim0 i)
  continuous_toFun := continuous_quot_lift _ (continuous_const.sumElim
    ((⟨H, continuous_of_discreteTopology⟩ : C(Fin h, C(Circle, X))).uncurry.continuous.sumElim
      ((T.continuous.comp continuous_snd).sumElim continuous_const)))

@[simp] theorem actualStarGraphZeroBoundaryMapOut_vertex {X : Type*} [TopologicalSpace X]
    (h : ℕ) (v : X) (H : Fin h → C(Circle, X)) (T : C(unitInterval, X))
    (hH : ∀ i, H i 1 = v) (hT : T 0 = v) :
    actualStarGraphZeroBoundaryMapOut h v H T hH hT (actualSurfaceStarGraphVertex h 0) = v := rfl

@[simp] theorem actualStarGraphZeroBoundaryMapOut_handle {X : Type*} [TopologicalSpace X]
    (h : ℕ) (v : X) (H : Fin h → C(Circle, X)) (T : C(unitInterval, X))
    (hH : ∀ i, H i 1 = v) (hT : T 0 = v) (i : Fin h) (z : Circle) :
    actualStarGraphZeroBoundaryMapOut h v H T hH hT (actualSurfaceStarGraphHandle h 0 i z) = H i z := rfl

@[simp] theorem actualStarGraphZeroBoundaryMapOut_tree {X : Type*} [TopologicalSpace X]
    (h : ℕ) (v : X) (H : Fin h → C(Circle, X)) (T : C(unitInterval, X))
    (hH : ∀ i, H i 1 = v) (hT : T 0 = v) (i : Fin 1) (t : unitInterval) :
    actualStarGraphZeroBoundaryMapOut h v H T hH hT (actualSurfaceStarGraphTree h 0 i t) = T t := rfl

def actualOrientableSingleBoundaryWordRoot (p : ℕ) : Quot (ActualOrientableWordRel p 1) :=
  Quot.mk _ ⟨0, by
    norm_num only [Nat.cast_one, mul_one]
    constructor <;> nlinarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]⟩

def actualNonOrientableSingleBoundaryWordRoot (p : ℕ) : Quot (ActualNonOrientableWordRel p 1) :=
  Quot.mk _ ⟨0, by
    norm_num only [Nat.cast_one, mul_one]
    constructor <;> nlinarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]⟩

/-- The actual positive first copy of each original a/b handle. -/
def actualOrientableSingleBoundaryHandleWordParameter (p : ℕ) (i : Fin (2 * p)) :
    C(unitInterval, Quot (ActualOrientableWordRel p 1)) where
  toFun t := Quot.mk _ ⟨4 * ((i.val / 2 : ℕ) : ℝ) + ((i.val % 2 : ℕ) : ℝ) + (t : ℝ), by
    have hi : ((i.val / 2 : ℕ) : ℝ) + 1 ≤ (p : ℝ) := by
      exact_mod_cast (show i.val / 2 + 1 ≤ p by omega)
    have hi0 : (0 : ℝ) ≤ (i.val / 2 : ℕ) := Nat.cast_nonneg _
    have hm0 : (0 : ℝ) ≤ (i.val % 2 : ℕ) := Nat.cast_nonneg _
    have hm1 : ((i.val % 2 : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast (show i.val % 2 ≤ 1 by have := Nat.mod_lt i.val (by omega : 0 < 2); omega)
    norm_num only [Nat.cast_one, mul_one]
    constructor <;> nlinarith [t.2.1, t.2.2]⟩
  continuous_toFun := continuous_quot_mk.comp (by apply Continuous.subtype_mk; fun_prop)

def actualNonOrientableSingleBoundaryHandleWordParameter (p : ℕ) (i : Fin p) :
    C(unitInterval, Quot (ActualNonOrientableWordRel p 1)) where
  toFun t := Quot.mk _ ⟨2 * (i.val : ℝ) + (t : ℝ), by
    have hi : (i.val : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    norm_num only [Nat.cast_one, mul_one]
    constructor <;> nlinarith [t.2.1, t.2.2]⟩
  continuous_toFun := continuous_quot_mk.comp (by apply Continuous.subtype_mk; fun_prop)

theorem actualOrientableSingleBoundaryHandleWordParameter_source (p : ℕ) (i : Fin (2 * p)) :
    actualOrientableSingleBoundaryHandleWordParameter p i 0 = actualOrientableSingleBoundaryWordRoot p := by
  apply orientableActualWordInclusion_injective p 1 (by omega)
  change actualModelVertex (OrientableRel p 1) (4 * p + 3 * (1 : ℕ))
    (4 * ((i.val / 2 : ℕ) : ℝ) + ((i.val % 2 : ℕ) : ℝ) + 0) =
      actualModelVertex (OrientableRel p 1) (4 * p + 3 * (1 : ℕ)) 0
  rw [add_zero]
  have hb := orientableActualModelBlockStarts p 1 (i.val / 2) (by omega)
  have hc := orientableHandleCorners p 1 ⟨i.val / 2, by omega⟩
  by_cases hm : i.val % 2 = 0
  · simpa only [hm, Nat.cast_zero, add_zero] using hb
  · have hm1 : i.val % 2 = 1 := by have := Nat.mod_lt i.val (by omega : 0 < 2); omega
    simpa only [hm1, Nat.cast_one] using hc.1.trans hb

theorem actualOrientableSingleBoundaryHandleWordParameter_target (p : ℕ) (i : Fin (2 * p)) :
    actualOrientableSingleBoundaryHandleWordParameter p i 1 = actualOrientableSingleBoundaryWordRoot p := by
  apply orientableActualWordInclusion_injective p 1 (by omega)
  change actualModelVertex (OrientableRel p 1) (4 * p + 3 * (1 : ℕ))
    (4 * ((i.val / 2 : ℕ) : ℝ) + ((i.val % 2 : ℕ) : ℝ) + 1) =
      actualModelVertex (OrientableRel p 1) (4 * p + 3 * (1 : ℕ)) 0
  have hb := orientableActualModelBlockStarts p 1 (i.val / 2) (by omega)
  have hc := orientableHandleCorners p 1 ⟨i.val / 2, by omega⟩
  by_cases hm : i.val % 2 = 0
  · simpa only [hm, Nat.cast_zero, add_zero] using hc.1.trans hb
  · have hm1 : i.val % 2 = 1 := by have := Nat.mod_lt i.val (by omega : 0 < 2); omega
    simpa only [hm1, Nat.cast_one, add_assoc, one_add_one_eq_two] using hc.2.1.trans hb

theorem actualNonOrientableSingleBoundaryHandleWordParameter_source (p : ℕ) (i : Fin p) :
    actualNonOrientableSingleBoundaryHandleWordParameter p i 0 = actualNonOrientableSingleBoundaryWordRoot p := by
  apply nonOrientableActualWordInclusion_injective p 1 (by omega)
  change actualModelVertex (NonOrientableRel p 1) (2 * p + 3 * (1 : ℕ)) (2 * (i.val : ℝ) + 0) =
    actualModelVertex (NonOrientableRel p 1) (2 * p + 3 * (1 : ℕ)) 0
  simpa only [add_zero] using nonOrientableActualModelBlockStarts p 1 i.val (Nat.le_of_lt i.isLt)

theorem actualNonOrientableSingleBoundaryHandleWordParameter_target (p : ℕ) (i : Fin p) :
    actualNonOrientableSingleBoundaryHandleWordParameter p i 1 = actualNonOrientableSingleBoundaryWordRoot p := by
  apply nonOrientableActualWordInclusion_injective p 1 (by omega)
  change actualModelVertex (NonOrientableRel p 1) (2 * p + 3 * (1 : ℕ)) (2 * (i.val : ℝ) + 1) =
    actualModelVertex (NonOrientableRel p 1) (2 * p + 3 * (1 : ℕ)) 0
  exact (nonOrientableHandleCorners p 1 i).1.trans
    (nonOrientableActualModelBlockStarts p 1 i.val (Nat.le_of_lt i.isLt))

def actualOrientableSingleBoundaryHandleWordCircle (p : ℕ) (i : Fin (2 * p)) :
    C(Circle, Quot (ActualOrientableWordRel p 1)) :=
  circleOfClosedUnitParameter (actualOrientableSingleBoundaryHandleWordParameter p i)
    ((actualOrientableSingleBoundaryHandleWordParameter_source p i).trans
      (actualOrientableSingleBoundaryHandleWordParameter_target p i).symm)

def actualNonOrientableSingleBoundaryHandleWordCircle (p : ℕ) (i : Fin p) :
    C(Circle, Quot (ActualNonOrientableWordRel p 1)) :=
  circleOfClosedUnitParameter (actualNonOrientableSingleBoundaryHandleWordParameter p i)
    ((actualNonOrientableSingleBoundaryHandleWordParameter_source p i).trans
      (actualNonOrientableSingleBoundaryHandleWordParameter_target p i).symm)

@[simp] theorem actualOrientableSingleBoundaryHandleWordCircle_root (p : ℕ) (i : Fin (2 * p)) :
    actualOrientableSingleBoundaryHandleWordCircle p i 1 = actualOrientableSingleBoundaryWordRoot p := by
  have h := circleOfClosedUnitParameter_at (actualOrientableSingleBoundaryHandleWordParameter p i)
    ((actualOrientableSingleBoundaryHandleWordParameter_source p i).trans
      (actualOrientableSingleBoundaryHandleWordParameter_target p i).symm) 0
  simpa only [actualOrientableSingleBoundaryHandleWordCircle, Path.source] using h.trans (actualOrientableSingleBoundaryHandleWordParameter_source p i)

@[simp] theorem actualNonOrientableSingleBoundaryHandleWordCircle_root (p : ℕ) (i : Fin p) :
    actualNonOrientableSingleBoundaryHandleWordCircle p i 1 = actualNonOrientableSingleBoundaryWordRoot p := by
  have h := circleOfClosedUnitParameter_at (actualNonOrientableSingleBoundaryHandleWordParameter p i)
    ((actualNonOrientableSingleBoundaryHandleWordParameter_source p i).trans
      (actualNonOrientableSingleBoundaryHandleWordParameter_target p i).symm) 0
  simpa only [actualNonOrientableSingleBoundaryHandleWordCircle, Path.source] using h.trans (actualNonOrientableSingleBoundaryHandleWordParameter_source p i)

def actualOrientableSingleBoundaryTreeWordParameter (p : ℕ) :
    C(unitInterval, Quot (ActualOrientableWordRel p 1)) where
  toFun t := Quot.mk _ ⟨4 * (p : ℝ) + (t : ℝ), by
    norm_num only [Nat.cast_one, mul_one]
    constructor <;> nlinarith [t.2.1, t.2.2, (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]⟩
  continuous_toFun := continuous_quot_mk.comp (by apply Continuous.subtype_mk; fun_prop)

def actualNonOrientableSingleBoundaryTreeWordParameter (p : ℕ) :
    C(unitInterval, Quot (ActualNonOrientableWordRel p 1)) where
  toFun t := Quot.mk _ ⟨2 * (p : ℝ) + (t : ℝ), by
    norm_num only [Nat.cast_one, mul_one]
    constructor <;> nlinarith [t.2.1, t.2.2, (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]⟩
  continuous_toFun := continuous_quot_mk.comp (by apply Continuous.subtype_mk; fun_prop)

@[simp] theorem actualOrientableSingleBoundaryTreeWordParameter_source (p : ℕ) :
    actualOrientableSingleBoundaryTreeWordParameter p 0 = actualOrientableSingleBoundaryWordRoot p := by
  apply orientableActualWordInclusion_injective p 1 (by omega)
  change actualModelVertex (OrientableRel p 1) (4 * p + 3 * (1 : ℕ)) (4 * (p : ℝ) + 0) =
    actualModelVertex (OrientableRel p 1) (4 * p + 3 * (1 : ℕ)) 0
  simpa only [add_zero] using orientableActualModelBlockStarts p 1 p le_rfl

@[simp] theorem actualNonOrientableSingleBoundaryTreeWordParameter_source (p : ℕ) :
    actualNonOrientableSingleBoundaryTreeWordParameter p 0 = actualNonOrientableSingleBoundaryWordRoot p := by
  apply nonOrientableActualWordInclusion_injective p 1 (by omega)
  change actualModelVertex (NonOrientableRel p 1) (2 * p + 3 * (1 : ℕ)) (2 * (p : ℝ) + 0) =
    actualModelVertex (NonOrientableRel p 1) (2 * p + 3 * (1 : ℕ)) 0
  simpa only [add_zero] using nonOrientableActualModelBlockStarts p 1 p le_rfl

/-- Actual generated continuous return map; every graph endpoint is proved. -/
def actualOrientableSingleBoundaryGraphWordMap (p : ℕ) :
    C(ActualSurfaceStarGraph (2 * p) 0, Quot (ActualOrientableWordRel p 1)) :=
  actualStarGraphZeroBoundaryMapOut (2 * p) (actualOrientableSingleBoundaryWordRoot p)
    (actualOrientableSingleBoundaryHandleWordCircle p) (actualOrientableSingleBoundaryTreeWordParameter p)
    (actualOrientableSingleBoundaryHandleWordCircle_root p) (actualOrientableSingleBoundaryTreeWordParameter_source p)

def actualNonOrientableSingleBoundaryGraphWordMap (p : ℕ) :
    C(ActualSurfaceStarGraph p 0, Quot (ActualNonOrientableWordRel p 1)) :=
  actualStarGraphZeroBoundaryMapOut p (actualNonOrientableSingleBoundaryWordRoot p)
    (actualNonOrientableSingleBoundaryHandleWordCircle p) (actualNonOrientableSingleBoundaryTreeWordParameter p)
    (actualNonOrientableSingleBoundaryHandleWordCircle_root p) (actualNonOrientableSingleBoundaryTreeWordParameter_source p)

@[simp] theorem actualOrientableSingleBoundaryGraphWordMap_vertex (p : ℕ) :
    actualOrientableSingleBoundaryGraphWordMap p (actualSurfaceStarGraphVertex (2 * p) 0) =
      actualOrientableSingleBoundaryWordRoot p := rfl

@[simp] theorem actualNonOrientableSingleBoundaryGraphWordMap_vertex (p : ℕ) :
    actualNonOrientableSingleBoundaryGraphWordMap p (actualSurfaceStarGraphVertex p 0) =
      actualNonOrientableSingleBoundaryWordRoot p := rfl

@[simp] theorem actualOrientableSingleBoundaryGraphWordMap_handle (p : ℕ) (i : Fin (2 * p)) (t : unitInterval) :
    actualOrientableSingleBoundaryGraphWordMap p (actualSurfaceStarGraphHandle (2 * p) 0 i (positiveLoop t)) =
      actualOrientableSingleBoundaryHandleWordParameter p i t := by
  unfold actualOrientableSingleBoundaryGraphWordMap
  rw [actualStarGraphZeroBoundaryMapOut_handle]
  unfold actualOrientableSingleBoundaryHandleWordCircle
  exact circleOfClosedUnitParameter_at _ _ t

@[simp] theorem actualNonOrientableSingleBoundaryGraphWordMap_handle (p : ℕ) (i : Fin p) (t : unitInterval) :
    actualNonOrientableSingleBoundaryGraphWordMap p (actualSurfaceStarGraphHandle p 0 i (positiveLoop t)) =
      actualNonOrientableSingleBoundaryHandleWordParameter p i t := by
  unfold actualNonOrientableSingleBoundaryGraphWordMap
  rw [actualStarGraphZeroBoundaryMapOut_handle]
  unfold actualNonOrientableSingleBoundaryHandleWordCircle
  exact circleOfClosedUnitParameter_at _ _ t

@[simp] theorem actualOrientableSingleBoundaryGraphWordMap_tree (p : ℕ) (i : Fin 1) (t : unitInterval) :
    actualOrientableSingleBoundaryGraphWordMap p (actualSurfaceStarGraphTree (2 * p) 0 i t) =
      actualOrientableSingleBoundaryTreeWordParameter p t := rfl

@[simp] theorem actualNonOrientableSingleBoundaryGraphWordMap_tree (p : ℕ) (i : Fin 1) (t : unitInterval) :
    actualNonOrientableSingleBoundaryGraphWordMap p (actualSurfaceStarGraphTree p 0 i t) =
      actualNonOrientableSingleBoundaryTreeWordParameter p t := rfl


/-- Every actual return handle uses the literal positive first a/b copy. -/
theorem actualOrientableSingleBoundaryHandleWordParameter_even (p : ℕ) (i : Fin p) (t : unitInterval) :
    actualOrientableSingleBoundaryHandleWordParameter p ⟨2 * i.val, by omega⟩ t =
      Quot.mk (ActualOrientableWordRel p 1) (actualOrientableWordAFirst p 1 (by omega) i t) := by
  apply congrArg (Quot.mk (ActualOrientableWordRel p 1))
  apply Subtype.ext
  change 4 * (((2 * i.val) / 2 : ℕ) : ℝ) + (((2 * i.val) % 2 : ℕ) : ℝ) + (t : ℝ) =
    4 * (i.val : ℝ) + (t : ℝ)
  have hd : (2 * i.val) / 2 = i.val := by omega
  have hm : (2 * i.val) % 2 = 0 := by omega
  rw [hd, hm]
  norm_num

theorem actualOrientableSingleBoundaryHandleWordParameter_odd (p : ℕ) (i : Fin p) (t : unitInterval) :
    actualOrientableSingleBoundaryHandleWordParameter p ⟨2 * i.val + 1, by omega⟩ t =
      Quot.mk (ActualOrientableWordRel p 1) (actualOrientableWordBFirst p 1 (by omega) i t) := by
  apply congrArg (Quot.mk (ActualOrientableWordRel p 1))
  apply Subtype.ext
  change 4 * (((2 * i.val + 1) / 2 : ℕ) : ℝ) + (((2 * i.val + 1) % 2 : ℕ) : ℝ) + (t : ℝ) =
    4 * (i.val : ℝ) + (1 + (t : ℝ))
  have hd : (2 * i.val + 1) / 2 = i.val := by omega
  have hm : (2 * i.val + 1) % 2 = 1 := by omega
  rw [hd, hm]
  norm_num only [Nat.cast_one]
  ring

theorem actualNonOrientableSingleBoundaryHandleWordParameter_first (p : ℕ) (i : Fin p) (t : unitInterval) :
    actualNonOrientableSingleBoundaryHandleWordParameter p i t =
      Quot.mk (ActualNonOrientableWordRel p 1) (actualNonOrientableWordAFirst p 1 (by omega) i t) := by
  apply congrArg (Quot.mk (ActualNonOrientableWordRel p 1))
  apply Subtype.ext
  change 2 * (i.val : ℝ) + (t : ℝ) = 2 * (i.val : ℝ) + (t : ℝ)
  rfl

theorem actualOrientableSingleBoundaryTreeWordParameter_second (p : ℕ) (t : unitInterval) :
    actualOrientableSingleBoundaryTreeWordParameter p t =
      Quot.mk (ActualOrientableWordRel p 1) (actualModelWordCSecondAt 4 p 1 (by omega) 0 t) := by
  apply congrArg (Quot.mk (ActualOrientableWordRel p 1))
  apply Subtype.ext
  norm_num [actualModelWordCSecondAt, actualModelWordCSecond,
    actualOrientableSingleBoundaryTreeWordParameter] <;> ring

theorem actualNonOrientableSingleBoundaryTreeWordParameter_second (p : ℕ) (t : unitInterval) :
    actualNonOrientableSingleBoundaryTreeWordParameter p t =
      Quot.mk (ActualNonOrientableWordRel p 1) (actualModelWordCSecondAt 2 p 1 (by omega) 0 t) := by
  apply congrArg (Quot.mk (ActualNonOrientableWordRel p 1))
  apply Subtype.ext
  norm_num [actualModelWordCSecondAt, actualModelWordCSecond,
    actualNonOrientableSingleBoundaryTreeWordParameter] <;> ring

theorem actualOrientableSingleBoundaryWordQuotientMap_evenHandle (p : ℕ) (i : Fin p) (t : unitInterval) :
    actualOrientableSingleBoundaryWordQuotientMap p
      (actualOrientableSingleBoundaryHandleWordParameter p ⟨2 * i.val, by omega⟩ t) =
      actualSurfaceStarGraphHandle (2 * p) 0 ⟨2 * i.val, by omega⟩ (positiveLoop t) := by
  rw [actualOrientableSingleBoundaryHandleWordParameter_even,
    actualOrientableSingleBoundaryWordQuotientMap_mk, actualOrientableSingleBoundaryWordMap_aFirst]

theorem actualOrientableSingleBoundaryWordQuotientMap_oddHandle (p : ℕ) (i : Fin p) (t : unitInterval) :
    actualOrientableSingleBoundaryWordQuotientMap p
      (actualOrientableSingleBoundaryHandleWordParameter p ⟨2 * i.val + 1, by omega⟩ t) =
      actualSurfaceStarGraphHandle (2 * p) 0 ⟨2 * i.val + 1, by omega⟩ (positiveLoop t) := by
  rw [actualOrientableSingleBoundaryHandleWordParameter_odd,
    actualOrientableSingleBoundaryWordQuotientMap_mk, actualOrientableSingleBoundaryWordMap_bFirst]

theorem actualOrientableSingleBoundaryWordQuotientMap_handleParameter (p : ℕ) (i : Fin (2 * p)) (t : unitInterval) :
    actualOrientableSingleBoundaryWordQuotientMap p (actualOrientableSingleBoundaryHandleWordParameter p i t) =
      actualSurfaceStarGraphHandle (2 * p) 0 i (positiveLoop t) := by
  let j : Fin p := ⟨i.val / 2, by omega⟩
  by_cases hm : i.val % 2 = 0
  · have hi : i = ⟨2 * j.val, by omega⟩ := by apply Fin.ext; dsimp [j]; omega
    rw [hi]
    exact actualOrientableSingleBoundaryWordQuotientMap_evenHandle p j t
  · have hm1 : i.val % 2 = 1 := by have := Nat.mod_lt i.val (by omega : 0 < 2); omega
    have hi : i = ⟨2 * j.val + 1, by omega⟩ := by apply Fin.ext; dsimp [j]; omega
    rw [hi]
    exact actualOrientableSingleBoundaryWordQuotientMap_oddHandle p j t

theorem actualNonOrientableSingleBoundaryWordQuotientMap_handleParameter (p : ℕ) (i : Fin p) (t : unitInterval) :
    actualNonOrientableSingleBoundaryWordQuotientMap p (actualNonOrientableSingleBoundaryHandleWordParameter p i t) =
      actualSurfaceStarGraphHandle p 0 i (positiveLoop t) := by
  rw [actualNonOrientableSingleBoundaryHandleWordParameter_first,
    actualNonOrientableSingleBoundaryWordQuotientMap_mk, actualNonOrientableSingleBoundaryWordMap_aFirst]

theorem actualOrientableSingleBoundaryWordQuotientMap_treeParameter (p : ℕ) (t : unitInterval) :
    actualOrientableSingleBoundaryWordQuotientMap p (actualOrientableSingleBoundaryTreeWordParameter p t) =
      actualSurfaceStarGraphTree (2 * p) 0 0 t := by
  rw [actualOrientableSingleBoundaryTreeWordParameter_second,
    actualOrientableSingleBoundaryWordQuotientMap_mk, actualOrientableSingleBoundaryWordMap_cSecond]

theorem actualNonOrientableSingleBoundaryWordQuotientMap_treeParameter (p : ℕ) (t : unitInterval) :
    actualNonOrientableSingleBoundaryWordQuotientMap p (actualNonOrientableSingleBoundaryTreeWordParameter p t) =
      actualSurfaceStarGraphTree p 0 0 t := by
  rw [actualNonOrientableSingleBoundaryTreeWordParameter_second,
    actualNonOrientableSingleBoundaryWordQuotientMap_mk, actualNonOrientableSingleBoundaryWordMap_cSecond]

@[simp] theorem actualOrientableSingleBoundaryWordQuotientMap_root (p : ℕ) :
    actualOrientableSingleBoundaryWordQuotientMap p (actualOrientableSingleBoundaryWordRoot p) =
      actualSurfaceStarGraphVertex (2 * p) 0 := by
  have h := actualOrientableSingleBoundaryWordQuotientMap_treeParameter p 0
  rwa [actualOrientableSingleBoundaryTreeWordParameter_source, actualSurfaceStarGraphTree_root] at h

@[simp] theorem actualNonOrientableSingleBoundaryWordQuotientMap_root (p : ℕ) :
    actualNonOrientableSingleBoundaryWordQuotientMap p (actualNonOrientableSingleBoundaryWordRoot p) =
      actualSurfaceStarGraphVertex p 0 := by
  have h := actualNonOrientableSingleBoundaryWordQuotientMap_treeParameter p 0
  rwa [actualNonOrientableSingleBoundaryTreeWordParameter_source, actualSurfaceStarGraphTree_root] at h

/-- The actual return map followed by the physical word map fixes EVERY graph point. -/
theorem actualOrientableSingleBoundaryWordGraph_comp (p : ℕ) :
    (actualOrientableSingleBoundaryWordQuotientMap p).comp (actualOrientableSingleBoundaryGraphWordMap p) =
      ContinuousMap.id (ActualSurfaceStarGraph (2 * p) 0) := by
  apply ContinuousMap.ext
  intro q
  induction q using Quot.inductionOn with
  | h x =>
    cases x with
    | inl u => cases u; exact actualOrientableSingleBoundaryWordQuotientMap_root p
    | inr y =>
      cases y with
      | inl iz =>
        rcases iz with ⟨i, z⟩
        obtain ⟨t, rfl⟩ := actualPositiveLoop_surjective z
        change actualOrientableSingleBoundaryWordQuotientMap p
          (actualOrientableSingleBoundaryGraphWordMap p (actualSurfaceStarGraphHandle (2 * p) 0 i (positiveLoop t))) = _
        rw [actualOrientableSingleBoundaryGraphWordMap_handle,
          actualOrientableSingleBoundaryWordQuotientMap_handleParameter]
        rfl
      | inr y =>
        cases y with
        | inl jt =>
          rcases jt with ⟨j, t⟩
          have hj : j = 0 := by apply Fin.ext; omega
          subst j
          change actualOrientableSingleBoundaryWordQuotientMap p
            (actualOrientableSingleBoundaryGraphWordMap p (actualSurfaceStarGraphTree (2 * p) 0 0 t)) = _
          rw [actualOrientableSingleBoundaryGraphWordMap_tree,
            actualOrientableSingleBoundaryWordQuotientMap_treeParameter]
          rfl
        | inr iz => exact Fin.elim0 iz.1

theorem actualNonOrientableSingleBoundaryWordGraph_comp (p : ℕ) :
    (actualNonOrientableSingleBoundaryWordQuotientMap p).comp (actualNonOrientableSingleBoundaryGraphWordMap p) =
      ContinuousMap.id (ActualSurfaceStarGraph p 0) := by
  apply ContinuousMap.ext
  intro q
  induction q using Quot.inductionOn with
  | h x =>
    cases x with
    | inl u => cases u; exact actualNonOrientableSingleBoundaryWordQuotientMap_root p
    | inr y =>
      cases y with
      | inl iz =>
        rcases iz with ⟨i, z⟩
        obtain ⟨t, rfl⟩ := actualPositiveLoop_surjective z
        change actualNonOrientableSingleBoundaryWordQuotientMap p
          (actualNonOrientableSingleBoundaryGraphWordMap p (actualSurfaceStarGraphHandle p 0 i (positiveLoop t))) = _
        rw [actualNonOrientableSingleBoundaryGraphWordMap_handle,
          actualNonOrientableSingleBoundaryWordQuotientMap_handleParameter]
        rfl
      | inr y =>
        cases y with
        | inl jt =>
          rcases jt with ⟨j, t⟩
          have hj : j = 0 := by apply Fin.ext; omega
          subst j
          change actualNonOrientableSingleBoundaryWordQuotientMap p
            (actualNonOrientableSingleBoundaryGraphWordMap p (actualSurfaceStarGraphTree p 0 0 t)) = _
          rw [actualNonOrientableSingleBoundaryGraphWordMap_tree,
            actualNonOrientableSingleBoundaryWordQuotientMap_treeParameter]
          rfl
        | inr iz => exact Fin.elim0 iz.1


@[simp] theorem actualClosedWordSegmentPoint_coordinates (N : ℕ) (j : Fin (N + 1))
    (x : actualClosedWordSegment N j) :
    actualClosedWordSegmentPoint N j (actualClosedWordSegmentCoordinates N j x) = x.val := by
  apply Subtype.ext
  change (j.val : ℝ) - 1 + ((x.val : ℝ) - (j.val : ℝ) + 1) = (x.val : ℝ)
  ring

/-- ALL points of each actual orientable closed segment return to their class. -/
theorem actualOrientableSingleBoundaryGraphWordMap_piece (p : ℕ)
    (j : Fin (4 * p + 1 + 1)) (t : unitInterval) :
    actualOrientableSingleBoundaryGraphWordMap p (actualOrientableSingleBoundaryWordPiece p j t) =
      Quot.mk (ActualOrientableWordRel p 1)
        ((actualSingleBoundaryWordCoordinates 4 p).symm (actualClosedWordSegmentPoint _ j t)) := by
  by_cases hz : j.val = 0
  · have hj : j = 0 := Fin.ext hz
    subst j
    have hp : actualOrientableSingleBoundaryWordPiece p 0 t =
        actualSurfaceStarGraphTree (2 * p) 0 0 (unitInterval.symm t) := rfl
    rw [hp, actualOrientableSingleBoundaryGraphWordMap_tree,
      actualOrientableSingleBoundaryTreeWordParameter_second]
    have hx : (actualSingleBoundaryWordCoordinates 4 p).symm (actualClosedWordSegmentPoint _ 0 t) =
        actualModelWordCFirstAt 4 p 1 (by omega) 0 (unitInterval.symm t) := by
      apply Subtype.ext
      rw [actualSingleBoundaryWordCoordinates_symm_val]
      norm_num [actualClosedWordSegmentPoint, actualModelWordCFirstAt, actualModelWordCFirst,
        unitInterval.symm] <;> ring
    rw [hx]
    exact (Quot.sound (actualOrientableWord_c p 1 (by omega) 0 (unitInterval.symm t))).symm
  · by_cases ht : j.val = 4 * p + 1
    · have hp : actualOrientableSingleBoundaryWordPiece p j t =
          actualSurfaceStarGraphTree (2 * p) 0 0 t := by
        unfold actualOrientableSingleBoundaryWordPiece
        simp only [dite_eq_right hz, dite_eq_left ht]
      rw [hp, actualOrientableSingleBoundaryGraphWordMap_tree,
        actualOrientableSingleBoundaryTreeWordParameter_second]
      have hx : (actualSingleBoundaryWordCoordinates 4 p).symm (actualClosedWordSegmentPoint _ j t) =
          actualModelWordCSecondAt 4 p 1 (by omega) 0 t := by
        apply Subtype.ext
        rw [actualSingleBoundaryWordCoordinates_symm_val]
        norm_num [actualClosedWordSegmentPoint, ht, actualModelWordCSecondAt, actualModelWordCSecond] <;> ring
      rw [hx]
    · let b : Fin p := ⟨(j.val - 1) / 4, by omega⟩
      let q : Fin 4 := ⟨(j.val - 1) % 4, Nat.mod_lt _ (by omega)⟩
      have hv : j.val = 4 * b.val + q.val + 1 := by dsimp [b, q]; omega
      have hj : j = ⟨4 * b.val + q.val + 1, by omega⟩ := Fin.ext hv
      have hp := actualOrientableSingleBoundaryWordPiece_handle p b q t
      rw [← hj] at hp
      rw [hp]
      have hqcases : q.val = 0 ∨ q.val = 1 ∨ q.val = 2 ∨ q.val = 3 := by omega
      rcases hqcases with hq | hq | hq | hq
      · norm_num only [hq]
        simp only [ite_true, ite_false, Function.comp_apply, Nat.add_zero]
        rw [actualOrientableSingleBoundaryGraphWordMap_handle,
          actualOrientableSingleBoundaryHandleWordParameter_even]
        have hx : (actualSingleBoundaryWordCoordinates 4 p).symm (actualClosedWordSegmentPoint _ j t) =
            actualOrientableWordAFirst p 1 (by omega) b t := by
          apply Subtype.ext
          rw [actualSingleBoundaryWordCoordinates_symm_val]
          change (j.val : ℝ) - 1 + (t : ℝ) = 4 * (b.val : ℝ) + (t : ℝ)
          rw [hv, hq]
          push_cast; ring
        rw [hx]
      · norm_num only [hq]
        simp only [ite_true, ite_false, Function.comp_apply, Nat.add_zero]
        rw [actualOrientableSingleBoundaryGraphWordMap_handle,
          actualOrientableSingleBoundaryHandleWordParameter_odd]
        have hx : (actualSingleBoundaryWordCoordinates 4 p).symm (actualClosedWordSegmentPoint _ j t) =
            actualOrientableWordBFirst p 1 (by omega) b t := by
          apply Subtype.ext
          rw [actualSingleBoundaryWordCoordinates_symm_val]
          change (j.val : ℝ) - 1 + (t : ℝ) = 4 * (b.val : ℝ) + (1 + (t : ℝ))
          rw [hv, hq]
          push_cast; ring
        rw [hx]
      · norm_num only [hq, Path.symm_apply]
        simp only [ite_true, ite_false, Function.comp_apply, Nat.add_zero]
        rw [actualOrientableSingleBoundaryGraphWordMap_handle,
          actualOrientableSingleBoundaryHandleWordParameter_even]
        have hx : (actualSingleBoundaryWordCoordinates 4 p).symm (actualClosedWordSegmentPoint _ j t) =
            actualOrientableWordASecond p 1 (by omega) b (unitInterval.symm t) := by
          apply Subtype.ext
          rw [actualSingleBoundaryWordCoordinates_symm_val]
          change (j.val : ℝ) - 1 + (t : ℝ) = 4 * (b.val : ℝ) + (3 - (1 - (t : ℝ)))
          rw [hv, hq]
          push_cast; ring
        rw [hx]
        exact Quot.sound (actualOrientableWord_a p 1 (by omega) b (unitInterval.symm t))
      · norm_num only [hq, Path.symm_apply]
        simp only [ite_true, ite_false, Function.comp_apply, Nat.add_zero]
        rw [actualOrientableSingleBoundaryGraphWordMap_handle,
          actualOrientableSingleBoundaryHandleWordParameter_odd]
        have hx : (actualSingleBoundaryWordCoordinates 4 p).symm (actualClosedWordSegmentPoint _ j t) =
            actualOrientableWordBSecond p 1 (by omega) b (unitInterval.symm t) := by
          apply Subtype.ext
          rw [actualSingleBoundaryWordCoordinates_symm_val]
          change (j.val : ℝ) - 1 + (t : ℝ) = 4 * (b.val : ℝ) + (4 - (1 - (t : ℝ)))
          rw [hv, hq]
          push_cast; ring
        rw [hx]
        exact Quot.sound (actualOrientableWord_b p 1 (by omega) b (unitInterval.symm t))

/-- The generated inverse fixes EVERY retained physical word class. -/
theorem actualOrientableSingleBoundaryGraphWord_comp (p : ℕ) :
    (actualOrientableSingleBoundaryGraphWordMap p).comp (actualOrientableSingleBoundaryWordQuotientMap p) =
      ContinuousMap.id (Quot (ActualOrientableWordRel p 1)) := by
  apply ContinuousMap.ext
  intro q
  induction q using Quot.inductionOn with
  | h x =>
    let z := actualSingleBoundaryWordCoordinates 4 p x
    obtain ⟨j, hj⟩ := Set.iUnion_eq_univ_iff.mp (actualClosedWordSegment_cover (4 * p + 1)) z
    let t := actualClosedWordSegmentCoordinates (4 * p + 1) j ⟨z, hj⟩
    have he : actualClosedWordSegmentPoint (4 * p + 1) j t = z :=
      actualClosedWordSegmentPoint_coordinates _ j ⟨z, hj⟩
    have hx : (actualSingleBoundaryWordCoordinates 4 p).symm (actualClosedWordSegmentPoint _ j t) = x := by
      rw [he]
      exact (actualSingleBoundaryWordCoordinates 4 p).symm_apply_apply x
    have h := actualOrientableSingleBoundaryGraphWordMap_piece p j t
    rw [hx] at h
    change actualOrientableSingleBoundaryGraphWordMap p (actualOrientableSingleBoundaryWordMap p x) = Quot.mk _ x
    have hf : actualOrientableSingleBoundaryWordMap p x = actualOrientableSingleBoundaryWordPiece p j t := by
      rw [← hx, actualOrientableSingleBoundaryWordMap_segment]
    rw [hf]
    exact h

/-- BOTH actual continuous inverses are on the 1D retained word quotient. -/
def actualOrientableSingleBoundaryWordGraphHomeomorph (p : ℕ) :
    Quot (ActualOrientableWordRel p 1) ≃ₜ ActualSurfaceStarGraph (2 * p) 0 where
  toFun := actualOrientableSingleBoundaryWordQuotientMap p
  invFun := actualOrientableSingleBoundaryGraphWordMap p
  left_inv x := congrArg (fun f => f x) (actualOrientableSingleBoundaryGraphWord_comp p)
  right_inv x := congrArg (fun f => f x) (actualOrientableSingleBoundaryWordGraph_comp p)
  continuous_toFun := (actualOrientableSingleBoundaryWordQuotientMap p).continuous
  continuous_invFun := (actualOrientableSingleBoundaryGraphWordMap p).continuous

/-- The ORIGINAL 2D disc quotient has an actual whole homotopy equivalence;
it is not homeomorphic to the graph. -/
theorem orientableActualSingleBoundaryGraphEquiv (p : ℕ) :
    Nonempty (ContinuousMap.HomotopyEquiv (Quot (OrientableRel p 1)) (ActualSurfaceStarGraph (2 * p) 0)) :=
  (orientableActualWordSpineEquiv p 1 (by omega)).map fun e =>
    e.trans (actualOrientableSingleBoundaryWordGraphHomeomorph p).toHomotopyEquiv

theorem orientableActualSingleBoundaryBouquetEquiv (p : ℕ) :
    Nonempty (ContinuousMap.HomotopyEquiv (Quot (OrientableRel p 1)) (ActualCircleBouquet (2 * p))) :=
  (orientableActualSingleBoundaryGraphEquiv p).map fun e =>
    e.trans (actualSurfaceStarGraphZeroBoundaryBouquetEquiv (2 * p))

/-- Genuine singular H1 of the ORIGINAL literal orientable one-boundary model. -/
def orientableActualSingleBoundaryH1Coordinates (p : ℕ) :
    H1Q (Quot (OrientableRel p 1)) ≃ₗ[ℚ] (Fin (2 * p) → ℚ) :=
  (homotopyEquivH1LinearEquiv (Classical.choice (orientableActualSingleBoundaryGraphEquiv p))).trans
    (actualSurfaceStarGraphZeroBoundaryH1Coordinates (2 * p))

theorem orientableActualSingleBoundaryH1_finrank (p : ℕ) :
    Module.finrank ℚ (H1Q (Quot (OrientableRel p 1))) = 2 * p := by
  simpa using (orientableActualSingleBoundaryH1Coordinates p).finrank_eq

theorem orientableActualSingleBoundary_hasGenus (p : ℕ) :
    HasHomologicalGenus (Quot (OrientableRel p 1)) p :=
  ⟨orientableActualSingleBoundaryH1Coordinates p⟩


/-- ALL points of both literal same-direction nonorientable copies return. -/
theorem actualNonOrientableSingleBoundaryGraphWordMap_piece (p : ℕ)
    (j : Fin (2 * p + 1 + 1)) (t : unitInterval) :
    actualNonOrientableSingleBoundaryGraphWordMap p (actualNonOrientableSingleBoundaryWordPiece p j t) =
      Quot.mk (ActualNonOrientableWordRel p 1)
        ((actualSingleBoundaryWordCoordinates 2 p).symm (actualClosedWordSegmentPoint _ j t)) := by
  by_cases hz : j.val = 0
  · have hj : j = 0 := Fin.ext hz
    subst j
    have hp : actualNonOrientableSingleBoundaryWordPiece p 0 t =
        actualSurfaceStarGraphTree p 0 0 (unitInterval.symm t) := rfl
    rw [hp, actualNonOrientableSingleBoundaryGraphWordMap_tree,
      actualNonOrientableSingleBoundaryTreeWordParameter_second]
    have hx : (actualSingleBoundaryWordCoordinates 2 p).symm (actualClosedWordSegmentPoint _ 0 t) =
        actualModelWordCFirstAt 2 p 1 (by omega) 0 (unitInterval.symm t) := by
      apply Subtype.ext
      rw [actualSingleBoundaryWordCoordinates_symm_val]
      norm_num [actualClosedWordSegmentPoint, actualModelWordCFirstAt, actualModelWordCFirst,
        unitInterval.symm] <;> ring
    rw [hx]
    exact (Quot.sound (actualNonOrientableWord_c p 1 (by omega) 0 (unitInterval.symm t))).symm
  · by_cases ht : j.val = 2 * p + 1
    · have hp : actualNonOrientableSingleBoundaryWordPiece p j t =
          actualSurfaceStarGraphTree p 0 0 t := by
        unfold actualNonOrientableSingleBoundaryWordPiece
        simp only [dite_eq_right hz, dite_eq_left ht]
      rw [hp, actualNonOrientableSingleBoundaryGraphWordMap_tree,
        actualNonOrientableSingleBoundaryTreeWordParameter_second]
      have hx : (actualSingleBoundaryWordCoordinates 2 p).symm (actualClosedWordSegmentPoint _ j t) =
          actualModelWordCSecondAt 2 p 1 (by omega) 0 t := by
        apply Subtype.ext
        rw [actualSingleBoundaryWordCoordinates_symm_val]
        norm_num [actualClosedWordSegmentPoint, ht, actualModelWordCSecondAt, actualModelWordCSecond] <;> ring
      rw [hx]
    · let b : Fin p := ⟨(j.val - 1) / 2, by omega⟩
      let q : Fin 2 := ⟨(j.val - 1) % 2, Nat.mod_lt _ (by omega)⟩
      have hv : j.val = 2 * b.val + q.val + 1 := by dsimp [b, q]; omega
      have hj : j = ⟨2 * b.val + q.val + 1, by omega⟩ := Fin.ext hv
      have hp := actualNonOrientableSingleBoundaryWordPiece_handle p b q t
      rw [← hj] at hp
      rw [hp, actualNonOrientableSingleBoundaryGraphWordMap_handle,
        actualNonOrientableSingleBoundaryHandleWordParameter_first]
      have hqcases : q.val = 0 ∨ q.val = 1 := by omega
      rcases hqcases with hq | hq
      · have hx : (actualSingleBoundaryWordCoordinates 2 p).symm (actualClosedWordSegmentPoint _ j t) =
            actualNonOrientableWordAFirst p 1 (by omega) b t := by
          apply Subtype.ext
          rw [actualSingleBoundaryWordCoordinates_symm_val]
          change (j.val : ℝ) - 1 + (t : ℝ) = 2 * (b.val : ℝ) + (t : ℝ)
          rw [hv, hq]
          push_cast; ring
        rw [hx]
      · have hx : (actualSingleBoundaryWordCoordinates 2 p).symm (actualClosedWordSegmentPoint _ j t) =
            actualNonOrientableWordASecond p 1 (by omega) b t := by
          apply Subtype.ext
          rw [actualSingleBoundaryWordCoordinates_symm_val]
          change (j.val : ℝ) - 1 + (t : ℝ) = 2 * (b.val : ℝ) + (1 + (t : ℝ))
          rw [hv, hq]
          push_cast; ring
        rw [hx]
        exact Quot.sound (actualNonOrientableWord_a p 1 (by omega) b t)

/-- Every original nonorientable retained class, not only loop generators. -/
theorem actualNonOrientableSingleBoundaryGraphWord_comp (p : ℕ) :
    (actualNonOrientableSingleBoundaryGraphWordMap p).comp (actualNonOrientableSingleBoundaryWordQuotientMap p) =
      ContinuousMap.id (Quot (ActualNonOrientableWordRel p 1)) := by
  apply ContinuousMap.ext
  intro q
  induction q using Quot.inductionOn with
  | h x =>
    let z := actualSingleBoundaryWordCoordinates 2 p x
    obtain ⟨j, hj⟩ := Set.iUnion_eq_univ_iff.mp (actualClosedWordSegment_cover (2 * p + 1)) z
    let t := actualClosedWordSegmentCoordinates (2 * p + 1) j ⟨z, hj⟩
    have he : actualClosedWordSegmentPoint (2 * p + 1) j t = z :=
      actualClosedWordSegmentPoint_coordinates _ j ⟨z, hj⟩
    have hx : (actualSingleBoundaryWordCoordinates 2 p).symm (actualClosedWordSegmentPoint _ j t) = x := by
      rw [he]
      exact (actualSingleBoundaryWordCoordinates 2 p).symm_apply_apply x
    have h := actualNonOrientableSingleBoundaryGraphWordMap_piece p j t
    rw [hx] at h
    change actualNonOrientableSingleBoundaryGraphWordMap p (actualNonOrientableSingleBoundaryWordMap p x) = Quot.mk _ x
    have hf : actualNonOrientableSingleBoundaryWordMap p x = actualNonOrientableSingleBoundaryWordPiece p j t := by
      rw [← hx, actualNonOrientableSingleBoundaryWordMap_segment]
    rw [hf]
    exact h

def actualNonOrientableSingleBoundaryWordGraphHomeomorph (p : ℕ) :
    Quot (ActualNonOrientableWordRel p 1) ≃ₜ ActualSurfaceStarGraph p 0 where
  toFun := actualNonOrientableSingleBoundaryWordQuotientMap p
  invFun := actualNonOrientableSingleBoundaryGraphWordMap p
  left_inv x := congrArg (fun f => f x) (actualNonOrientableSingleBoundaryGraphWord_comp p)
  right_inv x := congrArg (fun f => f x) (actualNonOrientableSingleBoundaryWordGraph_comp p)
  continuous_toFun := (actualNonOrientableSingleBoundaryWordQuotientMap p).continuous
  continuous_invFun := (actualNonOrientableSingleBoundaryGraphWordMap p).continuous

/-- ORIGINAL 2D nonorientable disc quotient→actual graph is a whole HE. -/
theorem nonOrientableActualSingleBoundaryGraphEquiv (p : ℕ) :
    Nonempty (ContinuousMap.HomotopyEquiv (Quot (NonOrientableRel p 1)) (ActualSurfaceStarGraph p 0)) :=
  (nonOrientableActualWordSpineEquiv p 1 (by omega)).map fun e =>
    e.trans (actualNonOrientableSingleBoundaryWordGraphHomeomorph p).toHomotopyEquiv

theorem nonOrientableActualSingleBoundaryBouquetEquiv (p : ℕ) :
    Nonempty (ContinuousMap.HomotopyEquiv (Quot (NonOrientableRel p 1)) (ActualCircleBouquet p)) :=
  (nonOrientableActualSingleBoundaryGraphEquiv p).map fun e =>
    e.trans (actualSurfaceStarGraphZeroBoundaryBouquetEquiv p)

/-- Genuine actual singular H1; no nonorientable exclusion is claimed. -/
def nonOrientableActualSingleBoundaryH1Coordinates (p : ℕ) :
    H1Q (Quot (NonOrientableRel p 1)) ≃ₗ[ℚ] (Fin p → ℚ) :=
  (homotopyEquivH1LinearEquiv (Classical.choice (nonOrientableActualSingleBoundaryGraphEquiv p))).trans
    (actualSurfaceStarGraphZeroBoundaryH1Coordinates p)

theorem nonOrientableActualSingleBoundaryH1_finrank (p : ℕ) :
    Module.finrank ℚ (H1Q (Quot (NonOrientableRel p 1))) = p := by
  simpa using (nonOrientableActualSingleBoundaryH1Coordinates p).finrank_eq

open CategoryTheory

/-! Concrete positive-loop normalized actual singular H1 coordinates.
The existing genuine Hurewicz basis is used ONLY for its proved dimension.
All new coordinate projections and their standard-generator equations are actual maps. -/

def actualCircleBouquetCoordinateProjectionRaw (m : ℕ) (i : Fin m) :
    C(ActualCircleBouquetRaw m, Circle) where
  toFun := Sum.elim (fun _ : Unit => 1) (fun x : Fin m × Circle => if x.1 = i then x.2 else 1)
  continuous_toFun := continuous_const.sumElim (continuous_prod_of_discrete_left.mpr fun j => by
    by_cases hj : j = i
    · simp only [hj, ite_true]; fun_prop
    · simpa [hj] using (continuous_const : Continuous (fun _ : Circle => (1 : Circle))))

def actualCircleBouquetCoordinateProjection (m : ℕ) (i : Fin m) : C(ActualCircleBouquet m, Circle) where
  toFun := Quot.lift (actualCircleBouquetCoordinateProjectionRaw m i) (by
    intro a b h; cases h with
    | root j => simp [actualCircleBouquetCoordinateProjectionRaw])
  continuous_toFun := continuous_quot_lift _ (actualCircleBouquetCoordinateProjectionRaw m i).continuous

@[simp] theorem actualCircleBouquetCoordinateProjection_component (m : ℕ) (i j : Fin m) (z : Circle) :
    actualCircleBouquetCoordinateProjection m i (actualCircleBouquetComponent m j z) =
      if j = i then z else 1 := rfl

@[simp] theorem actualCircleBouquetCoordinateProjection_vertex (m : ℕ) (i : Fin m) :
    actualCircleBouquetCoordinateProjection m i (actualCircleBouquetVertex m) = 1 := rfl

theorem actualCircleBouquetCoordinateProjection_comp_component (m : ℕ) (i j : Fin m) :
    (actualCircleBouquetCoordinateProjection m i).comp (actualCircleBouquetComponent m j) =
      if j = i then ContinuousMap.id Circle else ContinuousMap.const Circle 1 := by
  ext z
  by_cases h : j = i <;> simp [h]

theorem actualH1Map_comp {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) :
    (H1Functor.map (TopCat.ofHom (g.comp f))).hom =
      (H1Functor.map (TopCat.ofHom g)).hom.comp (H1Functor.map (TopCat.ofHom f)).hom := by
  change (H1Functor.map (TopCat.ofHom f ≫ TopCat.ofHom g)).hom = _
  rw [H1Functor.map_comp]
  rfl

theorem actualH1Map_circle_const_zero :
    (H1Functor.map (TopCat.ofHom (ContinuousMap.const Circle (1 : Circle)))).hom = 0 := by
  have he : ContinuousMap.const Circle (1 : Circle) =
      (ContinuousMap.const Unit (1 : Circle)).comp (ContinuousMap.const Circle ()) := rfl
  rw [he, actualH1Map_comp, actualH1Map_zero_of_contractible]
  exact LinearMap.zero_comp _

def actualCircleBouquetCoordinateH1 (m : ℕ) (i : Fin m) : H1Q (ActualCircleBouquet m) →ₗ[ℚ] ℚ :=
  circleH1Coordinates.toLinearMap.comp
    (H1Functor.map (TopCat.ofHom (actualCircleBouquetCoordinateProjection m i))).hom

theorem actualCircleBouquetCoordinateH1_component (m : ℕ) (i j : Fin m) (q : ℚ) :
    actualCircleBouquetCoordinateH1 m i (actualCircleBouquetComponentH1 m j q) =
      if j = i then q else 0 := by
  unfold actualCircleBouquetCoordinateH1 actualCircleBouquetComponentH1
  change circleH1Coordinates ((H1Functor.map (TopCat.ofHom (actualCircleBouquetCoordinateProjection m i))).hom
    ((H1Functor.map (TopCat.ofHom (actualCircleBouquetComponent m j))).hom (circleH1Coordinates.symm q))) = _
  rw [← LinearMap.comp_apply, ← actualH1Map_comp, actualCircleBouquetCoordinateProjection_comp_component]
  by_cases h : j = i
  · simp only [h, ite_true]
    change circleH1Coordinates ((H1Functor.map (𝟙 (TopCat.of Circle))).hom (circleH1Coordinates.symm q)) = q
    rw [H1Functor.map_id]
    exact circleH1Coordinates.apply_symm_apply q
  · simp only [h, ite_false, actualH1Map_circle_const_zero, LinearMap.zero_apply, map_zero]

def actualCircleBouquetPhysicalCoordinateMap (m : ℕ) : H1Q (ActualCircleBouquet m) →ₗ[ℚ] (Fin m → ℚ) :=
  LinearMap.pi (actualCircleBouquetCoordinateH1 m)

def actualCircleBouquetPhysicalVectorMap (m : ℕ) : (Fin m → ℚ) →ₗ[ℚ] H1Q (ActualCircleBouquet m) where
  toFun v := ∑ i : Fin m, actualCircleBouquetComponentH1 m i (v i)
  map_add' v w := by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c v := by simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

theorem actualCircleBouquetPhysicalCoordinateMap_vector (m : ℕ) (v : Fin m → ℚ) :
    actualCircleBouquetPhysicalCoordinateMap m (actualCircleBouquetPhysicalVectorMap m v) = v := by
  ext j
  change actualCircleBouquetCoordinateH1 m j (∑ i : Fin m, actualCircleBouquetComponentH1 m i (v i)) = v j
  rw [map_sum]
  simp only [actualCircleBouquetCoordinateH1_component]
  simp

theorem actualCircleBouquetPhysicalCoordinateMap_bijective (m : ℕ) :
    Function.Bijective (actualCircleBouquetPhysicalCoordinateMap m) := by
  let _ := actualCircleBouquetH1_finiteDimensional m
  have hs : Function.Surjective (actualCircleBouquetPhysicalCoordinateMap m) := fun v =>
    ⟨actualCircleBouquetPhysicalVectorMap m v, actualCircleBouquetPhysicalCoordinateMap_vector m v⟩
  have hr : Module.finrank ℚ (H1Q (ActualCircleBouquet m)) = Module.finrank ℚ (Fin m → ℚ) := by
    simpa using actualCircleBouquetH1_finrank m
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mpr hs, hs⟩

def actualCircleBouquetPhysicalH1Coordinates (m : ℕ) : H1Q (ActualCircleBouquet m) ≃ₗ[ℚ] (Fin m → ℚ) :=
  LinearEquiv.ofBijective _ (actualCircleBouquetPhysicalCoordinateMap_bijective m)

theorem actualCircleBouquetPhysicalH1Coordinates_component (m : ℕ) (i : Fin m) (q : ℚ) :
    actualCircleBouquetPhysicalH1Coordinates m (actualCircleBouquetComponentH1 m i q) = Pi.single i q := by
  ext j
  change actualCircleBouquetCoordinateH1 m j (actualCircleBouquetComponentH1 m i q) = _
  rw [actualCircleBouquetCoordinateH1_component]
  by_cases h : i = j <;> simp [h, Pi.single_apply]

/-! Literal graph/word generator naturality and ORIGINAL inclusion H1 injection. -/

theorem actualH1Map_id {X : Type u} [TopologicalSpace X] :
    (H1Functor.map (TopCat.ofHom (ContinuousMap.id X))).hom = LinearMap.id := by
  change (H1Functor.map (𝟙 (TopCat.of X))).hom = _
  rw [H1Functor.map_id]
  rfl

theorem actualSurfaceStarGraphZeroBoundaryCollapse_comp_handle (m : ℕ) (i : Fin m) :
    (actualSurfaceStarGraphZeroBoundaryCollapse m).comp (actualSurfaceStarGraphHandle m 0 i) =
      actualCircleBouquetComponent m i := by
  ext z
  rfl

def actualSurfaceStarGraphZeroBoundaryPhysicalH1Coordinates (m : ℕ) :
    H1Q (ActualSurfaceStarGraph m 0) ≃ₗ[ℚ] (Fin m → ℚ) :=
  (homotopyEquivH1LinearEquiv (actualSurfaceStarGraphZeroBoundaryBouquetEquiv m)).trans
    (actualCircleBouquetPhysicalH1Coordinates m)

theorem actualSurfaceStarGraphZeroBoundaryPhysicalH1Coordinates_handle (m : ℕ) (i : Fin m) (q : ℚ) :
    actualSurfaceStarGraphZeroBoundaryPhysicalH1Coordinates m
      ((H1Functor.map (TopCat.ofHom (actualSurfaceStarGraphHandle m 0 i))).hom (circleH1Coordinates.symm q)) =
      Pi.single i q := by
  change actualCircleBouquetPhysicalH1Coordinates m
    ((H1Functor.map (TopCat.ofHom (actualSurfaceStarGraphZeroBoundaryCollapse m))).hom
      ((H1Functor.map (TopCat.ofHom (actualSurfaceStarGraphHandle m 0 i))).hom (circleH1Coordinates.symm q))) = _
  rw [← LinearMap.comp_apply, ← actualH1Map_comp, actualSurfaceStarGraphZeroBoundaryCollapse_comp_handle]
  exact actualCircleBouquetPhysicalH1Coordinates_component m i q

theorem actualOrientableSingleBoundaryWordQuotientMap_comp_handleCircle (p : ℕ) (i : Fin (2 * p)) :
    (actualOrientableSingleBoundaryWordQuotientMap p).comp (actualOrientableSingleBoundaryHandleWordCircle p i) =
      actualSurfaceStarGraphHandle (2 * p) 0 i := by
  ext z
  obtain ⟨t, rfl⟩ := actualPositiveLoop_surjective z
  change actualOrientableSingleBoundaryWordQuotientMap p
    (actualOrientableSingleBoundaryHandleWordCircle p i (positiveLoop t)) = _
  rw [actualOrientableSingleBoundaryHandleWordCircle, circleOfClosedUnitParameter_at]
  exact actualOrientableSingleBoundaryWordQuotientMap_handleParameter p i t

theorem actualNonOrientableSingleBoundaryWordQuotientMap_comp_handleCircle (p : ℕ) (i : Fin p) :
    (actualNonOrientableSingleBoundaryWordQuotientMap p).comp (actualNonOrientableSingleBoundaryHandleWordCircle p i) =
      actualSurfaceStarGraphHandle p 0 i := by
  ext z
  obtain ⟨t, rfl⟩ := actualPositiveLoop_surjective z
  change actualNonOrientableSingleBoundaryWordQuotientMap p
    (actualNonOrientableSingleBoundaryHandleWordCircle p i (positiveLoop t)) = _
  rw [actualNonOrientableSingleBoundaryHandleWordCircle, circleOfClosedUnitParameter_at]
  exact actualNonOrientableSingleBoundaryWordQuotientMap_handleParameter p i t

def actualOrientableSingleBoundaryWordPhysicalH1Coordinates (p : ℕ) :
    H1Q (Quot (ActualOrientableWordRel p 1)) ≃ₗ[ℚ] (Fin (2 * p) → ℚ) :=
  (homotopyEquivH1LinearEquiv (actualOrientableSingleBoundaryWordGraphHomeomorph p).toHomotopyEquiv).trans
    (actualSurfaceStarGraphZeroBoundaryPhysicalH1Coordinates (2 * p))

def actualNonOrientableSingleBoundaryWordPhysicalH1Coordinates (p : ℕ) :
    H1Q (Quot (ActualNonOrientableWordRel p 1)) ≃ₗ[ℚ] (Fin p → ℚ) :=
  (homotopyEquivH1LinearEquiv (actualNonOrientableSingleBoundaryWordGraphHomeomorph p).toHomotopyEquiv).trans
    (actualSurfaceStarGraphZeroBoundaryPhysicalH1Coordinates p)

theorem actualOrientableSingleBoundaryWordPhysicalH1Coordinates_handle (p : ℕ) (i : Fin (2 * p)) (q : ℚ) :
    actualOrientableSingleBoundaryWordPhysicalH1Coordinates p
      ((H1Functor.map (TopCat.ofHom (actualOrientableSingleBoundaryHandleWordCircle p i))).hom (circleH1Coordinates.symm q)) =
      Pi.single i q := by
  change actualSurfaceStarGraphZeroBoundaryPhysicalH1Coordinates (2 * p)
    ((H1Functor.map (TopCat.ofHom (actualOrientableSingleBoundaryWordQuotientMap p))).hom
      ((H1Functor.map (TopCat.ofHom (actualOrientableSingleBoundaryHandleWordCircle p i))).hom (circleH1Coordinates.symm q))) = _
  rw [← LinearMap.comp_apply, ← actualH1Map_comp, actualOrientableSingleBoundaryWordQuotientMap_comp_handleCircle]
  exact actualSurfaceStarGraphZeroBoundaryPhysicalH1Coordinates_handle (2 * p) i q

theorem actualNonOrientableSingleBoundaryWordPhysicalH1Coordinates_handle (p : ℕ) (i : Fin p) (q : ℚ) :
    actualNonOrientableSingleBoundaryWordPhysicalH1Coordinates p
      ((H1Functor.map (TopCat.ofHom (actualNonOrientableSingleBoundaryHandleWordCircle p i))).hom (circleH1Coordinates.symm q)) =
      Pi.single i q := by
  change actualSurfaceStarGraphZeroBoundaryPhysicalH1Coordinates p
    ((H1Functor.map (TopCat.ofHom (actualNonOrientableSingleBoundaryWordQuotientMap p))).hom
      ((H1Functor.map (TopCat.ofHom (actualNonOrientableSingleBoundaryHandleWordCircle p i))).hom (circleH1Coordinates.symm q))) = _
  rw [← LinearMap.comp_apply, ← actualH1Map_comp, actualNonOrientableSingleBoundaryWordQuotientMap_comp_handleCircle]
  exact actualSurfaceStarGraphZeroBoundaryPhysicalH1Coordinates_handle p i q

/-- Actual closed-arc retraction supplies H1 left inverse; no H1 injection certificate input. -/
theorem actualDiscRestrictedQuotientInclusion_H1_injective
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop)
    (s : Set Complex.ClosedUnitDisc) (hs : IsClosed s)
    (a b : ℝ) (hab : a ≤ b) (e : s ≃ₜ Set.Icc a b)
    (hr : ∀ x y, r x y → x ∈ s ∧ y ∈ s) :
    Function.Injective (H1Functor.map (TopCat.ofHom (actualDiscRestrictedQuotientInclusion r s))).hom := by
  obtain ⟨R, hmem, hfix⟩ := actualDiscClosedArc_exists_retraction s hs a b hab e
  let P := actualDiscRetractionToRestrictedQuotient r s R hmem hfix hr
  have hcomp : P.comp (actualDiscRestrictedQuotientInclusion r s) = ContinuousMap.id _ :=
    actualDiscRetractionToRestrictedQuotient_comp_inclusion r s R hmem hfix hr
  apply Function.LeftInverse.injective (g := (H1Functor.map (TopCat.ofHom P)).hom)
  intro x
  change ((H1Functor.map (TopCat.ofHom P)).hom.comp
    (H1Functor.map (TopCat.ofHom (actualDiscRestrictedQuotientInclusion r s))).hom) x = x
  rw [← actualH1Map_comp, hcomp, actualH1Map_id]
  rfl

theorem orientableActualWordInclusion_H1_injective (p n : ℕ) (hn : 0 < n) :
    Function.Injective (H1Functor.map (TopCat.ofHom (orientableActualWordInclusion p n hn))).hom := by
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hd : 3 ≤ 4 * (p : ℝ) + 3 * n := by nlinarith [(Nat.cast_nonneg p : 0 ≤ (p : ℝ))]
  have hb := actualDiscUnpairedGapArc_bounds _ hd
  have hi := actualDiscRestrictedQuotientInclusion_H1_injective
    (OrientableRel p n) (orientableActualGapArc p n)
    (actualDiscBoundaryArc_isClosed _ _) _ _ hb.1 (actualDiscBoundaryArcHomeomorph _ _ hb.2)
    (orientableRel_in_actualGapArc p n hn)
  have hh := (homotopyEquivH1LinearEquiv (orientableActualWordQuotientHomeomorph p n hn).symm.toHomotopyEquiv).injective
  change Function.Injective (H1Functor.map (TopCat.ofHom
    ((actualDiscRestrictedQuotientInclusion (OrientableRel p n) (orientableActualGapArc p n)).comp
      ⟨(orientableActualWordQuotientHomeomorph p n hn).symm,
        (orientableActualWordQuotientHomeomorph p n hn).symm.continuous⟩))).hom
  rw [actualH1Map_comp]
  exact hi.comp hh

theorem nonOrientableActualWordInclusion_H1_injective (p n : ℕ) (hn : 0 < n) :
    Function.Injective (H1Functor.map (TopCat.ofHom (nonOrientableActualWordInclusion p n hn))).hom := by
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hd : 3 ≤ 2 * (p : ℝ) + 3 * n := by nlinarith [(Nat.cast_nonneg p : 0 ≤ (p : ℝ))]
  have hb := actualDiscUnpairedGapArc_bounds _ hd
  have hi := actualDiscRestrictedQuotientInclusion_H1_injective
    (NonOrientableRel p n) (nonOrientableActualGapArc p n)
    (actualDiscBoundaryArc_isClosed _ _) _ _ hb.1 (actualDiscBoundaryArcHomeomorph _ _ hb.2)
    (nonOrientableRel_in_actualGapArc p n hn)
  have hh := (homotopyEquivH1LinearEquiv (nonOrientableActualWordQuotientHomeomorph p n hn).symm.toHomotopyEquiv).injective
  change Function.Injective (H1Functor.map (TopCat.ofHom
    ((actualDiscRestrictedQuotientInclusion (NonOrientableRel p n) (nonOrientableActualGapArc p n)).comp
      ⟨(nonOrientableActualWordQuotientHomeomorph p n hn).symm,
        (nonOrientableActualWordQuotientHomeomorph p n hn).symm.continuous⟩))).hom
  rw [actualH1Map_comp]
  exact hi.comp hh

/-! ORIGINAL model H1 coordinates from the literal retained inclusion,
with physical positive handle parameters and commuting on all singular classes. -/

theorem orientableActualSingleBoundaryInclusionH1_bijective (p : ℕ) :
    Function.Bijective (H1Functor.map (TopCat.ofHom (orientableActualWordInclusion p 1 (by omega)))).hom := by
  let _ := (actualOrientableSingleBoundaryWordPhysicalH1Coordinates p).symm.finiteDimensional
  let _ := (orientableActualSingleBoundaryH1Coordinates p).symm.finiteDimensional
  have hi := orientableActualWordInclusion_H1_injective p 1 (by omega)
  have hr : Module.finrank ℚ (H1Q (Quot (ActualOrientableWordRel p 1))) =
      Module.finrank ℚ (H1Q (Quot (OrientableRel p 1))) :=
    (actualOrientableSingleBoundaryWordPhysicalH1Coordinates p).finrank_eq.trans
      (orientableActualSingleBoundaryH1Coordinates p).finrank_eq.symm
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp hi⟩

theorem nonOrientableActualSingleBoundaryInclusionH1_bijective (p : ℕ) :
    Function.Bijective (H1Functor.map (TopCat.ofHom (nonOrientableActualWordInclusion p 1 (by omega)))).hom := by
  let _ := (actualNonOrientableSingleBoundaryWordPhysicalH1Coordinates p).symm.finiteDimensional
  let _ := (nonOrientableActualSingleBoundaryH1Coordinates p).symm.finiteDimensional
  have hi := nonOrientableActualWordInclusion_H1_injective p 1 (by omega)
  have hr : Module.finrank ℚ (H1Q (Quot (ActualNonOrientableWordRel p 1))) =
      Module.finrank ℚ (H1Q (Quot (NonOrientableRel p 1))) :=
    (actualNonOrientableSingleBoundaryWordPhysicalH1Coordinates p).finrank_eq.trans
      (nonOrientableActualSingleBoundaryH1Coordinates p).finrank_eq.symm
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp hi⟩

def orientableActualSingleBoundaryInclusionH1Equiv (p : ℕ) :
    H1Q (Quot (ActualOrientableWordRel p 1)) ≃ₗ[ℚ] H1Q (Quot (OrientableRel p 1)) :=
  LinearEquiv.ofBijective _ (orientableActualSingleBoundaryInclusionH1_bijective p)

def nonOrientableActualSingleBoundaryInclusionH1Equiv (p : ℕ) :
    H1Q (Quot (ActualNonOrientableWordRel p 1)) ≃ₗ[ℚ] H1Q (Quot (NonOrientableRel p 1)) :=
  LinearEquiv.ofBijective _ (nonOrientableActualSingleBoundaryInclusionH1_bijective p)

def orientableActualSingleBoundaryPhysicalH1Coordinates (p : ℕ) :
    H1Q (Quot (OrientableRel p 1)) ≃ₗ[ℚ] (Fin (2 * p) → ℚ) :=
  (orientableActualSingleBoundaryInclusionH1Equiv p).symm.trans
    (actualOrientableSingleBoundaryWordPhysicalH1Coordinates p)

def nonOrientableActualSingleBoundaryPhysicalH1Coordinates (p : ℕ) :
    H1Q (Quot (NonOrientableRel p 1)) ≃ₗ[ℚ] (Fin p → ℚ) :=
  (nonOrientableActualSingleBoundaryInclusionH1Equiv p).symm.trans
    (actualNonOrientableSingleBoundaryWordPhysicalH1Coordinates p)

theorem orientableActualSingleBoundaryPhysicalH1Coordinates_inclusion (p : ℕ)
    (x : H1Q (Quot (ActualOrientableWordRel p 1))) :
    orientableActualSingleBoundaryPhysicalH1Coordinates p
      ((H1Functor.map (TopCat.ofHom (orientableActualWordInclusion p 1 (by omega)))).hom x) =
      actualOrientableSingleBoundaryWordPhysicalH1Coordinates p x := by
  change actualOrientableSingleBoundaryWordPhysicalH1Coordinates p
    ((orientableActualSingleBoundaryInclusionH1Equiv p).symm ((orientableActualSingleBoundaryInclusionH1Equiv p) x)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem nonOrientableActualSingleBoundaryPhysicalH1Coordinates_inclusion (p : ℕ)
    (x : H1Q (Quot (ActualNonOrientableWordRel p 1))) :
    nonOrientableActualSingleBoundaryPhysicalH1Coordinates p
      ((H1Functor.map (TopCat.ofHom (nonOrientableActualWordInclusion p 1 (by omega)))).hom x) =
      actualNonOrientableSingleBoundaryWordPhysicalH1Coordinates p x := by
  change actualNonOrientableSingleBoundaryWordPhysicalH1Coordinates p
    ((nonOrientableActualSingleBoundaryInclusionH1Equiv p).symm ((nonOrientableActualSingleBoundaryInclusionH1Equiv p) x)) = _
  rw [LinearEquiv.symm_apply_apply]

def orientableActualSingleBoundaryPhysicalHandleCircle (p : ℕ) (i : Fin (2 * p)) :
    C(Circle, Quot (OrientableRel p 1)) :=
  (orientableActualWordInclusion p 1 (by omega)).comp (actualOrientableSingleBoundaryHandleWordCircle p i)

def nonOrientableActualSingleBoundaryPhysicalHandleCircle (p : ℕ) (i : Fin p) :
    C(Circle, Quot (NonOrientableRel p 1)) :=
  (nonOrientableActualWordInclusion p 1 (by omega)).comp (actualNonOrientableSingleBoundaryHandleWordCircle p i)

theorem orientableActualSingleBoundaryPhysicalH1Coordinates_handle (p : ℕ) (i : Fin (2 * p)) (q : ℚ) :
    orientableActualSingleBoundaryPhysicalH1Coordinates p
      ((H1Functor.map (TopCat.ofHom (orientableActualSingleBoundaryPhysicalHandleCircle p i))).hom
        (circleH1Coordinates.symm q)) = Pi.single i q := by
  rw [orientableActualSingleBoundaryPhysicalHandleCircle, actualH1Map_comp]
  change orientableActualSingleBoundaryPhysicalH1Coordinates p
    ((H1Functor.map (TopCat.ofHom (orientableActualWordInclusion p 1 (by omega)))).hom
      ((H1Functor.map (TopCat.ofHom (actualOrientableSingleBoundaryHandleWordCircle p i))).hom (circleH1Coordinates.symm q))) = _
  rw [orientableActualSingleBoundaryPhysicalH1Coordinates_inclusion]
  exact actualOrientableSingleBoundaryWordPhysicalH1Coordinates_handle p i q

theorem nonOrientableActualSingleBoundaryPhysicalH1Coordinates_handle (p : ℕ) (i : Fin p) (q : ℚ) :
    nonOrientableActualSingleBoundaryPhysicalH1Coordinates p
      ((H1Functor.map (TopCat.ofHom (nonOrientableActualSingleBoundaryPhysicalHandleCircle p i))).hom
        (circleH1Coordinates.symm q)) = Pi.single i q := by
  rw [nonOrientableActualSingleBoundaryPhysicalHandleCircle, actualH1Map_comp]
  change nonOrientableActualSingleBoundaryPhysicalH1Coordinates p
    ((H1Functor.map (TopCat.ofHom (nonOrientableActualWordInclusion p 1 (by omega)))).hom
      ((H1Functor.map (TopCat.ofHom (actualNonOrientableSingleBoundaryHandleWordCircle p i))).hom (circleH1Coordinates.symm q))) = _
  rw [nonOrientableActualSingleBoundaryPhysicalH1Coordinates_inclusion]
  exact actualNonOrientableSingleBoundaryWordPhysicalH1Coordinates_handle p i q

theorem orientableActualSingleBoundaryPhysicalHandleCircle_even_at (p : ℕ) (i : Fin p) (t : unitInterval) :
    orientableActualSingleBoundaryPhysicalHandleCircle p ⟨2 * i.val, by omega⟩ (positiveLoop t) =
      Quot.mk (OrientableRel p 1) (Complex.ClosedUnitDisc.bdyPtOfReal
        ((4 * (i.val : ℝ) + (t : ℝ)) / (4 * (p : ℝ) + 3))) := by
  change orientableActualWordInclusion p 1 (by omega)
    (actualOrientableSingleBoundaryHandleWordCircle p ⟨2 * i.val, by omega⟩ (positiveLoop t)) = _
  rw [actualOrientableSingleBoundaryHandleWordCircle, circleOfClosedUnitParameter_at,
    actualOrientableSingleBoundaryHandleWordParameter_even, orientableActualWordInclusion_mk]
  simp only [actualModelWordPoint, actualOrientableWordAFirst, actualModelHandleWordCoordinate,
    Nat.cast_ofNat, Nat.cast_one, mul_one]

theorem orientableActualSingleBoundaryPhysicalHandleCircle_odd_at (p : ℕ) (i : Fin p) (t : unitInterval) :
    orientableActualSingleBoundaryPhysicalHandleCircle p ⟨2 * i.val + 1, by omega⟩ (positiveLoop t) =
      Quot.mk (OrientableRel p 1) (Complex.ClosedUnitDisc.bdyPtOfReal
        ((4 * (i.val : ℝ) + (1 + (t : ℝ))) / (4 * (p : ℝ) + 3))) := by
  change orientableActualWordInclusion p 1 (by omega)
    (actualOrientableSingleBoundaryHandleWordCircle p ⟨2 * i.val + 1, by omega⟩ (positiveLoop t)) = _
  rw [actualOrientableSingleBoundaryHandleWordCircle, circleOfClosedUnitParameter_at,
    actualOrientableSingleBoundaryHandleWordParameter_odd, orientableActualWordInclusion_mk]
  simp only [actualModelWordPoint, actualOrientableWordBFirst, actualModelHandleWordCoordinate,
    Nat.cast_ofNat, Nat.cast_one, mul_one]

theorem nonOrientableActualSingleBoundaryPhysicalHandleCircle_at (p : ℕ) (i : Fin p) (t : unitInterval) :
    nonOrientableActualSingleBoundaryPhysicalHandleCircle p i (positiveLoop t) =
      Quot.mk (NonOrientableRel p 1) (Complex.ClosedUnitDisc.bdyPtOfReal
        ((2 * (i.val : ℝ) + (t : ℝ)) / (2 * (p : ℝ) + 3))) := by
  change nonOrientableActualWordInclusion p 1 (by omega)
    (actualNonOrientableSingleBoundaryHandleWordCircle p i (positiveLoop t)) = _
  rw [actualNonOrientableSingleBoundaryHandleWordCircle, circleOfClosedUnitParameter_at,
    actualNonOrientableSingleBoundaryHandleWordParameter_first, nonOrientableActualWordInclusion_mk]
  simp only [actualModelWordPoint, actualNonOrientableWordAFirst, actualModelHandleWordCoordinate,
    Nat.cast_ofNat, Nat.cast_one, mul_one]

/-! Exact existing physical loop classes and literal h coefficient signs. -/

theorem actualLoopClass_eq_of_pointwise {X : Type u} [TopologicalSpace X] {x y : X}
    (γ : Path x x) (δ : Path y y) (h : ∀ t, γ t = δ t) : loopClass γ = loopClass δ := by
  have hxy : x = y := by simpa only [Path.source] using h 0
  subst y
  have he : γ = δ := by ext t; exact h t
  rw [he]

theorem orientableActualSingleBoundaryPhysicalHandleCircle_even_loopClass (p : ℕ) (i : Fin p) :
    loopClass (positiveLoop.map (orientableActualSingleBoundaryPhysicalHandleCircle p ⟨2 * i.val, by omega⟩).continuous) =
      loopClass (orientableHandleALoop p 1 i) := by
  apply actualLoopClass_eq_of_pointwise
  intro t
  change orientableActualSingleBoundaryPhysicalHandleCircle p ⟨2 * i.val, by omega⟩ (positiveLoop t) =
    (orientableHandleALoop p 1 i) t
  rw [orientableActualSingleBoundaryPhysicalHandleCircle_even_at]
  change Quot.mk (OrientableRel p 1) (Complex.ClosedUnitDisc.bdyPtOfReal
    ((4 * (i.val : ℝ) + (t : ℝ)) / (4 * (p : ℝ) + 3))) =
    Quot.mk (OrientableRel p 1) (Complex.ClosedUnitDisc.bdyPtOfReal
      ((4 * (i.val : ℝ) + (4 * (i.val : ℝ) + 1 - 4 * (i.val : ℝ)) * (t : ℝ)) /
        (4 * (p : ℝ) + 3 * ((1 : ℕ) : ℝ))))
  norm_num only [Nat.cast_one, mul_one]
  congr 2
  ring

theorem orientableActualSingleBoundaryPhysicalHandleCircle_odd_loopClass (p : ℕ) (i : Fin p) :
    loopClass (positiveLoop.map (orientableActualSingleBoundaryPhysicalHandleCircle p ⟨2 * i.val + 1, by omega⟩).continuous) =
      loopClass (orientableHandleBLoop p 1 i) := by
  apply actualLoopClass_eq_of_pointwise
  intro t
  change orientableActualSingleBoundaryPhysicalHandleCircle p ⟨2 * i.val + 1, by omega⟩ (positiveLoop t) =
    (orientableHandleBLoop p 1 i) t
  rw [orientableActualSingleBoundaryPhysicalHandleCircle_odd_at]
  change Quot.mk (OrientableRel p 1) (Complex.ClosedUnitDisc.bdyPtOfReal
    ((4 * (i.val : ℝ) + (1 + (t : ℝ))) / (4 * (p : ℝ) + 3))) =
    Quot.mk (OrientableRel p 1) (Complex.ClosedUnitDisc.bdyPtOfReal
      ((4 * (i.val : ℝ) + 1 + (4 * (i.val : ℝ) + 2 - (4 * (i.val : ℝ) + 1)) * (t : ℝ)) /
        (4 * (p : ℝ) + 3 * ((1 : ℕ) : ℝ))))
  norm_num only [Nat.cast_one, mul_one]
  congr 2
  ring

theorem nonOrientableActualSingleBoundaryPhysicalHandleCircle_loopClass (p : ℕ) (i : Fin p) :
    loopClass (positiveLoop.map (nonOrientableActualSingleBoundaryPhysicalHandleCircle p i).continuous) =
      loopClass (nonOrientableHandleLoop p 1 i) := by
  apply actualLoopClass_eq_of_pointwise
  intro t
  change nonOrientableActualSingleBoundaryPhysicalHandleCircle p i (positiveLoop t) =
    (nonOrientableHandleLoop p 1 i) t
  rw [nonOrientableActualSingleBoundaryPhysicalHandleCircle_at]
  change Quot.mk (NonOrientableRel p 1) (Complex.ClosedUnitDisc.bdyPtOfReal
    ((2 * (i.val : ℝ) + (t : ℝ)) / (2 * (p : ℝ) + 3))) =
    Quot.mk (NonOrientableRel p 1) (Complex.ClosedUnitDisc.bdyPtOfReal
      ((2 * (i.val : ℝ) + (2 * (i.val : ℝ) + 1 - 2 * (i.val : ℝ)) * (t : ℝ)) /
        (2 * (p : ℝ) + 3 * ((1 : ℕ) : ℝ))))
  norm_num only [Nat.cast_one, mul_one]
  congr 2
  ring

theorem orientableActualSingleBoundaryPhysicalH1Coordinates_aLoop (p : ℕ) (i : Fin p) :
    orientableActualSingleBoundaryPhysicalH1Coordinates p (loopClass (orientableHandleALoop p 1 i)) =
      Pi.single ⟨2 * i.val, by omega⟩ 1 := by
  have h := orientableActualSingleBoundaryPhysicalH1Coordinates_handle p ⟨2 * i.val, by omega⟩ 1
  rw [circleH1Coordinates_symm, one_smul, loopClass_natural,
    orientableActualSingleBoundaryPhysicalHandleCircle_even_loopClass] at h
  exact h

theorem orientableActualSingleBoundaryPhysicalH1Coordinates_bLoop (p : ℕ) (i : Fin p) :
    orientableActualSingleBoundaryPhysicalH1Coordinates p (loopClass (orientableHandleBLoop p 1 i)) =
      Pi.single ⟨2 * i.val + 1, by omega⟩ 1 := by
  have h := orientableActualSingleBoundaryPhysicalH1Coordinates_handle p ⟨2 * i.val + 1, by omega⟩ 1
  rw [circleH1Coordinates_symm, one_smul, loopClass_natural,
    orientableActualSingleBoundaryPhysicalHandleCircle_odd_loopClass] at h
  exact h

theorem nonOrientableActualSingleBoundaryPhysicalH1Coordinates_loop (p : ℕ) (i : Fin p) :
    nonOrientableActualSingleBoundaryPhysicalH1Coordinates p (loopClass (nonOrientableHandleLoop p 1 i)) =
      Pi.single i 1 := by
  have h := nonOrientableActualSingleBoundaryPhysicalH1Coordinates_handle p i 1
  rw [circleH1Coordinates_symm, one_smul, loopClass_natural,
    nonOrientableActualSingleBoundaryPhysicalHandleCircle_loopClass] at h
  exact h

/-- Actual literal sole h map vanishes for the orientable original model. -/
theorem orientableActualSingleBoundaryBoundaryH1_zero (p : ℕ) :
    orientableBoundaryCoefficientMap p 1 0 = 0 := by
  have hz : loopClass (orientableWrittenHLoop p 1 0) = 0 := by
    simpa only [Fin.sum_univ_one] using orientableActualFace_H1_relation p 1 (by omega)
  apply LinearMap.ext
  intro q
  rw [orientableBoundaryCoefficientMap_loop]
  change q • loopClass (orientableWrittenHLoop p 1 0) = 0
  rw [hz, smul_zero]

/-- Exact original negative-angle h convention: +2 on every positive handle. -/
theorem nonOrientableActualSingleBoundaryPhysicalH1Coordinates_boundary (p : ℕ) (q : ℚ) :
    nonOrientableActualSingleBoundaryPhysicalH1Coordinates p (nonOrientableBoundaryCoefficientMap p 1 0 q) =
      fun _ : Fin p => 2 * q := by
  have hr : (2 : ℚ) • (∑ i : Fin p, loopClass (nonOrientableHandleLoop p 1 i)) =
      loopClass (nonOrientableWrittenHLoop p 1 0) := by
    simpa only [Fin.sum_univ_one] using nonOrientableActualFace_H1_relation p 1 (by omega)
  rw [nonOrientableBoundaryCoefficientMap_loop]
  change nonOrientableActualSingleBoundaryPhysicalH1Coordinates p
    (q • loopClass (nonOrientableWrittenHLoop p 1 0)) = _
  rw [← hr, map_smul, map_smul, map_sum]
  simp only [nonOrientableActualSingleBoundaryPhysicalH1Coordinates_loop]
  ext j
  simp [Pi.smul_apply, Finset.sum_apply, Pi.single_apply]
  ring

theorem nonOrientableActualSingleBoundaryBoundaryH1_nonzero (p : ℕ) (hp : 1 ≤ p) :
    nonOrientableBoundaryCoefficientMap p 1 0 ≠ 0 := by
  intro hzero
  have h := nonOrientableActualSingleBoundaryPhysicalH1Coordinates_boundary p 1
  have hz : nonOrientableBoundaryCoefficientMap p 1 0 1 = 0 := by rw [hzero]; rfl
  rw [hz, map_zero] at h
  have hi := congrArg (fun v : Fin p → ℚ => v ⟨0, by omega⟩) h
  norm_num at hi

/-! Explicit one-boundary exponent quotient to actual original singular H1.
The finite nonorientable relation uses +2 handles +1 last generator; that last
algebraic generator maps to NEGATIVE literal h, not an inferred native direction. -/

def singleBoundaryExponentVector (m : ℕ) (a : Fin m → ℚ) : Fin (m + 1) → ℚ :=
  Fin.lastCases 1 a

def singleBoundaryExponentProjection (m : ℕ) (a : Fin m → ℚ) :
    (Fin (m + 1) → ℚ) →ₗ[ℚ] (Fin m → ℚ) where
  toFun v := fun i => v i.castSucc - v (Fin.last m) * a i
  map_add' := by
    intro v w
    ext i
    simp only [Pi.add_apply]
    ring
  map_smul' := by
    intro c v
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem singleBoundaryExponentProjection_surjective (m : ℕ) (a : Fin m → ℚ) :
    Function.Surjective (singleBoundaryExponentProjection m a) := by
  intro x
  refine ⟨Fin.lastCases 0 x, ?_⟩
  ext i
  simp [singleBoundaryExponentProjection]

theorem singleBoundaryExponentProjection_ker (m : ℕ) (a : Fin m → ℚ) :
    LinearMap.ker (singleBoundaryExponentProjection m a) =
      Submodule.span ℚ {singleBoundaryExponentVector m a} := by
  ext v
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro h
    refine ⟨v (Fin.last m), ?_⟩
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [singleBoundaryExponentVector]
    · have hi := congrFun h i
      change v i.castSucc - v (Fin.last m) * a i = 0 at hi
      simp only [Pi.smul_apply, singleBoundaryExponentVector, Fin.lastCases_castSucc, smul_eq_mul]
      linarith
  · rintro ⟨c, rfl⟩
    ext i
    simp [singleBoundaryExponentProjection, singleBoundaryExponentVector]

def singleBoundaryExponentCoordinates (m : ℕ) (a : Fin m → ℚ) :
    RelationModule (m + 1) (singleBoundaryExponentVector m a) ≃ₗ[ℚ] (Fin m → ℚ) :=
  (Submodule.quotEquivOfEq _ _ (singleBoundaryExponentProjection_ker m a).symm).trans
    ((singleBoundaryExponentProjection m a).quotKerEquivOfSurjective
      (singleBoundaryExponentProjection_surjective m a))

theorem singleBoundaryExponentCoordinates_mk (m : ℕ) (a : Fin m → ℚ) (v : Fin (m + 1) → ℚ) :
    singleBoundaryExponentCoordinates m a (Submodule.Quotient.mk v) =
      singleBoundaryExponentProjection m a v := by
  simp only [singleBoundaryExponentCoordinates, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]

theorem singleBoundaryExponentProjection_handle (m : ℕ) (a : Fin m → ℚ) (i : Fin m) (q : ℚ) :
    singleBoundaryExponentProjection m a (Pi.single i.castSucc q) = Pi.single i q := by
  ext j
  simp [singleBoundaryExponentProjection, Pi.single_apply]

theorem singleBoundaryExponentProjection_last (m : ℕ) (a : Fin m → ℚ) (q : ℚ) :
    singleBoundaryExponentProjection m a (Pi.single (Fin.last m) q) = fun i => -q * a i := by
  ext i
  simp [singleBoundaryExponentProjection, Pi.single_apply]

theorem orientableRelationVector_one_boundary_explicit (p : ℕ) :
    orientableRelationVector p 1 = singleBoundaryExponentVector (2 * p) 0 := by
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [orientableRelationVector, singleBoundaryExponentVector]
  · simp [orientableRelationVector, singleBoundaryExponentVector, i.isLt]

theorem nonOrientableRelationVector_one_boundary_explicit (p : ℕ) :
    nonOrientableRelationVector p 1 = singleBoundaryExponentVector p (fun _ => 2) := by
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [nonOrientableRelationVector, singleBoundaryExponentVector]
  · simp [nonOrientableRelationVector, singleBoundaryExponentVector, i.isLt]

def orientableActualSingleBoundaryRelationCoordinates (p : ℕ) :
    OrientableRelationModule p 1 ≃ₗ[ℚ] (Fin (2 * p) → ℚ) :=
  (Submodule.quotEquivOfEq _ _
    (congrArg (fun r : Fin (2 * p + 1) → ℚ => Submodule.span ℚ {r})
      (orientableRelationVector_one_boundary_explicit p))).trans
    (singleBoundaryExponentCoordinates (2 * p) 0)

def nonOrientableActualSingleBoundaryRelationCoordinates (p : ℕ) :
    NonOrientableRelationModule p 1 ≃ₗ[ℚ] (Fin p → ℚ) :=
  (Submodule.quotEquivOfEq _ _
    (congrArg (fun r : Fin (p + 1) → ℚ => Submodule.span ℚ {r})
      (nonOrientableRelationVector_one_boundary_explicit p))).trans
    (singleBoundaryExponentCoordinates p (fun _ => 2))

def orientableActualSingleBoundaryRelationComparison (p : ℕ) :
    OrientableRelationModule p 1 ≃ₗ[ℚ] H1Q (Quot (OrientableRel p 1)) :=
  (orientableActualSingleBoundaryRelationCoordinates p).trans
    (orientableActualSingleBoundaryPhysicalH1Coordinates p).symm

def nonOrientableActualSingleBoundaryRelationComparison (p : ℕ) :
    NonOrientableRelationModule p 1 ≃ₗ[ℚ] H1Q (Quot (NonOrientableRel p 1)) :=
  (nonOrientableActualSingleBoundaryRelationCoordinates p).trans
    (nonOrientableActualSingleBoundaryPhysicalH1Coordinates p).symm

theorem orientableActualSingleBoundaryRelationComparison_mk (p : ℕ) (v : Fin (2 * p + 1) → ℚ) :
    orientableActualSingleBoundaryPhysicalH1Coordinates p
      (orientableActualSingleBoundaryRelationComparison p (Submodule.Quotient.mk v)) =
      singleBoundaryExponentProjection (2 * p) 0 v := by
  simp only [orientableActualSingleBoundaryRelationComparison, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, orientableActualSingleBoundaryRelationCoordinates,
    Submodule.quotEquivOfEq_mk, singleBoundaryExponentCoordinates_mk]

theorem nonOrientableActualSingleBoundaryRelationComparison_mk (p : ℕ) (v : Fin (p + 1) → ℚ) :
    nonOrientableActualSingleBoundaryPhysicalH1Coordinates p
      (nonOrientableActualSingleBoundaryRelationComparison p (Submodule.Quotient.mk v)) =
      singleBoundaryExponentProjection p (fun _ => 2) v := by
  simp only [nonOrientableActualSingleBoundaryRelationComparison, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, nonOrientableActualSingleBoundaryRelationCoordinates,
    Submodule.quotEquivOfEq_mk, singleBoundaryExponentCoordinates_mk]

theorem orientableActualSingleBoundaryRelationComparison_handle (p : ℕ) (i : Fin (2 * p)) (q : ℚ) :
    orientableActualSingleBoundaryRelationComparison p (Submodule.Quotient.mk (Pi.single i.castSucc q)) =
      (H1Functor.map (TopCat.ofHom (orientableActualSingleBoundaryPhysicalHandleCircle p i))).hom
        (circleH1Coordinates.symm q) := by
  apply (orientableActualSingleBoundaryPhysicalH1Coordinates p).injective
  rw [orientableActualSingleBoundaryRelationComparison_mk,
    orientableActualSingleBoundaryPhysicalH1Coordinates_handle,
    singleBoundaryExponentProjection_handle]

theorem nonOrientableActualSingleBoundaryRelationComparison_handle (p : ℕ) (i : Fin p) (q : ℚ) :
    nonOrientableActualSingleBoundaryRelationComparison p (Submodule.Quotient.mk (Pi.single i.castSucc q)) =
      (H1Functor.map (TopCat.ofHom (nonOrientableActualSingleBoundaryPhysicalHandleCircle p i))).hom
        (circleH1Coordinates.symm q) := by
  apply (nonOrientableActualSingleBoundaryPhysicalH1Coordinates p).injective
  rw [nonOrientableActualSingleBoundaryRelationComparison_mk,
    nonOrientableActualSingleBoundaryPhysicalH1Coordinates_handle,
    singleBoundaryExponentProjection_handle]

theorem orientableActualSingleBoundaryRelationComparison_last (p : ℕ) (q : ℚ) :
    orientableActualSingleBoundaryRelationComparison p (Submodule.Quotient.mk (Pi.single (Fin.last (2 * p)) q)) =
      orientableBoundaryCoefficientMap p 1 0 q := by
  apply (orientableActualSingleBoundaryPhysicalH1Coordinates p).injective
  rw [orientableActualSingleBoundaryRelationComparison_mk,
    singleBoundaryExponentProjection_last, orientableActualSingleBoundaryBoundaryH1_zero,
    LinearMap.zero_apply, map_zero]
  ext i
  simp

/-- The old finite +2/+1 vector uses negative literal h as its last generator.
This is an exact singular trace equality; it makes no native outward claim. -/
theorem nonOrientableActualSingleBoundaryRelationComparison_last (p : ℕ) (q : ℚ) :
    nonOrientableActualSingleBoundaryRelationComparison p (Submodule.Quotient.mk (Pi.single (Fin.last p) q)) =
      -(nonOrientableBoundaryCoefficientMap p 1 0 q) := by
  apply (nonOrientableActualSingleBoundaryPhysicalH1Coordinates p).injective
  rw [nonOrientableActualSingleBoundaryRelationComparison_mk, singleBoundaryExponentProjection_last,
    map_neg, nonOrientableActualSingleBoundaryPhysicalH1Coordinates_boundary]
  ext i
  simp only [Pi.neg_apply]
  ring

/-- Exact comparison on ALL finite coefficient vectors, not just named generators. -/
theorem orientableActualSingleBoundaryRelationComparison_coefficients (p : ℕ) (v : Fin (2 * p + 1) → ℚ) :
    orientableActualSingleBoundaryRelationComparison p (Submodule.Quotient.mk v) =
      (∑ i : Fin (2 * p),
        (H1Functor.map (TopCat.ofHom (orientableActualSingleBoundaryPhysicalHandleCircle p i))).hom
          (circleH1Coordinates.symm (v i.castSucc))) +
        orientableBoundaryCoefficientMap p 1 0 (v (Fin.last (2 * p))) := by
  apply (orientableActualSingleBoundaryPhysicalH1Coordinates p).injective
  rw [orientableActualSingleBoundaryRelationComparison_mk, map_add, map_sum,
    orientableActualSingleBoundaryBoundaryH1_zero, LinearMap.zero_apply, map_zero, add_zero]
  simp only [orientableActualSingleBoundaryPhysicalH1Coordinates_handle]
  ext j
  simp [singleBoundaryExponentProjection, Finset.sum_apply, Pi.single_apply]

/-- The old finite +2/+1 relation last generator is negative literal h for every vector. -/
theorem nonOrientableActualSingleBoundaryRelationComparison_coefficients (p : ℕ) (v : Fin (p + 1) → ℚ) :
    nonOrientableActualSingleBoundaryRelationComparison p (Submodule.Quotient.mk v) =
      (∑ i : Fin p,
        (H1Functor.map (TopCat.ofHom (nonOrientableActualSingleBoundaryPhysicalHandleCircle p i))).hom
          (circleH1Coordinates.symm (v i.castSucc))) -
        nonOrientableBoundaryCoefficientMap p 1 0 (v (Fin.last p)) := by
  apply (nonOrientableActualSingleBoundaryPhysicalH1Coordinates p).injective
  rw [nonOrientableActualSingleBoundaryRelationComparison_mk, map_sub, map_sum,
    nonOrientableActualSingleBoundaryPhysicalH1Coordinates_boundary]
  simp only [nonOrientableActualSingleBoundaryPhysicalH1Coordinates_handle]
  ext j
  simp [singleBoundaryExponentProjection, Finset.sum_apply, Pi.single_apply, Pi.sub_apply]
  ring

end KnotHolonomy.Geometry.SurfaceClassificationHomology
