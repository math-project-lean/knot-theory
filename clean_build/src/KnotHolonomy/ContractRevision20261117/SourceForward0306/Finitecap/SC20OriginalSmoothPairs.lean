import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC20BarycentricCoordinate
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Manifold Convexity
open scoped Topology ContDiff Manifold Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace SC20Actual

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceCapFilledChartedSpace

open KnotHolonomy.Geometry.SurfaceHomology
open DifferentialGeometry.Topology

/-- Same ULift-Q coefficient object as the retained singular-chain spine. -/
abbrev rationalCoeff : ModuleCat.{0} ℚ := rationalCoefficient.{0}

/-- Complex-valued integration has this Q-module as target, NOT Q and NOT
an invented C-linear structure on the actual rational chain carrier. -/
abbrev complexCoeff : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℂ

section SmoothSubcomplex
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y]

/-- Boundary-correct smooth simplex: locally on its source it has an
AMBIENT TARGET-CHART smooth extension. The extension is E-valued, not
Y-valued on an open weight neighborhood; the latter would incorrectly
exclude simplices meeting a manifold boundary transversely. -/
def hasSmoothNeighborhood (m : SimplexCategoryᵒᵖ)
    (s : (TopCat.toSSet.obj (TopCat.of Y)).obj m) : Prop :=
  ∀ z : StdSimplex ℝ (Fin (m.unop.len + 1)),
    ∃ p : Y, ∃ U : Set (Fin (m.unop.len + 1) → ℝ), IsOpen U ∧
      (fun i => z.weights i) ∈ U ∧
      (∀ w : StdSimplex ℝ (Fin (m.unop.len + 1)),
        (fun i => w.weights i) ∈ U →
        (TopCat.toSSetObjEquiv (TopCat.of Y) m s) w ∈ (extChartAt I p).source) ∧
      ∃ F : (Fin (m.unop.len + 1) → ℝ) → E,
        (∀ a ∈ U, ContMDiffAt 𝓘(ℝ, Fin (m.unop.len + 1) → ℝ)
          𝓘(ℝ, E) ∞ F a) ∧
        ∀ w : StdSimplex ℝ (Fin (m.unop.len + 1)),
          (fun i => w.weights i) ∈ U →
          F (fun i => w.weights i) =
            extChartAt I p ((TopCat.toSSetObjEquiv (TopCat.of Y) m s) w)

/-- Face/degeneracy closure is derived using the actual affine barycentric
pushforward. All chart extensions are locally reindexed, including at
boundary and corner source points; no closure hypothesis is supplied. -/
def smoothSingularSubcomplex : (TopCat.toSSet.obj (TopCat.of Y)).Subcomplex where
  obj m := {s | hasSmoothNeighborhood I m s}
  map {m k} f := by
    intro s hs z
    let A : (Fin (k.unop.len + 1) → ℝ) →L[ℝ] (Fin (m.unop.len + 1) → ℝ) :=
      weightPush (fun i => f.unop i)
    have hMap (w : StdSimplex ℝ (Fin (k.unop.len + 1))) :
        A (fun i => w.weights i) = fun j => (StdSimplex.map f.unop w).weights j :=
      weightPush_onSimplex (fun i => f.unop i) w
    have hNat (w : StdSimplex ℝ (Fin (k.unop.len + 1))) :
        (TopCat.toSSetObjEquiv (TopCat.of Y) k
          ((TopCat.toSSet.obj (TopCat.of Y)).map f s)) w =
        (TopCat.toSSetObjEquiv (TopCat.of Y) m s) (StdSimplex.map f.unop w) :=
      TopCat.toSSetObjEquiv_naturality_apply f.unop s w
    rcases hs (StdSimplex.map f.unop z) with ⟨p, U, hU, hz, hsource, F, hF, hFs⟩
    refine ⟨p, A ⁻¹' U, hU.preimage A.continuous, ?_, ?_, F ∘ A, ?_, ?_⟩
    · change A (fun i => z.weights i) ∈ U
      rw [hMap z]
      exact hz
    · intro w hw
      rw [hNat w]
      apply hsource (StdSimplex.map f.unop w)
      change A (fun i => w.weights i) ∈ U at hw
      rw [hMap w] at hw
      exact hw
    · intro a ha
      exact (hF (A a) ha).comp a (A.contMDiffAt (n := ∞))
    · intro w hw
      change A (fun i => w.weights i) ∈ U at hw
      change F (A (fun i => w.weights i)) = _
      rw [hMap w] at hw ⊢
      rw [hFs (StdSimplex.map f.unop w) hw, hNat w]

/-- The actual canonical mono, not a chosen map between unrelated chains. -/
def smoothChainInclusion :
    ((smoothSingularSubcomplex (Y := Y) I : SSet.{0}).chainComplex rationalCoeff) ⟶
      ((TopCat.toSSet.obj (TopCat.of Y)).chainComplex rationalCoeff) :=
  SSet.chainComplexMap (smoothSingularSubcomplex (Y := Y) I).ι rationalCoeff

/-- Boundary/support simplices are the PREIMAGE of the inclusion in this
smooth subcomplex. No claim that every continuous boundary simplex is smooth. -/
abbrev smoothRelativePair (B : Set Y) : SSetPair.{0} :=
  (TopPair.toSSetPair.obj (TopPair.ofSubset (X := TopCat.of Y) B)).restrict
    (smoothSingularSubcomplex I)

def smoothRelativePairInclusion (B : Set Y) :
    smoothRelativePair I B ⟶
      TopPair.toSSetPair.obj (TopPair.ofSubset (X := TopCat.of Y) B) :=
  (TopPair.toSSetPair.obj (TopPair.ofSubset (X := TopCat.of Y) B)).restrictι
    (smoothSingularSubcomplex I)

/-- Literal smooth-subcomplex to ordinary relative quotient map. -/
def smoothRelativeChainInclusion (B : Set Y) :=
  SSetPair.chainComplexMap (smoothRelativePairInclusion I B) rationalCoeff

/-- The relative quotient square is the existing pair functor's actual
naturality equality. It is not a smooth/continuous quasi-isomorphism. -/
theorem smooth_relative_quotient_square (B : Set Y) :
    SSet.chainComplexMap (smoothRelativePairInclusion I B).right rationalCoeff ≫
      (TopPair.toSSetPair.obj (TopPair.ofSubset (X := TopCat.of Y) B)).chainComplexπ
        rationalCoeff =
    (smoothRelativePair I B).chainComplexπ rationalCoeff ≫
      smoothRelativeChainInclusion I B := by
  exact SSetPair.chainComplexπ_naturality rationalCoeff (smoothRelativePairInclusion I B)
end SmoothSubcomplex

section CochainOperators
/-- Q-linear Hom from the ACTUAL simplicial chain object to complex values. -/
abbrev Cochain (S : SSet.{0}) (k : ℕ) :=
  ((S.chainComplex rationalCoeff).X k ⟶ complexCoeff)

abbrev RelativeCochain (P : SSetPair.{0}) (k : ℕ) :=
  ((P.chainComplex rationalCoeff).X k ⟶ complexCoeff)

/-- Unscaled ordinary cochain differential, by precomposition with the
actual alternating-face chain differential. No normalized quotient used. -/
def cochainD (S : SSet.{0}) (k : ℕ) (a : Cochain S k) : Cochain S (k + 1) :=
  (S.chainComplex rationalCoeff).d (k + 1) k ≫ a

def relativeCochainD (P : SSetPair.{0}) (k : ℕ)
    (a : RelativeCochain P k) : RelativeCochain P (k + 1) :=
  (P.chainComplex rationalCoeff).d (k + 1) k ≫ a

theorem cochainD_sq (S : SSet.{0}) (k : ℕ) (a : Cochain S k) :
    cochainD S (k + 1) (cochainD S k a) = 0 := by
  unfold cochainD
  rw [← Category.assoc, HomologicalComplex.d_comp_d]
  simp

theorem relativeCochainD_sq (P : SSetPair.{0}) (k : ℕ)
    (a : RelativeCochain P k) :
    relativeCochainD P (k + 1) (relativeCochainD P k a) = 0 := by
  unfold relativeCochainD
  rw [← Category.assoc, HomologicalComplex.d_comp_d]
  simp

/-- Forgetting relative cochains is precomposition with the actual cokernel. -/
def relativeForget (P : SSetPair.{0}) (k : ℕ)
    (a : RelativeCochain P k) : Cochain P.right k :=
  (P.chainComplexπ rationalCoeff).f k ≫ a

theorem relativeForget_d (P : SSetPair.{0}) (k : ℕ)
    (a : RelativeCochain P k) :
    relativeForget P (k + 1) (relativeCochainD P k a) =
      cochainD P.right k (relativeForget P k a) := by
  unfold relativeForget relativeCochainD cochainD
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (fun t => t ≫ a) ((P.chainComplexπ rationalCoeff).comm (k + 1) k)

/-- Actual pullback on cochains induced by a simplicial map. -/
def cochainPullback {S T : SSet.{0}} (f : S ⟶ T) (k : ℕ)
    (a : Cochain T k) : Cochain S k :=
  (SSet.chainComplexMap f rationalCoeff).f k ≫ a

theorem cochainPullback_d {S T : SSet.{0}} (f : S ⟶ T) (k : ℕ)
    (a : Cochain T k) :
    cochainPullback f (k + 1) (cochainD T k a) =
      cochainD S k (cochainPullback f k a) := by
  unfold cochainPullback cochainD
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (fun t => t ≫ a)
    ((SSet.chainComplexMap f rationalCoeff).comm (k + 1) k)
end CochainOperators

#print axioms smoothSingularSubcomplex
#print axioms smooth_relative_quotient_square
#print axioms relativeForget_d
end SC20Actual
end KnotHolonomy.ContractRevision20261117.SourceForward0306
