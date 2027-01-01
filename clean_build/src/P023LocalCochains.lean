import P023CochainContraction
import P013LocalLaws
import P013LocalPointReceiver

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

open Set CategoryTheory CategoryTheory.Limits Opposite Manifold
open scoped Topology ContDiff Manifold Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P023LocalCochains

open SC20Actual SC22 P013Local P013Actual P013SmoothPrism P023Cochain
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledChartedSpace

variable {X : Type} [TopologicalSpace X]

abbrev ordinarySimplicial (X : Type) [TopologicalSpace X] : SSet.{0} :=
  TopCat.toSSet.obj (TopCat.of X)

/-- The actual unnormalized constant singular simplex, in every degree. -/
def ordinaryConstantSimplex (b : X) (k : ℕ) : (ordinarySimplicial X) _⦋k⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋k⦌)).symm (ContinuousMap.const _ b)

theorem ordinaryConstantSimplex_face (b : X) (k : ℕ) (i : Fin (k+2)) :
    (ordinarySimplicial X).δ i (ordinaryConstantSimplex b (k+1)) =
      ordinaryConstantSimplex b k := by
  apply (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋k⦌)).injective
  ext w
  rfl

theorem ordinaryConstantSimplex_push {Y : Type} [TopologicalSpace Y]
    (f : C(X,Y)) (b : X) (k : ℕ) :
    (TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋k⦌)
      (ordinaryConstantSimplex b k) = ordinaryConstantSimplex (f b) k := by
  apply (TopCat.toSSetObjEquiv (TopCat.of Y) (op ⦋k⦌)).injective
  ext w
  rfl

theorem ordinaryConstantSimplex_endpoint (b : X) (k : ℕ)
    (s : (ordinarySimplicial X) _⦋k⦌) :
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.const X b))).app (op ⦋k⦌) s =
      ordinaryConstantSimplex b k := by
  apply (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋k⦌)).injective
  ext w
  rfl

@[simp] theorem ordinaryConstantSimplex_zero (b : X) :
    ordinaryConstantSimplex b 0 = DR03.point0 (TopCat.of X) b := rfl

/-- The original rational coefficient one, inserted through the actual
degree-zero coproduct map. -/
def ordinaryUnit0 (b : X) : ((ordinarySimplicial X).chainComplex rationalCoeff).X 0 :=
  DR03.unit0 (ordinarySimplicial X) (ordinaryConstantSimplex b 0)

@[simp] theorem ordinaryUnit0_original (b : X) :
    ordinaryUnit0 b = DR03.unit0 (ordinarySimplicial X) (DR03.point0 (TopCat.of X) b) := rfl

theorem ordinary_constant_unit0 (b : X) (z : ℂ) :
    (constantCochain (ordinarySimplicial X) 0 z).hom (ordinaryUnit0 b) = z :=
  cochainOfValues_generator (ordinarySimplicial X) 0 (fun _ => z) (ordinaryConstantSimplex b 0)

theorem ordinary_value_unit0 (b : X) (a : Cochain (ordinarySimplicial X) 0) :
    cochainValue (ordinarySimplicial X) 0 a (ordinaryConstantSimplex b 0) =
      a.hom (ordinaryUnit0 b) := rfl

section Ordinary

variable (E : Set X) (b : X)
    (H : (ContinuousMap.id X).Homotopy (ContinuousMap.const X b))
    (hE : ∀ (t : unitInterval) (y : X), y ∈ E → H (t,y) ∈ E)

include E b H hE

theorem ordinary_positive_exact (k : ℕ) (a : Cochain (ordinarySimplicial X) (k+1))
    (ha : cochainD (ordinarySimplicial X) (k+1) a = 0) :
    ∃ eta : Cochain (ordinarySimplicial X) k, cochainD (ordinarySimplicial X) k eta = a :=
  absolute_positive_exact (ordinarySimplicial X)
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.const X b)))
    (ordinaryAbsoluteNormalized E b H hE) (ordinaryConstantSimplex b)
    (ordinaryConstantSimplex_face b) (ordinaryConstantSimplex_endpoint b) k a ha

theorem ordinary_closed_zero_constant (a : Cochain (ordinarySimplicial X) 0)
    (ha : cochainD (ordinarySimplicial X) 0 a = 0) :
    a = constantCochain (ordinarySimplicial X) 0 (a.hom (ordinaryUnit0 b)) :=
  absolute_closed_zero_constant (ordinarySimplicial X)
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.const X b)))
    (ordinaryAbsoluteNormalized E b H hE) (ordinaryConstantSimplex b)
    (ordinaryConstantSimplex_endpoint b) a ha

theorem ordinary_closed_zero_unique (a : Cochain (ordinarySimplicial X) 0)
    (ha : cochainD (ordinarySimplicial X) 0 a = 0) :
    ∃! z : ℂ, a = constantCochain (ordinarySimplicial X) 0 z := by
  refine ⟨a.hom (ordinaryUnit0 b), ordinary_closed_zero_constant E b H hE a ha, ?_⟩
  intro z hz
  have h := congrArg (fun t : Cochain (ordinarySimplicial X) 0 => t.hom (ordinaryUnit0 b)) hz
  rw [ordinary_constant_unit0] at h
  exact h.symm

theorem ordinary_relative_positive_exact (hb : b ∈ E) (k : ℕ)
    (a : RelativeCochain (ordinarySSetPair E) (k+1))
    (ha : relativeCochainD (ordinarySSetPair E) (k+1) a = 0) :
    ∃ eta : RelativeCochain (ordinarySSetPair E) k,
      relativeCochainD (ordinarySSetPair E) k eta = a :=
  contraction_positive_exact (ordinaryContraction E b H hE hb) k a ha

theorem ordinary_relative_closed_zero (hb : b ∈ E)
    (a : RelativeCochain (ordinarySSetPair E) 0)
    (ha : relativeCochainD (ordinarySSetPair E) 0 a = 0) : a = 0 :=
  contraction_closed_zero (ordinaryContraction E b H hE hb) a ha

end Ordinary

section Admissible

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (ι : C(X,Filled x d n))

abbrev admissibleSimplicial : SSet.{0} := (localSmooth x d n hn ι).toSSet

/-- The same literal constant simplex, with its original smooth-neighbourhood
proof supplied by P013's constantSmooth. -/
def admissibleConstantSimplex (b : X) (k : ℕ) :
    (admissibleSimplicial x d n hn ι) _⦋k⦌ :=
  ⟨ordinaryConstantSimplex b k, by
    let := capFilledChartedSpace x d n hn
    change hasSmoothNeighborhood (𝓡∂ 4) (op ⦋k⦌)
      ((TopCat.toSSet.map (TopCat.ofHom ι)).app (op ⦋k⦌) (ordinaryConstantSimplex b k))
    rw [ordinaryConstantSimplex_push]
    exact constantSmooth x d n hn (ι b) k⟩

theorem admissibleConstantSimplex_face (b : X) (k : ℕ) (i : Fin (k+2)) :
    (admissibleSimplicial x d n hn ι).δ i (admissibleConstantSimplex x d n hn ι b (k+1)) =
      admissibleConstantSimplex x d n hn ι b k := by
  apply Subtype.ext
  exact ordinaryConstantSimplex_face b k i

def admissibleUnit0 (b : X) :
    ((admissibleSimplicial x d n hn ι).chainComplex rationalCoeff).X 0 :=
  DR03.unit0 _ (admissibleConstantSimplex x d n hn ι b 0)

theorem admissible_constant_unit0 (b : X) (z : ℂ) :
    (constantCochain (admissibleSimplicial x d n hn ι) 0 z).hom
      (admissibleUnit0 x d n hn ι b) = z :=
  cochainOfValues_generator _ 0 (fun _ => z) (admissibleConstantSimplex x d n hn ι b 0)

theorem admissible_value_unit0 (b : X) (a : Cochain (admissibleSimplicial x d n hn ι) 0) :
    cochainValue (admissibleSimplicial x d n hn ι) 0 a
      (admissibleConstantSimplex x d n hn ι b 0) =
      a.hom (admissibleUnit0 x d n hn ι b) := rfl

/-- Forgetting admissibility sends the original rational generator to
exactly the same original ordinary generator. -/
theorem admissibleUnit0_forget (b : X) :
    ((absoluteInclusion x d n hn ι).f 0).hom (admissibleUnit0 x d n hn ι b) =
      ordinaryUnit0 b := by
  change ((SSet.chainComplexMap (localSmooth x d n hn ι).ι rationalCoeff).f 0).hom
    (DR03.unit0 _ _) = DR03.unit0 _ _
  rw [DR03.unit0_push]
  rfl

variable (E : Set X) (b : X)
    (H : (ContinuousMap.id X).Homotopy (ContinuousMap.const X b))
    (hE : ∀ (t : unitInterval) (y : X), y ∈ E → H (t,y) ∈ E)

theorem admissibleConstantSimplex_endpoint (k : ℕ)
    (s : (admissibleSimplicial x d n hn ι) _⦋k⦌) :
    (admissibleEnd x d n hn E ι b H hE).right.app (op ⦋k⦌) s =
      admissibleConstantSimplex x d n hn ι b k := by
  apply Subtype.ext
  exact ordinaryConstantSimplex_endpoint b k s.val

theorem admissible_positive_exact
    (cert : Certificate x d n hn E ι b H hE) (k : ℕ)
    (a : Cochain (admissibleSimplicial x d n hn ι) (k+1))
    (ha : cochainD (admissibleSimplicial x d n hn ι) (k+1) a = 0) :
    ∃ eta : Cochain (admissibleSimplicial x d n hn ι) k,
      cochainD (admissibleSimplicial x d n hn ι) k eta = a :=
  absolute_positive_exact (admissibleSimplicial x d n hn ι)
    (admissibleEnd x d n hn E ι b H hE).right
    (admissibleAbsoluteNormalized x d n hn E ι b H hE cert.extension)
    (admissibleConstantSimplex x d n hn ι b)
    (admissibleConstantSimplex_face x d n hn ι b)
    (admissibleConstantSimplex_endpoint x d n hn ι E b H hE) k a ha

theorem admissible_closed_zero_constant
    (cert : Certificate x d n hn E ι b H hE)
    (a : Cochain (admissibleSimplicial x d n hn ι) 0)
    (ha : cochainD (admissibleSimplicial x d n hn ι) 0 a = 0) :
    a = constantCochain (admissibleSimplicial x d n hn ι) 0
      (a.hom (admissibleUnit0 x d n hn ι b)) :=
  absolute_closed_zero_constant (admissibleSimplicial x d n hn ι)
    (admissibleEnd x d n hn E ι b H hE).right
    (admissibleAbsoluteNormalized x d n hn E ι b H hE cert.extension)
    (admissibleConstantSimplex x d n hn ι b)
    (admissibleConstantSimplex_endpoint x d n hn ι E b H hE) a ha

theorem admissible_closed_zero_unique
    (cert : Certificate x d n hn E ι b H hE)
    (a : Cochain (admissibleSimplicial x d n hn ι) 0)
    (ha : cochainD (admissibleSimplicial x d n hn ι) 0 a = 0) :
    ∃! z : ℂ, a = constantCochain (admissibleSimplicial x d n hn ι) 0 z := by
  refine ⟨a.hom (admissibleUnit0 x d n hn ι b),
    admissible_closed_zero_constant x d n hn ι E b H hE cert a ha, ?_⟩
  intro z hz
  have h := congrArg (fun t : Cochain (admissibleSimplicial x d n hn ι) 0 =>
    t.hom (admissibleUnit0 x d n hn ι b)) hz
  rw [admissible_constant_unit0] at h
  exact h.symm

theorem admissible_relative_positive_exact (hb : b ∈ E)
    (cert : BoundaryCertificate x d n hn E ι b H hE hb) (k : ℕ)
    (a : RelativeCochain (localSmoothPair x d n hn E ι) (k+1))
    (ha : relativeCochainD (localSmoothPair x d n hn E ι) (k+1) a = 0) :
    ∃ eta : RelativeCochain (localSmoothPair x d n hn E ι) k,
      relativeCochainD (localSmoothPair x d n hn E ι) k eta = a :=
  contraction_positive_exact (admissibleContraction x d n hn E ι b H hE cert.extension hb) k a ha

theorem admissible_relative_closed_zero (hb : b ∈ E)
    (cert : BoundaryCertificate x d n hn E ι b H hE hb)
    (a : RelativeCochain (localSmoothPair x d n hn E ι) 0)
    (ha : relativeCochainD (localSmoothPair x d n hn E ι) 0 a = 0) : a = 0 :=
  contraction_closed_zero (admissibleContraction x d n hn E ι b H hE cert.extension hb) a ha

end Admissible

#print axioms ordinary_positive_exact
#print axioms ordinary_closed_zero_unique
#print axioms ordinary_relative_positive_exact
#print axioms ordinary_relative_closed_zero
#print axioms admissible_positive_exact
#print axioms admissible_closed_zero_unique
#print axioms admissible_relative_positive_exact
#print axioms admissible_relative_closed_zero

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023LocalCochains
