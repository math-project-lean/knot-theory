import P013LocalContraction

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
open Set CategoryTheory CategoryTheory.Limits Opposite Manifold
open scoped Topology ContDiff Manifold Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P013Local
open SC20Actual P013Actual P013SmoothPrism P013Admissible
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledChartedSpace

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  {X : Type} [TopologicalSpace X] (E : Set X) (ι : C(X,Filled x d n)) (b : X)
  (H : (ContinuousMap.id X).Homotopy (ContinuousMap.const X b))
  (hE : ∀ (t : unitInterval) (y : X), y ∈ E → H (t,y) ∈ E)
  (he : letI := capFilledChartedSpace x d n hn
    ChartPrismExtension (𝓡∂ 4) ι H.toContinuousMap)

/-- The full local ordinary/admissible prism contract. Every operator is
constructed from the supplied original H, including its signed staircase,
face restriction, original quotient, and inclusion comparisons. -/
structure Laws : Prop where
  admissibility : ∀ (k : ℕ) (i : Fin (k+1))
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌),
    s ∈ (localSmooth x d n hn ι).obj (op ⦋k⦌) →
    (ordinaryCombinatorial E b H hE).total.h i s ∈
      (localSmooth x d n hn ι).obj (op ⦋k+1⦌)
  signedStaircase : ∀ k : ℕ,
    (admissibleAbsolute x d n hn E ι b H hE he).hom k (k+1) =
      -∑ i : Fin (k+1), ((-1 : ℤ)^i.val) •
        (sigmaConst.obj rationalCoeff).map
          ((admissiblePairHomotopy x d n hn E ι b H hE he).total.h i)
  faceRestriction : ∀ (k : ℕ) (i : Fin (k+1)),
    (admissiblePairHomotopy x d n hn E ι b H hE he).boundary.h i ≫
        (localSmoothPair x d n hn E ι).hom.app (op ⦋k+1⦌) =
      (localSmoothPair x d n hn E ι).hom.app (op ⦋k⦌) ≫
        (admissiblePairHomotopy x d n hn E ι b H hE he).total.h i
  absoluteComparison : ∀ p q : ℕ,
    (admissibleAbsolute x d n hn E ι b H hE he).hom p q ≫
        (absoluteInclusion x d n hn ι).f q =
      (absoluteInclusion x d n hn ι).f p ≫ (ordinaryAbsolute E b H hE).hom p q
  relativeComparison : ∀ p q : ℕ,
    (admissibleRelative x d n hn E ι b H hE he).hom p q ≫
        (relativeInclusion x d n hn E ι).f q =
      (relativeInclusion x d n hn E ι).f p ≫ (ordinaryRelative E b H hE).hom p q
  quotientPrism : ∀ p q : ℕ,
    ((localSmoothPair x d n hn E ι).chainComplexπ rationalCoeff).f p ≫
        (admissibleRelative x d n hn E ι b H hE he).hom p q =
      (admissibleAbsolute x d n hn E ι b H hE he).hom p q ≫
        ((localSmoothPair x d n hn E ι).chainComplexπ rationalCoeff).f q
  quotientComparison : ∀ k : ℕ,
    (absoluteInclusion x d n hn ι).f k ≫ ((ordinarySSetPair E).chainComplexπ rationalCoeff).f k =
      ((localSmoothPair x d n hn E ι).chainComplexπ rationalCoeff).f k ≫
        (relativeInclusion x d n hn E ι).f k
  differential : ∀ p q : ℕ,
    (absoluteInclusion x d n hn ι).f p ≫ (ordinaryChains (X := X)).d p q =
      (admissibleChains x d n hn ι).d p q ≫ (absoluteInclusion x d n hn ι).f q
  relativeDifferential : ∀ p q : ℕ,
    (relativeInclusion x d n hn E ι).f p ≫ (ordinaryRelativeChains E).d p q =
      (admissibleRelativeChains x d n hn E ι).d p q ≫ (relativeInclusion x d n hn E ι).f q
  quotientDifferential : ∀ p q : ℕ,
    ((localSmoothPair x d n hn E ι).chainComplexπ rationalCoeff).f p ≫
        (admissibleRelativeChains x d n hn E ι).d p q =
      (admissibleChains x d n hn ι).d p q ≫
        ((localSmoothPair x d n hn E ι).chainComplexπ rationalCoeff).f q
  ordinaryChainHomotopy : ∀ k : ℕ,
    𝟙 ((ordinaryChains (X := X)).X k) =
      dNext k (ordinaryAbsoluteNormalized E b H hE).hom +
        prevD k (ordinaryAbsoluteNormalized E b H hE).hom + (ordinaryConstant b).f k
  admissibleChainHomotopy : ∀ k : ℕ,
    𝟙 ((admissibleChains x d n hn ι).X k) =
      dNext k (admissibleAbsoluteNormalized x d n hn E ι b H hE he).hom +
        prevD k (admissibleAbsoluteNormalized x d n hn E ι b H hE he).hom +
        (admissibleConstant x d n hn E ι b H hE).f k
  ordinaryDegreeZeroConstant :
    (ordinaryAbsolute E b H hE).hom 0 1 ≫ (ordinaryChains (X := X)).d 1 0 =
      𝟙 ((ordinaryChains (X := X)).X 0) - (ordinaryConstant b).f 0
  admissibleDegreeZeroConstant :
    (admissibleAbsolute x d n hn E ι b H hE he).hom 0 1 ≫
        (admissibleChains x d n hn ι).d 1 0 =
      𝟙 ((admissibleChains x d n hn ι).X 0) -
        (admissibleConstant x d n hn E ι b H hE).f 0

/-- Assemble the proved laws; AD01's actual prism membership is in the
transitive proof body of the first field and of every restricted prism. -/
theorem laws : Laws x d n hn E ι b H hE he where
  admissibility := staircaseMember x d n hn E ι b H hE he
  signedStaircase k := chainHomotopy_hom_succ rationalCoeff
    (admissiblePairHomotopy x d n hn E ι b H hE he).total k
  faceRestriction := (admissiblePairHomotopy x d n hn E ι b H hE he).compat
  absoluteComparison := absolute_ι x d n hn E ι b H hE he
  relativeComparison := relative_ι x d n hn E ι b H hE he
  quotientPrism := prism_π x d n hn E ι b H hE he
  quotientComparison := π x d n hn E ι
  differential := absolute_d x d n hn ι
  relativeDifferential := relative_d x d n hn E ι
  quotientDifferential := quotient_d x d n hn E ι
  ordinaryChainHomotopy k := by
    simpa only [HomologicalComplex.id_f] using (ordinaryAbsoluteNormalized E b H hE).comm k
  admissibleChainHomotopy k := by
    simpa only [HomologicalComplex.id_f] using
      (admissibleAbsoluteNormalized x d n hn E ι b H hE he).comm k
  ordinaryDegreeZeroConstant := ordinaryAbsolute_degreeZero E b H hE
  admissibleDegreeZeroConstant := absolute_degreeZero x d n hn E ι b H hE he

/-- A local certificate carries the actual geometric proof and all ordinary/
admissible chain laws together, so downstream consumers use one witness. -/
structure Certificate : Prop where
  extension : letI := capFilledChartedSpace x d n hn
    ChartPrismExtension (𝓡∂ 4) ι H.toContinuousMap
  laws : Laws x d n hn E ι b H hE extension

include he in
theorem certificate : Certificate x d n hn E ι b H hE :=
  ⟨he,laws x d n hn E ι b H hE he⟩

/-- Boundary-only laws: the same constant endpoint factors through the
same boundary subcomplex and vanishes at its actual quotient. -/
structure BoundaryLaws (hb : b ∈ E) : Prop where
  sameBoundaryFactor :
    admissibleBoundaryFactor x d n hn E ι b H hE hb ≫ (localSmoothPair x d n hn E ι).hom =
      (admissibleEnd x d n hn E ι b H hE).right
  ordinaryEndpointZero :
    TopPair.singularChainComplexMap (endMap E b H hE) rationalCoeff = 0
  admissibleEndpointZero :
    SSetPair.chainComplexMap (admissibleEnd x d n hn E ι b H hE) rationalCoeff = 0
  ordinaryZero :
    (ordinaryRelative E b H hE).hom 0 1 ≫ (ordinaryRelativeChains E).d 1 0 =
      𝟙 ((ordinaryRelativeChains E).X 0)
  ordinarySuccessor : ∀ k : ℕ,
    (ordinaryRelativeChains E).d (k+1) k ≫ (ordinaryRelative E b H hE).hom k (k+1) +
      (ordinaryRelative E b H hE).hom (k+1) (k+2) ≫
        (ordinaryRelativeChains E).d (k+2) (k+1) =
      𝟙 ((ordinaryRelativeChains E).X (k+1))
  admissibleZero :
    (admissibleRelative x d n hn E ι b H hE he).hom 0 1 ≫
        (admissibleRelativeChains x d n hn E ι).d 1 0 =
      𝟙 ((admissibleRelativeChains x d n hn E ι).X 0)
  admissibleSuccessor : ∀ k : ℕ,
    (admissibleRelativeChains x d n hn E ι).d (k+1) k ≫
        (admissibleRelative x d n hn E ι b H hE he).hom k (k+1) +
      (admissibleRelative x d n hn E ι b H hE he).hom (k+1) (k+2) ≫
        (admissibleRelativeChains x d n hn E ι).d (k+2) (k+1) =
      𝟙 ((admissibleRelativeChains x d n hn E ι).X (k+1))

theorem boundaryLaws (hb : b ∈ E) : BoundaryLaws x d n hn E ι b H hE he hb where
  sameBoundaryFactor := admissibleBoundaryFactor_eq x d n hn E ι b H hE hb
  ordinaryEndpointZero := ordinaryEndpoint_zero E b H hE hb
  admissibleEndpointZero := admissibleEndpoint_zero x d n hn E ι b H hE hb
  ordinaryZero := ordinaryBoundary_degreeZero E b H hE hb
  ordinarySuccessor := ordinaryBoundary_degreeSucc E b H hE hb
  admissibleZero := boundary_degreeZero x d n hn E ι b H hE he hb
  admissibleSuccessor := boundary_degreeSucc x d n hn E ι b H hE he hb

structure BoundaryCertificate (hb : b ∈ E) : Prop extends Certificate x d n hn E ι b H hE where
  boundaryLaws : BoundaryLaws x d n hn E ι b H hE extension hb

include he in
theorem boundaryCertificate (hb : b ∈ E) : BoundaryCertificate x d n hn E ι b H hE hb where
  toCertificate := certificate x d n hn E ι b H hE he
  boundaryLaws := boundaryLaws x d n hn E ι b H hE he hb

#print axioms laws
#print axioms certificate
#print axioms boundaryCertificate
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P013Local
