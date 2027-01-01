import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.AD01
import SC22ReceiverPorts
import SC22RelativeDeckIntegration
import SC22DeckRelativeDifferential

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1600000
open CategoryTheory Convexity
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual SC22 SC22R1 SC22Deck
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Dots.SharedGeometry
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFullDiskTransition

/-- C0306-235. The actual original simplex integration maps on SC20's
unnormalized rational chains, with complex values. All geometric objects,
the relative quotient, the positive deck, and the three receiving ports are
fixed to the original parents. This is constructed below without a new
equivariance, descent, Stokes, comparison, or fundamental-class hypothesis. -/
structure SC22Data (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0<n) : Prop where
  originalAdmissible : AD01Data SC20.actual
  absolute_readback : ∀ k (a : SC01.OmegaF x d n hn k)
    (s : (actualSmoothSingular x d n hn) _⦋k⦌),
    (absoluteIntegration x d n hn k a).hom (absoluteSimplexChain x d n hn k s) =
      simplexIntegral x d n hn k s.val s.property a
  relative_readback : ∀ k (a : SC01.Erel x d n hn k)
    (s : (actualSmoothSingular x d n hn) _⦋k⦌),
    (relativeIntegration x d n hn k a).hom (relativeSimplexChain x d n hn k s) =
      simplexIntegral x d n hn k s.val s.property a.val
  signed_faces : ∀ k (s : (actualSmoothSingular x d n hn) _⦋k+1⦌)
    (a : SC01.OmegaF x d n hn k),
    simplexIntegral x d n hn (k+1) s.val s.property (SC01.dFilled x d n hn k a) =
      ∑ i : Fin (k+2), IF03.faceSign i.val •
        simplexIntegral x d n hn k (simplexFace x d n k i s.val)
          (simplexFace_smooth x d n hn k i s.val s.property) a
  absolute_stokes : ∀ (k : ℕ) (a : SC01.OmegaF x d n hn k),
    cochainD (actualSmoothSingular x d n hn) k (absoluteIntegration x d n hn k a) =
      absoluteIntegration x d n hn (k+1) (SC01.dFilled x d n hn k a)
  relative_stokes : ∀ (k : ℕ) (a : SC01.Erel x d n hn k),
    relativeCochainD (filledSmoothBoundaryPair x d n hn) k (relativeIntegration x d n hn k a) =
      relativeIntegration x d n hn (k+1) (SC01.dRel x d n hn k a)
  trace_zero : ∀ k (a : SC01.Erel x d n hn k),
    (SSet.chainComplexMap (filledSmoothBoundaryPair x d n hn).hom rationalCoeff).f k ≫
      absoluteIntegration x d n hn k a.val = 0
  quotient_descent : ∀ k (a : SC01.Erel x d n hn k),
    relativeForget (filledSmoothBoundaryPair x d n hn) k (relativeIntegration x d n hn k a) = absoluteIntegration x d n hn k a.val
  deck_inclusion : positiveSmoothPairMap x d n hn ≫ filledSmoothBoundaryInclusion x d n hn =
    filledSmoothBoundaryInclusion x d n hn ≫ positiveSingularPairMap x d n hn
  deck_point_readback : ∀ (m : SimplexCategoryᵒᵖ)
    (s : (actualSmoothSingular x d n hn).obj m)
    (w : StdSimplex ℝ (Fin (m.unop.len+1))),
    TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) m
      (((positiveSmoothMap x d n hn).app m s).val) w =
    capFilledPositiveDeck x d n
      (TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) m s.val w)
  deck_trace : ∀ (k : ℕ) (a : SC01.OmegaF x d n hn k),
    SC01.tangentialTrace x d n hn k (positiveFilledPullback x d n hn k a) =
      positiveBoundaryPullback x d n hn k (SC01.tangentialTrace x d n hn k a)
  deck_absolute : ∀ (k : ℕ) (a : SC01.OmegaF x d n hn k),
    absoluteIntegration x d n hn k (positiveFilledPullback x d n hn k a) =
      cochainPullback (positiveSmoothMap x d n hn) k (absoluteIntegration x d n hn k a)
  deck_relative : ∀ (k : ℕ) (a : SC01.Erel x d n hn k),
    relativeIntegration x d n hn k (positiveRelativePullback x d n hn k a) =
      (positiveRelativeChainMap x d n hn).f k ≫ relativeIntegration x d n hn k a
  deck_relative_d : ∀ (k : ℕ) (a : SC01.Erel x d n hn k),
    SC01.dRel x d n hn k (positiveRelativePullback x d n hn k a) =
      positiveRelativePullback x d n hn (k+1) (SC01.dRel x d n hn k a)
  conjugation_absolute : ∀ (k : ℕ) (a : SC01.OmegaF x d n hn k),
    absoluteIntegration x d n hn k (conjugateFilled x d n hn k a) =
      conjugateCochain (actualSmoothSingular x d n hn) k (absoluteIntegration x d n hn k a)
  conjugation_relative : ∀ (k : ℕ) (a : SC01.Erel x d n hn k),
    relativeIntegration x d n hn k (conjugateRelative x d n hn k a) =
      conjugateRelativeCochain (filledSmoothBoundaryPair x d n hn) k (relativeIntegration x d n hn k a)
  constant_zero : ∀ (s : (actualSmoothSingular x d n hn) _⦋0⦌) c,
    (absoluteIntegration x d n hn 0 (constantZeroForm x d n hn c)).hom (absoluteSimplexChain x d n hn 0 s) = c
  dr03 : DR03IntegrationPort x d n hn
  sc24 : SC24IntegrationPort x d n hn
  sc25 : SC25IntegrationPort x d n hn

namespace SC22Data
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ} {hn : 0<n}

/-- The fixed already elaborated linear maps. As in SC01Data's original
accessors, inferred result types retain their exact native module instances. -/
def absolute (_ : SC22Data x d n hn) (k : ℕ) := absoluteIntegrationLinear x d n hn k
def relative (_ : SC22Data x d n hn) (k : ℕ) := relativeIntegrationLinear x d n hn k
def deckPair (_ : SC22Data x d n hn) := positiveSmoothPairMap x d n hn

theorem absolute_actual (D : SC22Data x d n hn) (k : ℕ) :
    D.absolute k = absoluteIntegrationLinear x d n hn k := rfl
theorem relative_actual (D : SC22Data x d n hn) (k : ℕ) :
    D.relative k = relativeIntegrationLinear x d n hn k := rfl
theorem deckPair_actual (D : SC22Data x d n hn) :
    D.deckPair = positiveSmoothPairMap x d n hn := rfl
end SC22Data

namespace SC22
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

/-- Complete original SC22 constructor. Its only inputs are the original
cap parameters; every integration and compatibility field is proved. -/
def actual : SC22Data x d n hn where
  originalAdmissible := AD01Data.actual
  absolute_readback := absoluteIntegration_generator x d n hn
  relative_readback := relativeIntegration_generator x d n hn
  signed_faces := fun k s a => simplexIntegral_stokes x d n hn k s.val s.property a
  absolute_stokes := absoluteIntegration_stokes x d n hn
  relative_stokes := relativeIntegration_stokes x d n hn
  trace_zero := absoluteIntegration_relative_boundary_zero x d n hn
  quotient_descent := relativeIntegration_forget x d n hn
  deck_inclusion := positiveSmoothPairMap_inclusion x d n hn
  deck_point_readback := by
    intro m s w
    rw [positiveSmoothMap_apply_val]
    exact positiveSingularMap_apply x d n hn m s.val w
  deck_trace := positiveDeck_trace x d n hn
  deck_absolute := absoluteIntegration_positiveDeck x d n hn
  deck_relative := relativeIntegration_positiveDeck x d n hn
  deck_relative_d := positiveRelativePullback_d x d n hn
  conjugation_absolute := absoluteIntegration_conjugation x d n hn
  conjugation_relative := relativeIntegration_conjugation x d n hn
  constant_zero := dr03_constant_generator x d n hn
  dr03 := actualDR03IntegrationPort x d n hn
  sc24 := actualSC24IntegrationPort x d n hn
  sc25 := actualSC25IntegrationPort x d n hn

end SC22

def actualSC22Data (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n) :
    SC22Data x d n hn := SC22.actual x d n hn

#print axioms SC22.actual
#print axioms actualSC22Data
end KnotHolonomy.ContractRevision20261117.SourceForward0306
