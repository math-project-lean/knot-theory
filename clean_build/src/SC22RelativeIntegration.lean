import SC22FormLinearity
import SC22ConjugationIntegration
import SC22RelativeBoundary
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open CategoryTheory Convexity
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22
open SC20Actual SC22R1 SC22Deck
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

theorem boundary_generator_mem (k : ℕ)
    (s : (filledSmoothBoundaryPair x d n hn).left _⦋k⦌)
    (w : StdSimplex ℝ (Fin (k+1))) :
    (TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) (Opposite.op ⦋k⦌)
      (((filledSmoothBoundaryPair x d n hn).hom.app _ s).val)) w ∈
      GC01.actualBoundary x d n hn := by
  exact ((TopCat.toSSetObjEquiv (TopCat.of (SC01.Boundary x d n hn))
    (Opposite.op ⦋k⦌) s.val) w).property

theorem absoluteIntegration_relative_boundary_zero (k : ℕ) (a : SC01.Erel x d n hn k) :
    (SSet.chainComplexMap (filledSmoothBoundaryPair x d n hn).hom rationalCoeff).f k ≫
      absoluteIntegration x d n hn k a.val = 0 := by
  apply cochainOfValues_boundary_zero
  intro s
  exact relative_simplexIntegral_zero x d n hn k
    (((filledSmoothBoundaryPair x d n hn).hom.app _ s).val)
    (((filledSmoothBoundaryPair x d n hn).hom.app _ s).property) a
    (boundary_generator_mem x d n hn k s)

/-- The same actual relative chain quotient as SC20, constructed from the
proved vanishing of the original tangential trace on every boundary simplex. -/
def relativeIntegration (k : ℕ) (a : SC01.Erel x d n hn k) :
    RelativeCochain (filledSmoothBoundaryPair x d n hn) k :=
  relativeDesc (filledSmoothBoundaryPair x d n hn) k
    (absoluteIntegration x d n hn k a.val)
    (absoluteIntegration_relative_boundary_zero x d n hn k a)

theorem relativeIntegration_forget (k : ℕ) (a : SC01.Erel x d n hn k) :
    relativeForget (filledSmoothBoundaryPair x d n hn) k (relativeIntegration x d n hn k a) =
      absoluteIntegration x d n hn k a.val :=
  relativeDesc_forget _ _ _ _

theorem relativeIntegration_generator (k : ℕ) (a : SC01.Erel x d n hn k)
    (s : (actualSmoothSingular x d n hn) _⦋k⦌) :
    (relativeIntegration x d n hn k a).hom
      (((filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff).f k |>.hom
        (((actualSmoothSingular x d n hn).ιChainComplex (R := rationalCoeff) s).hom
          (ULift.up (1 : ℚ)))) = simplexIntegral x d n hn k s.val s.property a.val := by
  have h := relativeIntegration_forget x d n hn k a
  have he := ConcreteCategory.congr_hom h
    (((actualSmoothSingular x d n hn).ιChainComplex (R := rationalCoeff) s).hom
      (ULift.up (1 : ℚ)))
  exact he.trans (absoluteIntegration_generator x d n hn k a.val s)

theorem relativeIntegration_stokes (k : ℕ) (a : SC01.Erel x d n hn k) :
    relativeCochainD (filledSmoothBoundaryPair x d n hn) k (relativeIntegration x d n hn k a) =
      relativeIntegration x d n hn (k+1) (SC01.dRel x d n hn k a) := by
  apply relativeDesc_d
  exact absoluteIntegration_stokes x d n hn k a.val

theorem relativeIntegration_conjugation (k : ℕ) (a : SC01.Erel x d n hn k) :
    relativeIntegration x d n hn k (conjugateRelative x d n hn k a) =
      conjugateRelativeCochain (filledSmoothBoundaryPair x d n hn) k
        (relativeIntegration x d n hn k a) := by
  apply (cancel_epi ((filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff |>.f k)).mp
  change relativeForget _ k (relativeIntegration x d n hn k (conjugateRelative x d n hn k a)) =
    ((filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff).f k ≫
      (relativeIntegration x d n hn k a ≫ complexConjugation)
  rw [relativeIntegration_forget, ← Category.assoc]
  change absoluteIntegration x d n hn k (conjugateFilled x d n hn k a.val) =
    relativeForget _ k (relativeIntegration x d n hn k a) ≫ complexConjugation
  rw [relativeIntegration_forget]
  exact absoluteIntegration_conjugation x d n hn k a.val

#print axioms absoluteIntegration_relative_boundary_zero
#print axioms relativeIntegration
#print axioms relativeIntegration_stokes
#print axioms relativeIntegration_conjugation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22
