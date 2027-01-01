import SC22RelativeLinearity
import SC22SimplexConstantConsumer
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CategoryTheory Convexity
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22
open SC20Actual SC22R1 SC22Deck
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

/-- Original unnormalized rational simplex, with coefficient exactly one. -/
def absoluteSimplexChain (k : ℕ) (s : (actualSmoothSingular x d n hn) _⦋k⦌) :
    ((actualSmoothSingular x d n hn).chainComplex rationalCoeff).X k :=
  ((actualSmoothSingular x d n hn).ιChainComplex (R := rationalCoeff) s).hom
    (ULift.up (1 : ℚ))

/-- The image under SC20's literal relative chain quotient. -/
def relativeSimplexChain (k : ℕ) (s : (actualSmoothSingular x d n hn) _⦋k⦌) :
    ((filledSmoothBoundaryPair x d n hn).chainComplex rationalCoeff).X k :=
  (((filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff).f k).hom
    (absoluteSimplexChain x d n hn k s)

def signedRelativeSimplexChain (k : ℕ) (r : ℚ)
    (s : (actualSmoothSingular x d n hn) _⦋k⦌) :
    ((filledSmoothBoundaryPair x d n hn).chainComplex rationalCoeff).X k :=
  r • relativeSimplexChain x d n hn k s

theorem relativeSimplexChain_coefficient (k : ℕ) (r : ℚ)
    (s : (actualSmoothSingular x d n hn) _⦋k⦌) :
    (((filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff).f k).hom
      (((actualSmoothSingular x d n hn).ιChainComplex (R := rationalCoeff) s).hom
        (ULift.up r)) = signedRelativeSimplexChain x d n hn k r s := by
  have h : r • (ULift.up (1 : ℚ) : rationalCoeff) = ULift.up r := by
    apply ULift.ext
    simp
  rw [← h, map_smul, map_smul]
  rfl

theorem relativeIntegration_signed_generator (k : ℕ) (r : ℚ)
    (a : SC01.Erel x d n hn k) (s : (actualSmoothSingular x d n hn) _⦋k⦌) :
    (relativeIntegration x d n hn k a).hom (signedRelativeSimplexChain x d n hn k r s) =
      r • simplexIntegral x d n hn k s.val s.property a.val := by
  change (relativeIntegration x d n hn k a).hom
    (r • relativeSimplexChain x d n hn k s) = _
  rw [map_smul]
  exact congrArg (fun z : ℂ => r • z) (relativeIntegration_generator x d n hn k a s)

theorem dr03_constant_generator
    (s : (actualSmoothSingular x d n hn) _⦋0⦌) (c : ℂ) :
    (absoluteIntegration x d n hn 0 (constantZeroForm x d n hn c)).hom
      (absoluteSimplexChain x d n hn 0 s) = c :=
  (absoluteIntegration_generator x d n hn 0 (constantZeroForm x d n hn c) s).trans
    (simplexIntegral_constantZeroForm x d n hn s.val s.property c)

theorem dr03_relative_boundary_generator (k : ℕ) (a : SC01.Erel x d n hn k)
    (s : (filledSmoothBoundaryPair x d n hn).left _⦋k⦌) :
    (absoluteIntegration x d n hn k a.val).hom
      (absoluteSimplexChain x d n hn k ((filledSmoothBoundaryPair x d n hn).hom.app _ s)) = 0 :=
  (absoluteIntegration_generator x d n hn k a.val _).trans
    (relative_simplexIntegral_zero x d n hn k _ _ a (boundary_generator_mem x d n hn k s))

/-- P023 consumes precisely this SC22 local input. Its ordinary comparison,
selected DR01/AD04 contractions and restriction identifications remain DR03. -/
structure DR03IntegrationPort : Prop where
  constantReadback : ∀ (s : (actualSmoothSingular x d n hn) _⦋0⦌) (c : ℂ),
    (absoluteIntegration x d n hn 0 (constantZeroForm x d n hn c)).hom
      (absoluteSimplexChain x d n hn 0 s) = c
  signedStokes : ∀ (k : ℕ) (s : (actualSmoothSingular x d n hn) _⦋k+1⦌)
    (a : SC01.OmegaF x d n hn k),
    simplexIntegral x d n hn (k+1) s.val s.property (SC01.dFilled x d n hn k a) =
      ∑ i : Fin (k+2), IF03.faceSign i.val •
        simplexIntegral x d n hn k (simplexFace x d n k i s.val)
          (simplexFace_smooth x d n hn k i s.val s.property) a
  relativeZero : ∀ (k : ℕ) (a : SC01.Erel x d n hn k)
    (s : (filledSmoothBoundaryPair x d n hn).left _⦋k⦌),
    (absoluteIntegration x d n hn k a.val).hom
      (absoluteSimplexChain x d n hn k ((filledSmoothBoundaryPair x d n hn).hom.app _ s)) = 0
  quotientReadback : ∀ (k : ℕ) (a : SC01.Erel x d n hn k),
    relativeForget (filledSmoothBoundaryPair x d n hn) k (relativeIntegration x d n hn k a) =
      absoluteIntegration x d n hn k a.val

def actualDR03IntegrationPort : DR03IntegrationPort x d n hn where
  constantReadback := dr03_constant_generator x d n hn
  signedStokes := fun k s a => simplexIntegral_stokes x d n hn k s.val s.property a
  relativeZero := dr03_relative_boundary_generator x d n hn
  quotientReadback := relativeIntegration_forget x d n hn

/-- Concrete relative-left and absolute-right input to SC24. -/
def sc24IntegrationInputs (k l : ℕ) (a : SC01.Erel x d n hn k)
    (b : SC01.OmegaF x d n hn l) :
    RelativeCochain (filledSmoothBoundaryPair x d n hn) k ×
      Cochain (actualSmoothSingular x d n hn) l :=
  (relativeIntegration x d n hn k a, absoluteIntegration x d n hn l b)

/-- This port preserves both literal cochain species and first-slot conjugation;
SC24 supplies the original AW/prism/wedge comparison. -/
structure SC24IntegrationPort : Prop where
  relativeLeftReadback : ∀ (k l : ℕ) (a : SC01.Erel x d n hn k)
    (b : SC01.OmegaF x d n hn l) (s : (actualSmoothSingular x d n hn) _⦋k⦌),
    (sc24IntegrationInputs x d n hn k l a b).1.hom (relativeSimplexChain x d n hn k s) =
      simplexIntegral x d n hn k s.val s.property a.val
  absoluteRightReadback : ∀ (k l : ℕ) (a : SC01.Erel x d n hn k)
    (b : SC01.OmegaF x d n hn l) (s : (actualSmoothSingular x d n hn) _⦋l⦌),
    (sc24IntegrationInputs x d n hn k l a b).2.hom (absoluteSimplexChain x d n hn l s) =
      simplexIntegral x d n hn l s.val s.property b
  firstConjugation : ∀ (k l : ℕ) (a : SC01.Erel x d n hn k) (b : SC01.OmegaF x d n hn l),
    sc24IntegrationInputs x d n hn k l (conjugateRelative x d n hn k a) b =
      (conjugateRelativeCochain (filledSmoothBoundaryPair x d n hn) k
        (sc24IntegrationInputs x d n hn k l a b).1,
        (sc24IntegrationInputs x d n hn k l a b).2)
  relativeDifferential : ∀ (k l : ℕ) (a : SC01.Erel x d n hn k) (b : SC01.OmegaF x d n hn l),
    relativeCochainD (filledSmoothBoundaryPair x d n hn) k
      (sc24IntegrationInputs x d n hn k l a b).1 =
        (sc24IntegrationInputs x d n hn (k+1) l (SC01.dRel x d n hn k a) b).1
  absoluteDifferential : ∀ (k l : ℕ) (a : SC01.Erel x d n hn k) (b : SC01.OmegaF x d n hn l),
    cochainD (actualSmoothSingular x d n hn) l (sc24IntegrationInputs x d n hn k l a b).2 =
      (sc24IntegrationInputs x d n hn k (l+1) a (SC01.dFilled x d n hn l b)).2

def actualSC24IntegrationPort : SC24IntegrationPort x d n hn where
  relativeLeftReadback := fun k _ a _ s => relativeIntegration_generator x d n hn k a s
  absoluteRightReadback := fun _ l _ b s => absoluteIntegration_generator x d n hn l b s
  firstConjugation := by
    intro k l a b
    apply Prod.ext
    · exact relativeIntegration_conjugation x d n hn k a
    · rfl
  relativeDifferential := fun k _ a _ => relativeIntegration_stokes x d n hn k a
  absoluteDifferential := fun _ l _ b => absoluteIntegration_stokes x d n hn l b

/-- Literal evaluation of the constructed relative integration cochain on
an arbitrary original relative 4-chain. No fundamental class is selected here. -/
def sc25TopEvaluation (a : SC01.Erel x d n hn 4)
    (c : ((filledSmoothBoundaryPair x d n hn).chainComplex rationalCoeff).X 4) : ℂ :=
  (relativeIntegration x d n hn 4 a).hom c

theorem sc25TopEvaluation_boundary (a : SC01.Erel x d n hn 4)
    (ha : SC01.dRel x d n hn 4 a = 0)
    (c : ((filledSmoothBoundaryPair x d n hn).chainComplex rationalCoeff).X 5) :
    sc25TopEvaluation x d n hn a
      (((filledSmoothBoundaryPair x d n hn).chainComplex rationalCoeff).d 5 4 |>.hom c) = 0 :=
  relativeIntegration_boundary_evaluation x d n hn 4 a ha c

theorem sc25TopEvaluation_homologous (a : SC01.Erel x d n hn 4)
    (ha : SC01.dRel x d n hn 4 a = 0)
    (c : ((filledSmoothBoundaryPair x d n hn).chainComplex rationalCoeff).X 4)
    (b : ((filledSmoothBoundaryPair x d n hn).chainComplex rationalCoeff).X 5) :
    sc25TopEvaluation x d n hn a
      (c + (((filledSmoothBoundaryPair x d n hn).chainComplex rationalCoeff).d 5 4 |>.hom b)) =
      sc25TopEvaluation x d n hn a c := by
  change (relativeIntegration x d n hn 4 a).hom (_ + _) = _
  rw [map_add, relativeIntegration_boundary_evaluation x d n hn 4 a ha b, add_zero]
  rfl

/-- Signed simplex evaluation input to SC25 on the same quotient.
The coefficient-one generator is fixed. Evaluation on PD06's actual positive
fundamental class, its normalization and the global integral comparison are
SC25 outputs, and no replacement class occurs in this port. -/
structure SC25IntegrationPort : Prop where
  coefficientNormalization : ∀ (k : ℕ) (r : ℚ) (s : (actualSmoothSingular x d n hn) _⦋k⦌),
    (((filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff).f k).hom
      (((actualSmoothSingular x d n hn).ιChainComplex (R := rationalCoeff) s).hom
        (ULift.up r)) = signedRelativeSimplexChain x d n hn k r s
  signedSimplexReadback : ∀ (k : ℕ) (r : ℚ) (a : SC01.Erel x d n hn k)
    (s : (actualSmoothSingular x d n hn) _⦋k⦌),
    (relativeIntegration x d n hn k a).hom (signedRelativeSimplexChain x d n hn k r s) =
      r • simplexIntegral x d n hn k s.val s.property a.val
  topReadback : ∀ (a : SC01.Erel x d n hn 4)
    (c : ((filledSmoothBoundaryPair x d n hn).chainComplex rationalCoeff).X 4),
    sc25TopEvaluation x d n hn a c = (relativeIntegration x d n hn 4 a).hom c
  closedBoundaryZero : ∀ (a : SC01.Erel x d n hn 4), SC01.dRel x d n hn 4 a = 0 →
    ∀ c : ((filledSmoothBoundaryPair x d n hn).chainComplex rationalCoeff).X 5,
    sc25TopEvaluation x d n hn a
      (((filledSmoothBoundaryPair x d n hn).chainComplex rationalCoeff).d 5 4 |>.hom c) = 0
  relativeRepresentativeIndependence : ∀ (a : SC01.Erel x d n hn 4),
    SC01.dRel x d n hn 4 a = 0 →
    ∀ (c : ((filledSmoothBoundaryPair x d n hn).chainComplex rationalCoeff).X 4)
      (b : ((filledSmoothBoundaryPair x d n hn).chainComplex rationalCoeff).X 5),
    sc25TopEvaluation x d n hn a
      (c + (((filledSmoothBoundaryPair x d n hn).chainComplex rationalCoeff).d 5 4 |>.hom b)) =
      sc25TopEvaluation x d n hn a c

def actualSC25IntegrationPort : SC25IntegrationPort x d n hn where
  coefficientNormalization := relativeSimplexChain_coefficient x d n hn
  signedSimplexReadback := relativeIntegration_signed_generator x d n hn
  topReadback := fun _ _ => rfl
  closedBoundaryZero := sc25TopEvaluation_boundary x d n hn
  relativeRepresentativeIndependence := sc25TopEvaluation_homologous x d n hn

#print axioms actualDR03IntegrationPort
#print axioms actualSC24IntegrationPort
#print axioms actualSC25IntegrationPort
#print axioms sc25TopEvaluation_homologous
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22
