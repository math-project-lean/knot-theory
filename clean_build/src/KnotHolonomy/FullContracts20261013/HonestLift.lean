import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import KnotHolonomy.ProofContracts20261013.AnalyticRetainedPath
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeComplementCurvature
import KnotHolonomy.Dots.Development.ChernSimonsFunctional.RelativeDensity
import KnotHolonomy.Dots.ParameterDomain
import KnotHolonomy.ConcretePhase

/-!
A based lift is a genuine endpoint-relative path-homotopy class.  Its fiber
remembers the path from the selected reference configuration, not a chosen real
action or integer grade.  No topology is put on the total sigma type here:
in particular, a topological covering theorem is not asserted by definition.

Any target specialization must use the fixed singular configuration
quotient and the retained reference/full endpoints.  This primitive by itself
is not a construction of those analytical objects.
-/
noncomputable section
open scoped Topology
set_option autoImplicit false

namespace KnotHolonomy.FullContracts20261013.HonestLift

universe u
variable {X : Type u} [TopologicalSpace X]

/-- Endpoint together with an actual based path modulo endpoint-fixed homotopy. -/
def BasedLift (X : Type u) [TopologicalSpace X] (base : X) : Type u :=
  Σ endpoint : X, Path.Homotopic.Quotient base endpoint

/-- The exact configuration represented by the endpoint of the lifted path. -/
def projection {base : X} (p : BasedLift X base) : X := p.1

/-- The distinguished lift of the fixed reference is the constant path class. -/
def referenceLift (base : X) : BasedLift X base :=
  ⟨base, Path.Homotopic.Quotient.refl base⟩

/-- Send an actual path to its endpoint-fixed homotopy class, retaining its endpoint. -/
def fromPath {base endpoint : X} (p : Path base endpoint) : BasedLift X base :=
  ⟨endpoint, Path.Homotopic.Quotient.mk p⟩

/-- Loop concatenation on the left, before the based path. -/
def prepend {base : X} (g : Path.Homotopic.Quotient base base)
    (p : BasedLift X base) : BasedLift X base :=
  ⟨p.1, g.trans p.2⟩

@[simp] theorem projection_referenceLift (base : X) :
    projection (referenceLift base) = base := rfl

@[simp] theorem projection_fromPath {base endpoint : X} (p : Path base endpoint) :
    projection (fromPath p) = endpoint := rfl

@[simp] theorem projection_prepend {base : X}
    (g : Path.Homotopic.Quotient base base) (p : BasedLift X base) :
    projection (prepend g p) = projection p := rfl

@[simp] theorem prepend_refl {base : X} (p : BasedLift X base) :
    prepend (Path.Homotopic.Quotient.refl base) p = p := by
  rcases p with ⟨endpoint, p⟩
  change (⟨endpoint, (Path.Homotopic.Quotient.refl base).trans p⟩ : BasedLift X base) = _
  rw [Path.Homotopic.Quotient.refl_trans]

/-- The order of path traversal is explicit, independently of a group convention. -/
theorem prepend_trans {base : X}
    (g h : Path.Homotopic.Quotient base base) (p : BasedLift X base) :
    prepend (g.trans h) p = prepend g (prepend h p) := by
  rcases p with ⟨endpoint, p⟩
  change (⟨endpoint, (g.trans h).trans p⟩ : BasedLift X base) =
    ⟨endpoint, g.trans (h.trans p)⟩
  rw [Path.Homotopic.Quotient.trans_assoc]

/-- A based loop gives a fiber-preserving bijection, with the reversed loop as inverse.
This is an algebraic deck transformation of path classes; no covering-space
local-homeomorphism property is included in its name or type. -/
def loopEquiv {base : X} (g : Path.Homotopic.Quotient base base) :
    BasedLift X base ≃ BasedLift X base where
  toFun := prepend g
  invFun := prepend g.symm
  left_inv p := by
    rw [← prepend_trans, Path.Homotopic.Quotient.symm_trans, prepend_refl]
  right_inv p := by
    rw [← prepend_trans, Path.Homotopic.Quotient.trans_symm, prepend_refl]

/-- Mathlib multiplies fundamental-group loops in reverse traversal order.
Inverse-prepending therefore gives an honest left group action. -/
def deckAction {base : X} (g : FundamentalGroup X base)
    (p : BasedLift X base) : BasedLift X base :=
  prepend (FundamentalGroup.toPath g⁻¹) p

@[simp] theorem projection_deckAction {base : X} (g : FundamentalGroup X base)
    (p : BasedLift X base) : projection (deckAction g p) = projection p := rfl

@[simp] theorem deckAction_one {base : X} (p : BasedLift X base) :
    deckAction (1 : FundamentalGroup X base) p = p := by
  unfold deckAction
  have hi : ((1 : FundamentalGroup X base)⁻¹) = (1 : FundamentalGroup X base) := inv_one
  rw [hi]
  exact prepend_refl p

theorem deckAction_mul {base : X} (g h : FundamentalGroup X base)
    (p : BasedLift X base) :
    deckAction (g * h) p = deckAction g (deckAction h p) := by
  unfold deckAction
  rw [mul_inv_rev, FundamentalGroup.mul_def]
  exact prepend_trans (FundamentalGroup.toPath (g⁻¹))
    (FundamentalGroup.toPath (h⁻¹)) p

/-- Extension of a retained based lift along an actual path preserves its history. -/
def extend {base endpoint endpoint' : X} (p : Path.Homotopic.Quotient base endpoint)
    (q : Path endpoint endpoint') : BasedLift X base :=
  ⟨endpoint', p.trans (Path.Homotopic.Quotient.mk q)⟩

@[simp] theorem projection_extend {base endpoint endpoint' : X}
    (p : Path.Homotopic.Quotient base endpoint) (q : Path endpoint endpoint') :
    projection (extend p q) = endpoint' := rfl

/-- Equality in a fixed endpoint fiber is exactly endpoint-relative path homotopy. -/
theorem fromPath_eq_iff {base endpoint : X} (p q : Path base endpoint) :
    fromPath p = fromPath q ↔ p.Homotopic q := by
  constructor
  · intro h
    have hq : Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk q :=
      sigma_mk_injective h
    exact Path.Homotopic.Quotient.exact hq
  · intro h
    have hq := Path.Homotopic.Quotient.eq.mpr h
    exact congrArg (fun r : Path.Homotopic.Quotient base endpoint =>
      (⟨endpoint, r⟩ : BasedLift X base)) hq



/-! Actual oriented curvature integrals. These are expressions on the fixed
native smooth forms, not free action functions. Integrability and all geometric
identifications are explicit research outputs below. -/

open Set Function Filter Manifold MeasureTheory Bundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open BoundaryTransport ManifoldConnections SphereIntegration ChernSimonsFunctional
open KnotHolonomy.Handoff20261011
open ActualTargetBirthInputs TargetConvention
open KnotHolonomy.ProofContracts20261013.AnalyticPath
open KnotHolonomy.ProofContracts20261013.AnalyticRetainedPath

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

/-- Smooth native forms on the genuine knot complement; no compact-support
condition is silently imposed on a retained endpoint or cylinder family. -/
abbrev NativeFamily (K : Representative) := ℝ → SmoothForm K

/-- Exact spatial truncation: sphere distance from the literal embedded knot
image is at least r. At r>0 this removes a neighborhood of that actual knot. -/
def exteriorTruncation (K : Representative) (r : ℝ) : Set (Complement K) :=
  {p | r ≤ Metric.infDist (p : S3) (Set.range K)}

/-- The fixed finite time slab for a cutoff with endpoints at -1 and 1. -/
def cylinderStrip (K : Representative) : Set (ℝ × Complement K) :=
  Set.Icc (-1 : ℝ) 1 ×ˢ Set.univ

def cylinderTruncation (K : Representative) (r : ℝ) : Set (ℝ × Complement K) :=
  Set.Icc (-1 : ℝ) 1 ×ˢ exteriorTruncation K r

/-- Round sphere volume on the actual complement and the positively oriented
time coordinate. Orientation is supplied separately by orientedCoefficient. -/
def cylinderMeasure (K : Representative) : Measure (ℝ × Complement K) :=
  (volume : Measure ℝ).prod (complementMeasure K)

/-- Literal native coordinate component of the spatial curvature of B(t). -/
def spatialCurvatureCoefficient {K : Representative} (z₀ : Circle)
    (B : NativeFamily K) (t : ℝ) (p : Complement K) (i j : Fin 3) : Matrix2 :=
  complementCurvature K (B t).form p
    (complementCoordinateFrame K z₀ p (Pi.single i 1))
    (complementCoordinateFrame K z₀ p (Pi.single j 1))

/-- The actual time derivative of a native coordinate coefficient, not a
prescribed jet. Regularity sufficient to identify it is an output obligation. -/
def temporalCurvatureCoefficient {K : Representative} (z₀ : Circle)
    (B : NativeFamily K) (t : ℝ) (p : Complement K) (i : Fin 3) : Matrix2 :=
  deriv (fun s : ℝ => coefficient z₀ (B s) i p) t

/-- Positive dt followed by the existing outward-oriented spatial coordinates.
For temporal gauge, tr(F wedge F)=2 tr(dot B wedge F_B); hence 1/(4*pi^2).
The spatial density conversion is the existing independently oriented one. -/
def cylinderKappaDensity {K : Representative} (z₀ : Circle)
    (B : NativeFamily K) (z : ℝ × Complement K) : ℝ :=
  (1 / (4 * Real.pi ^ 2)) *
    orientedCoefficient z₀ (fun p =>
      (Matrix.trace (temporalCurvatureCoefficient z₀ B z.1 p 0 *
          spatialCurvatureCoefficient z₀ B z.1 p 1 2) +
       Matrix.trace (temporalCurvatureCoefficient z₀ B z.1 p 1 *
          spatialCurvatureCoefficient z₀ B z.1 p 2 0) +
       Matrix.trace (temporalCurvatureCoefficient z₀ B z.1 p 2 *
          spatialCurvatureCoefficient z₀ B z.1 p 0 1)).re) z.2

/-- Actual temporal-gauge curvature coefficients on the ordered tuple
(time, spatial 0, spatial 1, spatial 2). The time-time entry is zero;
time-space entries are actual derivatives and spatial entries are the native
curvature of B(t), with the opposite entries carrying the literal minus sign. -/
def temporalGaugeCurvatureCoefficient {K : Representative} (z₀ : Circle)
    (B : NativeFamily K) (z : ℝ × Complement K) (i j : Fin 4) : Matrix2 :=
  Fin.cases
    (Fin.cases 0 (fun j : Fin 3 => temporalCurvatureCoefficient z₀ B z.1 z.2 j) j)
    (fun i : Fin 3 => Fin.cases
      (-temporalCurvatureCoefficient z₀ B z.1 z.2 i)
      (fun j : Fin 3 => spatialCurvatureCoefficient z₀ B z.1 z.2 i j) j) i

/-- Literal six-shuffle Tr(F wedge F), before combining equal cyclic terms. -/
def imoriFourTraceCoefficient {K : Representative} (z₀ : Circle)
    (B : NativeFamily K) (z : ℝ × Complement K) : ℝ :=
  let F := temporalGaugeCurvatureCoefficient z₀ B z
  (Matrix.trace (F 0 1 * F 2 3) - Matrix.trace (F 0 2 * F 1 3) +
    Matrix.trace (F 0 3 * F 1 2) + Matrix.trace (F 2 3 * F 0 1) -
    Matrix.trace (F 1 3 * F 0 2) + Matrix.trace (F 1 2 * F 0 3)).re

/-- Imori Definition 2.12: positive 1/(8*pi^2) times the oriented
Tr(F wedge F) density. The normalization comparison below is an output. -/
def imoriKappaDensity {K : Representative} (z₀ : Circle)
    (B : NativeFamily K) (z : ℝ × Complement K) : ℝ :=
  (1 / (8 * Real.pi ^ 2)) *
    orientedCoefficient z₀ (fun p => imoriFourTraceCoefficient z₀ B (z.1,p)) z.2

def imoriTopologicalEnergy {K : Representative} (z₀ : Circle)
    (B : NativeFamily K) : ℝ :=
  ∫ z in cylinderStrip K, imoriKappaDensity z₀ B z ∂cylinderMeasure K

/-- The actual completed temporal cylinder, retaining both infinite flat
ends. Equality with the finite-strip expression requires the tail and
integrability outputs, rather than an implicit replacement of domains. -/
def imoriCompletedCylinderEnergy {K : Representative} (z₀ : Circle)
    (B : NativeFamily K) : ℝ :=
  ∫ z, imoriKappaDensity z₀ B z ∂cylinderMeasure K

/-- Integral of the actual Imori Chern-Simons differential along the oriented
family: the negative trace pairing contributes the minus sign. This is a
path integral, not an arbitrary scalar functional on configuration classes.
Descent to the correct singular configuration lift remains a separate goal. -/
def imoriCSIncrement {K : Representative} (z₀ : Circle)
    (B : NativeFamily K) : ℝ :=
  ∫ z in cylinderStrip K, -cylinderKappaDensity z₀ B z ∂cylinderMeasure K

/-- Time reversal changes the oriented cylinder; it is not a change of baseline. -/
def reverseTimeFamily {K : Representative} (B : NativeFamily K) : NativeFamily K :=
  fun t => B (-t)

/-- Actual restricted Bochner integral; finiteness is never inferred from the
fact that Lean's integral is a total expression. -/
def truncatedKappa {K : Representative} (z₀ : Circle) (B : NativeFamily K)
    (r : ℝ) : ℝ :=
  ∫ z in cylinderTruncation K r, cylinderKappaDensity z₀ B z ∂cylinderMeasure K

def kappa {K : Representative} (z₀ : Circle) (B : NativeFamily K) : ℝ :=
  ∫ z in cylinderStrip K, cylinderKappaDensity z₀ B z ∂cylinderMeasure K

/-- DISST convention cs=2*kappa, with kappa the actual expression above.
Descent to a path-homotopy lift remains an explicit output, not a definition. -/
def cylinderCSValue {K : Representative} (z₀ : Circle) (B : NativeFamily K) : ℝ :=
  2 * kappa z₀ B

/-- The literal native scalar reference and full endpoint are bundled without
changing their form, matrix model, smooth structure, or retained choices. -/
def retainedReference (m : ℕ) (hm : 2 ≤ m)
    (lambda : birthTargetResidueInterval m) : SmoothForm (targetRepresentative m) where
  form := targetReferenceForm m hm lambda.val
  mem_su2 := targetReferenceForm_mem_su2 m hm lambda.val
  smooth := targetReferenceForm_contMDiff m hm lambda.val

def retainedFull (m : ℕ) (hm : 2 ≤ m)
    (lambda : birthTargetResidueInterval m) : SmoothForm (targetRepresentative m) where
  form := targetFullResidueForm m hm lambda
  mem_su2 := targetFullResidueForm_mem_su2 m hm lambda
  smooth := targetFullResidueForm_contMDiff m hm lambda

/-- The same full-to-reference temporal cylinder used by the analytic graph
contracts: B(t)=R_lambda+(1-chi(t))*(A_lambda-R_lambda). -/
def retainedFamily (m : ℕ) (hm : 2 ≤ m)
    (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) :
    NativeFamily (targetRepresentative m) := fun t =>
  { form := RetainedCutoffConnection m hm lambda chi t
    mem_su2 := FixedConeFamilyBridge.nativeAffineConnection_mem_su2
      (targetRepresentative m) (RetainedFlatEndpoint m hm lambda)
      (targetFullResidueForm m hm lambda)
      (targetReferenceForm_mem_su2 m hm lambda.val)
      (targetFullResidueForm_mem_su2 m hm lambda) (1 - chi t)
    smooth := FixedConeFamilyBridge.nativeAffineConnection_contMDiff
      (targetRepresentative m) (RetainedFlatEndpoint m hm lambda)
      (targetFullResidueForm m hm lambda)
      (targetReferenceForm_contMDiff m hm lambda.val)
      (targetFullResidueForm_contMDiff m hm lambda) (1 - chi t) }

/-- The based-lift direction is reference to full. Its parameterization
REVERSES the actual temporal cylinder used for kappa. No equality of oriented
cylinders is inferred from having the same two endpoints. -/
def referenceToFullCurve (m : ℕ) (hm : 2 ≤ m)
    (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ)
    (s : unitInterval) : SmoothForm (targetRepresentative m) :=
  retainedFamily m hm lambda chi (1 - 2 * (s : ℝ))

/-- The temporal direction remains full to reference, at positive time speed. -/
def fullToReferenceCurve (m : ℕ) (hm : 2 ≤ m)
    (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ)
    (s : unitInterval) : SmoothForm (targetRepresentative m) :=
  retainedFamily m hm lambda chi (2 * (s : ℝ) - 1)

/-- Exact same-form endpoint and tail equations for the two named directions.
These are outputs, so no endpoint identity is slipped into an input carrier. -/
def RetainedEndpointGoal : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m)
    (chi : ℝ → ℝ), CutoffConditions chi →
      referenceToFullCurve m hm lambda chi 0 = retainedReference m hm lambda ∧
      referenceToFullCurve m hm lambda chi 1 = retainedFull m hm lambda ∧
      fullToReferenceCurve m hm lambda chi 0 = retainedFull m hm lambda ∧
      fullToReferenceCurve m hm lambda chi 1 = retainedReference m hm lambda ∧
      (∀ t : ℝ, t ≤ -1 → retainedFamily m hm lambda chi t = retainedFull m hm lambda) ∧
      (∀ t : ℝ, 1 ≤ t → retainedFamily m hm lambda chi t = retainedReference m hm lambda)

/-- Both parameter types are the same original closed interval; this conversion
retains the literal scalar and both endpoints. -/
def residueToPhaseParameter (m : ℕ) (lambda : birthTargetResidueInterval m) :
    KnotHolonomy.Dots.Interface.ParameterInterval m :=
  ⟨lambda.val, lambda.property⟩

def birthResidue (m : ℕ) (hm : 2 ≤ m) : birthTargetResidueInterval m :=
  ⟨birthTargetLowerResidue m, le_rfl, (birthTargetResidue_bounds m hm).2.1.le⟩

/-- The original native spatial trace/wedge density, with the same outward
orientation conversion and the fixed manuscript factor 1/(8*pi^2). -/
def exteriorFZDensity {K : Representative} (z₀ : Circle) (A : SmoothForm K)
    (p : Complement K) : ℝ :=
  (1 / (8 * Real.pi ^ 2)) *
    orientedCoefficient z₀ (fun q => (density z₀ A q).re) p

def truncatedFZ {K : Representative} (z₀ : Circle) (A : SmoothForm K) (r : ℝ) : ℝ :=
  ∫ p in exteriorTruncation K r, exteriorFZDensity z₀ A p ∂complementMeasure K

def exteriorFZ {K : Representative} (z₀ : Circle) (A : SmoothForm K) : ℝ :=
  ∫ p, exteriorFZDensity z₀ A p ∂complementMeasure K

/-- Actual integral of the DIFFERENCE of the two retained longitudinal
covectors. The same meridional residue makes this the quantity whose framing
correction cancels. No vanishing of the raw reference beta is assumed. -/
def retainedLongitudinalDifference (m : ℕ) (hm : 2 ≤ m)
    (lambda : birthTargetResidueInterval m) : ℝ :=
  (1 / (2 * Real.pi)) *
    ∫ theta in (0 : ℝ)..(2 * Real.pi),
      (targetFullNativeBeta m hm (targetFullResidueParameter m hm lambda) (Circle.exp theta)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp theta (1 : ℝ)) -
       targetReferenceBeta m hm lambda.val (Circle.exp theta)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp theta (1 : ℝ)))

/-- The same retained forms and their actual finite integrals enter Stokes.
A proof must establish the geometric tube/orientation comparison and singular
limit; the desired boundary identity is an output, never a carrier field. -/
def RetainedExteriorStokesGoal : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m)
    (chi : ℝ → ℝ), CutoffConditions chi → ∀ z₀ : Circle,
      Integrable (exteriorFZDensity z₀ (retainedReference m hm lambda))
        (complementMeasure (targetRepresentative m)) ∧
      Integrable (exteriorFZDensity z₀ (retainedFull m hm lambda))
        (complementMeasure (targetRepresentative m)) ∧
      Tendsto (truncatedFZ z₀ (retainedReference m hm lambda))
        (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (exteriorFZ z₀ (retainedReference m hm lambda))) ∧
      Tendsto (truncatedFZ z₀ (retainedFull m hm lambda))
        (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (exteriorFZ z₀ (retainedFull m hm lambda))) ∧
      exteriorFZ z₀ (retainedReference m hm lambda) = 0 ∧
      kappa z₀ (retainedFamily m hm lambda chi) =
        exteriorFZ z₀ (retainedReference m hm lambda) -
          exteriorFZ z₀ (retainedFull m hm lambda) -
          lambda.val * retainedLongitudinalDifference m hm lambda

/-- Literal derivative identification needed to read the cylinder expression
as curvature in temporal gauge. No derivative jet is supplied as input. -/
def RetainedTemporalDerivativeGoal : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m)
    (chi : ℝ → ℝ), CutoffConditions chi → ∀ (z₀ : Circle)
      (p : Complement (targetRepresentative m)) (i : Fin 3),
      ContDiff ℝ 1 (fun t : ℝ => coefficient z₀ (retainedFamily m hm lambda chi t) i p) ∧
      ∀ t : ℝ,
        temporalCurvatureCoefficient z₀ (retainedFamily m hm lambda chi) t p i =
          (-deriv chi t) •
            (coefficient z₀ (retainedFull m hm lambda) i p -
              coefficient z₀ (retainedReference m hm lambda) i p)

/-- Independence from the chosen admissible cutoff is a conclusion about
these exact native integrals, not a declaration that the value descends through
an unrestricted smooth-gauge quotient. -/
def RetainedCutoffIndependenceGoal : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m)
    (chi psi : ℝ → ℝ), CutoffConditions chi → CutoffConditions psi →
    ∀ z₀ : Circle,
      kappa z₀ (retainedFamily m hm lambda chi) =
        kappa z₀ (retainedFamily m hm lambda psi)

/-- Existing exact local-regularity hypotheses are retained as hypotheses of
the research goal; integrability, convergence and the numerical action are
conclusions. -/
def RetainedIntegralGoal : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m)
    (chi : ℝ → ℝ), CutoffConditions chi →
      IntegrableOn (cylinderKappaDensity (z₀ := (1 : Circle))
        (retainedFamily m hm lambda chi)) (cylinderStrip (targetRepresentative m))
        (cylinderMeasure (targetRepresentative m)) ∧
      ∀ r : ℝ, 0 < r →
        IntegrableOn (cylinderKappaDensity (z₀ := (1 : Circle))
          (retainedFamily m hm lambda chi)) (cylinderTruncation (targetRepresentative m) r)
          (cylinderMeasure (targetRepresentative m))

/-- Every anchor is included: eventual equality of the finite truncation
integrals with a limit is a theorem obligation, never built into the carrier. -/
def RetainedTruncationAndAnchorGoal : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m)
    (chi : ℝ → ℝ), CutoffConditions chi → ∀ z₀ : Circle,
      IntegrableOn (cylinderKappaDensity z₀ (retainedFamily m hm lambda chi))
        (cylinderStrip (targetRepresentative m)) (cylinderMeasure (targetRepresentative m)) ∧
      Tendsto (truncatedKappa z₀ (retainedFamily m hm lambda chi))
        (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (kappa z₀ (retainedFamily m hm lambda chi))) ∧
      kappa z₀ (retainedFamily m hm lambda chi) =
        kappa (1 : Circle) (retainedFamily m hm lambda chi)

/-- The exact fixed action and bounds, on the entire original closed interval.
This does not posit any instanton grade or Floer/Gamma identification. -/
def RetainedActionGoal : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m)
    (chi : ℝ → ℝ), CutoffConditions chi → ∀ z₀ : Circle,
      cylinderCSValue z₀ (retainedFamily m hm lambda chi) =
        (KnotHolonomy.concretePhaseModel m hm).action (residueToPhaseParameter m lambda) ∧
      0 ≤ cylinderCSValue z₀ (retainedFamily m hm lambda chi) ∧
      cylinderCSValue z₀ (retainedFamily m hm lambda chi) ≤ 4 * lambda.val

def RetainedBirthNormalizationGoal : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (chi : ℝ → ℝ), CutoffConditions chi →
    ∀ z₀ : Circle,
      cylinderCSValue z₀ (retainedFamily m hm (birthResidue m hm) chi) = 0

/-- The geometric birth anchor is the same retained D.form, independent
of every cutoff and time. It makes no declaration of a zero instanton grade. -/
def RetainedBirthAnchorGoal : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (chi : ℝ → ℝ) (t : ℝ),
    (retainedFamily m hm (birthResidue m hm) chi t).form = (targetBaseline m hm).form

/-- Exact sign and factor bridge. The retained temporal family runs A to R;
the based path runs R to A. Imori's differential is negative trace-wedge,
so its increment along the reversed family equals positive kappa(A to R).
No holonomy/index/Floer grading or coefficient exponent is assumed here. -/
def RetainedImoriNormalizationGoal : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m)
    (chi : ℝ → ℝ), CutoffConditions chi → ∀ z₀ : Circle,
      let B := retainedFamily m hm lambda chi
      (∀ z : ℝ × Complement (targetRepresentative m),
        imoriKappaDensity z₀ B z = cylinderKappaDensity z₀ B z) ∧
      IntegrableOn (imoriKappaDensity z₀ B) (cylinderStrip (targetRepresentative m))
        (cylinderMeasure (targetRepresentative m)) ∧
      IntegrableOn (imoriKappaDensity z₀ (reverseTimeFamily B))
        (cylinderStrip (targetRepresentative m)) (cylinderMeasure (targetRepresentative m)) ∧
      IntegrableOn (cylinderKappaDensity z₀ (reverseTimeFamily B))
        (cylinderStrip (targetRepresentative m)) (cylinderMeasure (targetRepresentative m)) ∧
      kappa z₀ B = imoriTopologicalEnergy z₀ B ∧
      imoriTopologicalEnergy z₀ (reverseTimeFamily B) = -imoriTopologicalEnergy z₀ B ∧
      imoriCSIncrement z₀ (reverseTimeFamily B) = imoriTopologicalEnergy z₀ B ∧
      cylinderCSValue z₀ B = 2 * imoriCSIncrement z₀ (reverseTimeFamily B)

/-- The temporal ends are actual flat retained endpoints. Their omitted
curvature-square density must be zero, and both orientations must be globally
integrable, before the strip is identified with the completed cylinder. -/
def RetainedCompletedCylinderGoal : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m)
    (chi : ℝ → ℝ), CutoffConditions chi → ∀ z₀ : Circle,
      let B := retainedFamily m hm lambda chi
      (∀ z : ℝ × Complement (targetRepresentative m), z ∉ cylinderStrip (targetRepresentative m) →
        imoriKappaDensity z₀ B z = 0) ∧
      Integrable (imoriKappaDensity z₀ B) (cylinderMeasure (targetRepresentative m)) ∧
      Integrable (imoriKappaDensity z₀ (reverseTimeFamily B))
        (cylinderMeasure (targetRepresentative m)) ∧
      imoriCompletedCylinderEnergy z₀ B = imoriTopologicalEnergy z₀ B ∧
      imoriCompletedCylinderEnergy z₀ (reverseTimeFamily B) =
        imoriTopologicalEnergy z₀ (reverseTimeFamily B) ∧
      cylinderCSValue z₀ B = 2 * imoriCompletedCylinderEnergy z₀ B

/-- No contribution is silently dropped near the actual knot: the GLOBAL
native cylinder density must vanish on a genuine punctured neighborhood.
This is stronger than a local coordinate calculation on an unrelated model. -/
def RetainedTubeNoExtraTermGoal : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m)
    (chi : ℝ → ℝ), CutoffConditions chi →
      ∃ r : ℝ, 0 < r ∧ ∀ (z₀ : Circle) (t : ℝ)
        (p : Complement (targetRepresentative m)),
        Metric.infDist (p : S3) (Set.range (targetRepresentative m)) < r →
          cylinderKappaDensity z₀ (retainedFamily m hm lambda chi) (t,p) = 0

/-- Actual analytic expression part of 06.07. The honest quotient-lift descent
and its singular Sobolev comparison require the separate actual singular
configuration carrier; they are not supplied by this integral contract. -/
def RetainedCSIntegralContract : Prop :=
  RetainedEndpointGoal ∧ RetainedBirthAnchorGoal ∧
  RetainedTemporalDerivativeGoal ∧ RetainedIntegralGoal ∧
  RetainedTruncationAndAnchorGoal ∧ RetainedCutoffIndependenceGoal ∧ RetainedExteriorStokesGoal ∧ RetainedBirthNormalizationGoal ∧
  RetainedImoriNormalizationGoal ∧ RetainedCompletedCylinderGoal ∧
  RetainedTubeNoExtraTermGoal ∧ RetainedActionGoal

end KnotHolonomy.FullContracts20261013.HonestLift
