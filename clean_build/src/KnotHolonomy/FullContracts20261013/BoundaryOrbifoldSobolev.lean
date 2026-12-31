import KnotHolonomy.FullContracts20261013.BoundaryConeMetric
import KnotHolonomy.FullContracts20261013.CovariantSobolev
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeRegularCoverExtension
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeRegularCoverGauge
import KnotHolonomy.ProofContracts20261013.AnalyticRetainedPath
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-!
Original three-dimensional regular-cover smooth core, using the ALREADY DEFINED
literal covering map, killing gauge and smooth extension across the normal axis.
The metric is exactly patchedConeInner and the measure is patchedConeMeasure.
Higher derivatives use the full supplied native reference A, including its
longitudinal term. Killing the normal theta term never replaces full A by zero.

These definitions construct the concrete completion and topology. They do not
prove higher-jet norm identities, elliptic regularity, Fredholmness, or a
comparison with the old compact-core minimal Hessian domain.
-/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.FullContracts20261013.BoundaryOrbifoldSobolev
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013

/-- A fixed basis of the actual trace-Hilbert coefficient model. Its choice is
only computational: the generic coefficient map incorporates the metric Gram. -/
def coefficientBasis : Module.Basis (Fin (Module.finrank ℝ HilbertSU2)) ℝ HilbertSU2 :=
  Module.finBasis ℝ HilbertSU2

variable (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA : ∀ p v, A p v ∈ su2)

/-- The norm connection is the unchanged actual full native reference. -/
abbrev normConnection := hilbertNativeAdjointConnection (𝓡 3) A hA

def scalarTensor (u : SmoothExtended K) :
    CovariantSobolev.Tensor (n := 3) (V := Bundle.Trivial (Complement K) HilbertSU2) 0 :=
  fun p => ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace (𝓡 3) p) (u.1 p)

def oneTensor (a : ConeSmoothOneForm K HilbertSU2) :
    CovariantSobolev.Tensor (n := 3) (V := Bundle.Trivial (Complement K) HilbertSU2) 1 :=
  fun p => ContinuousMultilinearMap.ofSubsingleton ℝ (TangentSpace (𝓡 3) p) HilbertSU2 (0 : Fin 1) (a p)

/-- This is a direct reuse of the original native cover extension predicate,
which already quantifies genuine smooth extensions on Circle times a disk. -/
abbrev OrbifoldSmooth (u : SmoothExtended K) : Prop :=
  RegularCoverSmooth K n ell (smoothNativeField K u)

/-- All higher covariant jets are computed from the literal metric and A. -/
def scalarJet (u : SmoothExtended K) (j : ℕ) :=
  CovariantSobolev.weightedJet HilbertSU2 (BoundaryConeMetric.metric K (n : ℝ) hn)
    (normConnection K A hA) coefficientBasis (fun _ => 1) (scalarTensor K u) j

def oneJet (a : ConeSmoothOneForm K HilbertSU2) (j : ℕ) :=
  CovariantSobolev.weightedJet HilbertSU2 (BoundaryConeMetric.metric K (n : ℝ) hn)
    (normConnection K A hA) coefficientBasis (fun _ => 1) (oneTensor K a) j

/-- Genuine regular-cover smooth fields with finite higher derivative norm.
The original theorem already supplies their physical zero-order L2 value. -/
def OrbifoldCore (k : ℕ) :=
  {u : SmoothExtended K // OrbifoldSmooth K n ell u ∧
    (∀ j : Fin k, MemLp (scalarJet K n hn A hA u (j.val + 1)) 2
      (patchedConeMeasure K (n : ℝ))) ∧
    (∀ j : Fin k, MemLp (oneJet K n hn A hA u.2 (j.val + 1)) 2
      (patchedConeMeasure K (n : ℝ)))}

/-- Reuse the existing proved physical admission. The anchor is explicitly 1. -/
def physicalValue (u : SmoothExtended K) (hu : OrbifoldSmooth K n ell u) : H K (n : ℝ) :=
  toH K (n : ℝ) 1 (smoothNativeField K u)
    (regularCoverSmooth_memL2 K (by exact_mod_cast hn) ell 1 u hu)

abbrev HigherJetL2 (k : ℕ) := PiLp 2 (fun j : Fin k => WithLp 2
  (Lp (CovariantSobolev.JetValue (n := 3) (r := Module.finrank ℝ HilbertSU2) 0 (j.val + 1))
    2 (patchedConeMeasure K (n : ℝ)) ×
   Lp (CovariantSobolev.JetValue (n := 3) (r := Module.finrank ℝ HilbertSU2) 1 (j.val + 1))
    2 (patchedConeMeasure K (n : ℝ))))
abbrev ExtendedJetL2 (k : ℕ) := WithLp 2 (H K (n : ℝ) × HigherJetL2 K n k)

def orbifoldJetLpMap (k : ℕ) (u : OrbifoldCore K n ell hn A hA k) : ExtendedJetL2 K n k :=
  WithLp.toLp 2 (physicalValue K n ell hn u.val u.property.1,
    WithLp.toLp 2 fun j => WithLp.toLp 2
      ((u.property.2.1 j).toLp (scalarJet K n hn A hA u.val (j.val + 1)),
       (u.property.2.2 j).toLp (oneJet K n hn A hA u.val.2 (j.val + 1))))

instance orbifoldCorePseudoMetric (k : ℕ) :
    PseudoMetricSpace (OrbifoldCore K n ell hn A hA k) :=
  PseudoMetricSpace.induced (orbifoldJetLpMap K n ell hn A hA k) inferInstance

/-- Literal separated Cauchy completion of the original regular-cover core.
Its norm product uses the actual physical H value at order zero, exactly once. -/
abbrev Sobolev (k : ℕ) := UniformSpace.Completion (OrbifoldCore K n ell hn A hA k)

theorem physicalProjection_uniformContinuous (k : ℕ) :
    UniformContinuous (fun u : OrbifoldCore K n ell hn A hA k =>
      (orbifoldJetLpMap K n ell hn A hA k u).fst) :=
  (WithLp.fstL 2 ℝ (H K (n : ℝ)) (HigherJetL2 K n k)).uniformContinuous.comp
    uniformContinuous_comap

/-- Canonical continuous extension into the ORIGINAL fixed physical H. -/
def realization (k : ℕ) : Sobolev K n ell hn A hA k → H K (n : ℝ) :=
  UniformSpace.Completion.extension (fun u : OrbifoldCore K n ell hn A hA k =>
    (orbifoldJetLpMap K n ell hn A hA k u).fst)

theorem realization_coe (k : ℕ) (u : OrbifoldCore K n ell hn A hA k) :
    realization K n ell hn A hA k (u : Sobolev K n ell hn A hA k) =
      physicalValue K n ell hn u.val u.property.1 :=
  UniformSpace.Completion.extension_coe
    (physicalProjection_uniformContinuous K n ell hn A hA k) u

/-- Original smooth scalar zero plus the original smooth native one-form. -/
def oneAsExtended (a : ConeSmoothOneForm K HilbertSU2) : SmoothExtended K := (0,a)

def OneFormCore (k : ℕ) :=
  {a : ConeSmoothOneForm K HilbertSU2 // OrbifoldSmooth K n ell (oneAsExtended K a) ∧
    ∀ j : Fin k, MemLp (oneJet K n hn A hA a (j.val + 1)) 2
      (patchedConeMeasure K (n : ℝ))}

abbrev OneHigherJetL2 (k : ℕ) := PiLp 2 (fun j : Fin k =>
  Lp (CovariantSobolev.JetValue (n := 3) (r := Module.finrank ℝ HilbertSU2) 1 (j.val + 1))
    2 (patchedConeMeasure K (n : ℝ)))
abbrev OneJetL2 (k : ℕ) := WithLp 2 (H K (n : ℝ) × OneHigherJetL2 K n k)

def oneFormJetLpMap (k : ℕ) (a : OneFormCore K n ell hn A hA k) : OneJetL2 K n k :=
  WithLp.toLp 2 (physicalValue K n ell hn (oneAsExtended K a.val) a.property.1,
    WithLp.toLp 2 fun j => (a.property.2 j).toLp (oneJet K n hn A hA a.val (j.val + 1)))

instance oneFormCorePseudoMetric (k : ℕ) :
    PseudoMetricSpace (OneFormCore K n ell hn A hA k) :=
  PseudoMetricSpace.induced (oneFormJetLpMap K n ell hn A hA k) inferInstance

/-- Concrete affine perturbation carrier about the actual reference A. -/
abbrev ConnectionPerturbations (k : ℕ) :=
  UniformSpace.Completion (OneFormCore K n ell hn A hA k)

theorem oneFormPhysicalProjection_uniformContinuous (k : ℕ) :
    UniformContinuous (fun a : OneFormCore K n ell hn A hA k =>
      (oneFormJetLpMap K n ell hn A hA k a).fst) :=
  (WithLp.fstL 2 ℝ (H K (n : ℝ)) (OneHigherJetL2 K n k)).uniformContinuous.comp
    uniformContinuous_comap

def connectionRealization (k : ℕ) : ConnectionPerturbations K n ell hn A hA k → H K (n : ℝ) :=
  UniformSpace.Completion.extension (fun a : OneFormCore K n ell hn A hA k =>
    (oneFormJetLpMap K n ell hn A hA k a).fst)

theorem connectionRealization_coe (k : ℕ) (a : OneFormCore K n ell hn A hA k) :
    connectionRealization K n ell hn A hA k (a : ConnectionPerturbations K n ell hn A hA k) =
      physicalValue K n ell hn (oneAsExtended K a.val) a.property.1 :=
  UniformSpace.Completion.extension_coe
    (oneFormPhysicalProjection_uniformContinuous K n ell hn A hA k) a

/-- The constructed extension is continuous; agreement on core was proved above. -/
theorem realization_continuous (k : ℕ) : Continuous (realization K n ell hn A hA k) :=
  UniformSpace.Completion.continuous_extension

theorem connectionRealization_continuous (k : ℕ) :
    Continuous (connectionRealization K n ell hn A hA k) :=
  UniformSpace.Completion.continuous_extension

/-- No ghost derivative classes: this analytic identification remains an output. -/
def RealizationInjectivityGoal (k : ℕ) : Prop :=
  Function.Injective (realization K n ell hn A hA k)

def ConnectionRealizationInjectivityGoal (k : ℕ) : Prop :=
  Function.Injective (connectionRealization K n ell hn A hA k)
/-- Higher-order norm admission for all original orbifold-smooth fields is an
explicit output for the actual retained connection; it is not an input fact. -/
def FiniteJetAdmissionGoal (k : ℕ) : Prop :=
  ∀ u : SmoothExtended K, OrbifoldSmooth K n ell u →
    (∀ j : Fin k, MemLp (scalarJet K n hn A hA u (j.val + 1)) 2
      (patchedConeMeasure K (n : ℝ))) ∧
    (∀ j : Fin k, MemLp (oneJet K n hn A hA u.2 (j.val + 1)) 2
      (patchedConeMeasure K (n : ℝ)))
open KnotHolonomy.Handoff20261011 ActualTargetBirthInputs TargetConvention
open KnotHolonomy.ProofContracts20261013.AnalyticRetainedPath

/-- Exact target specialization: keep the full retained R_lambda, including
its longitudinal term. The degree compatibility is an explicit rational cover
condition, not a new analytic assumption. -/
def TargetConnectionPerturbations (m : ℕ) (hm : 2 ≤ m)
    (degree exponent : ℕ) (hdegree : (degree : ℝ) ≠ 0)
    (lambda : birthTargetResidueInterval m)
    (_compatible : (degree : ℝ) * lambda.val = (exponent : ℝ)) (k : ℕ) :=
  ConnectionPerturbations (targetRepresentative m) degree exponent hdegree
    (targetReferenceForm m hm lambda.val) (targetReferenceForm_mem_su2 m hm lambda.val) k

end KnotHolonomy.FullContracts20261013.BoundaryOrbifoldSobolev