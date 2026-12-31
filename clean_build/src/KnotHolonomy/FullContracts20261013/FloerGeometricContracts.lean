import KnotHolonomy.FullContracts20261013.FloerPerturbations
import KnotHolonomy.FullContracts20261013.FloerObjects
import KnotHolonomy.FullContracts20261013.BoundaryOrbifoldSobolev
import KnotHolonomy.FullContracts20261013.HonestLift
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.Algebra.Module.Basic

/-!
Geometric realization contracts on the actual original regular-cover core and
its concrete Sobolev completion. No arbitrary configuration, gradient, moduli
carrier, linearization, count matrix, EnrichedSystem or Gamma is an input here.
The same full native origin A occurs in the norm and in the affine connection.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise Topology

namespace KnotHolonomy.FullContracts20261013.FloerGeometricContracts
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport ManifoldConnections GaugeGeometry SphereIntegration SingularAnalysis
open SU2HilbertTrace
open FloerPerturbations

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

/-- Native matrix one-form of the actual smooth Hilbert-su2 valued section. -/
def matrixOneForm {K : Representative} (a : ConeSmoothOneForm K HilbertSU2) :
    TangentMatrixForm (𝓡 3) (M := Complement K) :=
  fun p => toMatrix.comp (a p)

theorem matrixOneForm_mem_su2 {K : Representative} (a : ConeSmoothOneForm K HilbertSU2)
    (p : Complement K) (v : TangentSpace (𝓡 3) p) : matrixOneForm a p v ∈ su2 :=
  (toActual (a p v)).property

theorem matrixOneForm_smooth {K : Representative} (a : ConeSmoothOneForm K HilbertSU2) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => matrixOneForm a z.proj z.2) := by
  have ha : ContMDiff (𝓡 3).tangent 𝓘(ℝ, HilbertSU2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => a z.proj z.2) := by
    intro z
    exact (Bundle.contMDiffAt_totalSpace.mp (nativeSmoothOneForm_evaluation_contMDiff a z)).2
  exact toMatrix.contDiff.contMDiff.comp ha

/-- The actual affine connection A+a on the original complement. -/
def coreConnection {K : Representative} (A : SmoothConnection K)
    (a : ConeSmoothOneForm K HilbertSU2) : SmoothConnection K :=
  ⟨fun p => A.val p + matrixOneForm a p,
    ⟨fun p v => su2.add_mem (A.property.1 p v) (matrixOneForm_mem_su2 a p v),
      A.property.2.add (matrixOneForm_smooth a)⟩⟩

variable (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
    (A : SmoothConnection K) (k : ℕ)

/-- Exactly the Sobolev smooth core about the same full native A. -/
abbrev Core := BoundaryOrbifoldSobolev.OneFormCore K n ell hn A.val A.property.1 k

/-- Exactly the separated completion of the original orbifold-smooth core. -/
abbrev Configuration :=
  BoundaryOrbifoldSobolev.ConnectionPerturbations K n ell hn A.val A.property.1 k

/-- Evaluate the actual weighted holonomy series on A+a, with no arbitrary
functional supplied as an analytic placeholder. -/
def coreValue (P : WeightedFamily K) (pi : Perturbation) (a : Core K n ell hn A k) : ℝ :=
  seriesValue P pi (coreConnection A a.val)

/-- Required analytic output for every actual weighted holonomy perturbation.
The completion extension below is only used as a realization with this proof. -/
def SobolevExtensionGoal (P : WeightedFamily K) : Prop :=
  ∀ pi : Perturbation, UniformContinuous (coreValue K n ell hn A k P pi)

/-- Canonical extension of the concrete core functional. The hypothesis makes
core agreement mandatory and excludes relying on extension's fallback branch. -/
def realizedValue (P : WeightedFamily K) (h : SobolevExtensionGoal K n ell hn A k P)
    (pi : Perturbation) : Configuration K n ell hn A k → ℝ :=
  UniformSpace.Completion.extension (coreValue K n ell hn A k P pi)

theorem realizedValue_core (P : WeightedFamily K)
    (h : SobolevExtensionGoal K n ell hn A k P) (pi : Perturbation)
    (a : Core K n ell hn A k) :
    realizedValue K n ell hn A k P h pi (a : Configuration K n ell hn A k) =
      seriesValue P pi (coreConnection A a.val) :=
  UniformSpace.Completion.extension_coe (h pi) a

theorem realizedValue_continuous (P : WeightedFamily K)
    (h : SobolevExtensionGoal K n ell hn A k P) (pi : Perturbation) :
    Continuous (realizedValue K n ell hn A k P h pi) :=
  UniformSpace.Completion.continuous_extension

/-- Family construction and its actual same-domain analytic realization are
explicit upstream outputs. Critical/gauge/ASD regularity is not a field here. -/
def PerturbationRealizationConstructionGoal : Prop :=
  ∃ P : WeightedFamily K,
    SeriesAnalyticGoal P ∧ CylinderDensityGoal P ∧ SobolevExtensionGoal K n ell hn A k P



/-- The fixed closed real submodule generated by the ACTUAL original core-jet
image. This is an auxiliary Banach model until BanachModelComparisonGoal is
proved; taking a span does not assert linearity of the original smooth core. -/
def jetSubmodule : Submodule ℝ (BoundaryOrbifoldSobolev.OneJetL2 K n k) :=
  (Submodule.span ℝ (Set.range
    (BoundaryOrbifoldSobolev.oneFormJetLpMap K n ell hn A.val A.property.1 k))).topologicalClosure

abbrev BanachConfiguration := jetSubmodule K n ell hn A k

instance banachConfigurationComplete : CompleteSpace (BanachConfiguration K n ell hn A k) :=
  inferInstanceAs (CompleteSpace
    ((Submodule.span ℝ (Set.range
      (BoundaryOrbifoldSobolev.oneFormJetLpMap K n ell hn A.val A.property.1 k))).topologicalClosure))

/-- Dense-core candidate embedding with its literal full-jet coordinates. -/
def coreToBanach (a : Core K n ell hn A k) : BanachConfiguration K n ell hn A k :=
  ⟨BoundaryOrbifoldSobolev.oneFormJetLpMap K n ell hn A.val A.property.1 k a,
    (Submodule.le_topologicalClosure _)
      (Submodule.subset_span (Set.mem_range_self a))⟩

theorem coreToBanach_isometry : Isometry (coreToBanach K n ell hn A k) := by
  intro a b
  rfl

/-- Canonical extension into the fixed complete jet submodule. -/
def completionToBanach : Configuration K n ell hn A k → BanachConfiguration K n ell hn A k :=
  UniformSpace.Completion.extension (coreToBanach K n ell hn A k)

theorem completionToBanach_core (a : Core K n ell hn A k) :
    completionToBanach K n ell hn A k (a : Configuration K n ell hn A k) =
      coreToBanach K n ell hn A k a :=
  UniformSpace.Completion.extension_coe (coreToBanach_isometry K n ell hn A k).uniformContinuous a

theorem completionToBanach_isometry : Isometry (completionToBanach K n ell hn A k) :=
  (coreToBanach_isometry K n ell hn A k).completion_extension

/-- Original-core closure under the literal native section operations is an
upstream output; no core values are chosen when the required member is absent. -/
def CoreLinearityGoal : Prop :=
  (∃ a : Core K n ell hn A k, a.val = 0) ∧
  (∀ a b : Core K n ell hn A k, ∃ c : Core K n ell hn A k, c.val = a.val + b.val) ∧
  (∀ (t : ℝ) (a : Core K n ell hn A k), ∃ b : Core K n ell hn A k, b.val = t • a.val)

/-- This explicitly prevents silently changing the original domain to its
closed linear span. Faithful physical zero-jet realization is also mandatory. -/
def BanachModelComparisonGoal : Prop :=
  CoreLinearityGoal K n ell hn A k ∧
  (closure (Set.range
    (BoundaryOrbifoldSobolev.oneFormJetLpMap K n ell hn A.val A.property.1 k)) =
      (jetSubmodule K n ell hn A k : Set (BoundaryOrbifoldSobolev.OneJetL2 K n k))) ∧
  Function.Surjective (completionToBanach K n ell hn A k) ∧
  BoundaryOrbifoldSobolev.ConnectionRealizationInjectivityGoal K n ell hn A.val A.property.1 k

/-- All finite geometric data in this contract remain the original core; only
the functional's extension is sought. Uniqueness excludes an arbitrary added
functional on a larger, unverified completion. -/
def BanachPerturbationExtensionGoal (P : WeightedFamily K) : Prop :=
  ∀ pi : Perturbation, ∃! F : BanachConfiguration K n ell hn A k → ℝ,
    Continuous F ∧ ∀ a : Core K n ell hn A k,
      F (coreToBanach K n ell hn A k a) = coreValue K n ell hn A k P pi a

def banachPerturbationValue (P : WeightedFamily K)
    (h : BanachPerturbationExtensionGoal K n ell hn A k P) (pi : Perturbation) :
    BanachConfiguration K n ell hn A k → ℝ := Classical.choose (h pi).exists

theorem banachPerturbationValue_core (P : WeightedFamily K)
    (h : BanachPerturbationExtensionGoal K n ell hn A k P) (pi : Perturbation)
    (a : Core K n ell hn A k) :
    banachPerturbationValue K n ell hn A k P h pi (coreToBanach K n ell hn A k a) =
      coreValue K n ell hn A k P pi a :=
  (Classical.choose_spec (h pi).exists).2 a

/-- Actual affine temporal family A+((t+1)/2)a on the strip [-1,1]. It runs
from the reference A to A+a, with the positive cylinder-time orientation. -/
def affineNativeFamily (a : Core K n ell hn A k) : HonestLift.NativeFamily K := fun t =>
  let B := coreConnection A (((t + 1) / 2) • a.val)
  ⟨B.val, B.property.1, B.property.2⟩

/-- Literal cs=2CS convention, where CS uses Imori's negative trace pairing
along the reference-to-connection path. No numerical phase value is inserted. -/
def coreChernSimons (a : Core K n ell hn A k) : ℝ :=
  2 * HonestLift.imoriCSIncrement (1 : Circle) (affineNativeFamily K n ell hn A k a)

/-- Integrability of the actual cylinder density accompanies the unique
continuous extension. Neither the integral nor a totalized derivative supplies
an analytic theorem merely by being a Lean expression. -/
def ChernSimonsRealizationGoal : Prop :=
  (∀ a : Core K n ell hn A k,
    IntegrableOn (fun z => -HonestLift.cylinderKappaDensity (1 : Circle)
      (affineNativeFamily K n ell hn A k a) z)
      (HonestLift.cylinderStrip K) (HonestLift.cylinderMeasure K)) ∧
  ∃! F : BanachConfiguration K n ell hn A k → ℝ,
    Continuous F ∧ ∀ a : Core K n ell hn A k,
      F (coreToBanach K n ell hn A k a) = coreChernSimons K n ell hn A k a

def chernSimonsValue (h : ChernSimonsRealizationGoal K n ell hn A k) :
    BanachConfiguration K n ell hn A k → ℝ := Classical.choose h.2.exists

/-- The exact realized geometric functional on the fixed Banach model. -/
def perturbedFunctional (P : WeightedFamily K)
    (hp : BanachPerturbationExtensionGoal K n ell hn A k P)
    (hcs : ChernSimonsRealizationGoal K n ell hn A k) (pi : Perturbation)
    (a : BanachConfiguration K n ell hn A k) : ℝ :=
  chernSimonsValue K n ell hn A k hcs a + 2 * banachPerturbationValue K n ell hn A k P hp pi a

/-- Vanishing of the ACTUAL Frechet derivative. Using HasFDerivAt rather than
fderiv=0 prevents nondifferentiable points entering via a totalization default. -/
def IsCritical (P : WeightedFamily K)
    (hp : BanachPerturbationExtensionGoal K n ell hn A k P)
    (hcs : ChernSimonsRealizationGoal K n ell hn A k) (pi : Perturbation)
    (a : BanachConfiguration K n ell hn A k) : Prop :=
  HasFDerivAt (perturbedFunctional K n ell hn A k P hp hcs pi)
    (0 : BanachConfiguration K n ell hn A k →L[ℝ] ℝ) a

abbrev CriticalConfiguration (P : WeightedFamily K)
    (hp : BanachPerturbationExtensionGoal K n ell hn A k P)
    (hcs : ChernSimonsRealizationGoal K n ell hn A k) (pi : Perturbation) :=
  {a : BanachConfiguration K n ell hn A k // IsCritical K n ell hn A k P hp hcs pi a}

/-- The necessary smoothness theorem is a supplier output on the same carrier. -/
def FunctionalSmoothnessGoal (P : WeightedFamily K)
    (hp : BanachPerturbationExtensionGoal K n ell hn A k P)
    (hcs : ChernSimonsRealizationGoal K n ell hn A k) : Prop :=
  ∀ pi : Perturbation, ContDiff ℝ ∞ (perturbedFunctional K n ell hn A k P hp hcs pi)



open FloerObjects
open KnotHolonomy.Handoff20261011 ActualTargetBirthInputs

/-- Only genuine geometric choices on the exact original rational target.
Analytic regularity, finite critical sets, and count existence are NOT inputs. -/
structure TargetSetup where
  x : TargetSpectralPoint
  degree : ℕ
  exponent : ℕ
  degree_pos : 0 < degree
  compatible : (degree : ℝ) * (x.omega : ℝ) = (exponent : ℝ)
  order : ℕ
  order_large : 3 ≤ order

def targetResidue (x : TargetSpectralPoint) : birthTargetResidueInterval x.m :=
  ⟨x.parameter, x.parameter.property⟩

def targetReference (x : TargetSpectralPoint) : SmoothConnection x.representative :=
  let A := HonestLift.retainedReference x.m x.hm (targetResidue x)
  ⟨A.form, A.mem_su2, A.smooth⟩

namespace TargetSetup

theorem degree_ne_zero (s : TargetSetup) : (s.degree : ℝ) ≠ 0 := by
  exact_mod_cast Nat.ne_of_gt s.degree_pos

abbrev BanachSpace (s : TargetSetup) :=
  BanachConfiguration s.x.representative s.degree s.exponent s.degree_ne_zero
    (targetReference s.x) s.order

abbrev OriginalSpace (s : TargetSetup) :=
  Configuration s.x.representative s.degree s.exponent s.degree_ne_zero
    (targetReference s.x) s.order

end TargetSetup

/-- Upstream 08.01/08.03 realization OUTPUT. Every property refers to the
already defined same native core, integral, completion, and norm. Existence of
this package is the explicit task below; it is never an original input. -/
structure BoundaryRealizationData where
  model_comparison : BanachModelComparisonGoal K n ell hn A k
  family : WeightedFamily K
  series_analytic : SeriesAnalyticGoal family
  cylinder_density : CylinderDensityGoal family
  perturbation_extension : BanachPerturbationExtensionGoal K n ell hn A k family
  chern_simons : ChernSimonsRealizationGoal K n ell hn A k
  smoothness : FunctionalSmoothnessGoal K n ell hn A k family perturbation_extension chern_simons

abbrev BoundaryRealizationOutput (s : TargetSetup) :=
  BoundaryRealizationData s.x.representative s.degree s.exponent
    s.degree_ne_zero (targetReference s.x) s.order
/-- Entire construction goal from geometry-only inputs. It does not demand
that every unperturbed moduli space be regular or finite. -/
def BoundaryRealizationConstructionGoal : Prop :=
  ∀ s : TargetSetup, Nonempty (BoundaryRealizationOutput s)

abbrev TargetCriticalConfiguration (s : TargetSetup) (R : BoundaryRealizationOutput s)
    (pi : Perturbation) :=
  CriticalConfiguration s.x.representative s.degree s.exponent s.degree_ne_zero
    (targetReference s.x) s.order R.family R.perturbation_extension R.chern_simons pi

end KnotHolonomy.FullContracts20261013.FloerGeometricContracts

