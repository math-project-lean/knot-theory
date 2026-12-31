import KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
import KnotHolonomy.Dots.Development.HolonomyPerturbation.SmoothVariation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Proposed actual finite cylinder generators on the original 3D complement

Finite geometric encoding; native verification is recorded separately.
Source: Imori, Definition 2.5 and the preceding geometric setup:
https://arxiv.org/html/2108.13998v3#S2.SS4

A cylinder generator integrates an invariant function of actual nonflat
holonomies of a shared-base family of immersed solid tori against a normalized
smooth disk density. It is not an arbitrary connection functional or gradient.

The global periodic lift and ambient matrix extension below are explicit
encoding choices. Their equivalence to all intrinsic cylinder data is a
remaining obligation. In particular this is not yet the complete Banach
perturbation space, its singular Sobolev realization, or a regular stage.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Unknotting.KnotType

namespace KnotHolonomy.FullContracts20261013.FloerPerturbations

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

abbrev SmoothConnection :=
  KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Connection
abbrev SmoothGauge :=
  KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge

/-- Genuine periodic lifts of immersed solid tori. The injectivity condition is
on the actual native derivative, not an arbitrary rank certificate. -/
structure SolidTorusSystem (K : Representative) (r : ℕ) where
  q : Fin r → ℝ × ℂ → Complement K
  smooth : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (q i)
  periodic : ∀ i t z, q i (t + 1, z) = q i (t, z)
  immersion : ∀ i t z, ‖z‖ ≤ 1 →
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (q i) (t, z))
  eta : ℝ
  eta_pos : 0 < eta
  common_base_arc : ∀ i j t z, |t| < eta → ‖z‖ ≤ 1 →
    q i (t, z) = q j (t, z)

namespace SolidTorusSystem

/-- The curve fed into the existing actual ODE holonomy. -/
def curve {K : Representative} {r : ℕ} (Q : SolidTorusSystem K r)
    (i : Fin r) (z : ℂ) : ℝ → Complement K := fun t => Q.q i (t, z)

theorem curve_smooth {K : Representative} {r : ℕ} (Q : SolidTorusSystem K r)
    (i : Fin r) (z : ℂ) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (Q.curve i z) := by
  have hin : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℂ) ∞
      (fun t : ℝ => (t, z)) := (contDiff_id.prodMk contDiff_const).contMDiff
  exact (Q.smooth i).comp hin

theorem curve_closed {K : Representative} {r : ℕ} (Q : SolidTorusSystem K r)
    (i : Fin r) (z : ℂ) : Q.curve i z 1 = Q.curve i z 0 := by
  simpa only [curve, zero_add] using Q.periodic i 0 z

theorem common_basepoint {K : Representative} {r : ℕ} (Q : SolidTorusSystem K r)
    (i j : Fin r) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    Q.curve i z 0 = Q.curve j z 0 := by
  exact Q.common_base_arc i j 0 z (by simpa using Q.eta_pos) hz

end SolidTorusSystem

/-- An explicit normalized smooth disk density, using the ordinary real
2-dimensional volume on ℂ. This records a fixed positive bump-form choice. -/
structure DiskDensity where
  density : ℂ → ℝ
  smooth : ContDiff ℝ ∞ density
  compact_support : HasCompactSupport density
  support_in_disk : tsupport density ⊆ Metric.ball (0 : ℂ) 1
  nonnegative : ∀ z, 0 ≤ density z
  normalized : (∫ z : ℂ, density z) = 1

/-- The ambient extension is geometric function data; invariance is required
only on the actual SU2 tuple. Its extension equivalence remains below. -/
structure AmbientClassFunction (r : ℕ) where
  scalar : (Fin r → Matrix2) → ℝ
  smooth : ContDiff ℝ ∞ scalar
  diagonal_invariant : ∀ (g : SU2) (U : Fin r → SU2),
    scalar (fun i => ((g * U i * g⁻¹ : SU2) : Matrix2)) =
      scalar (fun i => (U i : Matrix2))

/-- Concrete intrinsic smoothness criterion via all finite-dimensional smooth
plots of the embedded SU2 tuple. No supplied smoothness predicate is used.
The bridge to a chosen native Lie-manifold presentation is not asserted. -/
def PlotSmoothClassFunction (r : ℕ) (f : (Fin r → SU2) → ℝ) : Prop :=
  ∀ (n : ℕ) (p : (Fin n → ℝ) → (Fin r → SU2)),
    ContDiff ℝ ∞ (fun x => (fun i => (p x i : Matrix2))) →
      ContDiff ℝ ∞ (fun x => f (p x))

def IntrinsicDiagonalInvariant (r : ℕ) (f : (Fin r → SU2) → ℝ) : Prop :=
  ∀ (g : SU2) (U : Fin r → SU2), f (fun i => g * U i * g⁻¹) = f U

/-- Not assumed and not proved: every intrinsic invariant smooth function
must admit the encoded global ambient extension, and conversely.
This obligation prevents calling the chosen extension encoding the full class. -/
def AmbientClassFunctionEquivalenceGoal (r : ℕ) : Prop :=
  ∀ f : (Fin r → SU2) → ℝ,
    (PlotSmoothClassFunction r f ∧ IntrinsicDiagonalInvariant r f) ↔
      ∃ h : AmbientClassFunction r, ∀ U : Fin r → SU2,
        h.scalar (fun i => (U i : Matrix2)) = f U

/-- One finite cylinder generator. No derivative, gradient, regularity of
critical points, or admissibility conclusion is stored as a field. -/
structure Generator (K : Representative) where
  arity : ℕ
  arity_pos : 0 < arity
  tori : SolidTorusSystem K arity
  class_function : AmbientClassFunction arity
  disk_density : DiskDensity

/-- Tuple of actual nonflat ODE holonomies, on the unchanged connection
carrier. Common base arcs synchronize the gauge conjugation for |z|≤1. -/
def holonomyTuple {K : Representative} (P : Generator K) (A : SmoothConnection K)
    (z : ℂ) : Fin P.arity → SU2 := fun i =>
  curveHolonomy (𝓡 3) A.1 A.2.1 A.2.2
    (P.tori.curve i z) (P.tori.curve_smooth i z)

def integrand {K : Representative} (P : Generator K) (A : SmoothConnection K)
    (z : ℂ) : ℝ :=
  P.disk_density.density z *
    P.class_function.scalar (fun i => (holonomyTuple P A z i : Matrix2))

/-- Actual cylinder integral. The support lies in the unit disk. The Bochner
integral's totalization is not used as a substitute for IntegrabilityGoal. -/
def value {K : Representative} (P : Generator K) (A : SmoothConnection K) : ℝ :=
  ∫ z : ℂ, integrand P A z

def IntegrabilityGoal {K : Representative} (P : Generator K) : Prop :=
  ∀ A : SmoothConnection K, Integrable (integrand P A) volume

/-- A proof output, not a premise included in generator data. -/
def GaugeInvariantGoal {K : Representative} (P : Generator K) : Prop :=
  ∀ (g : SmoothGauge K) (A : SmoothConnection K),
    value P (KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g A) = value P A

/-- Finite affine variation uses the actual old matrix-form definition and
its already proved su2-range and smoothness theorems. -/
def affineConnection {K : Representative} {m : ℕ} (A : SmoothConnection K)
    (V : Fin m → SmoothConnection K) (c : Fin m → ℝ) : SmoothConnection K :=
  ⟨affineTangentForm (𝓡 3) A.1 (fun i => (V i).1) c,
    ⟨affineTangentForm_mem_su2 (𝓡 3) A.1 (fun i => (V i).1)
        A.2.1 (fun i => (V i).2.1) c,
      affineTangentForm_contMDiff (𝓡 3) A.1 (fun i => (V i).1)
        A.2.2 (fun i => (V i).2.2) c⟩⟩

/-- Smooth forms are used as actual tangent directions in this ambient affine
space; singular weighted tangent admissibility is a separate restriction. -/
def affineLine {K : Representative} (A B : SmoothConnection K) (t : ℝ) :
    SmoothConnection K :=
  affineConnection A (fun _ : Fin 1 => B) (fun _ => t)

/-- The true directional derivative of the actual cylinder integral. Because
`deriv` is total, the companion HasDerivAt goal is mandatory before use. -/
def firstVariation {K : Representative} (P : Generator K)
    (A B : SmoothConnection K) : ℝ :=
  deriv (fun t : ℝ => value P (affineLine A B t)) 0

def FirstVariationGoal {K : Representative} (P : Generator K) : Prop :=
  ∀ A B : SmoothConnection K,
    HasDerivAt (fun t : ℝ => value P (affineLine A B t)) (firstVariation P A B) 0

def FiniteAffineSmoothnessGoal {K : Representative} (P : Generator K) : Prop :=
  ∀ (m : ℕ) (A : SmoothConnection K) (V : Fin m → SmoothConnection K),
    ContDiff ℝ ∞ (fun c : Fin m → ℝ => value P (affineConnection A V c))

/-- Only this finite generator's basic obligations. This does not contain or
imply a Banach perturbation space, gradient bounds, or generic regularity. -/
def GeneratorBasicGoal {K : Representative} (P : Generator K) : Prop :=
  IntegrabilityGoal P ∧ GaugeInvariantGoal P ∧
    FirstVariationGoal P ∧ FiniteAffineSmoothnessGoal P





/-- Local smooth germ encoding of the intrinsic solid torus. Values outside the
closed disk carry no conditions and never enter the functional. Unlike
SolidTorusSystem, no globally smooth ambient extension is required. -/
structure IntrinsicTori (K : Representative) (r : ℕ) where
  q : Fin r → ℝ × ℂ → Complement K
  smooth_at : ∀ i t z, ‖z‖ ≤ 1 →
    ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (q i) (t, z)
  periodic : ∀ i t z, ‖z‖ ≤ 1 → q i (t + 1, z) = q i (t, z)
  immersion : ∀ i t z, ‖z‖ ≤ 1 →
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (q i) (t, z))
  eta : ℝ
  eta_pos : 0 < eta
  common_base_arc : ∀ i j t z, |t| < eta → ‖z‖ ≤ 1 → q i (t, z) = q j (t, z)

namespace IntrinsicTori

def curve {K : Representative} {r : ℕ} (Q : IntrinsicTori K r)
    (i : Fin r) (z : ℂ) : ℝ → Complement K := fun t => Q.q i (t, z)

theorem curve_smooth {K : Representative} {r : ℕ} (Q : IntrinsicTori K r)
    (i : Fin r) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (Q.curve i z) := by
  intro t
  have hin : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℂ) ∞ (fun t : ℝ => (t,z)) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  exact (Q.smooth_at i t z hz).comp t (hin t)

end IntrinsicTori

/-- Actual invariant function on the SU2 tuple itself. Smoothness is tested on
all finite-dimensional smooth matrix-valued plots, not on a chosen extension. -/
structure IntrinsicClassFunction (r : ℕ) where
  scalar : (Fin r → SU2) → ℝ
  smooth : PlotSmoothClassFunction r scalar
  invariant : IntrinsicDiagonalInvariant r scalar

/-- Original normalized smooth 2-form density on the closed disk. Signed
values and nonzero boundary values are allowed; no positivity/support
restriction from the computational bump encoding is imposed. -/
structure IntrinsicDiskForm where
  density : ℂ → ℝ
  smooth_at : ∀ z, ‖z‖ ≤ 1 → ContDiffAt ℝ ∞ density z
  normalized : (∫ z in Metric.closedBall (0 : ℂ) 1, density z) = 1

/-- The full locally smooth solid-torus and invariant-function encoding. -/
structure IntrinsicGenerator (K : Representative) where
  arity : ℕ
  arity_pos : 0 < arity
  tori : IntrinsicTori K arity
  class_function : IntrinsicClassFunction arity
  disk_density : IntrinsicDiskForm

def intrinsicHolonomyTuple {K : Representative} (P : IntrinsicGenerator K)
    (A : SmoothConnection K) (z : ℂ) (hz : ‖z‖ ≤ 1) : Fin P.arity → SU2 := fun i =>
  curveHolonomy (𝓡 3) A.1 A.2.1 A.2.2 (P.tori.curve i z)
    (P.tori.curve_smooth i z hz)

/-- The outside-disk branch contributes exactly zero to the integral. -/
def intrinsicIntegrand {K : Representative} (P : IntrinsicGenerator K)
    (A : SmoothConnection K) (z : ℂ) : ℝ :=
  if hz : ‖z‖ ≤ 1 then P.disk_density.density z *
    P.class_function.scalar (intrinsicHolonomyTuple P A z hz) else 0

def intrinsicValue {K : Representative} (P : IntrinsicGenerator K)
    (A : SmoothConnection K) : ℝ := ∫ z : ℂ, intrinsicIntegrand P A z

def IntrinsicGeneratorBasicGoal {K : Representative} (P : IntrinsicGenerator K) : Prop :=
  (∀ A : SmoothConnection K, Integrable (intrinsicIntegrand P A) volume) ∧
  (∀ (g : SmoothGauge K) (A : SmoothConnection K),
    intrinsicValue P (KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g A) =
      intrinsicValue P A) ∧
  (∀ (m : ℕ) (A : SmoothConnection K) (V : Fin m → SmoothConnection K),
    ContDiff ℝ ∞ (fun c : Fin m → ℝ => intrinsicValue P (affineConnection A V c)))

/-- A countable geometric perturbation family and positive weights. Their
sufficiency, separability, and bounds are outputs below, not assumed fields. -/
structure WeightedFamily (K : Representative) where
  generator : ℕ → IntrinsicGenerator K
  weight : ℕ → ℝ
  weight_pos : ∀ i, 0 < weight i

/-- The complete l1 Banach carrier uses rescaled coordinates b_i=C_i a_i.
Thus the norm is exactly sum |a_i| C_i once the norm identity is proved. -/
abbrev Perturbation := lp (fun _ : ℕ => ℝ) 1

def coefficient {K : Representative} (P : WeightedFamily K) (pi : Perturbation)
    (i : ℕ) : ℝ := pi i / P.weight i

def seriesTerm {K : Representative} (P : WeightedFamily K) (pi : Perturbation)
    (A : SmoothConnection K) (i : ℕ) : ℝ :=
  coefficient P pi i * intrinsicValue (P.generator i) A

/-- Concrete series of geometric holonomy integrals. The mandatory summability
output below prevents treating a divergent tsum's default as a perturbation. -/
def seriesValue {K : Representative} (P : WeightedFamily K) (pi : Perturbation)
    (A : SmoothConnection K) : ℝ := ∑' i, seriesTerm P pi A i

def WeightedNormIdentityGoal {K : Representative} (P : WeightedFamily K) : Prop :=
  ∀ pi : Perturbation, ‖pi‖ = ∑' i, |coefficient P pi i| * P.weight i

def SeriesAnalyticGoal {K : Representative} (P : WeightedFamily K) : Prop :=
  (∀ i, IntrinsicGeneratorBasicGoal (P.generator i)) ∧
  WeightedNormIdentityGoal P ∧
  (∀ (pi : Perturbation) (A : SmoothConnection K), Summable (seriesTerm P pi A)) ∧
  (∀ (pi : Perturbation) (g : SmoothGauge K) (A : SmoothConnection K),
    seriesValue P pi (KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g A) =
      seriesValue P pi A) ∧
  (∀ (pi : Perturbation) (m : ℕ) (A : SmoothConnection K)
    (V : Fin m → SmoothConnection K),
    ContDiff ℝ ∞ (fun c : Fin m → ℝ => seriesValue P pi (affineConnection A V c)))

/-- The basic analytic family is itself an output. It is not a regularity
certificate for all unperturbed moduli and is not supplied by a caller. -/
def WeightedFamilyExistenceGoal (K : Representative) : Prop :=
  ∃ P : WeightedFamily K, SeriesAnalyticGoal P

/-- Smallness is measured in the actual l1 Banach norm. The regular/coherent
conditions and convergence rate needed by actual stages are additional outputs. -/
def SmallSequenceGoal (pi : ℕ → Perturbation) : Prop :=
  Filter.Tendsto (fun n => ‖pi n‖) Filter.atTop (nhds 0)



/-- A concrete density output in every finite smooth affine chart, with every
finite derivative order on every compact parameter set. The family cannot
satisfy this by declaring all cylinder functions zero. Gauge-theoretic
transversality still needs the actual irreducible quotient realization. -/
def CylinderDensityGoal {K : Representative} (P : WeightedFamily K) : Prop :=
  ∀ (Q : IntrinsicGenerator K) (m : ℕ) (A : SmoothConnection K)
    (V : Fin m → SmoothConnection K) (S : Set (Fin m → ℝ)), IsCompact S →
    ∀ (k : ℕ) (epsilon : ℝ), 0 < epsilon → ∃ pi : Perturbation,
      ∀ c ∈ S, ∀ j : ℕ, j ≤ k →
        ‖iteratedFDeriv ℝ j (fun y : Fin m → ℝ =>
          seriesValue P pi (affineConnection A V y) -
            intrinsicValue Q (affineConnection A V y)) c‖ < epsilon

/-- Actual construction output of the geometric family and its analytic
bounds/density. This declaration is a goal, not an existence theorem. -/
def AdmissibleFamilyConstructionGoal (K : Representative) : Prop :=
  ∃ P : WeightedFamily K, SeriesAnalyticGoal P ∧ CylinderDensityGoal P

/-- The earlier computational global encoding must realize a member of the
intrinsic class with the same value on every actual smooth connection. -/
def FiniteEncodingRealizationGoal (K : Representative) : Prop :=
  ∀ P : Generator K, ∃ Q : IntrinsicGenerator K,
    ∀ A : SmoothConnection K, value P A = intrinsicValue Q A

end KnotHolonomy.FullContracts20261013.FloerPerturbations
