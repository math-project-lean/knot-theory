import KnotHolonomy.FullContracts20261013.FloerObjects
import KnotHolonomy.FullContracts20261013.FloerCriticalContracts
import KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
import KnotHolonomy.Family.KnotComplement
import KnotHolonomy.Family.KnotTubularNeighborhood

/-!
Literal ambient representative transport for the ORIGINAL unoriented knot
quotient. Ambient motion begins at the identity, while the source-circle
reparametrization may have either orientation. No orientation-preserving source
reparametrization is inferred from equality in KnotType.Knot.

This fixes the actual pullback on smooth forms/gauges. The original singular
Sobolev, normal/eigenline/monopole, honest-lift and oriented-count comparisons
remain explicit downstream construction obligations; smooth image equivalence
alone is not asserted to supply a Floer equivalence or Gamma invariance.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.FullContracts20261013.FloerRepresentativeTransport
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

/-- Geometric ambient motion and its actual image equation. This is neither an
arbitrary complement map nor a claimed equality of oriented parametrizations. -/
structure AmbientData (K L : Representative) where
  motion : TauCeti.Diffeotopy (𝓡 3) ∞ S3
  image_eq : motion.final '' range K = range L

/-- Existing quotient equality supplies exactly the existing ambient witness. -/
def ambientOfKnotEquality {K L : Representative} (h : mk K = mk L) : AmbientData K L :=
  ⟨Classical.choose ((mk_eq_mk_iff K L).mp h),
    Classical.choose_spec ((mk_eq_mk_iff K L).mp h)⟩

namespace AmbientData
variable {K L : Representative} (A : AmbientData K L)

/-- The existing proved smooth restriction of THIS ambient motion. -/
def complement : Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement L :=
  complementDiffeomorph A.motion.final A.image_eq

@[simp] theorem complement_coe (p : Complement K) :
    (A.complement p : S3) = A.motion.final (p : S3) := rfl

/-- The actual source-circle reparametrization must be constructed; either
orientation is allowed. Its equality fixes all subsequent peripheral transport. -/
structure CircleReparametrizationOutput where
  map : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle
  parametrization : ∀ t, A.motion.final (K t) = L (map t)

def CircleReparametrizationGoal : Prop := Nonempty A.CircleReparametrizationOutput

/-- An adapted ambient motion must use the ORIGINAL tubular maps and preserve
normal radius by an actual fiber isometry. An arbitrary image diffeomorphism
need not have this form and is not asserted to preserve the orbifold core.
The normal isometry may reverse orientation, matching source reversal. -/
structure TubularAdaptationOutput where
  circle : A.CircleReparametrizationOutput
  normal : Circle →
    KnotHolonomy.Family.KnotNormalTwoFrame.E2 ≃ₗᵢ[ℝ] KnotHolonomy.Family.KnotNormalTwoFrame.E2
  radius : ℝ
  radius_pos : 0 < radius
  source_radius : radius ≤ KnotHolonomy.Family.KnotTubularNeighborhood.tubeRadius K
  target_radius : radius ≤ KnotHolonomy.Family.KnotTubularNeighborhood.tubeRadius L
  normal_smooth : ContMDiff ((𝓡 1).prod 𝓘(ℝ,KnotHolonomy.Family.KnotNormalTwoFrame.E2))
    𝓘(ℝ,KnotHolonomy.Family.KnotNormalTwoFrame.E2) ∞
    (fun p : Circle × KnotHolonomy.Family.KnotNormalTwoFrame.E2 => normal p.1 p.2)
  tube_equation : ∀ t v, ‖v‖ < radius →
    A.motion.final (KnotHolonomy.Family.KnotTubeMap.tubeMap K (t,v)) =
      KnotHolonomy.Family.KnotTubeMap.tubeMap L (circle.map t,normal t v)

/-- Literal pullback by the native tangent derivative of the actual complement
diffeomorphism. A later smoothness output packages precisely this form. -/
def pullbackForm (B : Connection L) : TangentMatrixForm (𝓡 3) (M := Complement K) :=
  fun p => (B.val (A.complement p)).comp (mfderiv (𝓡 3) (𝓡 3) A.complement p)

@[simp] theorem pullbackForm_apply (B : Connection L) (p : Complement K)
    (v : TangentSpace (𝓡 3) p) :
    A.pullbackForm B p v = B.val (A.complement p) (mfderiv (𝓡 3) (𝓡 3) A.complement p v) := rfl

/-- Smoothness of the actual pullback, rather than an arbitrary connection
operator chosen to manufacture an isomorphism of critical classes. -/
def PullbackSmoothnessGoal : Prop :=
  ∀ B : Connection L, ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A.pullbackForm B z.proj z.2)

def pullbackConnection (h : A.PullbackSmoothnessGoal) (B : Connection L) : Connection K :=
  ⟨A.pullbackForm B, fun p v => B.property.1 (A.complement p)
    (mfderiv (𝓡 3) (𝓡 3) A.complement p v), h B⟩

/-- Literal composition of the actual native gauge with the same diffeomorphism. -/
def pullbackGauge (g : Gauge L) : Gauge K :=
  ⟨fun p => g.val (A.complement p), g.property.comp A.complement.contMDiff⟩

/-- A separate naturality theorem target about the two displayed literal maps.
The original completed gauge-domain transport is not asserted by this goal. -/
def SmoothGaugeNaturalityGoal (h : A.PullbackSmoothnessGoal) : Prop :=
  ∀ (g : Gauge L) (B : Connection L),
    A.pullbackConnection h (act g B) = act (A.pullbackGauge g) (A.pullbackConnection h B)

/-- The inverse comparison must use the inverse of the SAME ambient motion. -/
def inverse : AmbientData L K :=
  ⟨A.motion.symm, by
    rw [TauCeti.Diffeotopy.final_symm, ← A.image_eq]
    ext x
    constructor
    · rintro ⟨y, ⟨z,hz,rfl⟩,hyx⟩
      have hzx : z = x := (A.motion.final.symm_apply_apply z).symm.trans hyx
      exact hzx ▸ hz
    · intro hx
      exact ⟨A.motion.final x,⟨x,hx,rfl⟩,A.motion.final.symm_apply_apply x⟩⟩

/-- Round-trip and gauge compatibility are required for the same actual
pullback, prior to any singular completion or Floer-level invariance claim. -/
structure SmoothTransportOutput where
  forward_smooth : A.PullbackSmoothnessGoal
  inverse_smooth : A.inverse.PullbackSmoothnessGoal
  forward_gauge : A.SmoothGaugeNaturalityGoal forward_smooth
  inverse_gauge : A.inverse.SmoothGaugeNaturalityGoal inverse_smooth
  left_inverse : ∀ B : Connection L,
    A.inverse.pullbackConnection inverse_smooth (A.pullbackConnection forward_smooth B) = B
  right_inverse : ∀ B : Connection K,
    A.pullbackConnection forward_smooth (A.inverse.pullbackConnection inverse_smooth B) = B

section Completion
variable (n ell : ℕ) (hn : (n : ℝ) ≠ 0) (reference : Connection L) (order : ℕ)
  (smooth : A.PullbackSmoothnessGoal) (g : Gauge K)

/-- Source reference is the actual native pulled-back reference followed by
one specified actual smooth gauge (which can include the Weyl correction for
source orientation reversal). It is not a newly chosen arbitrary connection. -/
def sourceReference : Connection K := act g (A.pullbackConnection smooth reference)

/-- Equality of full native smooth connections pins the core transformation.
Both cores are the ORIGINAL regular-cover cores at the same cover and order.
Existence and preservation of those singular domains are not inferred merely
from the smooth ambient diffeomorphism. -/
def CorePullbackRelation
    (a : FloerGeometricContracts.Core L n ell hn reference order)
    (b : FloerGeometricContracts.Core K n ell hn (A.sourceReference reference smooth g) order) : Prop :=
  FloerGeometricContracts.coreConnection (A.sourceReference reference smooth g) b.val =
    act g (A.pullbackConnection smooth (FloerGeometricContracts.coreConnection reference a.val))

/-- Closure of precisely the actual smooth pullback graph, in the two original
separated Sobolev completions. No unrelated operator or class bijection is used. -/
def CompletedPullbackGraph : Set
    (FloerGeometricContracts.Configuration L n ell hn reference order ×
     FloerGeometricContracts.Configuration K n ell hn (A.sourceReference reference smooth g) order) :=
  closure {ab | ∃ (a : FloerGeometricContracts.Core L n ell hn reference order)
      (b : FloerGeometricContracts.Core K n ell hn (A.sourceReference reference smooth g) order),
    ab.1 = (a : FloerGeometricContracts.Configuration L n ell hn reference order) ∧
    ab.2 = (b : FloerGeometricContracts.Configuration K n ell hn
      (A.sourceReference reference smooth g) order) ∧
    A.CorePullbackRelation n ell hn reference order smooth g a b}

/-- Exact singular completion comparison OUTPUT at the same adapted motion.
The homeomorphism is uniquely fixed by the displayed full graph relation.
Additional peripheral/eigenline, honest-lift and determinant-count transport
must use this same map; this output alone is not Floer invariance. -/
structure CompletedPullbackOutput where
  adapted : A.TubularAdaptationOutput
  map : FloerGeometricContracts.Configuration L n ell hn reference order ≃ₜ
    FloerGeometricContracts.Configuration K n ell hn (A.sourceReference reference smooth g) order
  graph : ∀ a b, (a,b) ∈ A.CompletedPullbackGraph n ell hn reference order smooth g ↔ map a = b

/-- Actual original weak-gauge relation preservation in BOTH directions.
This is an output about the graph-pinned completion map, not a free relation
on critical labels. Its proof must establish the actual gauge admission. -/
def OriginalGaugeNaturalityGoal
    (E : A.CompletedPullbackOutput n ell hn reference order smooth g) : Prop :=
  ∀ a b : FloerGeometricContracts.Configuration L n ell hn reference order,
    BoundaryFloerGauge.OriginalGaugeRelation L n ell hn reference order a b ↔
      BoundaryFloerGauge.OriginalGaugeRelation K n ell hn
        (A.sourceReference reference smooth g) order (E.map a) (E.map b)

/-- The quotient map is canonically descended from the very same physical
completion pullback. It is not a separately supplied equivalence of bases. -/
def quotientPullback
    (E : A.CompletedPullbackOutput n ell hn reference order smooth g)
    (h : A.OriginalGaugeNaturalityGoal n ell hn reference order smooth g E) :
    BoundaryFloerGauge.OriginalGaugeQuotient L n ell hn reference order →
    BoundaryFloerGauge.OriginalGaugeQuotient K n ell hn
      (A.sourceReference reference smooth g) order :=
  Quot.map E.map (fun a b hab => (h a b).mp hab)

@[simp] theorem quotientPullback_class
    (E : A.CompletedPullbackOutput n ell hn reference order smooth g)
    (h : A.OriginalGaugeNaturalityGoal n ell hn reference order smooth g E)
    (a : FloerGeometricContracts.Configuration L n ell hn reference order) :
    A.quotientPullback n ell hn reference order smooth g E h
      (BoundaryFloerGauge.originalGaugeClass L n ell hn reference order a) =
    BoundaryFloerGauge.originalGaugeClass K n ell hn
      (A.sourceReference reference smooth g) order (E.map a) := rfl

/-- A displayed native model end connection represents precisely the pulled
back ORIGINAL gauge class. The witness is an actual regular-cover core element;
no arbitrary critical-label correspondence can satisfy this definition. -/
def RepresentsPulledBackClass
    (E : A.CompletedPullbackOutput n ell hn reference order smooth g)
    (h : A.OriginalGaugeNaturalityGoal n ell hn reference order smooth g E)
    (q : BoundaryFloerGauge.OriginalGaugeQuotient L n ell hn reference order)
    (model : Connection K) : Prop :=
  ∃ b : FloerGeometricContracts.Core K n ell hn (A.sourceReference reference smooth g) order,
    FloerGeometricContracts.coreConnection (A.sourceReference reference smooth g) b.val = model ∧
    BoundaryFloerGauge.originalGaugeClass K n ell hn
      (A.sourceReference reference smooth g) order
      (b : FloerGeometricContracts.Configuration K n ell hn
        (A.sourceReference reference smooth g) order) =
      A.quotientPullback n ell hn reference order smooth g E h q

/-- Same actual native holonomy family and relative Chern-Simons normalization
on the graph-pinned completion pullback. The source family remains geometric
WeightedFamily data, and every equation compares its literal realized value.
No numerical action or free perturbation functional is supplied. -/
structure BoundaryFunctionalTransportOutput
    (E : A.CompletedPullbackOutput n ell hn reference order smooth g)
    (source : FloerGeometricContracts.BoundaryRealizationData K n ell hn
      (A.sourceReference reference smooth g) order)
    (target : FloerGeometricContracts.BoundaryRealizationData L n ell hn reference order) : Prop where
  smooth_family : ∀ (pi : FloerPerturbations.Perturbation) (B : Connection L),
    FloerPerturbations.seriesValue source.family pi (act g (A.pullbackConnection smooth B)) =
      FloerPerturbations.seriesValue target.family pi B
  chern_simons : ∀ a : FloerGeometricContracts.Configuration L n ell hn reference order,
    FloerGeometricContracts.chernSimonsValue K n ell hn
      (A.sourceReference reference smooth g) order source.chern_simons
      (FloerGeometricContracts.completionToBanach K n ell hn
        (A.sourceReference reference smooth g) order (E.map a)) =
    FloerGeometricContracts.chernSimonsValue L n ell hn reference order target.chern_simons
      (FloerGeometricContracts.completionToBanach L n ell hn reference order a)
  perturbation : ∀ (pi : FloerPerturbations.Perturbation)
    (a : FloerGeometricContracts.Configuration L n ell hn reference order),
    FloerGeometricContracts.banachPerturbationValue K n ell hn
      (A.sourceReference reference smooth g) order source.family source.perturbation_extension pi
      (FloerGeometricContracts.completionToBanach K n ell hn
        (A.sourceReference reference smooth g) order (E.map a)) =
    FloerGeometricContracts.banachPerturbationValue L n ell hn reference order
      target.family target.perturbation_extension pi
      (FloerGeometricContracts.completionToBanach L n ell hn reference order a)
  criticality : ∀ (pi : FloerPerturbations.Perturbation)
    (a : FloerGeometricContracts.Configuration L n ell hn reference order),
    FloerGeometricContracts.IsCritical K n ell hn
      (A.sourceReference reference smooth g) order source.family source.perturbation_extension
      source.chern_simons pi (FloerGeometricContracts.completionToBanach K n ell hn
        (A.sourceReference reference smooth g) order (E.map a)) ↔
    FloerGeometricContracts.IsCritical L n ell hn reference order target.family
      target.perturbation_extension target.chern_simons pi
      (FloerGeometricContracts.completionToBanach L n ell hn reference order a)

end Completion

end AmbientData

/-- Existence asks for a compatible ambient motion jointly; it does not claim
that every ambient witness of unoriented image equality is tube-adapted. -/
def AdaptedTransportConstructionGoal (K L : Representative) : Prop :=
  mk K = mk L → ∃ A : AmbientData K L,
    Nonempty A.TubularAdaptationOutput ∧ Nonempty A.SmoothTransportOutput

end KnotHolonomy.FullContracts20261013.FloerRepresentativeTransport

