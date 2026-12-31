import KnotHolonomy.FullContracts20261013.FloerGeometricContracts
import KnotHolonomy.Dots.Development.RepresentationDeformation.MeridianConstraint
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Group.Quotient

/-!
Actual three-dimensional regular-cover gauges and their W^(k+1,2) completion.
The norm uses the full native reference A, the original patched cone metric,
and global cone volume, including zero-order L2 on the compact boundary.
The action extension and Sobolev embedding are explicit analytic OUTPUTS.
No arbitrary gauge group, orbit closure, or identity action is substituted.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections SingularAnalysis BoundaryTransport ReferenceConnection
open SingularAnalysis.FixedCone SingularAnalysis.CompatibleCover
open FloerPerturbations FloerGeometricContracts
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

/-- The original bundle automorphism, pulled back and expressed in the actual
integer killing frame. This is conjugation, as required for an automorphism. -/
def regularizedGauge (K : Representative) (n ell : ℕ) (g : SmoothGauge K)
    (x : nativeTubeSourceOpen K) : SU2 :=
  nativeRegularGauge K ell x * g.val (nativeTubeCoveredParam K n x) *
    (nativeRegularGauge K ell x)⁻¹

/-- Smooth extension over the actual circle times normal disk, retaining
unitarity pointwise; the unregularized gauge need only be punctured-smooth. -/
def RegularCoverGauge (K : Representative) (n ell : ℕ) (g : SmoothGauge K) : Prop :=
  ∃ R : ℝ, 0 < R ∧ R ≤ innerRadius K ∧ ∃ F : Source → SU2,
    ContMDiffOn sourceModel 𝓘(ℝ, Matrix2) ∞ (fun x => (F x : Matrix2))
      {x : Source | ‖x.2‖ < R} ∧
    ∀ x : nativeTubeSourceOpen K, ‖x.val.2‖ < R →
      F (x : Source) = regularizedGauge K n ell g x

/-- The genuine commutator endomorphism on the original matrix bundle. -/
def matrixRightBracket (X : Matrix2) : Matrix2 →L[ℝ] Matrix2 :=
  -(LinearMap.toContinuousLinearMap (LieAlgebra.ad ℝ Matrix2 X))

theorem matrixRightBracket_apply (X Y : Matrix2) : matrixRightBracket X Y = ⁅Y, X⁆ := by
  change -⁅X, Y⁆ = ⁅Y, X⁆
  exact lie_skew Y X

/-- Endomorphism-bundle connection one-form from the SAME full native A. -/
def matrixAdjointOneForm {K : Representative}
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (p : Complement K) :
    Matrix2 →L[ℝ] (TangentSpace (𝓡 3) p →L[ℝ] Matrix2) :=
  LinearMap.toContinuousLinearMap {
    toFun X := (matrixRightBracket X).comp (A p)
    map_add' := by
      intro X Y
      ext v
      simp only [ContinuousLinearMap.comp_apply, matrixRightBracket_apply,
        add_apply, lie_add]
    map_smul' := by
      intro r X
      ext v
      simp only [ContinuousLinearMap.comp_apply, matrixRightBracket_apply,
        smul_apply, lie_smul, RingHom.id_apply] }

/-- Native CovariantDerivative, with additivity and Leibniz inherited from the
proved native trivial derivative and its actual commutator one-form. -/
def matrixNativeConnection {K : Representative}
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) :
    CovariantDerivative (𝓡 3) Matrix2 (Bundle.Trivial (Complement K) Matrix2) :=
  (trivialNativeCovariantDerivative (𝓡 3) Matrix2).addOneForm (matrixAdjointOneForm A)

theorem matrixNativeConnection_apply {K : Representative}
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (f : Complement K → Matrix2) (p : Complement K) (v : TangentSpace (𝓡 3) p) :
    matrixNativeConnection A f p v =
      mvfderiv (𝓡 3) f p v + (A p v * f p - f p * A p v) := by
  simp only [matrixNativeConnection, CovariantDerivative.addOneForm,
    add_apply, trivialNativeCovariantDerivative_apply,
    matrixAdjointOneForm, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, ContinuousLinearMap.comp_apply, matrixRightBracket_apply]
  rfl

abbrev MatrixTensorOnFields (K : Representative) (r : ℕ) :=
  (Fin r → CovariantSobolev.VectorField (n := 3) (M := Complement K)) →
    Complement K → Matrix2

variable (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
    (A : SmoothConnection K) (k : ℕ)

/-- Higher tensor derivatives use the native matrix connection and the actual
Levi-Civita formula of patchedConeInner; derivative families are not input. -/
def matrixCovariantStep (r : ℕ) (T : MatrixTensorOnFields K r) :
    MatrixTensorOnFields K (r + 1) := fun X p =>
  let tail := fun i : Fin r => X i.succ
  matrixNativeConnection A.val (T tail) p (X 0 p) -
    ∑ i : Fin r, T (Function.update tail i
      (CovariantSobolev.leviCivitaFormula (BoundaryConeMetric.metric K (n : ℝ) hn)
        (tail i) (X 0))) p

def iteratedGaugeJet (g : SmoothGauge K) :
    (j : ℕ) → MatrixTensorOnFields K (CovariantSobolev.tensorRank 0 j)
  | 0 => fun _ p => (g.val p : Matrix2)
  | j + 1 => matrixCovariantStep K n hn A (CovariantSobolev.tensorRank 0 j)
      (iteratedGaugeJet g j)

/-- All real and imaginary matrix entries, in the actual orthonormalized
metric frame. The factor sqrt(1/2) is the normalized real trace norm. -/
abbrev GaugeJetValue (j : ℕ) := EuclideanSpace ℝ
  ((Fin (CovariantSobolev.tensorRank 0 j) → Fin 3) × Fin 2 × Fin 2 × Fin 2)

def gaugeJet (g : SmoothGauge K) (j : ℕ) : Complement K → GaugeJetValue j := fun p =>
  WithLp.toLp 2 fun index =>
    let v := fun i => CovariantSobolev.metricFrame
      (BoundaryConeMetric.metric K (n : ℝ) hn) p (index.1 i)
    let T := iteratedGaugeJet K n hn A g j
      (fun i => FiberBundle.extend (EuclideanSpace ℝ (Fin 3)) (v i)) p
    Real.sqrt (1 / 2) *
      (if index.2.2.2 = 0 then (T index.2.1 index.2.2.1).re
        else (T index.2.1 index.2.2.1).im)

/-- Actual regular-cover smooth unitary bundle gauges of order k+1. j=0 is
included: compact-boundary L2 regularity is not replaced by a decay condition. -/
def GaugeCore := {g : SmoothGauge K // RegularCoverGauge K n ell g ∧
  ∀ j : Fin (k + 2), MemLp (gaugeJet K n hn A g j.val) 2
    (patchedConeMeasure K (n : ℝ))}

abbrev GaugeJetL2 := PiLp 2 (fun j : Fin (k + 2) =>
  Lp (GaugeJetValue j.val) 2 (patchedConeMeasure K (n : ℝ)))

def gaugeJetLpMap (g : GaugeCore K n ell hn A k) : GaugeJetL2 K n k :=
  WithLp.toLp 2 fun j => (g.property.2 j).toLp (gaugeJet K n hn A g.val j.val)

instance gaugeCorePseudoMetric : PseudoMetricSpace (GaugeCore K n ell hn A k) :=
  PseudoMetricSpace.induced (gaugeJetLpMap K n ell hn A k) inferInstance

/-- Actual separated Cauchy completion, before proving it is a topological group. -/
abbrev GaugeCompletion := UniformSpace.Completion (GaugeCore K n ell hn A k)

/-- The exact smooth affine action formula on A+a, before analytic admission. -/
def coreActionFormula (g : SmoothGauge K) (a : ConeSmoothOneForm K SU2HilbertTrace.HilbertSU2) :
    TangentMatrixForm (𝓡 3) (M := Complement K) :=
  (KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g (coreConnection A a)).val - A.val

theorem coreActionFormula_apply (g : SmoothGauge K)
    (a : ConeSmoothOneForm K SU2HilbertTrace.HilbertSU2)
    (p : Complement K) (v : TangentSpace (𝓡 3) p) :
    coreActionFormula K A g a p v =
      (g.val p : Matrix2) * (A.val p v + matrixOneForm a p v) *
        ((g.val p)⁻¹ : SU2) -
      mvfderiv (𝓡 3) (fun q => (g.val q : Matrix2)) p v * ((g.val p)⁻¹ : SU2) -
        A.val p v := rfl




/-- Required completion-group and Sobolev embedding OUTPUT on the already fixed
W^(k+1,2) carrier. Every operation is pinned to actual pointwise SU2 operations,
and faithfulness excludes ghost derivative classes. No group is supplied as
an unrelated input. Nonlinear operations require continuity, not a false
assertion of global uniform continuity. -/
structure GaugeAnalyticOutput where
  representative : GaugeCompletion K n ell hn A k → Complement K → SU2
  representative_continuous : ∀ g,
    Continuous (fun p => (representative g p : Matrix2))
  evaluation_continuous : ∀ p,
    Continuous (fun g => (representative g p : Matrix2))
  representative_core : ∀ (g : GaugeCore K n ell hn A k) p,
    representative (g : GaugeCompletion K n ell hn A k) p = g.val.val p
  representative_faithful : Function.Injective representative
  one : GaugeCompletion K n ell hn A k
  mul : GaugeCompletion K n ell hn A k → GaugeCompletion K n ell hn A k →
    GaugeCompletion K n ell hn A k
  inv : GaugeCompletion K n ell hn A k → GaugeCompletion K n ell hn A k
  one_value : ∀ p, representative one p = 1
  mul_value : ∀ g h p, representative (mul g h) p =
    representative g p * representative h p
  inv_value : ∀ g p, representative (inv g) p = (representative g p)⁻¹
  mul_continuous : Continuous (fun gh : GaugeCompletion K n ell hn A k ×
    GaugeCompletion K n ell hn A k => mul gh.1 gh.2)
  inv_continuous : Continuous inv
  one_core : ∃ g : GaugeCore K n ell hn A k,
    g.val = KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge.one K
  negative_one_core : ∃ g : GaugeCore K n ell hn A k, ∀ p, (g.val.val p : Matrix2) = -1
  mul_core : ∀ g h : GaugeCore K n ell hn A k,
    ∃ gh : GaugeCore K n ell hn A k,
      gh.val = KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge.mul g.val h.val
  inv_core : ∀ g : GaugeCore K n ell hn A k,
    ∃ gi : GaugeCore K n ell hn A k,
      gi.val = KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge.inv g.val

namespace GaugeAnalyticOutput
variable {K n ell hn A k} (R : GaugeAnalyticOutput K n ell hn A k)

theorem mul_assoc (g h f : GaugeCompletion K n ell hn A k) :
    R.mul (R.mul g h) f = R.mul g (R.mul h f) := by
  apply R.representative_faithful
  funext p
  simp only [R.mul_value, _root_.mul_assoc]

theorem one_mul (g : GaugeCompletion K n ell hn A k) : R.mul R.one g = g := by
  apply R.representative_faithful
  funext p
  rw [R.mul_value, R.one_value, _root_.one_mul]

theorem mul_one (g : GaugeCompletion K n ell hn A k) : R.mul g R.one = g := by
  apply R.representative_faithful
  funext p
  rw [R.mul_value, R.one_value, _root_.mul_one]

theorem inv_mul (g : GaugeCompletion K n ell hn A k) : R.mul (R.inv g) g = R.one := by
  apply R.representative_faithful
  funext p
  rw [R.mul_value, R.inv_value, R.one_value, inv_mul_cancel]

/-- Based gauges are defined using the actual continuous representative, whose
existence and agreement with smooth gauges are explicit embedding obligations. -/
def Based (b : Complement K) (g : GaugeCompletion K n ell hn A k) : Prop :=
  R.representative g b = 1

end GaugeAnalyticOutput

/-- Extension of the literal original affine action to the fixed Banach model.
Core agreement includes actual admission of the transformed field in the SAME
regular-cover core. The model comparison is mandatory, so closed span cannot
silently enlarge the original configuration completion. -/
structure GaugeActionOutput where
  model_comparison : BanachModelComparisonGoal K n ell hn A k
  gauge : GaugeAnalyticOutput K n ell hn A k
  act : GaugeCompletion K n ell hn A k → BanachConfiguration K n ell hn A k →
    BanachConfiguration K n ell hn A k
  continuous_act : Continuous (fun ga : GaugeCompletion K n ell hn A k ×
    BanachConfiguration K n ell hn A k => act ga.1 ga.2)
  core_action : ∀ (g : GaugeCore K n ell hn A k) (a : Core K n ell hn A k),
    ∃ b : Core K n ell hn A k,
      matrixOneForm b.val = coreActionFormula K A g.val a.val ∧
      act (g : GaugeCompletion K n ell hn A k) (coreToBanach K n ell hn A k a) =
        coreToBanach K n ell hn A k b
  one_act : ∀ a, act gauge.one a = a
  mul_act : ∀ g h a, act (gauge.mul g h) a = act g (act h a)
  central_act : ∀ g a, ((∀ p, gauge.representative g p = 1) ∨
    (∀ p, (gauge.representative g p : Matrix2) = -1)) → act g a = a

/-- The analytic supplier must construct the pinned action and continuous
representatives for the original required Sobolev range k>=3. -/
def GaugeConstructionGoal : Prop :=
  3 ≤ k → Nonempty (GaugeActionOutput K n ell hn A k)

namespace GaugeActionOutput
variable {K n ell hn A k} (R : GaugeActionOutput K n ell hn A k)

theorem inv_act (g : GaugeCompletion K n ell hn A k)
    (a : BanachConfiguration K n ell hn A k) : R.act (R.gauge.inv g) (R.act g a) = a := by
  rw [← R.mul_act, R.gauge.inv_mul, R.one_act]

/-- Genuine actual orbit equality. In particular no orbit closure is used. -/
def OrbitEquivalent (a b : BanachConfiguration K n ell hn A k) : Prop :=
  ∃ g : GaugeCompletion K n ell hn A k, R.act g a = b

def orbitSetoid : Setoid (BanachConfiguration K n ell hn A k) where
  r := R.OrbitEquivalent
  iseqv := by
    constructor
    · intro a
      exact ⟨R.gauge.one, R.one_act a⟩
    · intro a b h
      obtain ⟨g, rfl⟩ := h
      exact ⟨R.gauge.inv g, R.inv_act g a⟩
    · intro a b c hab hbc
      obtain ⟨g, rfl⟩ := hab
      obtain ⟨h, rfl⟩ := hbc
      exact ⟨R.gauge.mul h g, R.mul_act h g a⟩

abbrev GaugeQuotient := Quotient R.orbitSetoid

/-- Literal quotient topology induced by the actual Sobolev action orbits. -/
instance gaugeQuotientTopology : TopologicalSpace R.GaugeQuotient :=
  TopologicalSpace.coinduced (Quotient.mk R.orbitSetoid) inferInstance

def gaugeClass (a : BanachConfiguration K n ell hn A k) : R.GaugeQuotient :=
  Quotient.mk R.orbitSetoid a

theorem gaugeClass_continuous : Continuous R.gaugeClass := continuous_coinduced_rng

theorem gaugeClass_act (g : GaugeCompletion K n ell hn A k)
    (a : BanachConfiguration K n ell hn A k) :
    R.gaugeClass (R.act g a) = R.gaugeClass a :=
  (Quotient.sound (show R.OrbitEquivalent a (R.act g a) from ⟨g, rfl⟩)).symm

def BasedOrbitEquivalent (b : Complement K)
    (a c : BanachConfiguration K n ell hn A k) : Prop :=
  ∃ g : GaugeCompletion K n ell hn A k, R.gauge.Based b g ∧ R.act g a = c

def basedOrbitSetoid (b : Complement K) : Setoid (BanachConfiguration K n ell hn A k) where
  r := R.BasedOrbitEquivalent b
  iseqv := by
    constructor
    · intro a
      exact ⟨R.gauge.one, R.gauge.one_value b, R.one_act a⟩
    · intro a c h
      obtain ⟨g, hg, rfl⟩ := h
      refine ⟨R.gauge.inv g, ?_, R.inv_act g a⟩
      change R.gauge.representative (R.gauge.inv g) b = 1
      rw [R.gauge.inv_value, hg, inv_one]
    · intro a c d hac hcd
      obtain ⟨g, hg, rfl⟩ := hac
      obtain ⟨h, hh, rfl⟩ := hcd
      refine ⟨R.gauge.mul h g, ?_, R.mul_act h g a⟩
      change R.gauge.representative (R.gauge.mul h g) b = 1
      rw [R.gauge.mul_value, hh, hg, one_mul]

abbrev BasedGaugeQuotient (b : Complement K) := Quotient (R.basedOrbitSetoid b)

instance basedGaugeQuotientTopology (b : Complement K) :
    TopologicalSpace (R.BasedGaugeQuotient b) :=
  TopologicalSpace.coinduced (Quotient.mk (R.basedOrbitSetoid b)) inferInstance

/-- Stabilizers are actual completed bundle gauges, identified through their
faithful continuous representatives; no abstract stabilizer is supplied. -/
def IsIrreducible (a : BanachConfiguration K n ell hn A k) : Prop :=
  ∀ g : GaugeCompletion K n ell hn A k, R.act g a = a →
    (∀ p, R.gauge.representative g p = 1) ∨
    (∀ p, (R.gauge.representative g p : Matrix2) = -1)

end GaugeActionOutput

/-- The actual stabilizer criterion on the completed bundle-gauge action. -/
def IsIrreducibleConfiguration (R : GaugeActionOutput K n ell hn A k)
    (a : BanachConfiguration K n ell hn A k) : Prop := R.IsIrreducible a
/-- The dense ACTUAL action graph consists of triples of original smooth
regular-cover fields satisfying the original affine transformation formula.
The acting gauge is retained as a coordinate; it is never existentially
eliminated before closure. -/
def nativeActionCoreGraph : Set (GaugeCompletion K n ell hn A k ×
    BanachConfiguration K n ell hn A k × BanachConfiguration K n ell hn A k) :=
  {z | ∃ (g : GaugeCore K n ell hn A k) (a b : Core K n ell hn A k),
    z = ((g : GaugeCompletion K n ell hn A k), coreToBanach K n ell hn A k a,
      coreToBanach K n ell hn A k b) ∧
    matrixOneForm b.val = coreActionFormula K A g.val a.val}

/-- Closure of the actual triple ACTION GRAPH, not a closure of orbits.
This definition precedes any chosen completion-action output. Exact equality
with the continuous actual-action graph is a mandatory analytic output below. -/
def canonicalActionGraph : Set (GaugeCompletion K n ell hn A k ×
    BanachConfiguration K n ell hn A k × BanachConfiguration K n ell hn A k) :=
  closure (nativeActionCoreGraph K n ell hn A k)

def CanonicalGaugeRelation (a b : BanachConfiguration K n ell hn A k) : Prop :=
  ∃ g : GaugeCompletion K n ell hn A k, (g, a, b) ∈ canonicalActionGraph K n ell hn A k

/-- Fixed candidate quotient, independent of a chosen action package or CS
realization. Its generating relation is only identified with original gauge
orbits AFTER the action-graph comparison output is supplied. -/
def CanonicalGaugeQuotient := Quot (CanonicalGaugeRelation K n ell hn A k)

instance canonicalGaugeQuotientTopology :
    TopologicalSpace (CanonicalGaugeQuotient K n ell hn A k) :=
  TopologicalSpace.coinduced (Quot.mk (CanonicalGaugeRelation K n ell hn A k)) inferInstance

def canonicalGaugeClass (a : BanachConfiguration K n ell hn A k) :
    CanonicalGaugeQuotient K n ell hn A k := Quot.mk (CanonicalGaugeRelation K n ell hn A k) a

theorem canonicalGaugeClass_continuous : Continuous (canonicalGaugeClass K n ell hn A k) :=
  continuous_coinduced_rng

/-- Exact equality with the genuine continuous action graph is REQUIRED.
Without this output, graph closure is not asserted to be a single-valued action
or an equivalent replacement of the original orbit relation. -/
def CanonicalGaugeActionComparisonGoal (R : GaugeActionOutput K n ell hn A k) : Prop :=
  canonicalActionGraph K n ell hn A k = {z | R.act z.1 z.2.1 = z.2.2}

theorem canonicalGaugeRelation_iff (R : GaugeActionOutput K n ell hn A k)
    (h : CanonicalGaugeActionComparisonGoal K n ell hn A k R)
    (a b : BanachConfiguration K n ell hn A k) :
    CanonicalGaugeRelation K n ell hn A k a b ↔ R.OrbitEquivalent a b := by
  change (∃ g, (g, a, b) ∈ canonicalActionGraph K n ell hn A k) ↔
    ∃ g, R.act g a = b
  rw [h]
  rfl

/-- Equivalence is proved from the required exact graph identification. -/
theorem canonicalGaugeRelation_equivalence (R : GaugeActionOutput K n ell hn A k)
    (h : CanonicalGaugeActionComparisonGoal K n ell hn A k R) :
    Equivalence (CanonicalGaugeRelation K n ell hn A k) := by
  constructor
  · intro a
    exact (canonicalGaugeRelation_iff K n ell hn A k R h a a).mpr (R.orbitSetoid.refl a)
  · intro a b hab
    exact (canonicalGaugeRelation_iff K n ell hn A k R h b a).mpr
      (R.orbitSetoid.symm ((canonicalGaugeRelation_iff K n ell hn A k R h a b).mp hab))
  · intro a b c hab hbc
    exact (canonicalGaugeRelation_iff K n ell hn A k R h a c).mpr
      (R.orbitSetoid.trans ((canonicalGaugeRelation_iff K n ell hn A k R h a b).mp hab)
        ((canonicalGaugeRelation_iff K n ell hn A k R h b c).mp hbc))

/-- Topological comparison is pinned on every configuration class. Thus an
unrelated homeomorphic space cannot satisfy the intended comparison by name. -/
def CanonicalGaugeQuotientComparisonGoal (R : GaugeActionOutput K n ell hn A k) : Prop :=
  ∃ e : CanonicalGaugeQuotient K n ell hn A k ≃ₜ R.GaugeQuotient,
    ∀ a, e (canonicalGaugeClass K n ell hn A k a) = R.gaugeClass a

def CanonicalGaugeConstructionGoal : Prop :=
  3 ≤ k → ∃ R : GaugeActionOutput K n ell hn A k,
    CanonicalGaugeActionComparisonGoal K n ell hn A k R ∧
    CanonicalGaugeQuotientComparisonGoal K n ell hn A k R
/-- The same literal smooth action graph on the ORIGINAL separated completion.
This variant does not use the closed linear span or its unproved comparison. -/
def originalActionCoreGraph : Set (GaugeCompletion K n ell hn A k ×
    Configuration K n ell hn A k × Configuration K n ell hn A k) :=
  {z | ∃ (g : GaugeCore K n ell hn A k) (a b : Core K n ell hn A k),
    z = ((g : GaugeCompletion K n ell hn A k), (a : Configuration K n ell hn A k),
      (b : Configuration K n ell hn A k)) ∧
    matrixOneForm b.val = coreActionFormula K A g.val a.val}

/-- Closure of triples retains the actual acting gauge in the original norm.
It is not an orbit-closure equivalence. The identification output below is
mandatory before it is treated as the original completed gauge action. -/
def originalActionGraph : Set (GaugeCompletion K n ell hn A k ×
    Configuration K n ell hn A k × Configuration K n ell hn A k) :=
  closure (originalActionCoreGraph K n ell hn A k)

def OriginalGaugeRelation (a b : Configuration K n ell hn A k) : Prop :=
  ∃ g : GaugeCompletion K n ell hn A k, (g, a, b) ∈ originalActionGraph K n ell hn A k

/-- Fixed quotient on the literal ORIGINAL Sobolev completion. The type is
independent of the Banach-model, gauge-action, and CS-realization outputs. -/
def OriginalGaugeQuotient := Quot (OriginalGaugeRelation K n ell hn A k)

instance originalGaugeQuotientTopology : TopologicalSpace (OriginalGaugeQuotient K n ell hn A k) :=
  TopologicalSpace.coinduced (Quot.mk (OriginalGaugeRelation K n ell hn A k)) inferInstance

def originalGaugeClass (a : Configuration K n ell hn A k) :
    OriginalGaugeQuotient K n ell hn A k := Quot.mk (OriginalGaugeRelation K n ell hn A k) a

theorem originalGaugeClass_continuous : Continuous (originalGaugeClass K n ell hn A k) :=
  continuous_coinduced_rng

/-- Actual original graph identification under the already fixed isometric
comparison. An output proving its equality to this graph is required; no
arbitrary action or CS lift is an input to the fixed quotient definition. -/
def OriginalGaugeActionComparisonGoal (R : GaugeActionOutput K n ell hn A k) : Prop :=
  originalActionGraph K n ell hn A k = {z |
    R.act z.1 (completionToBanach K n ell hn A k z.2.1) =
      completionToBanach K n ell hn A k z.2.2}

theorem originalGaugeRelation_iff (R : GaugeActionOutput K n ell hn A k)
    (h : OriginalGaugeActionComparisonGoal K n ell hn A k R)
    (a b : Configuration K n ell hn A k) :
    OriginalGaugeRelation K n ell hn A k a b ↔
      R.OrbitEquivalent (completionToBanach K n ell hn A k a)
        (completionToBanach K n ell hn A k b) := by
  change (∃ g, (g, a, b) ∈ originalActionGraph K n ell hn A k) ↔
    ∃ g, R.act g (completionToBanach K n ell hn A k a) = completionToBanach K n ell hn A k b
  rw [h]
  rfl

theorem originalGaugeRelation_equivalence (R : GaugeActionOutput K n ell hn A k)
    (h : OriginalGaugeActionComparisonGoal K n ell hn A k R) :
    Equivalence (OriginalGaugeRelation K n ell hn A k) := by
  constructor
  · intro a
    exact (originalGaugeRelation_iff K n ell hn A k R h a a).mpr (R.orbitSetoid.refl _)
  · intro a b hab
    exact (originalGaugeRelation_iff K n ell hn A k R h b a).mpr
      (R.orbitSetoid.symm ((originalGaugeRelation_iff K n ell hn A k R h a b).mp hab))
  · intro a b c hab hbc
    exact (originalGaugeRelation_iff K n ell hn A k R h a c).mpr
      (R.orbitSetoid.trans ((originalGaugeRelation_iff K n ell hn A k R h a b).mp hab)
        ((originalGaugeRelation_iff K n ell hn A k R h b c).mp hbc))

/-- The comparison is pinned on every actual original configuration class. -/
def OriginalGaugeQuotientComparisonGoal (R : GaugeActionOutput K n ell hn A k) : Prop :=
  ∃ e : OriginalGaugeQuotient K n ell hn A k ≃ₜ R.GaugeQuotient,
    ∀ a, e (originalGaugeClass K n ell hn A k a) =
      R.gaugeClass (completionToBanach K n ell hn A k a)
variable (P : WeightedFamily K)
    (hp : BanachPerturbationExtensionGoal K n ell hn A k P)
    (hcs : ChernSimonsRealizationGoal K n ell hn A k)
    (R : GaugeActionOutput K n ell hn A k)

/-- Preservation is an explicit analytic output about the actual Frechet
critical predicate, rather than an arbitrary gauge-invariant predicate input. -/
def CriticalPreservationGoal : Prop :=
  ∀ (pi : Perturbation) (g : GaugeCompletion K n ell hn A k)
    (a : BanachConfiguration K n ell hn A k),
    IsCritical K n ell hn A k P hp hcs pi a →
      IsCritical K n ell hn A k P hp hcs pi (R.act g a)

def criticalOrbitSetoid (pi : Perturbation) :
    Setoid (CriticalConfiguration K n ell hn A k P hp hcs pi) :=
  R.orbitSetoid.comap Subtype.val

/-- Actual critical configurations modulo actual completed gauge orbits.
The construction supplier below must also prove critical preservation. -/
abbrev CriticalModuli (pi : Perturbation) :=
  Quotient (criticalOrbitSetoid K n ell hn A k P hp hcs R pi)

instance criticalModuliTopology (pi : Perturbation) :
    TopologicalSpace (CriticalModuli K n ell hn A k P hp hcs R pi) :=
  TopologicalSpace.coinduced
    (Quotient.mk (criticalOrbitSetoid K n ell hn A k P hp hcs R pi)) inferInstance

/-- Genuine irreducible critical configurations, prior to taking gauge orbits. -/
abbrev IrreducibleCriticalConfiguration (pi : Perturbation) :=
  {a : CriticalConfiguration K n ell hn A k P hp hcs pi //
    IsIrreducibleConfiguration K n ell hn A k R a.val}

def irreducibleCriticalSetoid (pi : Perturbation) :
    Setoid (IrreducibleCriticalConfiguration K n ell hn A k P hp hcs R pi) :=
  R.orbitSetoid.comap (fun a => a.val.val)

abbrev IrreducibleCriticalModuli (pi : Perturbation) :=
  Quotient (irreducibleCriticalSetoid K n ell hn A k P hp hcs R pi)

instance irreducibleCriticalModuliTopology (pi : Perturbation) :
    TopologicalSpace (IrreducibleCriticalModuli K n ell hn A k P hp hcs R pi) :=
  TopologicalSpace.coinduced
    (Quotient.mk (irreducibleCriticalSetoid K n ell hn A k P hp hcs R pi)) inferInstance
/-- Literal killing-frame representative for a completed bundle gauge. -/
def completedRegularizedGauge (Q : GaugeAnalyticOutput K n ell hn A k)
    (g : GaugeCompletion K n ell hn A k) (x : nativeTubeSourceOpen K) : SU2 :=
  nativeRegularGauge K ell x * Q.representative g (nativeTubeCoveredParam K n x) *
    (nativeRegularGauge K ell x)⁻¹

/-- Singular-axis trace embedding OUTPUT. The residual phase is tied to the
actual continuous extension over the normal axis in the same killing frame.
It is not evaluation at a point of the punctured complement. Surjectivity
records that the residual group is the full circle, rather than a subgroup. -/
structure AxisTraceOutput (Q : GaugeAnalyticOutput K n ell hn A k) where
  phase : GaugeCompletion K n ell hn A k → Circle → Circle
  phase_continuous : Continuous (fun gt : GaugeCompletion K n ell hn A k × Circle =>
    phase gt.1 gt.2)
  extension : ∀ g : GaugeCompletion K n ell hn A k,
    ∃ r : ℝ, 0 < r ∧ r ≤ innerRadius K ∧ ∃ F : Source → SU2,
      ContinuousOn (fun x => (F x : Matrix2)) {x : Source | ‖x.2‖ < r} ∧
      (∀ x : nativeTubeSourceOpen K, ‖x.val.2‖ < r →
        F (x : Source) = completedRegularizedGauge K n ell hn A k Q g x) ∧
      (∀ t : Circle, F (t, 0) =
        circleDiagonalHom (phase g t))
  phase_one : ∀ t, phase Q.one t = 1
  phase_mul : ∀ g h t, phase (Q.mul g h) t = phase g t * phase h t
  phase_inv : ∀ g t, phase (Q.inv g) t = (phase g t)⁻¹
  phase_surjective : ∀ t, Function.Surjective (fun g => phase g t)

/-- Kernel of the actual singular eigenline phase at a selected longitude
point. This is the fundamental eigenline framing; the effective adjoint-circle
framing used below instead takes the kernel of the squared phase. -/
def axisKernelSetoid (T : AxisTraceOutput K n ell hn A k R.gauge) (t : Circle) :
    Setoid (BanachConfiguration K n ell hn A k) where
  r a b := ∃ g : GaugeCompletion K n ell hn A k, T.phase g t = 1 ∧ R.act g a = b
  iseqv := by
    constructor
    · intro a
      exact ⟨R.gauge.one, T.phase_one t, R.one_act a⟩
    · intro a b h
      obtain ⟨g, hg, rfl⟩ := h
      refine ⟨R.gauge.inv g, ?_, R.inv_act g a⟩
      rw [T.phase_inv, hg, inv_one]
    · intro a b c hab hbc
      obtain ⟨g, hg, rfl⟩ := hab
      obtain ⟨h, hh, rfl⟩ := hbc
      refine ⟨R.gauge.mul h g, ?_, R.mul_act h g a⟩
      rw [T.phase_mul, hh, hg, one_mul]

def axisFramedCriticalSetoid (T : AxisTraceOutput K n ell hn A k R.gauge)
    (t : Circle) (pi : Perturbation) :
    Setoid (CriticalConfiguration K n ell hn A k P hp hcs pi) :=
  (axisKernelSetoid K n ell hn A k R T t).comap Subtype.val

abbrev AxisFramedCriticalModuli (T : AxisTraceOutput K n ell hn A k R.gauge)
    (t : Circle) (pi : Perturbation) :=
  Quotient (axisFramedCriticalSetoid K n ell hn A k P hp hcs R T t pi)

instance axisFramedCriticalModuliTopology (T : AxisTraceOutput K n ell hn A k R.gauge)
    (t : Circle) (pi : Perturbation) :
    TopologicalSpace (AxisFramedCriticalModuli K n ell hn A k P hp hcs R T t pi) :=
  TopologicalSpace.coinduced
    (Quotient.mk (axisFramedCriticalSetoid K n ell hn A k P hp hcs R T t pi)) inferInstance
/-- The actual adjoint rotation of the off-diagonal plane has squared phase.
This is kept distinct from fundamental SU2 eigenline evaluation. -/
def adjointAxisPhase (T : AxisTraceOutput K n ell hn A k R.gauge)
    (g : GaugeCompletion K n ell hn A k) (t : Circle) : Circle := (T.phase g t)^2

/-- Kernel of the adjoint-circle trace permits precisely the central signs at
the chosen axis point. It is distinct from fundamental-phase kernel framing. -/
def adjointAxisKernelSetoid (T : AxisTraceOutput K n ell hn A k R.gauge) (t : Circle) :
    Setoid (BanachConfiguration K n ell hn A k) where
  r a b := ∃ g : GaugeCompletion K n ell hn A k,
    adjointAxisPhase K n ell hn A k R T g t = 1 ∧ R.act g a = b
  iseqv := by
    constructor
    · intro a
      refine ⟨R.gauge.one, ?_, R.one_act a⟩
      simp only [adjointAxisPhase, T.phase_one, one_pow]
    · intro a b h
      obtain ⟨g, hg, rfl⟩ := h
      refine ⟨R.gauge.inv g, ?_, R.inv_act g a⟩
      change (T.phase (R.gauge.inv g) t)^2 = 1
      rw [T.phase_inv, inv_pow]
      change (adjointAxisPhase K n ell hn A k R T g t)⁻¹ = 1
      rw [hg, inv_one]
    · intro a b c hab hbc
      obtain ⟨g, hg, rfl⟩ := hab
      obtain ⟨h, hh, rfl⟩ := hbc
      refine ⟨R.gauge.mul h g, ?_, R.mul_act h g a⟩
      change (T.phase (R.gauge.mul h g) t)^2 = 1
      rw [T.phase_mul, mul_pow]
      change adjointAxisPhase K n ell hn A k R T h t *
        adjointAxisPhase K n ell hn A k R T g t = 1
      rw [hh, hg, one_mul]

def adjointAxisFramedCriticalSetoid (T : AxisTraceOutput K n ell hn A k R.gauge)
    (t : Circle) (pi : Perturbation) :
    Setoid (CriticalConfiguration K n ell hn A k P hp hcs pi) :=
  (adjointAxisKernelSetoid K n ell hn A k R T t).comap Subtype.val

abbrev AdjointAxisFramedCriticalModuli (T : AxisTraceOutput K n ell hn A k R.gauge)
    (t : Circle) (pi : Perturbation) :=
  Quotient (adjointAxisFramedCriticalSetoid K n ell hn A k P hp hcs R T t pi)

instance adjointAxisFramedCriticalModuliTopology
    (T : AxisTraceOutput K n ell hn A k R.gauge) (t : Circle) (pi : Perturbation) :
    TopologicalSpace (AdjointAxisFramedCriticalModuli K n ell hn A k P hp hcs R T t pi) :=
  TopologicalSpace.coinduced
    (Quotient.mk (adjointAxisFramedCriticalSetoid K n ell hn A k P hp hcs R T t pi)) inferInstance
def adjointAxisFramedIrreducibleCriticalSetoid
    (T : AxisTraceOutput K n ell hn A k R.gauge) (t : Circle) (pi : Perturbation) :
    Setoid (IrreducibleCriticalConfiguration K n ell hn A k P hp hcs R pi) :=
  (adjointAxisKernelSetoid K n ell hn A k R T t).comap (fun a => a.val.val)

abbrev AdjointAxisFramedIrreducibleCriticalModuli
    (T : AxisTraceOutput K n ell hn A k R.gauge) (t : Circle) (pi : Perturbation) :=
  Quotient (adjointAxisFramedIrreducibleCriticalSetoid K n ell hn A k P hp hcs R T t pi)

instance adjointAxisFramedIrreducibleCriticalModuliTopology
    (T : AxisTraceOutput K n ell hn A k R.gauge) (t : Circle) (pi : Perturbation) :
    TopologicalSpace (AdjointAxisFramedIrreducibleCriticalModuli K n ell hn A k P hp hcs R T t pi) :=
  TopologicalSpace.coinduced
    (Quotient.mk (adjointAxisFramedIrreducibleCriticalSetoid K n ell hn A k P hp hcs R T t pi))
    inferInstance
/-- Pre-CS analytic supplier, with geometry-only inputs. The SAME constructed
actual action must identify both fixed quotient models and carry the genuine
singular-axis trace. No CS realization or critical predicate is an input. -/
def OriginalGaugeConstructionGoal : Prop :=
  3 ≤ k → ∃ R : GaugeActionOutput K n ell hn A k,
    OriginalGaugeActionComparisonGoal K n ell hn A k R ∧
    OriginalGaugeQuotientComparisonGoal K n ell hn A k R ∧
    CanonicalGaugeActionComparisonGoal K n ell hn A k R ∧
    CanonicalGaugeQuotientComparisonGoal K n ell hn A k R ∧
    Nonempty (AxisTraceOutput K n ell hn A k R.gauge)

def TargetOriginalGaugeConstructionGoal : Prop :=
  ∀ s : TargetSetup, OriginalGaugeConstructionGoal s.x.representative s.degree s.exponent
    s.degree_ne_zero (targetReference s.x) s.order
/-- Geometry-only target specialization keeps the original compatibility
n*lambda=ell, full reference connection, and Sobolev order from TargetSetup. -/
structure GaugeRealizationData (B : BoundaryRealizationData K n ell hn A k) where
  action : GaugeActionOutput K n ell hn A k
  original_action : OriginalGaugeActionComparisonGoal K n ell hn A k action
  original_quotient : OriginalGaugeQuotientComparisonGoal K n ell hn A k action
  canonical_action : CanonicalGaugeActionComparisonGoal K n ell hn A k action
  canonical_quotient : CanonicalGaugeQuotientComparisonGoal K n ell hn A k action
  axis_trace : AxisTraceOutput K n ell hn A k action.gauge
  critical_preservation : CriticalPreservationGoal K n ell hn A k B.family
    B.perturbation_extension B.chern_simons action

abbrev TargetGaugeOutput (s : TargetSetup) (B : BoundaryRealizationOutput s) :=
  GaugeRealizationData s.x.representative s.degree s.exponent s.degree_ne_zero
    (targetReference s.x) s.order B
def TargetGaugeConstructionGoal : Prop :=
  ∀ (s : TargetSetup) (B : BoundaryRealizationOutput s), Nonempty (TargetGaugeOutput s B)

abbrev TargetCriticalModuli (s : TargetSetup) (B : BoundaryRealizationOutput s)
    (G : TargetGaugeOutput s B) (pi : Perturbation) :=
  CriticalModuli s.x.representative s.degree s.exponent s.degree_ne_zero
    (targetReference s.x) s.order B.family B.perturbation_extension B.chern_simons G.action pi











/-! The following additions type the actual effective residual-circle framing
contract. They do not change the original/full gauge quotient APIs above. -/

/-- The original matrix adjoint theorem identifies the fundamental eigenline
phase with the squared rotation of the actual off-diagonal plane. -/
theorem circleDiagonalHom_adjoint_offdiag (c : Circle) (z : ℂ) :
    (RepresentationDeformation.adjointLinear (circleDiagonalHom c)
      ⟨X z, X_mem_su2 z⟩ : Matrix2) = X ((c : ℂ)^2 * z) := by
  have hd : diagonalMeridian (Complex.arg (c : ℂ)) = (c : ℂ) := by
    have h := congrArg (fun M : Matrix2 => M 0 0) (circleDiagonal_coe c)
    simpa [circleDiagonal, KnotHolonomy.Family.SU2Characters.meridian_coe,
      KnotHolonomy.Family.SU2Characters.meridianMatrix] using h
  change (RepresentationDeformation.adjointLinear
    (KnotHolonomy.Family.SU2Characters.meridian (Complex.arg (c : ℂ)))
      ⟨X z, X_mem_su2 z⟩ : Matrix2) = X ((c : ℂ)^2 * z)
  rw [RepresentationDeformation.adjoint_meridian_offdiag, hd]

variable (T : AxisTraceOutput K n ell hn A k R.gauge) (t : Circle) (pi : Perturbation)

/-- Literal link from the axis phase used in the framed quotient to the
original SU2 adjoint action. The factor of two is proved, not assumed. -/
theorem adjointAxisPhase_offdiag (g : GaugeCompletion K n ell hn A k) (z : ℂ) :
    (RepresentationDeformation.adjointLinear (circleDiagonalHom (T.phase g t))
      ⟨X z, X_mem_su2 z⟩ : Matrix2) =
      X (((adjointAxisPhase K n ell hn A k R T g t : Circle) : ℂ) * z) := by
  simpa only [adjointAxisPhase, Circle.coe_pow] using
    circleDiagonalHom_adjoint_offdiag (T.phase g t) z

/-- Surjectivity of the actual fundamental trace supplies every effective
adjoint phase; the square-root argument takes place in the genuine Circle. -/
theorem adjointAxisPhase_surjective :
    Function.Surjective (fun g => adjointAxisPhase K n ell hn A k R T g t) := by
  intro c
  obtain ⟨u, rfl⟩ := Circle.exp_surjective c
  obtain ⟨g, hg⟩ := T.phase_surjective t (Circle.exp (u / 2))
  refine ⟨g, ?_⟩
  change (T.phase g t)^2 = Circle.exp u
  change T.phase g t = Circle.exp (u / 2) at hg
  rw [hg, ← Circle.exp_natCast_mul]
  congr 1
  ring

/-- Actual class maps of the same irreducible critical representative. -/
def irreducibleCriticalClass
    (a : IrreducibleCriticalConfiguration K n ell hn A k P hp hcs R pi) :
    IrreducibleCriticalModuli K n ell hn A k P hp hcs R pi :=
  Quotient.mk (irreducibleCriticalSetoid K n ell hn A k P hp hcs R pi) a

def adjointFramedIrreducibleCriticalClass
    (a : IrreducibleCriticalConfiguration K n ell hn A k P hp hcs R pi) :
    AdjointAxisFramedIrreducibleCriticalModuli K n ell hn A k P hp hcs R T t pi :=
  Quotient.mk (adjointAxisFramedIrreducibleCriticalSetoid K n ell hn A k P hp hcs R T t pi) a

/-- Forget only the singular-axis adjoint framing. This is the genuine
inclusion of the actual phase-kernel gauge orbits into full gauge orbits. -/
def framedToUnbased :
    AdjointAxisFramedIrreducibleCriticalModuli K n ell hn A k P hp hcs R T t pi →
      IrreducibleCriticalModuli K n ell hn A k P hp hcs R pi :=
  Quotient.lift (irreducibleCriticalClass K n ell hn A k P hp hcs R pi) (by
    intro a b h
    obtain ⟨g, _, hg⟩ := h
    exact Quotient.sound (show
      (irreducibleCriticalSetoid K n ell hn A k P hp hcs R pi).r a b from ⟨g, hg⟩))

theorem framedToUnbased_class
    (a : IrreducibleCriticalConfiguration K n ell hn A k P hp hcs R pi) :
    framedToUnbased K n ell hn A k P hp hcs R T t pi
      (adjointFramedIrreducibleCriticalClass K n ell hn A k P hp hcs R T t pi a) =
        irreducibleCriticalClass K n ell hn A k P hp hcs R pi a := rfl

theorem framedToUnbased_continuous :
    Continuous (framedToUnbased K n ell hn A k P hp hcs R T t pi) := by
  apply continuous_coinduced_dom.2
  change Continuous (irreducibleCriticalClass K n ell hn A k P hp hcs R pi)
  exact continuous_coinduced_rng

theorem framedToUnbased_surjective :
    Function.Surjective (framedToUnbased K n ell hn A k P hp hcs R T t pi) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro a
  exact ⟨adjointFramedIrreducibleCriticalClass K n ell hn A k P hp hcs R T t pi a, rfl⟩

/-- Canonical residual graph, defined BEFORE a circle action is chosen.
Every witness is an actual completed gauge between actual irreducible critical
representatives; its effective phase is precisely the proved adjoint z^2.
Neither an arbitrary residual action nor a closure of gauge orbits is used. -/
def residualCircleGraph : Set (Circle ×
    AdjointAxisFramedIrreducibleCriticalModuli K n ell hn A k P hp hcs R T t pi ×
    AdjointAxisFramedIrreducibleCriticalModuli K n ell hn A k P hp hcs R T t pi) :=
  {q | ∃ (g : GaugeCompletion K n ell hn A k)
      (a b : IrreducibleCriticalConfiguration K n ell hn A k P hp hcs R pi),
    q.1 = adjointAxisPhase K n ell hn A k R T g t ∧
    R.act g a.val.val = b.val.val ∧
    q.2.1 = adjointFramedIrreducibleCriticalClass K n ell hn A k P hp hcs R T t pi a ∧
    q.2.2 = adjointFramedIrreducibleCriticalClass K n ell hn A k P hp hcs R T t pi b}

/-- Construction OUTPUT for the actual effective residual-circle action.
All assertions refer to the fixed gauge graph and fixed quotient topologies.
The homeomorphism's forward map is pinned to the actual orbit map; its inverse
continuity is a genuine analytic obligation and is not inferred from mere
continuous surjectivity of the gauge trace. -/
structure ResidualCircleOutput where
  act : Circle →
    AdjointAxisFramedIrreducibleCriticalModuli K n ell hn A k P hp hcs R T t pi →
    AdjointAxisFramedIrreducibleCriticalModuli K n ell hn A k P hp hcs R T t pi
  continuous_act : Continuous (fun zx : Circle ×
    AdjointAxisFramedIrreducibleCriticalModuli K n ell hn A k P hp hcs R T t pi => act zx.1 zx.2)
  graph_exact : ∀ z x y,
    (z, x, y) ∈ residualCircleGraph K n ell hn A k P hp hcs R T t pi ↔ act z x = y
  one_act : ∀ x, act 1 x = x
  mul_act : ∀ z w x, act (z * w) x = act z (act w x)
  free : ∀ z x, act z x = x → z = 1
  projection_invariant : ∀ z x,
    framedToUnbased K n ell hn A k P hp hcs R T t pi (act z x) =
      framedToUnbased K n ell hn A k P hp hcs R T t pi x
  fiber_orbit_iff : ∀ x y,
    framedToUnbased K n ell hn A k P hp hcs R T t pi x =
      framedToUnbased K n ell hn A k P hp hcs R T t pi y ↔ ∃ z : Circle, act z x = y
  fiber_homeomorphism : ∀ x,
    ∃ e : Circle ≃ₜ {y : AdjointAxisFramedIrreducibleCriticalModuli K n ell hn A k P hp hcs R T t pi //
      framedToUnbased K n ell hn A k P hp hcs R T t pi y =
        framedToUnbased K n ell hn A k P hp hcs R T t pi x},
      ∀ z : Circle, (e z).val = act z x

/-- Exact graph agreement proves uniqueness of the action, before invoking any
analytic existence theorem. Hence an unrelated continuous circle action cannot
be supplied in place of the genuine gauge-induced one. -/
theorem residualCircleAction_unique
    (U V : ResidualCircleOutput K n ell hn A k P hp hcs R T t pi) : U.act = V.act := by
  funext z x
  exact ((V.graph_exact z x (U.act z x)).mp ((U.graph_exact z x (U.act z x)).mpr rfl)).symm

/-- The 08.04 framing supplier must construct this unique, graph-pinned
continuous free action with the stated actual projection and fiber topology. -/
def ResidualCircleConstructionGoal : Prop :=
  Nonempty (ResidualCircleOutput K n ell hn A k P hp hcs R T t pi)

/-- Target statement uses the exact boundary realization and its actual
completed gauge/axis-trace outputs; no residual action is an input. -/
def TargetResidualCircleConstructionGoal : Prop :=
  ∀ (s : TargetSetup) (B : BoundaryRealizationOutput s) (G : TargetGaugeOutput s B)
    (t : Circle) (pi : Perturbation),
    ResidualCircleConstructionGoal s.x.representative s.degree s.exponent s.degree_ne_zero
      (targetReference s.x) s.order B.family B.perturbation_extension B.chern_simons
      G.action G.axis_trace t pi

end KnotHolonomy.FullContracts20261013.BoundaryFloerGauge


