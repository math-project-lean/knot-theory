import KnotHolonomy.Dots.Development.GaugeGeometry.ManifoldGauge
import KnotHolonomy.Dots.Development.ManifoldConnections.CurvatureTensor

/-!
# Smooth ambient connection and gauge carriers on the actual knot complement

These are genuine coefficient forms on the existing `Complement K`, with its
existing tangent spaces, su(2), matrix derivative and gauge transformation.
They fix the smooth trivial-SU(2)-bundle layer of task 08.01. No Sobolev norm,
singular asymptotic condition, Fredholm theorem, or ASD moduli space is supplied
by this file. In particular `GaugeQuotient` is not an instanton/Floer invariant.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Unknotting.KnotType

namespace KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

/-- Actual smooth su(2)-valued forms, representing connections in a fixed
trivialization of the trivial SU(2) bundle on the actual open complement. -/
def Connection (K : Representative) :=
  {A : TangentMatrixForm (𝓡 3) (M := Complement K) //
    (∀ p u, A p u ∈ su2) ∧
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)}

/-- Actual smooth SU(2)-valued functions. No Sobolev/end condition is implicit. -/
def Gauge (K : Representative) :=
  {g : Complement K → SU2 //
    ContMDiff (𝓡 3) 𝓘(ℝ, Matrix2) ∞ (fun p => (g p : Matrix2))}

namespace Gauge

def one (K : Representative) : Gauge K := ⟨fun _ => 1, contMDiff_const⟩

def mul {K : Representative} (g h : Gauge K) : Gauge K :=
  ⟨fun p => g.1 p * h.1 p, matrix_contMDiff_mul (𝓡 3) g.2 h.2⟩

def inv {K : Representative} (g : Gauge K) : Gauge K :=
  ⟨fun p => (g.1 p)⁻¹, su2Inverse_contMDiff (𝓡 3) g.1 g.2⟩

end Gauge

/-- The existing actual gauge formula, restricted to the smooth carrier.
Range and smoothness follow from the already proved matrix calculus. -/
def act {K : Representative} (g : Gauge K) (A : Connection K) : Connection K :=
  ⟨manifoldGaugeTransform (𝓡 3) A.1 g.1,
    ⟨fun p u => manifoldGaugeTransform_mem_su2 (𝓡 3) A.1 g.1 p u
      (A.2.1 p u) (g.2.mdifferentiable (by simp) p),
      manifoldGaugeTransform_contMDiff (𝓡 3) A.1 g.1 A.2.2 g.2⟩⟩

@[simp] theorem act_apply {K : Representative} (g : Gauge K) (A : Connection K)
    (p : Complement K) (u : TangentSpace (𝓡 3) p) :
    (act g A).1 p u =
      (g.1 p : Matrix2) * A.1 p u * ((g.1 p)⁻¹ : SU2) -
        mvfderiv (𝓡 3) (fun q => (g.1 q : Matrix2)) p u * ((g.1 p)⁻¹ : SU2) := rfl

@[simp] theorem act_one {K : Representative} (A : Connection K) :
    act (Gauge.one K) A = A := by
  apply Subtype.ext
  exact manifoldGaugeTransform_one (𝓡 3) A.1

theorem act_mul {K : Representative} (g h : Gauge K) (A : Connection K) :
    act (Gauge.mul g h) A = act g (act h A) := by
  apply Subtype.ext
  exact manifoldGaugeTransform_mul (𝓡 3) A.1 g.1 h.1
    (g.2.mdifferentiable (by simp)) (h.2.mdifferentiable (by simp))

@[simp] theorem act_inv {K : Representative} (g : Gauge K) (A : Connection K) :
    act (Gauge.inv g) (act g A) = A := by
  apply Subtype.ext
  exact manifoldGaugeTransform_inverse (𝓡 3) A.1 g.1
    (g.2.mdifferentiable (by simp))

/-- Orbit equivalence for actual smooth SU(2) gauge functions. -/
def GaugeEquivalent {K : Representative} (A B : Connection K) : Prop :=
  ∃ g : Gauge K, act g A = B

theorem gaugeEquivalent_refl {K : Representative} (A : Connection K) :
    GaugeEquivalent A A := ⟨Gauge.one K, act_one A⟩

theorem gaugeEquivalent_symm {K : Representative} {A B : Connection K}
    (h : GaugeEquivalent A B) : GaugeEquivalent B A := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨Gauge.inv g, act_inv g A⟩

theorem gaugeEquivalent_trans {K : Representative} {A B C : Connection K}
    (hAB : GaugeEquivalent A B) (hBC : GaugeEquivalent B C) : GaugeEquivalent A C := by
  obtain ⟨g, rfl⟩ := hAB
  obtain ⟨h, rfl⟩ := hBC
  exact ⟨Gauge.mul h g, act_mul h g A⟩

def gaugeSetoid (K : Representative) : Setoid (Connection K) where
  r := GaugeEquivalent
  iseqv := ⟨gaugeEquivalent_refl, gaugeEquivalent_symm, gaugeEquivalent_trans⟩

/-- Unbased smooth ambient orbit space. It has no singular Sobolev or ASD claim. -/
def GaugeQuotient (K : Representative) := Quotient (gaugeSetoid K)

def gaugeClass {K : Representative} (A : Connection K) : GaugeQuotient K :=
  Quotient.mk (gaugeSetoid K) A

@[simp] theorem gaugeClass_act {K : Representative} (g : Gauge K) (A : Connection K) :
    gaugeClass (act g A) = gaugeClass A :=
  (Quotient.sound (show GaugeEquivalent A (act g A) from ⟨g, rfl⟩)).symm

/-- Based and unbased quotients remain distinct, at an explicit actual point. -/
def BasedGaugeEquivalent {K : Representative} (b : Complement K)
    (A B : Connection K) : Prop := ∃ g : Gauge K, g.1 b = 1 ∧ act g A = B

def basedGaugeSetoid (K : Representative) (b : Complement K) : Setoid (Connection K) where
  r := BasedGaugeEquivalent b
  iseqv := by
    constructor
    · intro A
      exact ⟨Gauge.one K, rfl, act_one A⟩
    · intro A B h
      obtain ⟨g, hg, rfl⟩ := h
      refine ⟨Gauge.inv g, ?_, act_inv g A⟩
      change (g.1 b)⁻¹ = 1
      rw [hg, inv_one]
    · intro A B C hAB hBC
      obtain ⟨g, hg, rfl⟩ := hAB
      obtain ⟨h, hh, rfl⟩ := hBC
      refine ⟨Gauge.mul h g, ?_, act_mul h g A⟩
      change h.1 b * g.1 b = 1
      rw [hh, hg, one_mul]

def BasedGaugeQuotient (K : Representative) (b : Complement K) :=
  Quotient (basedGaugeSetoid K b)

/-- Forgetting the chosen framing uses only the inclusion of actual gauge relations. -/
def forgetBasepoint {K : Representative} (b : Complement K) :
    BasedGaugeQuotient K b → GaugeQuotient K :=
  Quotient.lift gaugeClass (by
    intro A B h
    obtain ⟨g, _, hAB⟩ := h
    exact Quotient.sound (show GaugeEquivalent A B from ⟨g, hAB⟩))

/-- The existing, genuinely constructed cutoff angular reference connection.
Its cutoff curvature is not asserted to vanish. -/
def reference (K : Representative) (omega : ℝ) : Connection K :=
  ⟨referenceConnection K omega,
    ⟨referenceConnection_mem_su2 K omega, referenceConnection_contMDiff K omega⟩⟩

/-- The actual native covariant derivative of the given smooth connection. -/
def adjointConnection {K : Representative} (A : Connection K) :
    CovariantDerivative (𝓡 3) su2 (Bundle.Trivial (Complement K) su2) :=
  complementNativeAdjointConnection K A.1 A.2.1

/-- Actual chart-independent curvature, rather than a supplied curvature predicate. -/
def curvature {K : Representative} (A : Connection K) (p : Complement K) :
    TangentSpace (𝓡 3) p →L[ℝ] TangentSpace (𝓡 3) p →L[ℝ] Matrix2 :=
  complementCurvature K A.1 p

/-- Flatness at this smooth layer means the actual curvature vanishes. -/
def IsFlat {K : Representative} (A : Connection K) : Prop :=
  ∀ p u v, curvature A p u v = 0

/-- The literal cylinder before any choice of end decay or PDE domain. -/
abbrev Cylinder (K : Representative) := ℝ × Complement K

end KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
