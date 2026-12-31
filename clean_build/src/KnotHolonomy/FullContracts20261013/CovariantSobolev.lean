import KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.MetricSpace.Completion

/-!
Actual higher covariant jets and a smooth-core Sobolev completion candidate.
The spatial derivative uses the Levi-Civita Christoffel formula of the GIVEN
metric, and the coefficient derivative uses the GIVEN native bundle connection.
No jet family, norm, topology or Sobolev space is supplied as arbitrary data.

This is a candidate completion of all smooth finite-norm tensors, WITHOUT a
compact-support-away-from-the-divisor restriction. Identification with the
maximal local-weak Sobolev domain of KM is a separate density/weak-jet theorem.
For the rational orbifold convention of Imori 2.1, smoothness must instead
be imposed on the actual finite-cover orbifold lifts across the divisor.
That core is not identified with this punctured-smooth core here.
The formula-to-native-tensor and metric-norm identifications are also explicit
obligations; this file does not assert that those results are already proved.
-/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold Matrix MatrixOrder Matrix.Norms.L2Operator
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

abbrev VectorField := (x : M) → TangentSpace (𝓡 n) x

/-- Coordinate metric coefficients in one fixed actual manifold chart. -/
def chartMetric (g : SmoothMetric (n := n) M) (a : M) (z : Model n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => g.tensor ((extChartAt (𝓡 n) a).symm z)
    (chartFrame a z i) (chartFrame a z j)

/-- Actual Christoffel formula, with all derivatives taken in this fixed chart. -/
def christoffel (g : SmoothMetric (n := n) M) (a : M) (z : Model n)
    (out i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin n, (chartMetric g a z)⁻¹ out l *
    (fderiv ℝ (fun y => chartMetric g a y l j) z
        (EuclideanSpace.basisFun (Fin n) ℝ i) +
     fderiv ℝ (fun y => chartMetric g a y i l) z
        (EuclideanSpace.basisFun (Fin n) ℝ j) -
     fderiv ℝ (fun y => chartMetric g a y i j) z
        (EuclideanSpace.basisFun (Fin n) ℝ l))

/-- Push-forward of an actual vector field by the fixed chart. -/
def chartVector (a : M) (X : VectorField (n := n) (M := M)) (z : Model n) : Model n :=
  let q := (extChartAt (𝓡 n) a).symm z
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((extChartAt (𝓡 n) a) q))
    (mfderiv (𝓡 n) 𝓘(ℝ, Model n) (extChartAt (𝓡 n) a) q (X q))

/-- Levi-Civita formula on the original tangent fibers. Its compatibility,
locality and equality to a bundled Levi-Civita connection are outputs. -/
def leviCivitaFormula (g : SmoothMetric (n := n) M)
    (Y X : VectorField (n := n) (M := M)) : VectorField (n := n) (M := M) := fun q =>
  let z := (extChartAt (𝓡 n) q) q
  let x := chartVector q X z
  let y := chartVector q Y z
  ∑ out : Fin n,
    ((fderiv ℝ (chartVector q Y) z x) out +
      ∑ i : Fin n, ∑ j : Fin n, christoffel g q z out i j * x i * y j) •
      chartFrame q z out

/-- The native tangent bundle trivialization fixes only a computational frame. -/
def tangentCoordinates (q : M) : TangentSpace (𝓡 n) q ≃L[ℝ] Model n :=
  (trivializationAt (Model n) (TangentSpace (𝓡 n)) q).continuousLinearEquivAt ℝ q
    (mem_baseSet_trivializationAt _ _ q)

def tangentFrame (q : M) (i : Fin n) : TangentSpace (𝓡 n) q :=
  (tangentCoordinates q).symm (EuclideanSpace.basisFun (Fin n) ℝ i)

def metricGram (g : SmoothMetric (n := n) M) (q : M) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => g.tensor q (tangentFrame q i) (tangentFrame q j)

/-- Inverse square root of the actual positive metric Gram matrix. This is an
explicit orthonormalization formula, not an assumed orthonormal frame. -/
def metricFrame (g : SmoothMetric (n := n) M) (q : M) (i : Fin n) :
    TangentSpace (𝓡 n) q :=
  ∑ j : Fin n, ((CFC.sqrt (metricGram g q))⁻¹ j i) • tangentFrame q j

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]

abbrev Tensor (p : ℕ) := (x : M) →
  ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) x) (V x)
abbrev TensorOnFields (p : ℕ) :=
  (Fin p → VectorField (n := n) (M := M)) → (x : M) → V x

/-- Prepending one derivative slot avoids any implicit identification of ranks. -/
def tensorRank (p : ℕ) : ℕ → ℕ
  | 0 => p
  | k + 1 => tensorRank p k + 1

variable (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)

/-- The actual induced covariant derivative on a coefficient-valued covariant
tensor: differentiate its value and subtract one LC correction per old slot. -/
def covariantStep (r : ℕ) (T : TensorOnFields (n := n) (V := V) r) :
    TensorOnFields (n := n) (V := V) (r + 1) := fun X q =>
  let tail : Fin r → VectorField (n := n) (M := M) := fun i => X i.succ
  A (T tail) q (X 0 q) -
    ∑ i : Fin r, T (Function.update tail i (leviCivitaFormula g (tail i) (X 0))) q

/-- Literal iteration of the previous native formula; jets are not input fields. -/
def iteratedCovariantJet {p : ℕ} (a : Tensor (n := n) (V := V) p) :
    (k : ℕ) → TensorOnFields (n := n) (V := V) (tensorRank p k)
  | 0 => fun X q => a q (fun i => X i q)
  | k + 1 => covariantStep F g A (tensorRank p k) (iteratedCovariantJet a k)

/-- Pointwise evaluation uses the standard native local extension of each
argument. Tensorial independence of this extension remains an explicit theorem. -/
def jetAt {p : ℕ} (a : Tensor (n := n) (V := V) p) (k : ℕ) (q : M)
    (v : Fin (tensorRank p k) → TangentSpace (𝓡 n) q) : V q :=
  iteratedCovariantJet F g A a k (fun i => FiberBundle.extend (Model n) (v i)) q

def fiberCoordinates (q : M) : V q ≃L[ℝ] F :=
  (trivializationAt F V q).continuousLinearEquivAt ℝ q
    (mem_baseSet_trivializationAt _ _ q)

variable {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

/-- The actual bundle metric, expressed in the native local frame. -/
def fiberGram (q : M) : Matrix (Fin r) (Fin r) ℝ := fun i j =>
  inner ℝ ((fiberCoordinates F (V := V) q).symm (b i)) ((fiberCoordinates F (V := V) q).symm (b j))

/-- Square-root metric coordinates preserve the actual fiber inner product;
the corresponding identity is an output, not an assumed analytic estimate. -/
def metricFiberCoefficient (q : M) (v : V q) (i : Fin r) : ℝ :=
  ∑ j : Fin r, CFC.sqrt (fiberGram F (V := V) b q) i j * b.repr (fiberCoordinates F (V := V) q v) j

abbrev JetIndex (p k : ℕ) := (Fin (tensorRank p k) → Fin n) × Fin r
abbrev JetValue (p k : ℕ) := EuclideanSpace ℝ (JetIndex (n := n) (r := r) p k)

/-- Weight multiplies the tensor before L2 integration. For a prescribed end
weight exp(epsilon h), pass that exact function; radial weights are not inserted. -/
def weightedJet {p : ℕ} (weight : M → ℝ) (a : Tensor (n := n) (V := V) p) (k : ℕ) :
    M → JetValue (n := n) (r := r) p k := fun q =>
  WithLp.toLp 2 fun index => weight q * metricFiberCoefficient F b q
    (jetAt F g A a k q (fun j => metricFrame g q (index.1 j))) index.2

/-- Smoothness of the original tensor in actual manifold and bundle charts. -/
def SmoothTensor {p : ℕ} (a : Tensor (n := n) (V := V) p) : Prop :=
  ∀ (q : M) (index : Fin p → Fin n),
    ContDiffOn ℝ ∞ (fun z : Model n =>
      (trivializationAt F V q
        ⟨(extChartAt (𝓡 n) q).symm z,
          a ((extChartAt (𝓡 n) q).symm z) (fun j => chartFrame q z (index j))⟩).2)
      ((extChartAt (𝓡 n) q).target ∩
        (extChartAt (𝓡 n) q).symm ⁻¹' (trivializationAt F V q).baseSet)

variable [MeasurableSpace M] (μ : Measure M) (weight : M → ℝ) (p k : ℕ)

/-- All smooth tensors with finite actual jet L2 norms. No support condition
near a divisor or at an end is silently imposed. -/
def SmoothFiniteNormCore :=
  {a : Tensor (n := n) (V := V) p // SmoothTensor F a ∧
    ∀ j : Fin (k + 1), MemLp (weightedJet F g A b weight a j.val) 2 μ}

abbrev JetL2 := PiLp 2 (fun j : Fin (k + 1) =>
  MeasureTheory.Lp (JetValue (n := n) (r := r) p j.val) 2 μ)

def jetLpMap (a : SmoothFiniteNormCore F g A b μ weight p k) :
    JetL2 (n := n) (r := r) μ p k :=
  WithLp.toLp 2 fun j => (a.property.2 j).toLp
    (weightedJet F g A b weight a.val j.val)

/-- The candidate norm is the literal finite sum-of-squares L2 jet norm. -/
def sobolevNorm (a : SmoothFiniteNormCore F g A b μ weight p k) : ℝ :=
  ‖jetLpMap F g A b μ weight p k a‖

/-- Pulling back the genuine jet L2 metric proves all pseudometric laws, without
assuming tensor linearity, an analytic estimate, or injectivity of smooth jets. -/
instance corePseudoMetric :
    PseudoMetricSpace (SmoothFiniteNormCore F g A b μ weight p k) :=
  PseudoMetricSpace.induced (jetLpMap F g A b μ weight p k) inferInstance

/-- Genuine separated Cauchy completion of the prescribed smooth finite-norm
core. Identification with maximal local-weak Sobolev sections is NOT asserted. -/
abbrev SmoothCoreCompletion :=
  UniformSpace.Completion (SmoothFiniteNormCore F g A b μ weight p k)

/-- Equivalent concrete candidate carrier inside the complete L2 jet product.
Linearity and agreement with maximal weak derivatives remain output duties. -/
abbrev SobolevJetClosure :=
  ↥(closure (Set.range (jetLpMap F g A b μ weight p k)))

end KnotHolonomy.FullContracts20261013.CovariantSobolev