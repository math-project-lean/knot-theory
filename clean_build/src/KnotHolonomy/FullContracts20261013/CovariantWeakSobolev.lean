import KnotHolonomy.FullContracts20261013.CovariantSobolev
import Mathlib.Topology.Algebra.Support

/-!
Literal maximal local-weak covariant Sobolev jets. The weak derivative is fixed
by integration by parts in actual manifold/bundle charts. Its zero-order terms
are computed from the native connection and the metric Christoffel formula.
The jet fields are existential weak derivative witnesses, not arbitrary input
fields or an assumed derivative relation. No density or elliptic theorem is
required to define this domain. For Imori 2.1 this is a comparison domain:
an equality with completion of actual orbifold-smooth lifted sections remains
a separate theorem. The orbifold core itself is not defined in these files.
-/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold Matrix MatrixOrder Matrix.Norms.L2Operator
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

/-- The intersection on which both actual charts are valid. -/
def chartDomain (q : M) : Set (Model n) :=
  (extChartAt (𝓡 n) q).target ∩
    (extChartAt (𝓡 n) q).symm ⁻¹' (trivializationAt F V q).baseSet

/-- Coefficient of the literal tensor, rather than of a separately supplied
function, in the native chart frame and native bundle frame. -/
def tensorCoefficient {p : ℕ} (a : Tensor (n := n) (V := V) p) (q : M)
    (index : Fin p → Fin n) (l : Fin r) (z : Model n) : ℝ :=
  b.repr ((trivializationAt F V q
    ⟨(extChartAt (𝓡 n) q).symm z,
      a ((extChartAt (𝓡 n) q).symm z) (fun j => chartFrame q z (index j))⟩).2) l

/-- The actual local frame section; only its germ within chartDomain is used. -/
def frameSection (q : M) (l : Fin r) : (x : M) → V x :=
  fun x => (trivializationAt F V q).symm x (b l)

/-- Actual native-connection coefficients, obtained by differentiating its
local bundle frame with A. No coefficient array is supplied independently. -/
def connectionCoefficient (q : M) (i : Fin n) (out input : Fin r)
    (z : Model n) : ℝ :=
  let x := (extChartAt (𝓡 n) q).symm z
  b.repr ((trivializationAt F V q
    ⟨x, A (frameSection F b q input) x (chartFrame q z i)⟩).2) out

/-- Local L2 on every compact subset of the actual coordinate domain. -/
def LocallyL2 (U : Set (Model n)) (f : Model n → ℝ) : Prop :=
  ∀ C : Set (Model n), IsCompact C → C ⊆ U → MemLp f 2 (volume.restrict C)

/-- The corrected coefficient which must be the distributional partial
 derivative: D_i a minus A_i a plus one Christoffel term per tensor slot. -/
def weakPartialCoefficient {p : ℕ} (a : Tensor (n := n) (V := V) p)
    (da : Tensor (n := n) (V := V) (p + 1)) (q : M) (i : Fin n)
    (index : Fin p → Fin n) (out : Fin r) (z : Model n) : ℝ :=
  tensorCoefficient F b da q (Fin.cases i index) out z -
    (∑ input : Fin r, connectionCoefficient F A b q i out input z *
      tensorCoefficient F b a q index input z) +
    ∑ slot : Fin p, ∑ j : Fin n,
      christoffel g q z j i (index slot) *
        tensorCoefficient F b a q (Function.update index slot j) out z

/-- Literal local weak derivative. Tests are globally smooth compactly
supported scalar functions whose support lies inside both native charts.
No boundary condition or vanishing near a divisor is imposed on a or da. -/
def WeakCovariantDerivative {p : ℕ} (a : Tensor (n := n) (V := V) p)
    (da : Tensor (n := n) (V := V) (p + 1)) : Prop :=
  (∀ (q : M) (index : Fin p → Fin n) (l : Fin r),
    LocallyL2 (chartDomain (n := n) F (V := V) q) (tensorCoefficient F b a q index l)) ∧
  (∀ (q : M) (index : Fin (p + 1) → Fin n) (l : Fin r),
    LocallyL2 (chartDomain (n := n) F (V := V) q) (tensorCoefficient F b da q index l)) ∧
  ∀ (q : M) (i : Fin n) (index : Fin p → Fin n) (l : Fin r)
    (test : Model n → ℝ),
    ContDiff ℝ ∞ test → HasCompactSupport test →
    tsupport test ⊆ chartDomain (n := n) F (V := V) q →
      (∫ z, weakPartialCoefficient F g A b a da q i index l z * test z) =
        -(∫ z, tensorCoefficient F b a q index l z *
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ i))

/-- Pointwise metric-adjusted coefficients of a weak tensor witness. Unlike
weightedJet, this does not differentiate a nonsmooth representative with fderiv. -/
def weightedTensor {p : ℕ} (weight : M → ℝ) (a : Tensor (n := n) (V := V) p) :
    M → EuclideanSpace ℝ ((Fin p → Fin n) × Fin r) := fun q =>
  WithLp.toLp 2 fun index => weight q * metricFiberCoefficient F b q
    (a q (fun j => metricFrame g q (index.1 j))) index.2

variable [MeasurableSpace M] (μ : Measure M) (weight : M → ℝ) (p k : ℕ)

/-- Every derivative order is an actual covariant tensor on the same bundle. -/
abbrev WeakJetFamily := (j : Fin (k + 1)) → Tensor (n := n) (V := V) (tensorRank p j.val)

/-- The precise native weak-jet relation and finite-energy requirement. -/
def IsWeakJet (J : WeakJetFamily (n := n) (V := V) p k) : Prop :=
  (∀ (q : M) (index : Fin p → Fin n) (l : Fin r),
    LocallyL2 (chartDomain (n := n) F (V := V) q) (tensorCoefficient F b (J 0) q index l)) ∧
  (∀ j : Fin k, WeakCovariantDerivative F g A b (J j.castSucc) (J j.succ)) ∧
  ∀ j : Fin (k + 1), MemLp (weightedTensor F g b weight (J j)) 2 μ

/-- Witness subtype, with no analytic conclusion made into an input field. -/
def WeakJetWitness := {J : WeakJetFamily (n := n) (V := V) p k // IsWeakJet F g A b μ weight p k J}

/-- Map a genuine weak-jet witness to its metric-weighted L2 equivalence class. -/
def weakJetLpMap (J : WeakJetWitness F g A b μ weight p k) :
    JetL2 (n := n) (r := r) μ p k :=
  WithLp.toLp 2 fun j => (J.property.2.2 j).toLp
    (weightedTensor F g b weight (J.val j))

/-- Exact maximal weak Sobolev graph in the finite L2 jet product. Taking this
image removes duplicate representatives using the actual Lp a.e. quotient. -/
def MaximalWeakJetSet : Set (JetL2 (n := n) (r := r) μ p k) :=
  Set.range (weakJetLpMap F g A b μ weight p k)

/-- The actual maximal weak-jet carrier. It inherits its metric and topology
from the concrete jet product; closedness/completeness/linearity are outputs. -/
abbrev MaximalWeakSobolev := ↥(MaximalWeakJetSet F g A b μ weight p k)

/-- Same-space exact density/identification target. This is deliberately a
proposition to prove, rather than an assumption used to define the carrier. -/
def SmoothDensityGoal : Prop :=
  closure (Set.range (jetLpMap F g A b μ weight p k)) =
    MaximalWeakJetSet F g A b μ weight p k

/-- Distinct jet classes with the same physical zero jet must coincide.
This output is needed before identifying the graph carrier with sections alone. -/
def ZeroJetUniquenessGoal : Prop :=
  ∀ u v : MaximalWeakSobolev F g A b μ weight p k,
    u.val 0 = v.val 0 → u = v

/-- These actual analytic properties remain theorem outputs on a fixed domain. -/
def ClosedGraphGoal : Prop := IsClosed (MaximalWeakJetSet F g A b μ weight p k)


/-- Exact native tensoriality obligation for the explicitly iterated smooth jet. -/
def NativeTensorialityGoal : Prop :=
  ∀ (a : Tensor (n := n) (V := V) p), SmoothTensor F a →
    ∀ j : ℕ, ∃ T : Tensor (n := n) (V := V) (tensorRank p j),
      ∀ (q : M) (v : Fin (tensorRank p j) → TangentSpace (𝓡 n) q),
        T q v = jetAt F g A a j q v

/-- The actual inverse-Gram square-root frame is orthonormal for this metric. -/
def MetricFrameIdentityGoal : Prop :=
  ∀ (q : M) (i j : Fin n),
    g.tensor q (metricFrame g q i) (metricFrame g q j) = if i = j then 1 else 0

/-- Exact norm identity with the supplied native bundle's actual inner product. -/
def FiberMetricIdentityGoal : Prop :=
  ∀ (q : M) (v : V q),
    (∑ i : Fin r, (metricFiberCoefficient F b q v i) ^ 2) = inner ℝ v v

/-- Scalar multiplication of the literal native tensor before differentiation. -/
def rescaleTensor (phi : M → ℝ) (a : Tensor (n := n) (V := V) p) :
    Tensor (n := n) (V := V) p := fun q => phi q • a q

/-- Exact Imori end-rescaling convention at the smooth-candidate level:
the differentiated variable is phi inverse times u. This does not identify
the punctured-smooth candidate with the as-yet unconstructed orbifold core. -/
def RescaledSmoothCore (phi : M → ℝ) :=
  {u : Tensor (n := n) (V := V) p //
    SmoothTensor F (rescaleTensor p (fun q => (phi q)⁻¹) u) ∧
    ∀ j : Fin (k + 1), MemLp
      (weightedJet F g A b (fun _ => 1)
        (rescaleTensor p (fun q => (phi q)⁻¹) u) j.val) 2 μ}

def rescaledJetLpMap (phi : M → ℝ) (u : RescaledSmoothCore F g A b μ p k phi) :
    JetL2 (n := n) (r := r) μ p k :=
  WithLp.toLp 2 fun j => (u.property.2 j).toLp
    (weightedJet F g A b (fun _ => 1)
      (rescaleTensor p (fun q => (phi q)⁻¹) u.val) j.val)

instance rescaledCorePseudoMetric (phi : M → ℝ) :
    PseudoMetricSpace (RescaledSmoothCore F g A b μ p k phi) :=
  PseudoMetricSpace.induced (rescaledJetLpMap F g A b μ p k phi) inferInstance

abbrev RescaledSmoothCompletion (phi : M → ℝ) :=
  UniformSpace.Completion (RescaledSmoothCore F g A b μ p k phi)

/-- Literal physical section criterion for the maximal-weak comparison domain.
All unweighted weak derivatives are derivatives of phi inverse times u, rather
than phi inverse times a weak derivative of u. -/
def RescaledMaximalWeakSection (phi : M → ℝ) (u : Tensor (n := n) (V := V) p) : Prop :=
  ∃ J : WeakJetWitness F g A b μ (fun _ => 1) p k,
    J.val 0 = rescaleTensor p (fun q => (phi q)⁻¹) u
end KnotHolonomy.FullContracts20261013.CovariantWeakSobolev