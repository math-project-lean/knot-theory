import KnotHolonomy.ContractRevision20261021.CovariantSobolev

/-!
E21 maximal local-weak covariant jets on the SAME physical tensor bundle.
Local charts, native connection coefficients, test functions, and distributional
integration-by-parts equations are exactly the original definitions.  Only the
global coefficient map used by MemLp/toLp is replaced by the jointly selected
Borel metric coefficients from E21.CovariantSobolev.

The original end-rescaling convention is preserved: the differentiated variable
is phi⁻¹ u and its jet norm has core weight 1.  This file supplies no density,
closedness, realization, Fredholm, index, or physical-number conclusion as input.
-/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix MatrixOrder
  Matrix.Norms.L2Operator
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261021.CovariantSobolev

/- These are the original local weak derivative and physical rescaling,
including the original metric Christoffel and native connection formulas. -/
export KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
  (chartDomain tensorCoefficient frameSection connectionCoefficient LocallyL2
   weakPartialCoefficient WeakCovariantDerivative NativeTensorialityGoal rescaleTensor)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

/-- Coefficients of an actual weak tensor witness in the new joint frames.
No fderiv is applied to a nonsmooth witness or to the selected anchor. -/
abbrev weightedTensor {p : ℕ} (weight : M → ℝ)
    (a : Tensor (n := n) (V := V) p) :
    M → EuclideanSpace ℝ ((Fin p → Fin n) × Fin r) :=
  weightedTensorCoefficients F g b weight a

/-- The same physical tensor has the original scalar intrinsic norm.  The old
coefficient vector and its potentially nonmeasurable carrier remain distinct. -/
theorem weightedTensor_norm_eq_original {p : ℕ} (weight : M → ℝ)
    (a : Tensor (n := n) (V := V) p) (q : M) :
    ‖weightedTensor F g b weight a q‖ =
      ‖KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.weightedTensor
        F g b weight a q‖ :=
  weightedTensorCoefficients_norm_eq_original F g b weight a q

/-- Actual normalized tangent-frame identity for the new joint selector. -/
def MetricFrameIdentityGoal : Prop :=
  ∀ (q : M) (i j : Fin n),
    g.tensor q (metricFrame F g (V := V) q i) (metricFrame F g (V := V) q j) =
      if i = j then 1 else 0

theorem metricFrameIdentity : MetricFrameIdentityGoal F g (V := V) :=
  metricFrame_orthonormal F g

/-- Actual coefficient-fiber inner product, with no model orthonormality
assumption on the supplied finite basis b. -/
def FiberMetricIdentityGoal : Prop :=
  ∀ (q : M) (v : V q),
    (∑ i : Fin r, (metricFiberCoefficient (n := n) F b q v i)^2) = inner ℝ v v

theorem fiberMetricIdentity : FiberMetricIdentityGoal (n := n) F b (V := V) := by
  intro q v
  simpa only [pow_two] using metricFiberCoefficient_inner (n := n) F b q v v

variable [MeasurableSpace M] (μ : Measure M) (weight : M → ℝ) (p k : ℕ)

/-- Every order is an actual covariant tensor on the same original bundle. -/
abbrev WeakJetFamily :=
  (j : Fin (k + 1)) → Tensor (n := n) (V := V) (tensorRank p j.val)

/-- Original local weak derivative equations, new global L2 coefficients. -/
def IsWeakJet (J : WeakJetFamily (n := n) (V := V) p k) : Prop :=
  (∀ (q : M) (index : Fin p → Fin n) (l : Fin r),
    LocallyL2 (chartDomain (n := n) F (V := V) q)
      (tensorCoefficient F b (J 0) q index l)) ∧
  (∀ j : Fin k, WeakCovariantDerivative F g A b (J j.castSucc) (J j.succ)) ∧
  ∀ j : Fin (k + 1), MemLp (weightedTensor F g b weight (J j)) 2 μ

/-- Witness subtype for the same local physical equations and new coefficients. -/
def WeakJetWitness :=
  {J : WeakJetFamily (n := n) (V := V) p k // IsWeakJet F g A b μ weight p k J}

def weakJetLpMap (J : WeakJetWitness F g A b μ weight p k) :
    JetL2 (n := n) (r := r) μ p k :=
  WithLp.toLp 2 fun j => (J.property.2.2 j).toLp
    (weightedTensor F g b weight (J.val j))

def MaximalWeakJetSet : Set (JetL2 (n := n) (r := r) μ p k) :=
  Set.range (weakJetLpMap F g A b μ weight p k)

abbrev MaximalWeakSobolev := ↥(MaximalWeakJetSet F g A b μ weight p k)

/-- Equality of the new smooth-core closure and new maximal weak graph.
This remains an output proposition; it is not an admission assumption. -/
def SmoothDensityGoal : Prop :=
  closure (Set.range (jetLpMap F g A b μ weight p k)) =
    MaximalWeakJetSet F g A b μ weight p k

def ZeroJetUniquenessGoal : Prop :=
  ∀ u v : MaximalWeakSobolev F g A b μ weight p k,
    u.val 0 = v.val 0 → u = v

def ClosedGraphGoal : Prop :=
  IsClosed (MaximalWeakJetSet F g A b μ weight p k)

/-- The rescaled physical section is phi⁻¹ u BEFORE differentiation.  Each
jet is measured with weight 1, exactly as in the original Imori convention. -/
def RescaledSmoothCore (phi : M → ℝ) :=
  {u : Tensor (n := n) (V := V) p //
    SmoothTensor F (rescaleTensor p (fun q => (phi q)⁻¹) u) ∧
    ∀ j : Fin (k + 1), MemLp
      (weightedJet F g A b (fun _ => 1)
        (rescaleTensor p (fun q => (phi q)⁻¹) u) j.val) 2 μ}

def rescaledJetLpMap (phi : M → ℝ)
    (u : RescaledSmoothCore F g A b μ p k phi) :
    JetL2 (n := n) (r := r) μ p k :=
  WithLp.toLp 2 fun j => (u.property.2 j).toLp
    (weightedJet F g A b (fun _ => 1)
      (rescaleTensor p (fun q => (phi q)⁻¹) u.val) j.val)

instance rescaledCorePseudoMetric (phi : M → ℝ) :
    PseudoMetricSpace (RescaledSmoothCore F g A b μ p k phi) :=
  PseudoMetricSpace.induced (rescaledJetLpMap F g A b μ p k phi) inferInstance

abbrev RescaledSmoothCompletion (phi : M → ℝ) :=
  UniformSpace.Completion (RescaledSmoothCore F g A b μ p k phi)

/-- Same physical zero jet: u is rescaled once, and the witness is unweighted. -/
def RescaledMaximalWeakSection (phi : M → ℝ)
    (u : Tensor (n := n) (V := V) p) : Prop :=
  ∃ J : WeakJetWitness F g A b μ (fun _ => 1) p k,
    J.val 0 = rescaleTensor p (fun q => (phi q)⁻¹) u

/-- The unchanged local weak derivative relation is literal definitional equality. -/
theorem weakCovariantDerivative_unchanged {p : ℕ}
    (a : Tensor (n := n) (V := V) p)
    (da : Tensor (n := n) (V := V) (p + 1)) :
    WeakCovariantDerivative F g A b a da ↔
      KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.WeakCovariantDerivative
        F g A b a da := Iff.rfl

#print axioms weightedTensor_norm_eq_original
#print axioms metricFrameIdentity
#print axioms fiberMetricIdentity
#print axioms weakCovariantDerivative_unchanged

end KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev

