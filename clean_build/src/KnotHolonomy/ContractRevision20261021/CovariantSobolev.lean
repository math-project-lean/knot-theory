import KnotHolonomy.ContractRevision20261021.LocalMetricCoordinates
import KnotHolonomy.ContractRevision20261020.NativeSmoothTensorJet

/-!
E21 covariant Sobolev coordinates on the same actual tensor and connection.
Only the pointwise tangent/fiber frame selector is changed.  The countable
joint chart cover and its Borel membership partition are constructed from the
existing second-countable smooth base and actual bundle.  No new Raw field,
analytic conclusion, or nonemptiness premise is introduced.

The scalar metric norm is compared with the original intrinsic norm.  The old
possibly nonmeasurable coefficient vectors, their Lp carrier, and their graph
completion are not identified with these new carriers.
-/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix MatrixOrder
  Matrix.Norms.L2Operator InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261021.LocalMetricCoordinates
open KnotHolonomy.ContractRevision20261021.BorelTensorCoordinates
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

/- The actual differential formulas and the ambient finite L2 product retain
their original definitions.  In particular no derivative is taken of the
Borel choice of anchor. -/
export KnotHolonomy.FullContracts20261013.CovariantSobolev
  (VectorField chartMetric christoffel chartVector leviCivitaFormula
   Tensor TensorOnFields tensorRank covariantStep iteratedCovariantJet jetAt
   SmoothTensor JetIndex JetValue JetL2)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]

/-- A genuine tangent basis in the jointly selected actual chart. -/
def tangentBasis (q : M) : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) q) :=
  fixedTangentBasis F (canonicalAnchor (n := n) F (V := V) q) q
    (canonicalAnchor_mem (n := n) F (V := V) q)

variable (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)

/-- Actual orthonormalization in the selected fixed chart.  F and V remain
parameters because the tangent chart is selected jointly with the fiber chart. -/
def metricFrame (q : M) (i : Fin n) : TangentSpace (𝓡 n) q :=
  normalizedTangentFrame g q (tangentBasis F (V := V) q) i

theorem metricFrame_orthonormal (q : M) (i j : Fin n) :
    g.tensor q (metricFrame F g (V := V) q i) (metricFrame F g (V := V) q j) =
      if i = j then 1 else 0 :=
  normalizedTangentFrame_orthonormal g q (tangentBasis F (V := V) q) i j

variable {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

/-- The actual coefficient-fiber basis in the SAME selected joint chart. -/
def fiberBasis (q : M) : Module.Basis (Fin r) ℝ (V q) :=
  fixedFiberBasis F b (canonicalAnchor (n := n) F (V := V) q) q
    (canonicalAnchor_mem (n := n) F (V := V) q)

def metricFiberCoefficient (q : M) (v : V q) (i : Fin r) : ℝ :=
  normalizedFiberCoefficient (fiberBasis (n := n) F b q) v i

theorem metricFiberCoefficient_inner (q : M) (v w : V q) :
    (∑ i : Fin r, metricFiberCoefficient (n := n) F b q v i *
      metricFiberCoefficient (n := n) F b q w i) = inner ℝ v w :=
  normalizedFiberCoefficient_inner (fiberBasis (n := n) F b q) v w

/-- Coordinates of the SAME physical tensor in the selected actual frames. -/
def metricTensorCoefficient {p : ℕ} (T : Tensor (n := n) (V := V) p) (q : M) :
    EuclideanSpace ℝ ((Fin p → Fin n) × Fin r) :=
  normalizedTensorCoefficient g q (tangentBasis F (V := V) q)
    (fiberBasis (n := n) F b q) (T q)

theorem metricTensorCoefficient_norm_eq_original {p : ℕ}
    (T : Tensor (n := n) (V := V) p) (q : M) :
    ‖metricTensorCoefficient F g b T q‖ =
      ‖KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.weightedTensor
        F g b (fun _ => 1) T q‖ :=
  normalizedTensorCoefficient_norm_eq_original F g b T q _ _

/-- Weight is applied exactly once to the physical tensor coefficients. -/
def weightedTensorCoefficients {p : ℕ} (weight : M → ℝ)
    (T : Tensor (n := n) (V := V) p) (q : M) :
    EuclideanSpace ℝ ((Fin p → Fin n) × Fin r) :=
  weight q • metricTensorCoefficient F g b T q

theorem weightedTensorCoefficients_norm_eq_original {p : ℕ}
    (weight : M → ℝ) (T : Tensor (n := n) (V := V) p) (q : M) :
    ‖weightedTensorCoefficients F g b weight T q‖ =
      ‖KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.weightedTensor
        F g b weight T q‖ := by
  have hw : KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.weightedTensor
      F g b weight T q = weight q •
        KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.weightedTensor
          F g b (fun _ => 1) T q := by
    ext index
    simp [KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.weightedTensor]
  rw [hw, weightedTensorCoefficients, norm_smul, norm_smul,
    metricTensorCoefficient_norm_eq_original]


/-- The original jetAt is evaluated on the new actual metric frames.
The chosen chart is never differentiated; the original physical tensor is. -/
def weightedJet {p : ℕ} (weight : M → ℝ)
    (a : Tensor (n := n) (V := V) p) (k : ℕ) :
    M → JetValue (n := n) (r := r) p k := fun q =>
  WithLp.toLp 2 fun index => weight q * metricFiberCoefficient (n := n) F b q
    (jetAt F g A a k q (fun j => metricFrame F g (V := V) q (index.1 j))) index.2

/-- Existing native tensoriality supplies the very same jet tensor at every
order.  Smoothness of the actual native connection is the geometric premise;
tensoriality is derived, not supplied as a new analytic assumption. -/
theorem weightedJet_eq_nativeSmoothTensorJet [T2Space M]
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    {p : ℕ} (weight : M → ℝ) (a : Tensor (n := n) (V := V) p)
    (ha : SmoothTensor F a) (k : ℕ) :
    weightedJet F g A b weight a k =
      weightedTensorCoefficients F g b weight
        (nativeSmoothTensorJet F b g A hA a ha k).val := by
  funext q
  ext index
  change weight q * metricFiberCoefficient (n := n) F b q
      (jetAt F g A a k q
        (fun j => metricFrame F g (V := V) q (index.1 j))) index.2 =
    weight q * metricFiberCoefficient (n := n) F b q
      ((nativeSmoothTensorJet F b g A hA a ha k).val q
        (fun j => metricFrame F g (V := V) q (index.1 j))) index.2
  rw [nativeSmoothTensorJet_eq_jetAt]

/-- Exact scalar jet-norm agreement.  No equality or measurability of the
old selected coefficient functions, and no old/new Lp equivalence, is claimed. -/
theorem weightedJet_norm_eq_original [T2Space M]
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    {p : ℕ} (weight : M → ℝ) (a : Tensor (n := n) (V := V) p)
    (ha : SmoothTensor F a) (k : ℕ) (q : M) :
    ‖weightedJet F g A b weight a k q‖ =
      ‖KnotHolonomy.FullContracts20261013.CovariantSobolev.weightedJet
        F g A b weight a k q‖ := by
  have hold :
      KnotHolonomy.FullContracts20261013.CovariantSobolev.weightedJet
          F g A b weight a k =
        KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.weightedTensor
          F g b weight (nativeSmoothTensorJet F b g A hA a ha k).val := by
    funext x
    ext index
    change weight x *
        KnotHolonomy.FullContracts20261013.CovariantSobolev.metricFiberCoefficient
          F b x (jetAt F g A a k x
            (fun j => KnotHolonomy.FullContracts20261013.CovariantSobolev.metricFrame
              g x (index.1 j))) index.2 =
      weight x *
        KnotHolonomy.FullContracts20261013.CovariantSobolev.metricFiberCoefficient
          F b x ((nativeSmoothTensorJet F b g A hA a ha k).val x
            (fun j => KnotHolonomy.FullContracts20261013.CovariantSobolev.metricFrame
              g x (index.1 j))) index.2
    rw [nativeSmoothTensorJet_eq_jetAt]
  rw [weightedJet_eq_nativeSmoothTensorJet F g A b hA weight a ha k,
    weightedTensorCoefficients_norm_eq_original, hold]

variable [MeasurableSpace M] (μ : Measure M) (weight : M → ℝ) (p k : ℕ)

/-- Smooth physical tensors admitted by the NEW Borel selected coefficients.
No support restriction near the divisor or the ends is introduced. -/
def SmoothFiniteNormCore :=
  {a : Tensor (n := n) (V := V) p // SmoothTensor F a ∧
    ∀ j : Fin (k + 1), MemLp (weightedJet F g A b weight a j.val) 2 μ}

def jetLpMap (a : SmoothFiniteNormCore F g A b μ weight p k) :
    JetL2 (n := n) (r := r) μ p k :=
  WithLp.toLp 2 fun j => (a.property.2 j).toLp
    (weightedJet F g A b weight a.val j.val)

def sobolevNorm (a : SmoothFiniteNormCore F g A b μ weight p k) : ℝ :=
  ‖jetLpMap F g A b μ weight p k a‖

instance corePseudoMetric :
    PseudoMetricSpace (SmoothFiniteNormCore F g A b μ weight p k) :=
  PseudoMetricSpace.induced (jetLpMap F g A b μ weight p k) inferInstance

/-- Separated Cauchy completion of the new selected-coordinate smooth core. -/
abbrev SmoothCoreCompletion :=
  UniformSpace.Completion (SmoothFiniteNormCore F g A b μ weight p k)

/-- Concrete closure inside the unchanged finite product of actual L2 spaces.
Maximal weak identification and closed-graph realization remain theorem duties. -/
abbrev SobolevJetClosure :=
  ↥(closure (Set.range (jetLpMap F g A b μ weight p k)))

#print axioms metricFrame_orthonormal
#print axioms metricFiberCoefficient_inner
#print axioms metricTensorCoefficient_norm_eq_original
#print axioms weightedTensorCoefficients_norm_eq_original
#print axioms weightedJet_eq_nativeSmoothTensorJet
#print axioms weightedJet_norm_eq_original

end KnotHolonomy.ContractRevision20261021.CovariantSobolev

