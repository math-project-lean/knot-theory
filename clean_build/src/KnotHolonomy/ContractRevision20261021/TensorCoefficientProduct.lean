import KnotHolonomy.ContractRevision20261021.TensorReconstruction
import KnotHolonomy.ContractRevision20261021.ASDDomains
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeTensorCommutator

/-!
SOURCE-ONLY E21 DRAFT. A product at each actual point is transported through
the actual fiber coefficient equivalence and its inverse. Its coefficient
formula may depend on that point. Only continuity in its finite coefficient
arguments is asserted; no joint measurability, frame Lie-equivariance, or
global L2 multiplication bound is inferred. The physical tensors are unchanged.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.TensorCoefficientProduct
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.TensorReconstruction
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

section Generic
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {dim : ℕ} (basis : Module.Basis (Fin dim) ℝ F)

/-- The same actual bilinear fiber operation, in the chosen actual coordinates. -/
def fiberProductCoefficient (q : M) (B : V q →L[ℝ] V q →L[ℝ] V q)
    (a b : Fin dim → ℝ) : Fin dim → ℝ :=
  metricFiberEquiv (n := n) (V := V) F basis q
    (B ((metricFiberEquiv (n := n) (V := V) F basis q).symm a)
      ((metricFiberEquiv (n := n) (V := V) F basis q).symm b))

theorem fiberProductCoefficient_continuous (q : M)
    (B : V q →L[ℝ] V q →L[ℝ] V q) :
    Continuous (fun x : (Fin dim → ℝ) × (Fin dim → ℝ) =>
      fiberProductCoefficient (n := n) (V := V) F basis q B x.1 x.2) := by
  let e := metricFiberEquiv (n := n) (V := V) F basis q
  letI : FiniteDimensional ℝ (V q) :=
    FiniteDimensional.of_injective e.toLinearMap e.injective
  have he : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  have hi : Continuous e.symm := e.symm.toLinearMap.continuous_of_finiteDimensional
  exact he.comp ((B.cont.comp (hi.comp continuous_fst)).clm_apply
    (hi.comp continuous_snd))

def tensorProductCoefficient (q : M) (B : V q →L[ℝ] V q →L[ℝ] V q)
    (p r : ℕ)
    (a : EuclideanSpace ℝ ((Fin p → Fin n) × Fin dim))
    (b : EuclideanSpace ℝ ((Fin r → Fin n) × Fin dim)) :
    EuclideanSpace ℝ ((Fin (p+r) → Fin n) × Fin dim) :=
  WithLp.toLp 2 fun index => fiberProductCoefficient (n := n) (V := V) F basis q B
    (fun out => a ((fun i => index.1 (Fin.castAdd r i)),out))
    (fun out => b ((fun i => index.1 (Fin.natAdd p i)),out)) index.2

theorem tensorProductCoefficient_continuous (q : M)
    (B : V q →L[ℝ] V q →L[ℝ] V q) (p r : ℕ) :
    Continuous (fun x : EuclideanSpace ℝ ((Fin p → Fin n) × Fin dim) ×
      EuclideanSpace ℝ ((Fin r → Fin n) × Fin dim) =>
      tensorProductCoefficient (n := n) (V := V) F basis q B p r x.1 x.2) := by
  unfold tensorProductCoefficient
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro index
  have hleft : Continuous (fun x : EuclideanSpace ℝ ((Fin p → Fin n) × Fin dim) ×
      EuclideanSpace ℝ ((Fin r → Fin n) × Fin dim) =>
      fun out => x.1 ((fun i => index.1 (Fin.castAdd r i)),out)) := by fun_prop
  have hright : Continuous (fun x : EuclideanSpace ℝ ((Fin p → Fin n) × Fin dim) ×
      EuclideanSpace ℝ ((Fin r → Fin n) × Fin dim) =>
      fun out => x.2 ((fun i => index.1 (Fin.natAdd p i)),out)) := by fun_prop
  have hproduct := (fiberProductCoefficient_continuous (n := n) (V := V) F basis q B).comp
    (hleft.prodMk hright)
  exact (continuous_pi_iff.mp hproduct) index.2

/-- This is a pointwise formula for arbitrary, possibly rough actual tensors.
There is no derivative of the selected frame and no change of physical fiber. -/
theorem weightedTensor_product_coefficient
    (g : SmoothMetric (n := n) M)
    (B : (q : M) → V q →L[ℝ] V q →L[ℝ] V q) {p r : ℕ}
    (a : Tensor (n := n) (V := V) p) (b : Tensor (n := n) (V := V) r)
    (q : M) :
    weightedTensor F g basis (fun _ => 1)
      (fun x => actualBilinearTensorProduct (B x) (a x) (b x)) q =
      tensorProductCoefficient (n := n) (V := V) F basis q (B q) p r
        (weightedTensor F g basis (fun _ => 1) a q)
        (weightedTensor F g basis (fun _ => 1) b q) := by
  apply PiLp.ext
  rintro ⟨index,out⟩
  have hleft :
      (fun i => weightedTensor F g basis (fun _ => 1) a q
        ((fun j => index (Fin.castAdd r j)),i)) =
      metricFiberEquiv (n := n) (V := V) F basis q
        (a q (fun j => metricFrame F g (V := V) q (index (Fin.castAdd r j)))) := by
    funext i
    change 1 * metricFiberCoefficient (n := n) (V := V) F basis q
      (a q (fun j => metricFrame F g (V := V) q (index (Fin.castAdd r j)))) i = _
    rw [one_mul]
    rfl
  have hright :
      (fun i => weightedTensor F g basis (fun _ => 1) b q
        ((fun j => index (Fin.natAdd p j)),i)) =
      metricFiberEquiv (n := n) (V := V) F basis q
        (b q (fun j => metricFrame F g (V := V) q (index (Fin.natAdd p j)))) := by
    funext i
    change 1 * metricFiberCoefficient (n := n) (V := V) F basis q
      (b q (fun j => metricFrame F g (V := V) q (index (Fin.natAdd p j)))) i = _
    rw [one_mul]
    rfl
  change 1 * metricFiberCoefficient (n := n) (V := V) F basis q
      (actualBilinearTensorProduct (B q) (a q) (b q)
        (fun j => metricFrame F g (V := V) q (index j))) out =
    fiberProductCoefficient (n := n) (V := V) F basis q (B q)
      (fun i => weightedTensor F g basis (fun _ => 1) a q
        ((fun j => index (Fin.castAdd r j)),i))
      (fun i => weightedTensor F g basis (fun _ => 1) b q
        ((fun j => index (Fin.natAdd p j)),i)) out
  rw [one_mul, hleft, hright, fiberProductCoefficient,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  rfl
end Generic

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

def actualTensorCommutatorCoefficient (p r : ℕ) (q : ASDGeometry.Complement G) :
    EuclideanSpace ℝ ((Fin p → Fin 4) × Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) →
    EuclideanSpace ℝ ((Fin r → Fin 4) × Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) →
    EuclideanSpace ℝ ((Fin (p+r) → Fin 4) × Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  exact tensorProductCoefficient (n := 4) (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis q
    (commutatorContinuous (E.Fiber q)) p r

theorem actualTensorCommutatorCoefficient_continuous
    (p r : ℕ) (q : ASDGeometry.Complement G) :
    Continuous (fun x : EuclideanSpace ℝ ((Fin p → Fin 4) × Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) ×
      EuclideanSpace ℝ ((Fin r → Fin 4) × Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) =>
      actualTensorCommutatorCoefficient E J p r q x.1 x.2) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  exact tensorProductCoefficient_continuous (n := 4) (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis q
    (commutatorContinuous (E.Fiber q)) p r

theorem actualTensorCommutator_coefficient_formula (g : ASDGeometry.Metric G)
    {p r : ℕ} (a : ASDAdjoint.CovariantTensor E p)
    (b : ASDAdjoint.CovariantTensor E r) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    weightedTensor ASDAdjoint.AdjointModel g
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      (fun _ => 1) (nativeTensorCommutator E a b) q =
      actualTensorCommutatorCoefficient E J p r q
        (weightedTensor ASDAdjoint.AdjointModel g
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) a q)
        (weightedTensor ASDAdjoint.AdjointModel g
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) b q) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  exact weightedTensor_product_coefficient (n := 4) (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis g
    (fun x => commutatorContinuous (E.Fiber x)) a b q

#print axioms fiberProductCoefficient_continuous
#print axioms tensorProductCoefficient_continuous
#print axioms weightedTensor_product_coefficient
#print axioms actualTensorCommutatorCoefficient_continuous
#print axioms actualTensorCommutator_coefficient_formula
end KnotHolonomy.ContractRevision20261021.TensorCoefficientProduct
