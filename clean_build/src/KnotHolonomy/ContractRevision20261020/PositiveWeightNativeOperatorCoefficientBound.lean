import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeConjugatedTensor
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeHodgeMetricNorm
import KnotHolonomy.ContractRevision20261020.PositiveWeightTensorCoefficientAlgebra

/-!
Pointwise control of the actual conjugated native operator in the exact
original tensor coefficient norms. The same first tensor produces the scalar
trace and self-dual exterior output. The rough background enters only through
its actual commutator, and the same admitted phi enters through d(log phi).
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open NativeWeakCurvatureConstruction NativeSharpCommutatorBound NativeMetricCoordinates
universe u

section NormAlgebra
variable {W : Type*} [NormedAddCommGroup W]

theorem actualTripleSum_norm_sq_le (x y z : W) :
    ‖x + y + z‖^2 ≤ 3 * (‖x‖^2 + ‖y‖^2 + ‖z‖^2) := by
  have hn : ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ :=
    (norm_add_le (x+y) z).trans (add_le_add (norm_add_le x y) le_rfl)
  have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hn
  nlinarith [sq_nonneg (‖x‖-‖y‖), sq_nonneg (‖x‖-‖z‖), sq_nonneg (‖y‖-‖z‖)]

theorem actualDifference_norm_sq_le (x y : W) :
    ‖x-y‖^2 ≤ 2 * ‖x‖^2 + 2 * ‖y‖^2 := by
  have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_sub_le x y)
  nlinarith [sq_nonneg (‖x‖-‖y‖)]

end NormAlgebra

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (g : ASDGeometry.Metric G)

/-- The actual mixed adjoint commutator obeys the original rank-two metric
coefficient bound, with the proved literal su(2) constant two. -/
theorem nativeMixedCommutatorTensor_coefficient_sq_bound
    (a b : ASDAdjoint.CovariantTensor E 1) (q : ASDGeometry.Complement G) :
    ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g
      (nativeMixedCommutatorTensor E a b) q‖^2 ≤
      4 * ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g a q‖^2 *
        ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g b q‖^2 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  change ‖CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
    ASDDomains.coefficientBasis (fun _ => 1) (nativeMixedCommutatorTensor E a b) q‖^2 ≤
    4 * ‖CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
      ASDDomains.coefficientBasis (fun _ => 1) a q‖^2 *
      ‖CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
        ASDDomains.coefficientBasis (fun _ => 1) b q‖^2
  rw [actualWeightedTwoTensor_norm_sq, actualWeightedOneTensor_norm_sq,
    actualWeightedOneTensor_norm_sq]
  simp only [nativeMixedCommutatorTensor_apply]
  calc
    _ ≤ ∑ i : Fin 4, ∑ j : Fin 4,
      4 * ‖a q ![CovariantSobolev.metricFrame g q i]‖^2 *
        ‖b q ![CovariantSobolev.metricFrame g q j]‖^2 := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      have hn := norm_actualCommutator_fiber_le_two E J q
        (a q ![CovariantSobolev.metricFrame g q i])
        (b q ![CovariantSobolev.metricFrame g q j])
      have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hn
      nlinarith
    _ = _ := by simp only [← Finset.mul_sum, ← Finset.sum_mul]

/-- The coefficient square of the actual d(log phi) tensor b is the exact
product of the squared covector norm and the original one-form norm. -/
theorem nativeLogTensor_coefficient_norm_sq
    (phi : ASDGeometry.Complement G → ℝ) (b : ASDAdjoint.CovariantTensor E 1)
    (q : ASDGeometry.Complement G) :
    ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g
      (nativeLogTensor E phi b) q‖^2 =
      (∑ i : Fin 4, (mvfderiv (𝓡 4) (fun r => Real.log (phi r)) q
        (CovariantSobolev.metricFrame g q i))^2) *
      ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g b q‖^2 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  change ‖CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
    ASDDomains.coefficientBasis (fun _ => 1) (nativeLogTensor E phi b) q‖^2 =
    _ * ‖CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
      ASDDomains.coefficientBasis (fun _ => 1) b q‖^2
  rw [actualWeightedTwoTensor_norm_sq, actualWeightedOneTensor_norm_sq]
  simp only [nativeLogTensor_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    ← Finset.mul_sum, ← Finset.sum_mul]

/-- The scalar and exterior tensors below are the original trace and
antisymmetrization, applied to the same actual rank-two tensor. -/
def nativeTensorTraceOutput (B : ASDAdjoint.CovariantTensor E 2) :
    ASDAdjoint.CovariantTensor E 0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact actualMetricTraceTensor g B

def nativeTensorExteriorOutput (B : ASDAdjoint.CovariantTensor E 2) :
    ASDClosedGraph.TwoForm E := fun q => antisymmetricDerivative (E.Fiber q) (B q)

def nativeTensorSelfDualOutput (B : ASDAdjoint.CovariantTensor E 2) :
    ASDAdjoint.CovariantTensor E 2 := fun q =>
  (ASDClosedGraph.selfDualPart E g (nativeTensorExteriorOutput E B) q).toContinuousMultilinearMap

theorem nativeTensorTraceOutput_coefficient_sq_bound
    (B : ASDAdjoint.CovariantTensor E 2) (q : ASDGeometry.Complement G) :
    ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g
      (nativeTensorTraceOutput E g B) q‖^2 ≤
      4 * ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g B q‖^2 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  exact actualMetricTraceTensor_nativeCoefficient_sq_bound ASDAdjoint.AdjointModel g
    ASDDomains.coefficientBasis B q

theorem nativeTensorExteriorOutput_coefficient_sq_bound
    (B : ASDAdjoint.CovariantTensor E 2) (q : ASDGeometry.Complement G) :
    ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g
      (fun r => (nativeTensorExteriorOutput E B r).toContinuousMultilinearMap) q‖^2 ≤
      4 * ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g B q‖^2 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  change ‖CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
    ASDDomains.coefficientBasis (fun _ => 1)
    (fun r => (nativeTensorExteriorOutput E B r).toContinuousMultilinearMap) q‖^2 ≤
    4 * ‖CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
      ASDDomains.coefficientBasis (fun _ => 1) B q‖^2
  rw [actualWeightedTwoTensor_norm_sq, actualWeightedTwoTensor_norm_sq]
  simp only [ContinuousAlternatingMap.coe_toContinuousMultilinearMap,
    nativeTensorExteriorOutput, antisymmetricDerivative_apply]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      actualDifference_norm_sq_le
        (B q ![CovariantSobolev.metricFrame g q i, CovariantSobolev.metricFrame g q j])
        (B q ![CovariantSobolev.metricFrame g q j, CovariantSobolev.metricFrame g q i])))
  apply hs.trans_eq
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hswap : (∑ i : Fin 4, ∑ j : Fin 4,
      ‖B q ![CovariantSobolev.metricFrame g q j, CovariantSobolev.metricFrame g q i]‖^2) =
      ∑ i : Fin 4, ∑ j : Fin 4,
        ‖B q ![CovariantSobolev.metricFrame g q i, CovariantSobolev.metricFrame g q j]‖^2 :=
    Finset.sum_comm
  rw [hswap]
  ring

theorem nativeTensorSelfDualOutput_coefficient_sq_bound
    (B : ASDAdjoint.CovariantTensor E 2) (q : ASDGeometry.Complement G) :
    ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g
      (nativeTensorSelfDualOutput E g B) q‖^2 ≤
      4 * ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g B q‖^2 :=
  (nativeSelfDualPart_nativeCoefficient_sq_le E J g (nativeTensorExteriorOutput E B) q).trans
    (nativeTensorExteriorOutput_coefficient_sq_bound E J g B q)

/-- This bounds the two components of the ordinary native operator together
in their original coefficient norms, with one shared tensor witness. -/
theorem nativeTensorOperatorPair_coefficient_sq_bound
    (B : ASDAdjoint.CovariantTensor E 2) (q : ASDGeometry.Complement G) :
    ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g
      (nativeTensorTraceOutput E g B) q‖^2 +
    ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g
      (nativeTensorSelfDualOutput E g B) q‖^2 ≤
      8 * ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g B q‖^2 := by
  have h0 := nativeTensorTraceOutput_coefficient_sq_bound E J g B q
  have h2 := nativeTensorSelfDualOutput_coefficient_sq_bound E J g B q
  linarith

variable (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

/-- The actual derivative, the same rough background, and the same scalar
logarithmic differential control the actual conjugated first tensor. -/
theorem nativeConjugatedFirstTensor_coefficient_sq_bound
    (a b : ASDAdjoint.CovariantTensor E 1)
    (hb : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b)
    (phi : ASDGeometry.Complement G → ℝ) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g
      (nativeConjugatedFirstTensor E J g Aref Dref a b hb phi) q‖^2 ≤
      3 * ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val
        ASDDomains.coefficientBasis (fun _ => 1) b 1 q‖^2 +
      12 * ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g a q‖^2 *
        ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g b q‖^2 +
      3 * (∑ i : Fin 4, (mvfderiv (𝓡 4) (fun r => Real.log (phi r)) q
        (CovariantSobolev.metricFrame g q i))^2) *
        ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g b q‖^2 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  let db := nativeCovariantTensor ASDAdjoint.AdjointModel g Dref.val b hb
  have hcomm := nativeMixedCommutatorTensor_coefficient_sq_bound E J g a b q
  have hlog := nativeLogTensor_coefficient_norm_sq E J g phi b q
  have hsum := actualTripleSum_norm_sq_le
    (CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
      ASDDomains.coefficientBasis (fun _ => 1) db q)
    (KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g
      (nativeMixedCommutatorTensor E a b) q)
    (KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g
      (nativeLogTensor E phi b) q)
  have he : KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g
      (nativeConjugatedFirstTensor E J g Aref Dref a b hb phi) q =
      CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
        ASDDomains.coefficientBasis (fun _ => 1) db q +
      KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g
        (nativeMixedCommutatorTensor E a b) q +
      KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g
        (nativeLogTensor E phi b) q := by
    change CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
      ASDDomains.coefficientBasis (fun _ => 1)
      ((db + nativeMixedCommutatorTensor E a b) + nativeLogTensor E phi b) q = _
    rw [actualWeightedTensor_add, actualWeightedTensor_add]
    rfl
  rw [he]
  apply hsum.trans
  have hd : CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
      ASDDomains.coefficientBasis (fun _ => 1) db q =
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val
        ASDDomains.coefficientBasis (fun _ => 1) b 1 q := rfl
  rw [hd, hlog]
  nlinarith

/-- Full zeroth-component bound for the original ordinary trace/self-dual
pair. Constants are coarse and finite; all source objects remain literal. -/
theorem nativeConjugatedOperatorPair_coefficient_sq_bound
    (a b : ASDAdjoint.CovariantTensor E 1)
    (hb : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b)
    (phi : ASDGeometry.Complement G → ℝ) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    let B := nativeConjugatedFirstTensor E J g Aref Dref a b hb phi
    ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g
      (nativeTensorTraceOutput E g B) q‖^2 +
    ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g
      (nativeTensorSelfDualOutput E g B) q‖^2 ≤
      24 * ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val
        ASDDomains.coefficientBasis (fun _ => 1) b 1 q‖^2 +
      96 * ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g a q‖^2 *
        ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g b q‖^2 +
      24 * (∑ i : Fin 4, (mvfderiv (𝓡 4) (fun r => Real.log (phi r)) q
        (CovariantSobolev.metricFrame g q i))^2) *
        ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g b q‖^2 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  have hpair := nativeTensorOperatorPair_coefficient_sq_bound E J g
    (nativeConjugatedFirstTensor E J g Aref Dref a b hb phi) q
  have ht := nativeConjugatedFirstTensor_coefficient_sq_bound E J g Aref Dref a b hb phi q
  dsimp only
  linarith

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
