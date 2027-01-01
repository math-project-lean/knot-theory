import KnotHolonomy.ContractRevision20261020.NativeCovariantTensor
import KnotHolonomy.ContractRevision20261020.NativeSharpCommutatorBound
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeConjugation
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeTraceConjugation
import KnotHolonomy.ContractRevision20261020.PositiveWeightTwoTensorContraction

/-!
The original conjugated native covariant expression is represented by the
actual rank-two tensor Dref b + [a,b] + d(log phi) tensor b. The derivative
is the same original first jet, and a is the same possibly rough background.
The scalar and exterior outputs use the trace and antisymmetrization of this
single tensor. No operator norm or output existence is assumed.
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
open NativeWeakCurvatureConstruction
universe u

section ScalarProduct
variable {T W : Type*} [AddCommGroup T] [Module ℝ T] [TopologicalSpace T]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def actualScalarVectorProduct (a : T →L[ℝ] ℝ) (b : T →L[ℝ] W) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => T) W where
  toMultilinearMap := MultilinearMap.mk' (fun v => a (v 0) • b (v 1))
    (by
      intro v i X Y
      fin_cases i <;> simp [map_add, add_smul, smul_add])
    (by
      intro v i c X
      fin_cases i <;> simp [map_smul, smul_smul, smul_eq_mul,
        mul_comm, mul_left_comm, mul_assoc])
  cont := (a.cont.comp (continuous_apply 0)).smul (b.cont.comp (continuous_apply 1))

theorem actualScalarVectorProduct_apply (a : T →L[ℝ] ℝ) (b : T →L[ℝ] W)
    (v : Fin 2 → T) :
    actualScalarVectorProduct a b v = a (v 0) • b (v 1) := rfl

end ScalarProduct

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G)

/-- Actual endomorphism commutator in two separate one-form slots. -/
def nativeMixedCommutatorTensor (a b : ASDAdjoint.CovariantTensor E 1) :
    ASDAdjoint.CovariantTensor E 2 := fun q =>
  (commutatorMultilinear (E.Fiber q)).compContinuousLinearMap
    ![actualOneTensorLinear (a q), actualOneTensorLinear (b q)]

theorem nativeMixedCommutatorTensor_apply
    (a b : ASDAdjoint.CovariantTensor E 1) (q : ASDGeometry.Complement G)
    (X Y : TangentSpace (𝓡 4) q) :
    nativeMixedCommutatorTensor E a b q ![X,Y] =
      actualCommutator (E.Fiber q) (a q ![X]) (b q ![Y]) := rfl

/-- The exact scalar first-jet correction of the same phi. -/
def nativeLogTensor (phi : ASDGeometry.Complement G → ℝ)
    (b : ASDAdjoint.CovariantTensor E 1) : ASDAdjoint.CovariantTensor E 2 := fun q =>
  actualScalarVectorProduct (mvfderiv (𝓡 4) (fun r => Real.log (phi r)) q)
    (actualOneTensorLinear (b q))

theorem nativeLogTensor_apply (phi : ASDGeometry.Complement G → ℝ)
    (b : ASDAdjoint.CovariantTensor E 1) (q : ASDGeometry.Complement G)
    (X Y : TangentSpace (𝓡 4) q) :
    nativeLogTensor E phi b q ![X,Y] =
      mvfderiv (𝓡 4) (fun r => Real.log (phi r)) q X • b q ![Y] := rfl

variable (J : ASDAdjoint.Geometry E) (g : ASDGeometry.Metric G)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

/-- The actual tensor of the original conjugated covariant expression. -/
def nativeConjugatedFirstTensor
    (a b : ASDAdjoint.CovariantTensor E 1)
    (hb : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b)
    (phi : ASDGeometry.Complement G → ℝ) : ASDAdjoint.CovariantTensor E 2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  exact fun q => nativeCovariantTensor ASDAdjoint.AdjointModel g Dref.val b hb q +
    nativeMixedCommutatorTensor E a b q + nativeLogTensor E phi b q

theorem nativeConjugatedFirstTensor_apply
    (a b : ASDAdjoint.CovariantTensor E 1)
    (hb : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b)
    (phi : ASDGeometry.Complement G → ℝ)
    (q : ASDGeometry.Complement G) (X Y : TangentSpace (𝓡 4) q) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    nativeConjugatedFirstTensor E J g Aref Dref a b hb phi q ![X,Y] =
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g Dref.val b 1 q ![X,Y] +
        actualCommutator (E.Fiber q) (a q ![X]) (b q ![Y]) +
        mvfderiv (𝓡 4) (fun r => Real.log (phi r)) q X • b q ![Y] := rfl

/-- The first-jet coefficient is exactly the already fixed original weighted
first jet, with unit weight and the identical source tensor. -/
theorem nativeReferenceFirstTensor_coefficient_eq_weightedJet
    (b : ASDAdjoint.CovariantTensor E 1)
    (hb : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
      ASDDomains.coefficientBasis (fun _ => 1)
      (nativeCovariantTensor ASDAdjoint.AdjointModel g Dref.val b hb) =
    CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val
      ASDDomains.coefficientBasis (fun _ => 1) b 1 := rfl

variable {nu : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E nu omega)

/-- Exact equality on every original tangent pair and every original vector
in the rank-two complex fiber. The admitted phi is not changed. -/
theorem nativeConjugatedFirstTensor_represents
    (a b : ASDAdjoint.CovariantTensor E 1)
    (hb : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b)
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    {phi : ASDGeometry.Complement G → ℝ}
    (h : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      E atlas reducible delta phi)
    (q : ASDGeometry.Complement G) (X Y : TangentSpace (𝓡 4) q) (s : E.Fiber q) :
    ASDAdjoint.AdjointFiber.toEnd _
        (nativeConjugatedFirstTensor E J g Aref Dref a b hb phi q ![X,Y]) s =
      (phi q)⁻¹ • ASDLinearization.covariantAction E J g Aref Dref a
        (fun r => phi r • b r) q X Y s := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  rw [nativeCovariantAction_conjugated E atlas J g Aref Dref a b hb h,
    nativeConjugatedFirstTensor_apply]
  simp only [nativeAdjointToEnd_add_apply, nativeAdjointToEnd_smul_apply,
    actualCommutator_apply, ASDLinearization.covariantAction]
  abel

/-- The scalar trace is formed from that same actual conjugated tensor. -/
theorem nativeConjugatedFirstTensor_trace_represents
    (a b : ASDAdjoint.CovariantTensor E 1)
    (hb : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b)
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    {phi : ASDGeometry.Complement G → ℝ}
    (h : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      E atlas reducible delta phi)
    (q : ASDGeometry.Complement G) (s : E.Fiber q) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ASDAdjoint.AdjointFiber.toEnd _
      (actualMetricTraceTensor g (nativeConjugatedFirstTensor E J g Aref Dref a b hb phi)
        q (fun i => Fin.elim0 i)) s =
      (phi q)⁻¹ • ASDLinearization.negativeCodifferentialAction E J g Aref Dref a
        (fun r => phi r • b r) q s := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  simp only [actualMetricTraceTensor, ContinuousMultilinearMap.constOfIsEmpty_apply,
    nativeAdjointToEnd_sum_apply, nativeAdjointToEnd_smul_apply,
    nativeConjugatedFirstTensor_represents E J g Aref Dref atlas a b hb h,
    ASDLinearization.negativeCodifferentialAction, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  ring

/-- The exterior form is the antisymmetrization of the same tensor. -/
theorem nativeConjugatedFirstTensor_exterior_represents
    (a b : ASDAdjoint.CovariantTensor E 1)
    (hb : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b)
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    {phi : ASDGeometry.Complement G → ℝ}
    (h : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      E atlas reducible delta phi)
    (q : ASDGeometry.Complement G) (X Y : TangentSpace (𝓡 4) q) (s : E.Fiber q) :
    ASDAdjoint.AdjointFiber.toEnd _
      (antisymmetricDerivative (E.Fiber q)
        (nativeConjugatedFirstTensor E J g Aref Dref a b hb phi q) ![X,Y]) s =
      (phi q)⁻¹ •
        (ASDLinearization.covariantAction E J g Aref Dref a
          (fun r => phi r • b r) q X Y s -
        ASDLinearization.covariantAction E J g Aref Dref a
          (fun r => phi r • b r) q Y X s) := by
  rw [antisymmetricDerivative_apply, nativeAdjointToEnd_sub_apply,
    nativeConjugatedFirstTensor_represents E J g Aref Dref atlas a b hb h,
    nativeConjugatedFirstTensor_represents E J g Aref Dref atlas a b hb h, smul_sub]

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
