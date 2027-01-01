import KnotHolonomy.ContractRevision20261030.ActualCanonicalChartFiniteTests
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryMaximalL2

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The original H0 one-form and scalar/self-dual tensor readouts give the
same fixed-frame ordinary values and four source rows. Their compact
test pairings are continuous, and the values are locally L2. Only
finite fixed-frame sums are used; no derivative of an H0 tensor occurs.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261030.ActualH0OrdinaryReadouts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261029
open ActualCanonicalCoverLinear ActualCanonicalChartLinear ActualOrdinaryMaximalL2
open KnotHolonomy.ContractRevision20261030
open ActualCanonicalChartL2Map ActualCanonicalChartFiniteTests
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev (LocallyL2)

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

def actualH0OrdinaryFrozenValue (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (v : OriginalTensorSobolevModule S 1 0) (j : Fin 4) (out : Fin coefficientDimension) :
    Model 4 → ℝ :=
  actualOrdinaryFrozenScalarValue S q z0 (actualCanonicalTensor S hS 1 0 0 v) j out

def actualH0OrdinarySourceRows (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (v0 : OriginalTensorSobolevModule S 0 0) (v2 : OriginalTensorSobolevModule S 2 0)
    (r : Fin 4) (out : Fin coefficientDimension) : Model 4 → ℝ :=
  actualOrdinaryScalarSourceRows S q z0
    (actualCanonicalTensor S hS 0 0 0 v0) (actualCanonicalTensor S hS 2 0 0 v2) r out

theorem actualH0OrdinaryFrozenValue_locallyL2
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (v : OriginalTensorSobolevModule S 1 0) (j : Fin 4) (out : Fin coefficientDimension) :
    LocallyL2 (chartDomain AdjointModel (V := Fiber S.bundle) q)
      (actualH0OrdinaryFrozenValue S hS q z0 v j out) := by
  intro P hP hPU
  change MemLp (fun z => ∑ i : Fin 4,
    nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0 i j *
      actualCanonicalChartScalar S hS q 1 0 0 (fun _ => i) out v z) 2 (volume.restrict P)
  exact memLp_finsetSum Finset.univ (fun i _ =>
    (actualCanonicalChartScalar_memLp S hS q 1 0 0 (fun _ => i) out P hP hPU v).const_mul _)

theorem actualH0OrdinarySourceRows_locallyL2
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (v0 : OriginalTensorSobolevModule S 0 0) (v2 : OriginalTensorSobolevModule S 2 0)
    (r : Fin 4) (out : Fin coefficientDimension) :
    LocallyL2 (chartDomain AdjointModel (V := Fiber S.bundle) q)
      (actualH0OrdinarySourceRows S hS q z0 v0 v2 r out) := by
  intro P hP hPU
  refine Fin.cases ?_ (fun k => ?_) r
  · exact (actualCanonicalChartScalar_memLp S hS q 0 0 0 Fin.elim0 out P hP hPU v0).neg
  · exact (memLp_finsetSum _ (fun i _ => memLp_finsetSum _ (fun j _ =>
      (actualCanonicalChartScalar_memLp S hS q 2 0 0 ![i,j] out P hP hPU v2).const_mul _))).const_mul 2

theorem actualH0OrdinaryFrozenValue_testPairing_continuous
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (j : Fin 4) (out : Fin coefficientDimension)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPU : P ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (test : Model 4 → ℝ) (htest : ContinuousOn test P)
    (hsupport : ∀ z, z ∉ P → test z = 0) :
    Continuous (fun v : OriginalTensorSobolevModule S 1 0 =>
      ∫ z, actualH0OrdinaryFrozenValue S hS q z0 v j out z*test z) := by
  let Q := nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0
  have hc := actualCanonicalChart_finite_testPairing_continuous S hS q 1 0 0
    (fun i : Fin 4 => fun _ => i) (fun _ => out) P hP hPU
    (fun i z => Q i j*test z) (fun i => continuousOn_const.mul htest)
    (fun i z hz => by rw [hsupport z hz,mul_zero])
  convert hc using 1
  funext v
  apply integral_congr_ae
  filter_upwards [] with z
  change (∑ i : Fin 4, Q i j *
    actualCanonicalChartScalar S hS q 1 0 0 (fun _ => i) out v z) * test z =
      ∑ i : Fin 4, actualCanonicalChartScalar S hS q 1 0 0 (fun _ => i) out v z *
        (Q i j * test z)
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem actualH0OrdinarySourceRows_testPairing_continuous
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L0 : X →L[ℝ] OriginalTensorSobolevModule S 0 0)
    (L2 : X →L[ℝ] OriginalTensorSobolevModule S 2 0)
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (r : Fin 4) (out : Fin coefficientDimension)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPU : P ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (test : Model 4 → ℝ) (htest : ContinuousOn test P)
    (hsupport : ∀ z, z ∉ P → test z = 0) :
    Continuous (fun x : X =>
      ∫ z, actualH0OrdinarySourceRows S hS q z0 (L0 x) (L2 x) r out z*test z) := by
  let Q := nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0
  refine Fin.cases ?_ (fun k => ?_) r
  · change Continuous (fun x : X => ∫ z,
      (-actualCanonicalChartScalar S hS q 0 0 0 Fin.elim0 out (L0 x) z) * test z)
    have hc := ((actualCanonicalChart_testPairing_continuous S hS q 0 0 0
      Fin.elim0 out P hP hPU test htest hsupport).comp L0.continuous).neg
    simpa only [Function.comp_def,Pi.neg_def,neg_mul,integral_neg] using hc
  · let c := fun p : Fin 4 × Fin 4 =>
      2*(Q p.1 (ASDGeometry.pairFirst (Fin.castLE (by decide : 3 ≤ 6) k))*
        Q p.2 (ASDGeometry.pairSecond (Fin.castLE (by decide : 3 ≤ 6) k)))
    have hc := (actualCanonicalChart_finite_testPairing_continuous S hS q 2 0 0
      (fun p : Fin 4 × Fin 4 => ![p.1,p.2]) (fun _ => out) P hP hPU
      (fun p z => c p*test z) (fun p => continuousOn_const.mul htest)
      (fun p z hz => by rw [hsupport z hz,mul_zero])).comp L2.continuous
    convert hc using 1
    funext x
    apply integral_congr_ae
    filter_upwards [] with z
    simp only [actualH0OrdinarySourceRows,actualOrdinaryScalarSourceRows,Fin.cases_succ,
      actualCanonicalChartScalar,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [c,Q]
    ring

#print axioms actualH0OrdinaryFrozenValue_locallyL2
#print axioms actualH0OrdinarySourceRows_locallyL2
#print axioms actualH0OrdinaryFrozenValue_testPairing_continuous
#print axioms actualH0OrdinarySourceRows_testPairing_continuous
end KnotHolonomy.ContractRevision20261030.ActualH0OrdinaryReadouts
end
