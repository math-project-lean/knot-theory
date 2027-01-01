import KnotHolonomy.ContractRevision20261030.ActualNormalScalarReadoutLinear
import KnotHolonomy.ContractRevision20261030.ActualCanonicalCoverScalarTests
import KnotHolonomy.ContractRevision20261030.ActualCanonicalH0CoverPhysical

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The same original H0 tensors have full normal-cover L2 values and
continuous compact-test readouts. Every original physical
representative agrees with these readouts almost everywhere on the
compact normal subset. No extra normal representative or weak equation
is supplied as an input.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261030.ActualH0NormalReadouts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeCanonicalNormalTensor
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.ASDDomains (PhysicalRealization)
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp
open KnotHolonomy.ContractRevision20261029
open ActualCanonicalCoverLinear ActualNormalCoulombValueL2 ActualNormalFourSourceL2
open KnotHolonomy.ContractRevision20261030
open ActualNormalScalarReadoutLinear ActualCanonicalCoverScalarTests ActualCanonicalH0CoverPhysical

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

def actualH0NormalFrozenValue (s : Completion.Surface disk) (z0 : Model 4)
    (v : OriginalTensorSobolevModule S 1 0) (j : Fin 4)
    (out : Fin ASDDomains.coefficientDimension) : Model 4 → ℝ :=
  actualNormalFrozenScalarCoefficient S s z0 j out (canonicalCoverTensor S hS s 1 0 v 0)

def actualH0NormalSourceRows (s : Completion.Surface disk) (z0 : Model 4)
    (v0 : OriginalTensorSobolevModule S 0 0) (v2 : OriginalTensorSobolevModule S 2 0)
    (r : Fin 4) (out : Fin ASDDomains.coefficientDimension) (z : Model 4) : ℝ :=
  ASDDomains.coefficientBasis.repr (actualNormalTensorSourceRows S s z0
    (canonicalCoverTensor S hS s 0 0 v0 0) (canonicalCoverTensor S hS s 2 0 v2 0) r z) out

theorem actualH0NormalFrozenValue_locallyL2
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface disk) (z0 : Model 4)
    (v : OriginalTensorSobolevModule S 1 0) (j : Fin 4)
    (out : Fin ASDDomains.coefficientDimension) :
    LocallyL2 (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
      (actualH0NormalFrozenValue S hS s z0 v j out) := by
  intro P hP hPU
  exact actualNormalFrozenScalarCoefficient_memLp S s z0 j out _ _
    (canonicalCoverTensor_memLp S hS q0 s P hP hPU 1 0 v 0)

theorem actualH0NormalSourceRows_locallyL2
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface disk) (z0 : Model 4)
    (v0 : OriginalTensorSobolevModule S 0 0) (v2 : OriginalTensorSobolevModule S 2 0)
    (r : Fin 4) (out : Fin ASDDomains.coefficientDimension) :
    LocallyL2 (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
      (actualH0NormalSourceRows S hS s z0 v0 v2 r out) := by
  intro P hP hPU
  exact (ASDDomains.coefficientBasis.coord out).toContinuousLinearMap.comp_memLp'
    (actualNormalTensorSourceRows_memLp S s z0 _ _ _
      (canonicalCoverTensor_memLp S hS q0 s P hP hPU 0 0 v0 0)
      (canonicalCoverTensor_memLp S hS q0 s P hP hPU 2 0 v2 0) r)

theorem actualH0NormalFrozenValue_testPairing_continuous
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface disk) (z0 : Model 4)
    (j : Fin 4) (out : Fin ASDDomains.coefficientDimension)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPU : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (test : Model 4 → ℝ) (htest : ContinuousOn test P)
    (hsupport : ∀ z, z ∉ P → test z = 0) :
    Continuous (fun v : OriginalTensorSobolevModule S 1 0 =>
      ∫ z, actualH0NormalFrozenValue S hS s z0 v j out z*test z) := by
  simpa only [actualNormalFrozenScalarMap_apply,actualH0NormalFrozenValue] using
    actualCoverScalar_testPairing_continuous S hS q0 s P hP hPU 1
      (actualNormalFrozenScalarMap S s z0 j out) test htest hsupport

theorem actualH0NormalSourceRows_testPairing_continuous
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L0 : X →L[ℝ] OriginalTensorSobolevModule S 0 0)
    (L2 : X →L[ℝ] OriginalTensorSobolevModule S 2 0)
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface disk) (z0 : Model 4)
    (r : Fin 4) (out : Fin ASDDomains.coefficientDimension)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPU : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (test : Model 4 → ℝ) (htest : ContinuousOn test P)
    (hsupport : ∀ z, z ∉ P → test z = 0) :
    Continuous (fun x : X =>
      ∫ z, actualH0NormalSourceRows S hS s z0 (L0 x) (L2 x) r out z*test z) := by
  let U := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  let C0 := actualNormalScalarSourceZeroMap r out
  let C2 := actualNormalScalarSourceTwoMap S s z0 r out
  have h0 (x : X) : LocallyL2 U (fun z => C0 (canonicalCoverTensor S hS s 0 0 (L0 x) 0 z)) := by
    intro Q hQ hQU
    exact C0.comp_memLp' (canonicalCoverTensor_memLp S hS q0 s Q hQ hQU 0 0 (L0 x) 0)
  have h2 (x : X) : LocallyL2 U (fun z => C2 (canonicalCoverTensor S hS s 2 0 (L2 x) 0 z)) := by
    intro Q hQ hQU
    exact C2.comp_memLp' (canonicalCoverTensor_memLp S hS q0 s Q hQ hQU 2 0 (L2 x) 0)
  have he (x : X) :
      (∫ z, actualH0NormalSourceRows S hS s z0 (L0 x) (L2 x) r out z*test z) =
      (∫ z, C0 (canonicalCoverTensor S hS s 0 0 (L0 x) 0 z)*test z) +
      (∫ z, C2 (canonicalCoverTensor S hS s 2 0 (L2 x) 0 z)*test z) := by
    rw [← integral_add
      (nativeLocalL2_testPairing_integrable U _ (h0 x) P hP hPU test htest hsupport)
      (nativeLocalL2_testPairing_integrable U _ (h2 x) P hP hPU test htest hsupport)]
    apply integral_congr_ae
    filter_upwards [] with z
    rw [← add_mul]
    exact congrArg (fun t => t*test z)
      (actualNormalScalarSourceMaps_apply S s z0 r out _ _ z).symm
  have hc := ((actualCoverScalar_testPairing_continuous S hS q0 s P hP hPU 0 C0
      test htest hsupport).comp L0.continuous).add
    ((actualCoverScalar_testPairing_continuous S hS q0 s P hP hPU 2 C2
      test htest hsupport).comp L2.continuous)
  change Continuous (fun x : X =>
    (∫ z, C0 (canonicalCoverTensor S hS s 0 0 (L0 x) 0 z)*test z) +
      (∫ z, C2 (canonicalCoverTensor S hS s 2 0 (L2 x) 0 z)*test z)) at hc
  exact hc.congr (fun x => (he x).symm)

theorem actualH0NormalFrozenValue_physical_ae
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface disk) (z0 : Model 4)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPU : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (v : OriginalTensorSobolevModule S 1 0) (T : CovariantTensor S.bundle 1)
    (hT : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 0 (fun _ => 1) v T) :
    ∀ᵐ z ∂volume.restrict P, ∀ j out,
      actualH0NormalFrozenValue S hS s z0 v j out z =
        actualNormalFrozenScalarCoefficient S s z0 j out (nativeNormalTensorPullback S s T) z := by
  filter_upwards [actualCanonicalH0_cover_eq_physical_ae S hS q0 s P hP hPU 1 v T hT]
    with z hz
  intro j out
  simpa only [actualNormalFrozenScalarMap_apply,actualH0NormalFrozenValue] using
    congrArg (actualNormalFrozenScalarMap S s z0 j out) hz

theorem actualH0NormalSourceRows_physical_ae
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface disk) (z0 : Model 4)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPU : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (v0 : OriginalTensorSobolevModule S 0 0) (v2 : OriginalTensorSobolevModule S 2 0)
    (T0 : CovariantTensor S.bundle 0) (T2 : CovariantTensor S.bundle 2)
    (h0 : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 0 0 (fun _ => 1) v0 T0)
    (h2 : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 0 (fun _ => 1) v2 T2) :
    ∀ᵐ z ∂volume.restrict P, ∀ r out,
      actualH0NormalSourceRows S hS s z0 v0 v2 r out z =
        ASDDomains.coefficientBasis.repr (actualNormalTensorSourceRows S s z0
          (nativeNormalTensorPullback S s T0) (nativeNormalTensorPullback S s T2) r z) out := by
  filter_upwards [actualCanonicalH0_cover_eq_physical_ae S hS q0 s P hP hPU 0 v0 T0 h0,
    actualCanonicalH0_cover_eq_physical_ae S hS q0 s P hP hPU 2 v2 T2 h2] with z hz0 hz2
  intro r out
  simp only [actualH0NormalSourceRows,actualNormalTensorSourceRows,hz0,hz2]

#print axioms actualH0NormalFrozenValue_locallyL2
#print axioms actualH0NormalSourceRows_locallyL2
#print axioms actualH0NormalFrozenValue_testPairing_continuous
#print axioms actualH0NormalSourceRows_testPairing_continuous
#print axioms actualH0NormalFrozenValue_physical_ae
#print axioms actualH0NormalSourceRows_physical_ae
end KnotHolonomy.ContractRevision20261030.ActualH0NormalReadouts
end
