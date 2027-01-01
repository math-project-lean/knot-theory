import KnotHolonomy.ContractRevision20261030.ActualH0NormalReadouts
import KnotHolonomy.ContractRevision20261030.ActualH0OrdinaryReadouts

set_option synthInstance.maxHeartbeats 1000000

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The actual canonical H0 readouts commute with subtraction almost
everywhere for the SAME original class and SAME chart/cover measure.
No arbitrary representative is identified pointwise and no derivative
or higher regularity of an H0 class is used.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualH0LocalSourceSubtraction
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp
open KnotHolonomy.ContractRevision20261029
open ActualCanonicalCoverLinear ActualCanonicalChartLinear ActualOrdinaryMaximalL2
open KnotHolonomy.ContractRevision20261030
open ActualH0NormalReadouts ActualNormalScalarReadoutLinear ActualH0OrdinaryReadouts

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

private theorem canonicalCoverH0_sub_ae
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface disk)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPU : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (p : ℕ) (v w : OriginalTensorSobolevModule S p 0) :
    ∀ᵐ z ∂volume.restrict P,
      canonicalCoverTensor S hS s p 0 (v-w) 0 z =
        canonicalCoverTensor S hS s p 0 v 0 z - canonicalCoverTensor S hS s p 0 w 0 z := by
  filter_upwards [canonicalCoverTensor_add_ae S hS q0 s P hP hPU p 0 0 v ((-1 : ℝ) • w),
    canonicalCoverTensor_smul_ae S hS q0 s P hP hPU p 0 0 (-1 : ℝ) w] with z ha hs
  simp only [Pi.add_apply,Pi.smul_apply] at ha hs
  rw [hs] at ha
  simpa only [neg_one_smul,sub_eq_add_neg] using ha

theorem actualH0NormalSourceRows_sub_ae
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface disk) (z0 : Model 4)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPU : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (v0 w0 : OriginalTensorSobolevModule S 0 0) (v2 w2 : OriginalTensorSobolevModule S 2 0) :
    ∀ᵐ z ∂volume.restrict P, ∀ r out,
      actualH0NormalSourceRows S hS s z0 (v0-w0) (v2-w2) r out z =
        actualH0NormalSourceRows S hS s z0 v0 v2 r out z -
          actualH0NormalSourceRows S hS s z0 w0 w2 r out z := by
  filter_upwards [canonicalCoverH0_sub_ae S hS q0 s P hP hPU 0 v0 w0,
    canonicalCoverH0_sub_ae S hS q0 s P hP hPU 2 v2 w2] with z h0 h2
  intro r out
  simp only [actualH0NormalSourceRows,← actualNormalScalarSourceMaps_apply]
  rw [h0,h2,map_sub,map_sub]
  ring

private theorem actualCanonicalH0Chart_sub_ae
    (q : ASDGeometry.Complement S.completion) (p : ℕ)
    (index : Fin p → Fin 4) (out : Fin coefficientDimension)
    (v w : OriginalTensorSobolevModule S p 0) :
    ∀ᵐ z ∂volume, z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q →
      actualCanonicalChartScalar S hS q p 0 0 index out (v-w) z =
        actualCanonicalChartScalar S hS q p 0 0 index out v z -
          actualCanonicalChartScalar S hS q p 0 0 index out w z := by
  filter_upwards [actualCanonicalChartScalar_add_ae S hS q p 0 0 index out v ((-1 : ℝ) • w),
    actualCanonicalChartScalar_smul_ae S hS q p 0 0 index out (-1 : ℝ) w] with z ha hs
  intro hz
  have he := ha hz
  rw [hs hz] at he
  simpa only [neg_one_smul,neg_one_mul,sub_eq_add_neg] using he

theorem actualH0OrdinarySourceRows_sub_ae
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (v0 w0 : OriginalTensorSobolevModule S 0 0) (v2 w2 : OriginalTensorSobolevModule S 2 0) :
    ∀ᵐ z ∂volume, z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q → ∀ r out,
      actualH0OrdinarySourceRows S hS q z0 (v0-w0) (v2-w2) r out z =
        actualH0OrdinarySourceRows S hS q z0 v0 v2 r out z -
          actualH0OrdinarySourceRows S hS q z0 w0 w2 r out z := by
  have h0 := ae_all_iff.mpr (fun out : Fin coefficientDimension =>
    actualCanonicalH0Chart_sub_ae S hS q 0 Fin.elim0 out v0 w0)
  have h2 := ae_all_iff.mpr (fun index : Fin 2 → Fin 4 => ae_all_iff.mpr
    (fun out : Fin coefficientDimension => actualCanonicalH0Chart_sub_ae S hS q 2 index out v2 w2))
  filter_upwards [h0,h2] with z hz0 hz2
  intro hzU r out
  refine Fin.cases ?_ (fun k => ?_) r
  · change -actualCanonicalChartScalar S hS q 0 0 0 Fin.elim0 out (v0-w0) z =
      -actualCanonicalChartScalar S hS q 0 0 0 Fin.elim0 out v0 z -
        -actualCanonicalChartScalar S hS q 0 0 0 Fin.elim0 out w0 z
    rw [hz0 out hzU]
    ring
  · let c := fun i j : Fin 4 =>
      nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0 i
          (ASDGeometry.pairFirst (Fin.castLE (by decide : 3 ≤ 6) k)) *
        nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0 j
          (ASDGeometry.pairSecond (Fin.castLE (by decide : 3 ≤ 6) k))
    change 2*(∑ i : Fin 4, ∑ j : Fin 4, c i j *
      actualCanonicalChartScalar S hS q 2 0 0 ![i,j] out (v2-w2) z) =
        2*(∑ i : Fin 4, ∑ j : Fin 4, c i j *
          actualCanonicalChartScalar S hS q 2 0 0 ![i,j] out v2 z) -
        2*(∑ i : Fin 4, ∑ j : Fin 4, c i j *
          actualCanonicalChartScalar S hS q 2 0 0 ![i,j] out w2 z)
    have hs (i j : Fin 4) := hz2 ![i,j] out hzU
    simp_rw [hs,mul_sub,Finset.sum_sub_distrib]
    ring

#print axioms actualH0NormalSourceRows_sub_ae
#print axioms actualH0OrdinarySourceRows_sub_ae
end KnotHolonomy.ContractRevision20261030.ActualH0LocalSourceSubtraction
end
