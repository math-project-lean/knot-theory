import KnotHolonomy.ContractRevision20261030.ActualRegularLogLocalMatrices
import KnotHolonomy.ContractRevision20261030.ActualH0LocalSourceSubtraction
import KnotHolonomy.ContractRevision20261030.ActualReferencePairNormalWeak
import KnotHolonomy.ContractRevision20261030.ActualReferencePairOrdinaryWeak

set_option maxHeartbeats 8000000

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The original pair source equals its genuine output forcing minus the
actual logarithmic zeroth-order matrix applied to the SAME original H0
value. PhysicalRealization and the existing cover/chart AE transfer are
used before the pointwise log dictionary. The normal statement uses
volume on each compact subset of the FULL original cover. Nothing is
prescribed pointwise on its null axis.

Only the order-zero bounded log map is used to identify its physical
output. High regularity is NOT inferred from its H0 boundedness.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualReferencePairLogRows
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeTensorTraceLast NativeCanonicalNormalTensor
open NativeWeakCurvatureConstruction NativeNormalCoverAlmostEverywhere
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.TraceLinearMap
open KnotHolonomy.ContractRevision20261029
open ActualCanonicalChartLinear ActualNormalCoulombValueL2 ActualNormalFourSourceL2
open ActualOrdinaryChartCoefficients ActualOrdinaryLowerRows ActualOrdinaryRowSourcePairing
open ActualOrdinaryMaximalL2
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualReferencePairClosure ActualReferencePairLogTensor
open ActualReferencePairUnweightedSource ActualAuxiliaryTargetH0Linear ActualH0SelfDualOutputMap
open ActualCanonicalH0PhysicalReadout ActualH0NormalReadouts
open ActualH0OrdinaryReadouts ActualH0OrdinaryReadoutPhysical
open ActualReferencePairNormalWeak ActualReferencePairOrdinaryWeak
open ActualRegularLogLocalMatrices ActualH0LocalSourceSubtraction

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

def actualReferencePairNormalForcing
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (s : Completion.Surface disk) (z0 : Model 4)
    (x : actualReferencePairSpace S D0) : Fin 4 → Fin coefficientDimension → Model 4 → ℝ :=
  actualH0NormalSourceRows S hS s z0
    (actualLowerTargetScalarH0Map S (actualReferencePairOutput S D0 x))
    (actualLowerTargetTwoH0Map S (actualReferencePairOutput S D0 x))

def actualReferencePairOrdinaryForcing
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (x : actualReferencePairSpace S D0) : Fin 4 → Fin coefficientDimension → Model 4 → ℝ :=
  actualH0OrdinarySourceRows S hS q z0
    (actualLowerTargetScalarH0Map S (actualReferencePairOutput S D0 x))
    (actualLowerTargetTwoH0Map S (actualReferencePairOutput S D0 x))

variable {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

theorem actualReferencePairNormalLogRows_matrix_ae
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPU : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (x : actualReferencePairSpace S D0) :
    ∀ᵐ z ∂volume.restrict P, ∀ r out,
      actualH0NormalSourceRows S hS s z0
        (originalSobolevTraceMap S hS 0 0 (actualReferencePairLogTensorMap S hS hphi D0 x))
        (actualH0SelfDualOutputMap S hS (actualReferencePairLogTensorMap S hS hphi D0 x)) r out z =
      ∑ i : Fin 4 × Fin coefficientDimension,
        actualNormalLogScalarMatrix S hphi s z0 r out i.1 i.2 z *
          actualReferencePairNormalValue S hS D0 s z0 x i.1 i.2 z := by
  let b := actualCanonicalTensor S hS 1 0 0 (actualReferencePairValue S D0 x)
  have hb := actualCanonicalH0_physical S hS 1 (actualReferencePairValue S D0 x)
  have hlog := actualReferencePairLogTensor_physical S hS hphi D0 x b hb
  have htrace := originalSobolevTraceMap_physical S hS 0 0
    (actualReferencePairLogTensorMap S hS hphi D0 x)
    (nativeLogTensor S.bundle S.weight b) hlog
  have htwo := actualH0SelfDualOutputMap_physical S hS
    (actualReferencePairLogTensorMap S hS hphi D0 x)
    (nativeLogTensor S.bundle S.weight b) hlog
  have hrows := actualH0NormalSourceRows_physical_ae S hS q0 s z0 P hP hPU
    _ _ _ _ htrace htwo
  have hvalue := actualH0NormalFrozenValue_physical_ae S hS q0 s z0 P hP hPU
    (actualReferencePairValue S D0 x) b hb
  filter_upwards [hrows,hvalue,ae_restrict_mem hP.measurableSet,
    ae_restrict_of_ae actualNormalProjection_ne_zero_ae] with z hr hv hz hn
  let zz : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart :=
    ⟨z,actualOffAxisSource_mem_of_normalProjection_ne_zero S.completion nu
      (S.atlas.charts s).chart z (hPU hz) hn⟩
  intro r out
  rw [hr r out,actualNormalLogRowOperator_physical S hphi hS s z0 hz0 b zz r,
    actualNormalLogScalarMatrix_expansion S hphi s z0 hz0 r out]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hv i.1 i.2]
  rfl

theorem actualReferencePairOrdinaryLogRows_matrix_ae
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target)
    (x : actualReferencePairSpace S D0) :
    ∀ᵐ z ∂volume, z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q → ∀ r out,
      actualH0OrdinarySourceRows S hS q z0
        (originalSobolevTraceMap S hS 0 0 (actualReferencePairLogTensorMap S hS hphi D0 x))
        (actualH0SelfDualOutputMap S hS (actualReferencePairLogTensorMap S hS hphi D0 x)) r out z =
      ∑ i : Fin 4 × Fin coefficientDimension,
        actualOrdinaryLogScalarMatrix S (phi := S.weight) q z0 r out i.1 i.2 z *
          actualReferencePairOrdinaryValue S hS D0 q z0 x i.1 i.2 z := by
  let b := actualCanonicalTensor S hS 1 0 0 (actualReferencePairValue S D0 x)
  have hb := actualCanonicalH0_physical S hS 1 (actualReferencePairValue S D0 x)
  have hlog := actualReferencePairLogTensor_physical S hS hphi D0 x b hb
  have htrace := originalSobolevTraceMap_physical S hS 0 0
    (actualReferencePairLogTensorMap S hS hphi D0 x)
    (nativeLogTensor S.bundle S.weight b) hlog
  have htwo := actualH0SelfDualOutputMap_physical S hS
    (actualReferencePairLogTensorMap S hS hphi D0 x)
    (nativeLogTensor S.bundle S.weight b) hlog
  have hrows := actualH0OrdinarySourceRows_physical_ae S hS q z0 _ _ _ _ htrace htwo
  filter_upwards [hrows] with z hr
  intro hz r out
  rw [hr hz r out,actualOrdinaryLogRowLinear_physical S hphi q z0 z hz b r out,
    actualOrdinaryLogScalarMatrix_expansion S q z0 hz0]
  apply Finset.sum_congr rfl
  intro i _
  rw [actualOrdinaryFrozenArray_repr S q z0 z hz b i.1 i.2]
  rfl

theorem actualReferencePairNormalSource_forcing_log_ae
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPU : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (x : actualReferencePairSpace S D0) :
    ∀ᵐ z ∂volume.restrict P, ∀ r out,
      actualReferencePairNormalSource S hS hphi D0 s z0 x r out z =
        actualReferencePairNormalForcing S hS D0 s z0 x r out z -
          ∑ i : Fin 4 × Fin coefficientDimension,
            actualNormalLogScalarMatrix S hphi s z0 r out i.1 i.2 z *
              actualReferencePairNormalValue S hS D0 s z0 x i.1 i.2 z := by
  have hs := actualH0NormalSourceRows_sub_ae S hS q0 s z0 P hP hPU
    (actualLowerTargetScalarH0Map S (actualReferencePairOutput S D0 x))
    (originalSobolevTraceMap S hS 0 0 (actualReferencePairLogTensorMap S hS hphi D0 x))
    (actualLowerTargetTwoH0Map S (actualReferencePairOutput S D0 x))
    (actualH0SelfDualOutputMap S hS (actualReferencePairLogTensorMap S hS hphi D0 x))
  filter_upwards [hs,actualReferencePairNormalLogRows_matrix_ae S hS hphi
    D0 q0 s z0 hz0 P hP hPU x] with z hz hl
  intro r out
  have he := hz r out
  rw [hl r out] at he
  simpa only [actualReferencePairNormalSource,actualReferencePairNormalForcing,
    actualReferencePairScalarSourceMap,actualReferencePairTwoSourceMap,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply] using he

theorem actualReferencePairOrdinarySource_forcing_log_ae
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target)
    (x : actualReferencePairSpace S D0) :
    ∀ᵐ z ∂volume, z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q → ∀ r out,
      actualReferencePairOrdinarySource S hS hphi D0 q z0 x r out z =
        actualReferencePairOrdinaryForcing S hS D0 q z0 x r out z -
          ∑ i : Fin 4 × Fin coefficientDimension,
            actualOrdinaryLogScalarMatrix S (phi := S.weight) q z0 r out i.1 i.2 z *
              actualReferencePairOrdinaryValue S hS D0 q z0 x i.1 i.2 z := by
  have hs := actualH0OrdinarySourceRows_sub_ae S hS q z0
    (actualLowerTargetScalarH0Map S (actualReferencePairOutput S D0 x))
    (originalSobolevTraceMap S hS 0 0 (actualReferencePairLogTensorMap S hS hphi D0 x))
    (actualLowerTargetTwoH0Map S (actualReferencePairOutput S D0 x))
    (actualH0SelfDualOutputMap S hS (actualReferencePairLogTensorMap S hS hphi D0 x))
  filter_upwards [hs,actualReferencePairOrdinaryLogRows_matrix_ae S hS hphi
    D0 q z0 hz0 x] with z hs hl
  intro hz r out
  have he := hs hz r out
  rw [hl hz r out] at he
  simpa only [actualReferencePairOrdinarySource,actualReferencePairOrdinaryForcing,
    actualReferencePairScalarSourceMap,actualReferencePairTwoSourceMap,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply] using he

#print axioms actualReferencePairNormalLogRows_matrix_ae
#print axioms actualReferencePairOrdinaryLogRows_matrix_ae
#print axioms actualReferencePairNormalSource_forcing_log_ae
#print axioms actualReferencePairOrdinarySource_forcing_log_ae
end KnotHolonomy.ContractRevision20261030.ActualReferencePairLogRows
end
