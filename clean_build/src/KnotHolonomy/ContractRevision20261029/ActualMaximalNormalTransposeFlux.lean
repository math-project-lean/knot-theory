import KnotHolonomy.ContractRevision20261029.ActualNormalTransposeScalarFlux
import KnotHolonomy.ContractRevision20261029.ActualNormalCovariantWeakIntegral
import KnotHolonomy.ContractRevision20261029.ActualLocalFluxLocality

set_option maxHeartbeats 8000000

/-! The ORIGINAL maximal oneform graph itself supplies the finite flux
equation for every constant normal tensor test. Original physical
sheet equations are scalarized, glued, and extended across the original
null axis. The full reference/LC lower term has its original positive
source sign; no weak equation or H1 property is assumed as input. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261029.ActualMaximalNormalTransposeFlux
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFredholm NativeEndParameterGeometry NativeCanonicalNormalTensor
open NativeNormalCoverAlmostEverywhere NativeNormalChartVolume
open ActualSupportedEndSuspension ActualNormalCovariantMaximalWeak ActualNormalCovariantWeakIntegral
open ActualNormalFullSourcePairing ActualRoughEndNormalL2 ActualNormalTransposeScalarFlux ActualLocalFluxLocality

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (s : Completion.Surface disk) (circle0 : Circle) (side : Bool)
  (anchor : physicalEndOpen S.completion side)

local instance tensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance tensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

theorem actualMaximalNormalTranspose_full_flux
    (U : Set (Model 4))
    (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hUtail : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ U → coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (hchi : ∀ t, HasDerivAt chi (chiTime t) t) (hchiTime : Continuous chiTime)
    (hcchi : HasCompactSupport chi)
    (huw : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
        (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph)
    (hs : tsupport chi ⊆ Ioi (1 : ℝ)) (E : NormalOneTensor) :
    let A := nativeNormalTensorPullback S s
      (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi)
    let G := nativeNormalTensorPullback S s
      (actualPhysicalFullSourceEncoding S circle0 side anchor u w chi chiTime)
    (∀ index, LocallyL2 U (actualNormalTransposeScalarFlux S hS s circle0 side anchor A E index)) ∧
      LocallyL2 U (actualNormalTransposeScalarSource S hS s circle0 side anchor A G E) ∧
      ∀ test : Model 4 → ℝ, ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ U →
        (∫ z, actualNormalTransposeScalarSource S hS s circle0 side anchor A G E z*test z) =
          -(∑ index : TransposeFluxIndex, ∫ z,
            actualNormalTransposeScalarFlux S hS s circle0 side anchor A E index z*
              fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ index.2.2.2)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let A := nativeNormalTensorPullback S s
    (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi)
  let G := nativeNormalTensorPullback S s
    (actualPhysicalFullSourceEncoding S circle0 side anchor u w chi chiTime)
  have hAc : ∀ P, IsCompact P → P ⊆ U → MemLp A 2 (volume.restrict P) := by
    intro P hP hPU
    exact actualSignedBoundarySuspension_normal_compact_memLp S hS s (if side then 1 else -1)
      (by cases side <;> norm_num) circle0 side anchor u chi
      (continuous_iff_continuousAt.mpr (fun t => (hchi t).continuousAt)) hcchi P hP (hPU.trans hUc)
  have hGc : ∀ P, IsCompact P → P ⊆ U → MemLp G 2 (volume.restrict P) := by
    intro P hP hPU
    exact actualPhysicalFullSourceEncoding_normal_compact_memLp S hS circle0 side anchor s
      u w chi chiTime hchi hchiTime hcchi P hP (hPU.trans hUc)
  have hc := actualNormalTranspose_scalar_coefficients_locallyL2 S hS s circle0 side anchor
    U hUc hUtail A G E hAc hGc
  refine ⟨hc.1,hc.2.2.2,?_⟩
  apply actualOffAxisLocalFlux_full_test U _ _
    (fun index : TransposeFluxIndex => EuclideanSpace.basisFun (Fin 4) ℝ index.2.2.2) hc.1 hc.2.2.2
  intro z hz
  have hzoff := actualOffAxisSource_mem_of_normalProjection_ne_zero S.completion nu
    (S.atlas.charts s).chart z (hUc hz.1) hz.2
  obtain ⟨W,hW,hzW,hWoff,hweak⟩ := exists_actualNormalCovariantMaximalWeak_integral
    S hS s circle0 side anchor ⟨z,hzoff⟩ (hUtail ⟨z,hzoff⟩ hz.1)
  refine ⟨W,hW,hzW,?_⟩
  intro test htest htc hsub
  have htestU : tsupport test ⊆ U := hsub.trans (inter_subset_left.trans inter_subset_left)
  have hT : ContDiff ℝ ∞ (fun y => test y • E) := htest.smul contDiff_const
  have hTc : HasCompactSupport (fun y => test y • E) := htc.smul_right
  have hTs : tsupport (fun y => test y • E) ⊆ W :=
    (tsupport_smul_subset_left test (fun _ => E)).trans (hsub.trans inter_subset_right)
  obtain ⟨hIold,hIsold,heq⟩ := hweak (fun y => test y • E) hT hTc hTs
    u w chi chiTime hchi hchiTime hcchi huw hs
  have hIflux (index : TransposeFluxIndex) : Integrable (fun y =>
      actualNormalTransposeScalarFlux S hS s circle0 side anchor A E index y*
        fderiv ℝ test y (EuclideanSpace.basisFun (Fin 4) ℝ index.2.2.2)) :=
    nativeLocalL2_testPairing_integrable U _ (hc.1 index) (tsupport test) htc htestU _
      (((htest.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn)
      (fun y hy => by rw [fderiv_of_notMem_tsupport ℝ hy]; rfl)
  have hIlower : Integrable (fun y =>
      actualNormalTransposeScalarLower S hS s circle0 side anchor A E y*test y) :=
    nativeLocalL2_testPairing_integrable U _ hc.2.1 (tsupport test) htc htestU _
      htest.continuous.continuousOn (fun y hy => image_eq_zero_of_notMem_tsupport hy)
  have hIvalue : Integrable (fun y =>
      actualNormalTransposeScalarValue S hS s circle0 side anchor G E y*test y) :=
    nativeLocalL2_testPairing_integrable U _ hc.2.2.1 (tsupport test) htc htestU _
      htest.continuous.continuousOn (fun y hy => image_eq_zero_of_notMem_tsupport hy)
  have hleft : actualNormalCovariantTransposeIntegrand S hS s circle0 side anchor
      (fun y => test y • E) u chi = fun y =>
      -(∑ index : TransposeFluxIndex,
        actualNormalTransposeScalarFlux S hS s circle0 side anchor A E index y*
          fderiv ℝ test y (EuclideanSpace.basisFun (Fin 4) ℝ index.2.2.2)) -
        actualNormalTransposeScalarLower S hS s circle0 side anchor A E y*test y := by
    funext y
    exact actualNormalTranspose_scalar_test_pointwise S hS s circle0 side anchor A E test y
      ((htest.differentiable (by simp)).differentiableAt)
  have hright : actualNormalFullSourceIntegrand S hS s circle0 side anchor
      (fun y => test y • E) u w chi chiTime = fun y =>
      actualNormalTransposeScalarValue S hS s circle0 side anchor G E y*test y := by
    funext y
    simp only [actualNormalFullSourceIntegrand,actualNormalTransposeScalarValue,
      ContinuousMultilinearMap.smul_apply,real_inner_smul_right]
    rw [← Finset.mul_sum]
    ring
  rw [hleft,hright] at heq
  dsimp only at heq
  have hIneg : Integrable (fun y => -(∑ index : TransposeFluxIndex,
      actualNormalTransposeScalarFlux S hS s circle0 side anchor A E index y*
        fderiv ℝ test y (EuclideanSpace.basisFun (Fin 4) ℝ index.2.2.2))) := by
    exact (integrable_finsetSum Finset.univ (fun i _ => hIflux i)).neg.congr
      (Filter.Eventually.of_forall (fun y => rfl))
  rw [integral_sub hIneg hIlower,
    integral_neg,integral_finsetSum Finset.univ (fun i _ => hIflux i)] at heq
  have hsource : (fun y => actualNormalTransposeScalarSource S hS s circle0 side anchor A G E y*test y) =
      fun y => actualNormalTransposeScalarValue S hS s circle0 side anchor G E y*test y+
        actualNormalTransposeScalarLower S hS s circle0 side anchor A E y*test y := by
    funext y
    unfold actualNormalTransposeScalarSource
    ring
  rw [hsource,integral_add hIvalue hIlower]
  linarith only [heq]

#print axioms actualMaximalNormalTranspose_full_flux
end KnotHolonomy.ContractRevision20261029.ActualMaximalNormalTransposeFlux
end
