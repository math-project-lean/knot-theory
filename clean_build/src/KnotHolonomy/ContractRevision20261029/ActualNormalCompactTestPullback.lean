import KnotHolonomy.ContractRevision20261029.ActualCompactNormalRowTests

/-! Smooth compact model tests obtained from the SAME physical tests by
restricting to the chosen injective normal sheet. Only test tensors are
restricted. Their values and reference covariant derivatives on the sheet
are unchanged, so the established normal Green identities apply. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualNormalCompactTestPullback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeNormalCoverCovariantTensor
open KnotHolonomy.ContractRevision20261021.SmoothNormalCoverTransport
open ActualNormalPhysicalTestJets

section Indicator
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem compactSheetIndicator_contDiff
    (U P : Set (Model 4)) (hU : IsOpen U) (hP : IsCompact P) (hPU : P ⊆ U)
    (f : Model 4 → W) (hf : ContDiffOn ℝ ∞ f U) (hzero : ∀ z ∈ U, z ∉ P → f z = 0) :
    ContDiff ℝ ∞ (U.indicator f) ∧ HasCompactSupport (U.indicator f) ∧
      tsupport (U.indicator f) ⊆ P := by
  classical
  have hsp : Function.support (U.indicator f) ⊆ P := by
    intro z hz
    by_contra hzP
    apply hz
    by_cases hzU : z ∈ U
    · rw [indicator_of_mem hzU,hzero z hzU hzP]
    · exact indicator_of_notMem hzU f
  have hts : tsupport (U.indicator f) ⊆ P := closure_minimal hsp hP.isClosed
  refine ⟨?_,hP.of_isClosed_subset (isClosed_tsupport _) hts,hts⟩
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ U
  · apply (hf.contDiffAt (hU.mem_nhds hz)).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hz] with y hy
    exact indicator_of_mem hy f
  · apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : Model 4 => (0 : W)) z).congr_of_eventuallyEq
    apply notMem_tsupport_iff_eventuallyEq.mp
    exact fun hh => hz (hPU (hts hh))
end Indicator

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)

local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

def actualNormalSheetTensorTest {p : ℕ} (s : Completion.Surface disk)
    (U : Set (Model 4)) (T : CovariantTensor S.bundle p) :
    Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel :=
  U.indicator (nativeNormalTensorPullback S s T)

theorem actualNormalSheetTensorTest_contDiff {p : ℕ}
    (s : Completion.Surface disk) (U P : Set (Model 4)) (hU : IsOpen U)
    (hUoff : U ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hP : IsCompact P) (hPU : P ⊆ U) (T : CovariantTensor S.bundle p)
    (hT : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel T)
    (hzero : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ U → z.val ∉ P → T (coverPoint nu (S.atlas.charts s).chart z) = 0) :
    ContDiff ℝ ∞ (actualNormalSheetTensorTest S s U T) ∧
      HasCompactSupport (actualNormalSheetTensorTest S s U T) ∧
      tsupport (actualNormalSheetTensorTest S s U T) ⊆ P := by
  apply compactSheetIndicator_contDiff U P hU hP hPU
    (nativeNormalTensorPullback S s T) ((nativeNormalTensorPullback_contDiffOn_offAxis S s T hT).mono hUoff)
  intro y hy hyP
  apply ContinuousMultilinearMap.ext
  intro v
  rw [nativeNormalTensorPullback_offAxis S s T ⟨y,hUoff hy⟩,hzero ⟨y,hUoff hy⟩ hy hyP]
  change (S.atlas.charts s).fiberIsometry ⟨y,hUoff hy⟩ 0 = 0
  exact map_zero _

theorem actualNormalSheetTensorTest_value {p : ℕ}
    (s : Completion.Surface disk) (U : Set (Model 4)) (T : CovariantTensor S.bundle p)
    (z : Model 4) (hz : z ∈ U) :
    actualNormalSheetTensorTest S s U T z = nativeNormalTensorPullback S s T z :=
  indicator_of_mem hz _

theorem actualNormalSheetTensorTest_covariant {p : ℕ}
    (s : Completion.Surface disk) (U : Set (Model 4)) (hU : IsOpen U)
    (T : CovariantTensor S.bundle p) (z : Model 4) (hz : z ∈ U) :
    actualReferenceCoverCovariantTensor S hS s (actualNormalSheetTensorTest S s U T) z =
      actualReferenceCoverCovariantTensor S hS s (nativeNormalTensorPullback S s T) z := by
  apply actualReferenceCoverCovariantTensor_congr_germ
  filter_upwards [hU.mem_nhds hz] with y hy
  exact actualNormalSheetTensorTest_value S s U T y hy

#print axioms compactSheetIndicator_contDiff
#print axioms actualNormalSheetTensorTest_contDiff
#print axioms actualNormalSheetTensorTest_covariant
end KnotHolonomy.ContractRevision20261029.ActualNormalCompactTestPullback
end
