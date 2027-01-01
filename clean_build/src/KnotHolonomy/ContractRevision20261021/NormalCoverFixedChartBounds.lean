import KnotHolonomy.ContractRevision20261020.NativeAdjointChartIsometry
import KnotHolonomy.ContractRevision20261020.NativeContinuousTensorNormalLift
import KnotHolonomy.ContractRevision20261020.NativeCanonicalNormalTensor

/-!
The actual normal pullback is bounded by the SAME fixed-chart model tensor
on each compact off-axis set. The original actual adjoint chart is an
isometry; the only variable norm factor is the actual covering derivative,
which is smooth in the genuine fixed chart. This is a pointwise estimate.
No vector measurability or Lp conclusion is inferred from a norm identity.

SOURCE CANDIDATE: native source and fresh owned audit have not been run.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.NormalCoverFixedChartBounds
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeAdjointChartIsometry
open KnotHolonomy.ContractRevision20261020.NativeOrbifoldFiberChartContinuity
open KnotHolonomy.ContractRevision20261020.NativeContinuousTensorNormalLift
open KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorAssembly
open KnotHolonomy.ContractRevision20261020.NativeCoverCoordinateDifferential
open KnotHolonomy.ContractRevision20261020.NativeCanonicalNormalTensor

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : Geometry E)
  {nu : ℕ} {omega : ℝ} (C : OrbifoldChart E nu omega)

/-- This pointwise map uses the actual SAME fiber norm and actual fixed
bundle trivialization. It is an isometry wherever that chart is defined. -/
theorem actualFiberChartMap_norm
    (a : ASDGeometry.Complement G) (z : OffAxisSource (G := G) nu C.chart) :
    letI := J.fiberBundle; letI := J.vectorBundle
    ∀ (hz : coverPoint nu C.chart z ∈ (trivializationAt AdjointModel (Fiber E) a).baseSet)
      (v : AdjointModel), ‖actualOrbifoldFiberChartMap E J C a z v‖ = ‖v‖ := by
  letI := J.fiberBundle; letI := J.vectorBundle
  intro hz v
  let e := trivializationAt AdjointModel (Fiber E) a
  let q := coverPoint nu C.chart z
  have h := continuousLinearEquivAt_norm E J a q hz (e.symmL ℝ q v)
  rw [e.coe_continuousLinearEquivAt_eq hz, e.continuousLinearMapAt_symmL hz] at h
  rw [actualOrbifoldFiberChartMap_apply, LinearIsometryEquiv.norm_map]
  exact h.symm

variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)

/-- At a fixed off-axis point, only the original derivative of the
covering coordinates appears in the norm factor. The tensor is arbitrary. -/
theorem normalTensorPullback_fixedChart_norm_le
    (s : Completion.Surface d) (a : ASDGeometry.Complement S.completion)
    {p : ℕ} (T : CovariantTensor S.bundle p)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ hz : coverPoint nu (S.atlas.charts s).chart z ∈
        nativeTensorChartBase (n := 4) AdjointModel (V := Fiber S.bundle) a,
      ‖nativeNormalTensorPullback S s T z.val‖ ≤
        ‖fderiv ℝ (coverCoordinates S.bundle (S.atlas.charts s) a) z.val‖ ^ p *
        ‖nativeFixedChartModelTensor AdjointModel a T
          (coverPoint nu (S.atlas.charts s).chart z)‖ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro hz
  let R := actualOrbifoldFiberChartMap S.bundle S.adjoint (S.atlas.charts s) a z
  let L := fderiv ℝ (coverCoordinates S.bundle (S.atlas.charts s) a) z.val
  let M := nativeFixedChartModelTensor AdjointModel a T
    (coverPoint nu (S.atlas.charts s).chart z)
  have hR : ‖R‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound R (by norm_num)
    intro v
    simpa only [one_mul] using
      (actualFiberChartMap_norm S.bundle S.adjoint (S.atlas.charts s) a z hz.2 v).le
  rw [← actualTensorLift_fixedChart S.bundle S.adjoint (S.atlas.charts s) T
    (nativeNormalTensorPullback S s T) (nativeNormalTensorPullback_offAxis S s T) a z hz]
  change ‖R.compContinuousMultilinearMap (M.compContinuousLinearMap (fun _ : Fin p => L))‖ ≤ _
  calc
    _ ≤ ‖R‖ * ‖M.compContinuousLinearMap (fun _ : Fin p => L)‖ :=
      ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ ≤ ‖M.compContinuousLinearMap (fun _ : Fin p => L)‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hR (norm_nonneg _)
    _ ≤ ‖M‖ * ∏ _ : Fin p, ‖L‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖L‖ ^ p * ‖M‖ := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]

/-- One finite constant controls all actual tensors on the SAME compact
off-axis set. No tensor smoothness, preferred selector, or norm integrability
is required for this purely pointwise bound. -/
theorem normalTensorPullback_fixedChart_compact_bound
    (s : Completion.Surface d) (a : ASDGeometry.Complement S.completion)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPO : P ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (p : ℕ) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    (∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ P → coverPoint nu (S.atlas.charts s).chart z ∈
        nativeTensorChartBase (n := 4) AdjointModel (V := Fiber S.bundle) a) →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T : CovariantTensor S.bundle p,
      ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
        z.val ∈ P → ‖nativeNormalTensorPullback S s T z.val‖ ≤ B *
          ‖nativeFixedChartModelTensor AdjointModel a T
            (coverPoint nu (S.atlas.charts s).chart z)‖ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro hbase
  let D := fun z => fderiv ℝ (coverCoordinates S.bundle (S.atlas.charts s) a) z
  have hD : ContinuousOn D P := by
    intro z hz
    let zz : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := ⟨z, hPO hz⟩
    exact ((coverCoordinates_contDiffAt S.bundle (S.atlas.charts s) a zz
      (hbase zz hz).1).continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨B0, hB0⟩ := hP.exists_bound_of_continuousOn hD
  let B := max B0 0
  have hB : 0 ≤ B := le_max_right _ _
  refine ⟨B ^ p, pow_nonneg hB p, ?_⟩
  intro T z hz
  have hDle : ‖D z.val‖ ≤ B := (hB0 z.val hz).trans (le_max_left _ _)
  exact (normalTensorPullback_fixedChart_norm_le S s a T z (hbase z hz)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hDle p) (norm_nonneg _))

#print axioms actualFiberChartMap_norm
#print axioms normalTensorPullback_fixedChart_norm_le
#print axioms normalTensorPullback_fixedChart_compact_bound
end KnotHolonomy.ContractRevision20261021.NormalCoverFixedChartBounds
