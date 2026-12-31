import KnotHolonomy.ProofExecution20261113.OriginalTheActualClosedTargetHasDenseSmoothSelfDualTwoSlotTests
import KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalHighPairIsPureForTheSameFaithfulTarget

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal

open OriginalASDRegularSourcePRO002RealizationNativeSubmodules

namespace KnotHolonomy.ProofExecution20261113.OriginalTheProjectedFaithfulTargetSuppliesItsWholeDenseTestFamily

universe u

theorem the_projected_faithful_target_supplies_its_whole_dense_test_family :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    ∀ m : ℕ, ∀ Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure m),
      (Y : Set (ASDLinearization.TargetSpace S.measure m)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m →
    let V := originalNativeSobolevSubmodule S 0 (m-1);
    let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure;
    ∀ (Aall : Y →L[ℝ] H)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ y : Y, ∀ᵐ p ∂S.measure, targetFrame p (Aall y p) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) →
    ∃ q : Y →L[ℝ] V, ∃ i : V →L[ℝ] Y, ∃ D : Y →L[ℝ] Y,
      (∀ y : Y, (q y).val = (WithLp.ofLp y.val).1) ∧
      (∀ v : V, (i v).val = WithLp.toLp 2 (v.val, 0)) ∧
      (∀ v : V, q (i v) = v) ∧
      (∀ y : Y, D y = y - i (q y)) ∧
      (∀ y : Y, (D y).val = WithLp.toLp 2 (0, (WithLp.ofLp y.val).2)) ∧
      (∀ y : Y, q (D y) = 0) ∧
      (∀ y : Y, D (D y) = D y) ∧
      (∀ y : Y, q y = 0 ↔ (WithLp.ofLp y.val).1 0 = 0) ∧
      (∀ y : Y, D y = 0 ↔ (WithLp.ofLp y.val).2 0 = 0) ∧
    ∃ A : Y →L[ℝ] H,
      A = Aall.comp D ∧
      (∀ y : Y, ∀ᵐ p ∂S.measure, targetFrame p (A y p) =
        WithLp.toLp 2 (0, (WithLp.ofLp y.val).2 0 p)) ∧
      (∀ y : Y, q y = 0 → A y = Aall y) ∧
      (∀ v : V, A (i v) = 0) ∧
      (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (B : X →L[ℝ] X →L[ℝ] Y),
        (∀ x z : X, ∀ᵐ p ∂S.measure,
          (WithLp.ofLp (targetFrame p (Aall (B x z) p))).1 = 0) →
        ∀ x z : X, q (B x z) = 0 ∧ D (B x z) = B x z ∧ A (B x z) = Aall (B x z)) ∧
    let g := S.metricData.metric
    let ad := ASDAdjoint.AdjointModel
    let μ := S.measure
    let val := fun (q : P) (p : ℕ) (X : ASDAdjoint.CovariantTensor S.bundle p) =>
      CFCMetricReadout.originalTensorReadout ad g q ASDDomains.coefficientBasis (X q)
    let VF := ∀ q : P, TangentSpace (𝓡 4) q
    let smooth := fun (V : VF) (q : P) =>
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 4) P)) q
    let good := fun (f : ∀ q : P, ASDAdjoint.Fiber S.bundle q) (q : P) =>
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ad)) ∞
        (fun x => (⟨x, f x⟩ : TotalSpace ad (ASDAdjoint.Fiber S.bundle))) q
    let read := fun (q : P) (U : ASDClosedGraph.TwoForm S.bundle) =>
      (WithLp.toLp 2 (0, val q 2 (fun r => (U r).toContinuousMultilinearMap)) :
        NativePointRows)
    ∃ S₀ : Set Y, Dense S₀ ∧
    ∀ y ∈ S₀, ∃ F : ASDClosedGraph.TwoForm S.bundle,
      (∀ᵐ q ∂μ, targetFrame q ((A y) q) = read q F) ∧
      (∀ q : P, ∀ V W : VF, smooth V q → smooth W q →
        good (fun x => F x ![V x,W x]) q) ∧
      (∀ᵐ q ∂μ,
        let V := TangentSpace (𝓡 4) q
        let Wq := ASDAdjoint.Fiber S.bundle q
        let sd := fun U : V [⋀^Fin 2]→L[ℝ] Wq =>
          (1 / 2 : ℝ) • (U + ASDGeometry.hodgeAt G g q U)
        sd (F q) = F q) := by
  intro K disk ν omega S hGeom G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : MeasurableSpace P := borel P
  intro m Y hY V H Aall targetFrame hread
  obtain ⟨q, i, D, hq, hi, hqi, hD, hval, hqD, hDD, hs, ht, A, hA, hr, heq, hz, hB⟩ :=
    OriginalEveryPhysicalHighPairIsPureForTheSameFaithfulTarget.every_physical_high_pair_is_pure_for_the_same_faithful_target
      S hGeom m Y hY Aall targetFrame hread
  refine ⟨q, i, D, hq, hi, hqi, hD, hval, hqD, hDD, hs, ht, A, hA, hr, heq, hz, hB, ?_⟩
  intro g ad μ val VF smooth good read
  let S₀ : Set Y := {y | y.val ∈
    ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas g μ S.reference S.nativeAdjoint m}
  obtain ⟨hd, htests⟩ :=
    OriginalTheActualClosedTargetHasDenseSmoothSelfDualTwoSlotTests.the_actual_closed_target_has_dense_smooth_self_dual_two_slot_tests
      S hGeom m Y hY
  refine ⟨S₀, hd, ?_⟩
  intro y hy
  obtain ⟨F, hreadF, hgood, _, hsd⟩ := htests y hy
  refine ⟨F, ?_, hgood, ?_⟩
  · filter_upwards [hr y, hreadF] with x hx hxF
    exact hx.trans hxF
  · exact Filter.Eventually.of_forall hsd

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    ∀ m : ℕ, ∀ Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure m),
      (Y : Set (ASDLinearization.TargetSpace S.measure m)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m →
    let V := originalNativeSobolevSubmodule S 0 (m-1);
    let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure;
    ∀ (Aall : Y →L[ℝ] H)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ y : Y, ∀ᵐ p ∂S.measure, targetFrame p (Aall y p) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) →
    ∃ q : Y →L[ℝ] V, ∃ i : V →L[ℝ] Y, ∃ D : Y →L[ℝ] Y,
      (∀ y : Y, (q y).val = (WithLp.ofLp y.val).1) ∧
      (∀ v : V, (i v).val = WithLp.toLp 2 (v.val, 0)) ∧
      (∀ v : V, q (i v) = v) ∧
      (∀ y : Y, D y = y - i (q y)) ∧
      (∀ y : Y, (D y).val = WithLp.toLp 2 (0, (WithLp.ofLp y.val).2)) ∧
      (∀ y : Y, q (D y) = 0) ∧
      (∀ y : Y, D (D y) = D y) ∧
      (∀ y : Y, q y = 0 ↔ (WithLp.ofLp y.val).1 0 = 0) ∧
      (∀ y : Y, D y = 0 ↔ (WithLp.ofLp y.val).2 0 = 0) ∧
    ∃ A : Y →L[ℝ] H,
      A = Aall.comp D ∧
      (∀ y : Y, ∀ᵐ p ∂S.measure, targetFrame p (A y p) =
        WithLp.toLp 2 (0, (WithLp.ofLp y.val).2 0 p)) ∧
      (∀ y : Y, q y = 0 → A y = Aall y) ∧
      (∀ v : V, A (i v) = 0) ∧
      (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (B : X →L[ℝ] X →L[ℝ] Y),
        (∀ x z : X, ∀ᵐ p ∂S.measure,
          (WithLp.ofLp (targetFrame p (Aall (B x z) p))).1 = 0) →
        ∀ x z : X, q (B x z) = 0 ∧ D (B x z) = B x z ∧ A (B x z) = Aall (B x z)) ∧
    let g := S.metricData.metric
    let ad := ASDAdjoint.AdjointModel
    let μ := S.measure
    let val := fun (q : P) (p : ℕ) (X : ASDAdjoint.CovariantTensor S.bundle p) =>
      CFCMetricReadout.originalTensorReadout ad g q ASDDomains.coefficientBasis (X q)
    let VF := ∀ q : P, TangentSpace (𝓡 4) q
    let smooth := fun (V : VF) (q : P) =>
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 4) P)) q
    let good := fun (f : ∀ q : P, ASDAdjoint.Fiber S.bundle q) (q : P) =>
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ad)) ∞
        (fun x => (⟨x, f x⟩ : TotalSpace ad (ASDAdjoint.Fiber S.bundle))) q
    let read := fun (q : P) (U : ASDClosedGraph.TwoForm S.bundle) =>
      (WithLp.toLp 2 (0, val q 2 (fun r => (U r).toContinuousMultilinearMap)) :
        NativePointRows)
    ∃ S₀ : Set Y, Dense S₀ ∧
    ∀ y ∈ S₀, ∃ F : ASDClosedGraph.TwoForm S.bundle,
      (∀ᵐ q ∂μ, targetFrame q ((A y) q) = read q F) ∧
      (∀ q : P, ∀ V W : VF, smooth V q → smooth W q →
        good (fun x => F x ![V x,W x]) q) ∧
      (∀ᵐ q ∂μ,
        let V := TangentSpace (𝓡 4) q
        let Wq := ASDAdjoint.Fiber S.bundle q
        let sd := fun U : V [⋀^Fin 2]→L[ℝ] Wq =>
          (1 / 2 : ℝ) • (U + ASDGeometry.hodgeAt G g q U)
        sd (F q) = F q) := the_projected_faithful_target_supplies_its_whole_dense_test_family.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheProjectedFaithfulTargetSuppliesItsWholeDenseTestFamily
