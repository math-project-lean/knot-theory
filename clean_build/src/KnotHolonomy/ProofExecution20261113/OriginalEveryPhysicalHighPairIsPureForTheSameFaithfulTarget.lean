import KnotHolonomy.ProofExecution20261113.OriginalTheActualClosedHighTargetSplitsIntoItsScalarAndPureRows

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

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalHighPairIsPureForTheSameFaithfulTarget

universe u

theorem every_physical_high_pair_is_pure_for_the_same_faithful_target :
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
      ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (B : X →L[ℝ] X →L[ℝ] Y),
        (∀ x z : X, ∀ᵐ p ∂S.measure,
          (WithLp.ofLp (targetFrame p (Aall (B x z) p))).1 = 0) →
        ∀ x z : X, q (B x z) = 0 ∧ D (B x z) = B x z ∧ A (B x z) = Aall (B x z) := by
  intro K disk ν omega S hGeom G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : MeasurableSpace P := borel P
  intro m Y hY V H Aall targetFrame hread
  obtain ⟨q, i, D, hq, hi, hqi, hD, hval, hqD, hDD, hs, ht⟩ :=
    OriginalTheActualClosedHighTargetSplitsIntoItsScalarAndPureRows.the_actual_closed_high_target_splits_into_its_scalar_and_pure_rows
      S hGeom m Y hY
  let A : Y →L[ℝ] H := Aall.comp D
  have hfix (y : Y) (hy : q y = 0) : D y = y := by
    rw [hD, hy, map_zero, sub_zero]
  have heq (y : Y) (hy : q y = 0) : A y = Aall y := congrArg Aall (hfix y hy)
  refine ⟨q, i, D, hq, hi, hqi, hD, hval, hqD, hDD, hs, ht, A, rfl, ?_, heq, ?_, ?_⟩
  · intro y
    have hr := hread (D y)
    rw [hval y] at hr
    filter_upwards [hr, Lp.coeFn_zero (NativeCoordinate 0) 2 S.measure] with p hp hz
    change targetFrame p (Aall (D y) p) =
      WithLp.toLp 2 ((0 : Lp (NativeCoordinate 0) 2 S.measure) p,
        (WithLp.ofLp y.val).2 0 p) at hp
    change (0 : Lp (NativeCoordinate 0) 2 S.measure) p = 0 at hz
    rw [hz] at hp
    exact hp
  · intro v
    change Aall (D (i v)) = 0
    rw [hD, hqi, sub_self, map_zero]
  · intro X instAdd instSpace B hB x z
    have hzero : q (B x z) = 0 := by
      apply (hs (B x z)).mpr
      apply Lp.ext
      filter_upwards [hread (B x z), hB x z,
        Lp.coeFn_zero (NativeCoordinate 0) 2 S.measure] with p hp hb hz
      change (WithLp.ofLp (targetFrame p (Aall (B x z) p))).1 = 0 at hb
      rw [hp] at hb
      change (WithLp.ofLp (B x z).val).1 0 p = 0 at hb
      change (0 : Lp (NativeCoordinate 0) 2 S.measure) p = 0 at hz
      exact hb.trans hz.symm
    exact ⟨hzero, hfix _ hzero, heq _ hzero⟩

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
      ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (B : X →L[ℝ] X →L[ℝ] Y),
        (∀ x z : X, ∀ᵐ p ∂S.measure,
          (WithLp.ofLp (targetFrame p (Aall (B x z) p))).1 = 0) →
        ∀ x z : X, q (B x z) = 0 ∧ D (B x z) = B x z ∧ A (B x z) = Aall (B x z) := every_physical_high_pair_is_pure_for_the_same_faithful_target.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalHighPairIsPureForTheSameFaithfulTarget
