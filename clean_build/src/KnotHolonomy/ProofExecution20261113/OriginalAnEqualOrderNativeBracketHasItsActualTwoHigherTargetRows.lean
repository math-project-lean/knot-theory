import KnotHolonomy.ProofExecution20261113.OriginalTheCompletedEqualOrderBracketReadsBothActualDiagonalDirections
import Pro002V004.OriginalGlobalAndEndReferenceFoundation

noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDMeasuredPRO002ActualHigherReferenceForcing
open OriginalTheCompletedEqualOrderBracketReadsBothActualDiagonalDirections
open scoped Topology ContDiff Manifold ENNReal NNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 6000000

open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

namespace KnotHolonomy.ProofExecution20261113.OriginalAnEqualOrderNativeBracketHasItsActualTwoHigherTargetRows

universe u

theorem an_equal_order_native_bracket_has_its_actual_two_higher_target_rows :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions)
    (_q₀ : ASDGeometry.Complement S.completion),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1)),
      (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint 1 →
    ∀ (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
           (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q)) →
    ∀ (k : ℕ) (_hk : 4 ≤ k),
    let X := fun p k => originalNativeSobolevSubmodule S p k;
    let Tensor := ASDAdjoint.CovariantTensor S.bundle;
    let enc := fun p k (x : X p k) =>
      (⟨x.val,by
        rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k]
        exact x.property⟩ : ASDDomains.Sobolev S.bundle S.adjoint S.atlas
          S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k);
    let Phys := fun p k (x : X p k) (a : Tensor p) =>
      ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k (fun _ => 1) (enc p k x) a;
    ∀ Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure (k+1)),
      (Y : Set (ASDLinearization.TargetSpace S.measure (k+1))) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint (k+1) →
    ∃ C : X 1 k →L[ℝ] X 1 k →L[ℝ] Y,
      ∀ (x y : X 1 k) (a b : Tensor 1),
        Phys 1 k x a → Phys 1 k y b →
        ∃ c : Tensor 2,
          (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
            c q ![v,w] = originalAdjointCommutator (S.bundle.Fiber q)
              (a q ![v]) (b q ![w])) ∧
          ((fun q => WithLp.toLp 2 ((WithLp.ofLp (C x y).val).1 0 q,
            (WithLp.ofLp (C x y).val).2 0 q)) =ᵐ[S.measure]
              fun q => nativeFirstRows (preferredOrientationSign G q)
                (CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
                  S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) c q)) ∧
          ∀ φ : P → ℝ,
            a = (fun q => φ q • b q) →
            (∀ (q : P) (v : TangentSpace (𝓡 4) q), c q ![v,v] = 0) ∧
            ∀ (q : P) (v w : TangentSpace (𝓡 4) q),
              c q ![v,w] - c q ![w,v] =
                (2 * φ q) • originalAdjointCommutator (S.bundle.Fiber q)
                  (b q ![v]) (b q ![w]) := by
  intro K disk ν omega S hGeom q₀ G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro TY hTY IY targetFrame hTarget k hk X Tensor enc Phys Y hY
  obtain ⟨B, _, _, _, _, hB⟩ :=
    the_completed_equal_order_bracket_reads_both_actual_diagonal_directions S hGeom q₀ k hk
  obtain ⟨R, hR, hRows⟩ :=
    same_actual_hodge_projector_enters_the_original_higher_target_set
      S hGeom TY hTY IY targetFrame hTarget k
  have hRange (z : X 2 k) : R z ∈ Y := by
    change R z ∈ (Y : Set _)
    rw [hY]
    exact hR z
  let RY : X 2 k →L[ℝ] Y := R.codRestrict Y hRange
  let C : X 1 k →L[ℝ] X 1 k →L[ℝ] Y :=
    (ContinuousLinearMap.compL ℝ (X 1 k) (X 2 k) Y RY).comp B
  refine ⟨C, ?_⟩
  intro x y a b ha hb
  obtain ⟨c, hc, hComm, hAlt⟩ := hB x y a b ha hb
  refine ⟨c, hComm, ?_, hAlt⟩
  change (fun q => CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
      S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) c q) =ᵐ[S.measure]
    (fun q => (1 : ℝ) • (B x y).val 0 q) at hc
  refine (hRows (B x y)).trans ?_
  filter_upwards [hc] with q hq
  rw [one_smul] at hq
  exact congrArg (nativeFirstRows (preferredOrientationSign G q)) hq.symm

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions)
    (_q₀ : ASDGeometry.Complement S.completion),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1)),
      (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint 1 →
    ∀ (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
           (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q)) →
    ∀ (k : ℕ) (_hk : 4 ≤ k),
    let X := fun p k => originalNativeSobolevSubmodule S p k;
    let Tensor := ASDAdjoint.CovariantTensor S.bundle;
    let enc := fun p k (x : X p k) =>
      (⟨x.val,by
        rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k]
        exact x.property⟩ : ASDDomains.Sobolev S.bundle S.adjoint S.atlas
          S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k);
    let Phys := fun p k (x : X p k) (a : Tensor p) =>
      ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k (fun _ => 1) (enc p k x) a;
    ∀ Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure (k+1)),
      (Y : Set (ASDLinearization.TargetSpace S.measure (k+1))) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint (k+1) →
    ∃ C : X 1 k →L[ℝ] X 1 k →L[ℝ] Y,
      ∀ (x y : X 1 k) (a b : Tensor 1),
        Phys 1 k x a → Phys 1 k y b →
        ∃ c : Tensor 2,
          (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
            c q ![v,w] = originalAdjointCommutator (S.bundle.Fiber q)
              (a q ![v]) (b q ![w])) ∧
          ((fun q => WithLp.toLp 2 ((WithLp.ofLp (C x y).val).1 0 q,
            (WithLp.ofLp (C x y).val).2 0 q)) =ᵐ[S.measure]
              fun q => nativeFirstRows (preferredOrientationSign G q)
                (CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
                  S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) c q)) ∧
          ∀ φ : P → ℝ,
            a = (fun q => φ q • b q) →
            (∀ (q : P) (v : TangentSpace (𝓡 4) q), c q ![v,v] = 0) ∧
            ∀ (q : P) (v w : TangentSpace (𝓡 4) q),
              c q ![v,w] - c q ![w,v] =
                (2 * φ q) • originalAdjointCommutator (S.bundle.Fiber q)
                  (b q ![v]) (b q ![w]) := an_equal_order_native_bracket_has_its_actual_two_higher_target_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAnEqualOrderNativeBracketHasItsActualTwoHigherTargetRows
