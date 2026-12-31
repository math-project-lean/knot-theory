import KnotHolonomy.ProofExecution20261113.OriginalOneHighReferenceAndItsActualCoreKeepExactlyTheLowRows
import KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualHighTargetLowersFaithfullyThroughTheSameTwoZeroSlots

universe u

private theorem restriction_is_faithful :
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
    ∀ (j k : ℕ) (hjk : j ≤ k)
      (U : Submodule ℝ (ASDLinearization.TargetSpace S.measure j))
      (V : Submodule ℝ (ASDLinearization.TargetSpace S.measure k))
      (hU : (U : Set (ASDLinearization.TargetSpace S.measure j)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint j)
      (hV : (V : Set (ASDLinearization.TargetSpace S.measure k)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint k),
      Function.Injective (actualOriginalTargetCarrierRestriction S j k hjk U V hU hV) := by
  intro K disk ν omega S hGeom G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : MeasurableSpace P := borel P
  intro j k hjk U V hU hV
  have hmem (y : V) : y.val ∈ ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint k := by
    rw [← hV]
    exact y.property
  let scalar (y : V) : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 0 (k-1) :=
    ⟨(WithLp.ofLp y.val).1,
      actual_original_target_scalar_jet_mem_sobolev_set S k y.val (hmem y)⟩
  let two (y : V) : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 2 (k-1) :=
    ⟨(WithLp.ofLp y.val).2,
      actual_original_target_two_form_jet_mem_sobolev_set S k y.val (hmem y)⟩
  have hs := AdjointZeroJetFaithfulness.zeroJet_injective S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 0 (k-1) hGeom.volume
  have ht := AdjointZeroJetFaithfulness.zeroJet_injective S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 2 (k-1) hGeom.volume
  intro a b hab
  have hscalar : scalar a = scalar b := by
    apply hs
    exact congrArg (fun z : U => (WithLp.ofLp z.val).1 0) hab
  have htwo : two a = two b := by
    apply ht
    exact congrArg (fun z : U => (WithLp.ofLp z.val).2 0) hab
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · exact congrArg Subtype.val hscalar
  · exact congrArg Subtype.val htwo

private theorem dense_frame_unique
    {P X Y : Type} [MeasurableSpace P] (μ : Measure P)
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 μ)
    (hA : Function.Injective A)
    (frame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows)
    (D : Set X) (hD : Dense D) (L L' : X →L[ℝ] Y)
    (h : ∀ x ∈ D, ∀ᵐ q ∂μ, frame q (A (L x) q) = frame q (A (L' x) q)) :
    L = L' := by
  have hsub : D ⊆ {x | L x = L' x} := by
    intro x hx
    apply hA
    apply Lp.ext
    filter_upwards [h x hx] with q hq
    exact (frame q).injective hq
  have hcl : closure D ⊆ {x | L x = L' x} :=
    closure_minimal hsub (isClosed_eq L.continuous L'.continuous)
  exact ContinuousLinearMap.ext (fun x => hcl (hD x))

theorem the_actual_high_target_lowers_faithfully_through_the_same_two_zero_slots :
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
    ∀ m : ℕ, 1 ≤ m →
    ∀ Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure m),
      (Y : Set (ASDLinearization.TargetSpace S.measure m)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m →
    ∀ Yplus : Submodule ℝ (ASDLinearization.TargetSpace S.measure (m+1)),
      (Yplus : Set (ASDLinearization.TargetSpace S.measure (m+1))) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint (m+1) →
    ∃ R : Yplus →L[ℝ] Y,
    ∃ Aall : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
      Function.Injective R ∧
      Function.Injective Aall ∧
      (∀ y : Yplus,
        (WithLp.ofLp (R y).val).1 0 = (WithLp.ofLp y.val).1 0 ∧
        (WithLp.ofLp (R y).val).2 0 = (WithLp.ofLp y.val).2 0) ∧
      (∀ y : Y, ∀ᵐ q ∂S.measure, targetFrame q (Aall y q) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 q, (WithLp.ofLp y.val).2 0 q)) ∧
      (∀ y : Yplus, ∀ᵐ q ∂S.measure, targetFrame q (Aall (R y) q) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 q, (WithLp.ofLp y.val).2 0 q)) ∧
      ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (D : Set X),
        Dense D → ∀ L L' : X →L[ℝ] Y,
          (∀ x ∈ D, ∀ᵐ q ∂S.measure, targetFrame q (Aall (L x) q) =
            targetFrame q (Aall (L' x) q)) → L = L' := by
  intro K disk ν omega S hGeom G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : MeasurableSpace P := borel P
  intro TY hTY IY targetFrame hRead m hm Y hY Yplus hYplus
  let R := actualOriginalTargetCarrierRestriction S m (m+1) (Nat.le_succ m)
    Y Yplus hY hYplus
  let low := actualOriginalTargetCarrierRestriction S 1 m hm TY Y hTY hY
  let Aall := IY.symm.toContinuousLinearMap.comp low
  have hR : Function.Injective R :=
    restriction_is_faithful S hGeom m (m+1) (Nat.le_succ m) Y Yplus hY hYplus
  have hLow : Function.Injective low :=
    restriction_is_faithful S hGeom 1 m hm TY Y hTY hY
  have hA : Function.Injective Aall := IY.symm.injective.comp hLow
  have hSlots (y : Yplus) :
      (WithLp.ofLp (R y).val).1 0 = (WithLp.ofLp y.val).1 0 ∧
      (WithLp.ofLp (R y).val).2 0 = (WithLp.ofLp y.val).2 0 := ⟨rfl, rfl⟩
  have hAll (y : Y) : ∀ᵐ q ∂S.measure, targetFrame q (Aall y q) =
      WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 q, (WithLp.ofLp y.val).2 0 q) := by
    have he : IY (Aall y) = low y := IY.apply_symm_apply (low y)
    have hr := hRead (Aall y)
    rw [he] at hr
    exact hr.symm
  refine ⟨R, Aall, hR, hA, hSlots, hAll, ?_, ?_⟩
  · intro y
    exact hAll (R y)
  · intro X instAdd instSpace D hD L L' h
    exact dense_frame_unique S.measure Aall hA targetFrame D hD L L' h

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
    ∀ m : ℕ, 1 ≤ m →
    ∀ Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure m),
      (Y : Set (ASDLinearization.TargetSpace S.measure m)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m →
    ∀ Yplus : Submodule ℝ (ASDLinearization.TargetSpace S.measure (m+1)),
      (Yplus : Set (ASDLinearization.TargetSpace S.measure (m+1))) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint (m+1) →
    ∃ R : Yplus →L[ℝ] Y,
    ∃ Aall : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
      Function.Injective R ∧
      Function.Injective Aall ∧
      (∀ y : Yplus,
        (WithLp.ofLp (R y).val).1 0 = (WithLp.ofLp y.val).1 0 ∧
        (WithLp.ofLp (R y).val).2 0 = (WithLp.ofLp y.val).2 0) ∧
      (∀ y : Y, ∀ᵐ q ∂S.measure, targetFrame q (Aall y q) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 q, (WithLp.ofLp y.val).2 0 q)) ∧
      (∀ y : Yplus, ∀ᵐ q ∂S.measure, targetFrame q (Aall (R y) q) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 q, (WithLp.ofLp y.val).2 0 q)) ∧
      ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (D : Set X),
        Dense D → ∀ L L' : X →L[ℝ] Y,
          (∀ x ∈ D, ∀ᵐ q ∂S.measure, targetFrame q (Aall (L x) q) =
            targetFrame q (Aall (L' x) q)) → L = L' := the_actual_high_target_lowers_faithfully_through_the_same_two_zero_slots.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualHighTargetLowersFaithfullyThroughTheSameTwoZeroSlots
