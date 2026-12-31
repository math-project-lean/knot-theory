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

open OriginalASDRegularSourcePRO002RealizationNativeSubmodules

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualClosedHighTargetSplitsIntoItsScalarAndPureRows

universe u

private theorem scalar_axis_of_closed_rectangle
    {X Z : Type} [NormedAddCommGroup X] [NormedAddCommGroup Z]
    (R : Set X) (C : Set (WithLp 2 (X × Z)))
    (swap : ∀ x ∈ R, ∀ y ∈ C, WithLp.toLp 2 (x, (WithLp.ofLp y).2) ∈ C)
    (hz : 0 ∈ closure C) :
    ∀ x ∈ closure R, WithLp.toLp 2 (x, (0 : Z)) ∈ closure C := by
  have hpack := WithLp.prod_continuous_toLp 2 X Z
  let embed (x : X) := WithLp.toLp 2 (x, (0 : Z))
  have hEmbed : Continuous embed :=
    hpack.comp (continuous_id.prodMk continuous_const)
  have hRange : R ⊆ embed ⁻¹' closure C := by
    intro x hx
    let replace (y : WithLp 2 (X × Z)) := WithLp.toLp 2 (x, (WithLp.ofLp y).2)
    have hc : Continuous replace :=
      hpack.comp (continuous_const.prodMk (WithLp.continuous_snd 2 X Z))
    have hcore : C ⊆ replace ⁻¹' closure C := by
      intro y hy
      exact subset_closure (swap x hx y hy)
    have hfull : closure C ⊆ replace ⁻¹' closure C :=
      closure_minimal hcore (isClosed_closure.preimage hc)
    exact hfull hz
  have hall : closure R ⊆ embed ⁻¹' closure C :=
    closure_minimal hRange (isClosed_closure.preimage hEmbed)
  exact fun _ hx => hall hx

private theorem split_axes
    {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (Y : Submodule ℝ (WithLp 2 (X × Z))) (V : Submodule ℝ X)
    (hfst : ∀ y : Y, (WithLp.ofLp y.val).1 ∈ V)
    (haxis : ∀ v : V, WithLp.toLp 2 (v.val, (0 : Z)) ∈ Y) :
    ∃ q : Y →L[ℝ] V, ∃ i : V →L[ℝ] Y, ∃ D : Y →L[ℝ] Y,
      (∀ y : Y, (q y).val = (WithLp.ofLp y.val).1) ∧
      (∀ v : V, (i v).val = WithLp.toLp 2 (v.val, 0)) ∧
      (∀ v : V, q (i v) = v) ∧
      (∀ y : Y, D y = y - i (q y)) ∧
      (∀ y : Y, (D y).val = WithLp.toLp 2 (0, (WithLp.ofLp y.val).2)) ∧
      (∀ y : Y, q (D y) = 0) ∧
      (∀ y : Y, D (D y) = D y) := by
  let q : Y →L[ℝ] V := ((WithLp.fstL 2 ℝ X Z).comp Y.subtypeL).codRestrict V hfst
  let pack := (WithLp.prodContinuousLinearEquiv 2 ℝ X Z).symm.toContinuousLinearMap
  let lift : V →L[ℝ] WithLp 2 (X × Z) :=
    pack.comp (V.subtypeL.prod (0 : V →L[ℝ] Z))
  let i : V →L[ℝ] Y := lift.codRestrict Y haxis
  let D : Y →L[ℝ] Y := ContinuousLinearMap.id ℝ Y - i.comp q
  have hqi (v : V) : q (i v) = v := Subtype.ext rfl
  have hD (y : Y) : D y = y - i (q y) := rfl
  have hval (y : Y) : (D y).val = WithLp.toLp 2 (0, (WithLp.ofLp y.val).2) := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change (WithLp.ofLp y.val).1 - (WithLp.ofLp y.val).1 = 0
      exact sub_self _
    · change (WithLp.ofLp y.val).2 - 0 = (WithLp.ofLp y.val).2
      exact sub_zero _
  have hqD (y : Y) : q (D y) = 0 := by
    rw [hD, map_sub, hqi, sub_self]
  refine ⟨q, i, D, fun _ => rfl, fun _ => rfl, hqi, hD, hval, hqD, ?_⟩
  intro y
  rw [hD (D y), hqD, map_zero, sub_zero]

theorem the_actual_closed_high_target_splits_into_its_scalar_and_pure_rows :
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
    ∃ q : Y →L[ℝ] V, ∃ i : V →L[ℝ] Y, ∃ D : Y →L[ℝ] Y,
      (∀ y : Y, (q y).val = (WithLp.ofLp y.val).1) ∧
      (∀ v : V, (i v).val = WithLp.toLp 2 (v.val, 0)) ∧
      (∀ v : V, q (i v) = v) ∧
      (∀ y : Y, D y = y - i (q y)) ∧
      (∀ y : Y, (D y).val = WithLp.toLp 2 (0, (WithLp.ofLp y.val).2)) ∧
      (∀ y : Y, q (D y) = 0) ∧
      (∀ y : Y, D (D y) = D y) ∧
      (∀ y : Y, q y = 0 ↔ (WithLp.ofLp y.val).1 0 = 0) ∧
      (∀ y : Y, D y = 0 ↔ (WithLp.ofLp y.val).2 0 = 0) := by
  intro K disk ν omega S hGeom G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : MeasurableSpace P := borel P
  intro m Y hY V
  let J := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint 0 (m-1)
  let C := ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference S.nativeAdjoint m
  have hclosed : (Y : Set (ASDLinearization.TargetSpace S.measure m)) = closure C := hY
  have hz : 0 ∈ closure C := by
    rw [← hclosed]
    exact Y.zero_mem
  have hswap : ∀ x ∈ Set.range J, ∀ y ∈ C,
      WithLp.toLp 2 (x, (WithLp.ofLp y).2) ∈ C := by
    rintro x ⟨b, rfl⟩ y ⟨_, c, F, rfl, hc⟩
    exact ⟨b, c, F, rfl, hc⟩
  have haxis (v : V) :
      WithLp.toLp 2 (v.val, (0 : ASDDomains.JetSpace S.measure 2 (m-1))) ∈ Y := by
    change WithLp.toLp 2 (v.val, (0 : ASDDomains.JetSpace S.measure 2 (m-1))) ∈
      (Y : Set (ASDLinearization.TargetSpace S.measure m))
    rw [hclosed]
    exact scalar_axis_of_closed_rectangle (Set.range J) C hswap hz v.val v.property
  have hmem (y : Y) : y.val ∈ ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint m := by
    rw [← hY]
    exact y.property
  have hfst (y : Y) : (WithLp.ofLp y.val).1 ∈ V :=
    actual_original_target_scalar_jet_mem_sobolev_set S m y.val (hmem y)
  obtain ⟨q, i, D, hq, hi, hqi, hD, hval, hqD, hDD⟩ := split_axes Y V hfst haxis
  let scalar (y : Y) : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 0 (m-1) :=
    ⟨(WithLp.ofLp y.val).1, hfst y⟩
  let two (y : Y) : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 2 (m-1) :=
    ⟨(WithLp.ofLp y.val).2,
      actual_original_target_two_form_jet_mem_sobolev_set S m y.val (hmem y)⟩
  have hs := AdjointZeroJetFaithfulness.zeroJet_injective S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 0 (m-1) hGeom.volume
  have ht := AdjointZeroJetFaithfulness.zeroJet_injective S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 2 (m-1) hGeom.volume
  refine ⟨q, i, D, hq, hi, hqi, hD, hval, hqD, hDD, ?_, ?_⟩
  · intro y
    constructor
    · intro h
      rw [← hq y, h]
      rfl
    · intro h
      have he : scalar y = scalar 0 := by
        apply hs
        exact h
      apply Subtype.ext
      rw [hq]
      exact congrArg Subtype.val he
  · intro y
    constructor
    · intro h
      have he := hval y
      rw [h] at he
      exact congrArg (fun z : ASDLinearization.TargetSpace S.measure m =>
        (WithLp.ofLp z).2 0) he.symm
    · intro h
      have he : two y = two 0 := by
        apply ht
        exact h
      have hz₂ : (WithLp.ofLp y.val).2 = 0 := congrArg Subtype.val he
      apply Subtype.ext
      rw [hval, hz₂]
      rfl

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
    ∃ q : Y →L[ℝ] V, ∃ i : V →L[ℝ] Y, ∃ D : Y →L[ℝ] Y,
      (∀ y : Y, (q y).val = (WithLp.ofLp y.val).1) ∧
      (∀ v : V, (i v).val = WithLp.toLp 2 (v.val, 0)) ∧
      (∀ v : V, q (i v) = v) ∧
      (∀ y : Y, D y = y - i (q y)) ∧
      (∀ y : Y, (D y).val = WithLp.toLp 2 (0, (WithLp.ofLp y.val).2)) ∧
      (∀ y : Y, q (D y) = 0) ∧
      (∀ y : Y, D (D y) = D y) ∧
      (∀ y : Y, q y = 0 ↔ (WithLp.ofLp y.val).1 0 = 0) ∧
      (∀ y : Y, D y = 0 ↔ (WithLp.ofLp y.val).2 0 = 0) := the_actual_closed_high_target_splits_into_its_scalar_and_pure_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualClosedHighTargetSplitsIntoItsScalarAndPureRows
