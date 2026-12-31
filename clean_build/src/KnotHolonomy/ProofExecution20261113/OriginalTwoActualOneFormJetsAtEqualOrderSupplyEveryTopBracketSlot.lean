import Pro002V004.OriginalAsymmetricNativeBracketAssembly

noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open Pro002V004.OriginalGlobalAsymmetricNativeBracket
open Pro002V004.OriginalNativeBracketFromLiteralSlotProducts
open scoped Topology ContDiff Manifold ENNReal NNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

open private fixedCFCBracketTerm from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualHighWeightedCommutatorProducts

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoActualOneFormJetsAtEqualOrderSupplyEveryTopBracketSlot

universe u

private theorem equal_order_slot_product
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (q₀ : ASDGeometry.Complement S.completion)
    (k i j : ℕ) (hk : 4 ≤ k) (hij : i + j ≤ k)
    (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 i
      →L[ℝ] CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 j
      →L[ℝ] H) :
    letI := S.completion.ambientCharts;
    letI := S.completion.ambientManifold;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    let X := originalNativeSobolevSubmodule S 1 k;
    ∃ M : X →L[ℝ] X →L[ℝ] Lp H 2 S.measure,
      ∀ (x y : X), (fun q => M x y q) =ᵐ[S.measure]
        fun q => B (WithLp.ofLp x.val ⟨i, by omega⟩ q)
          (WithLp.ofLp y.val ⟨j, by omega⟩ q) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  by_cases hi : i = 0
  · subst i
    exact same_original_zero_and_top_native_slots_have_a_bounded_L2_product
      S hGeom q₀ 1 k 1 k j hk (by omega) H B
  by_cases hj : j = 0
  · subst j
    obtain ⟨M,hM⟩ := same_original_zero_and_top_native_slots_have_a_bounded_L2_product
      S hGeom q₀ 1 k 1 k i hk (by omega) H B.flip
    exact ⟨M.flip, fun x y => hM y x⟩
  exact same_two_remaining_native_slots_have_a_bounded_L2_product
    S hGeom 1 k i 1 k j (by omega) (by omega) H B

theorem two_actual_one_form_jets_at_equal_order_supply_every_top_bracket_slot :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions)
    (_q₀ : ASDGeometry.Complement S.completion)
    (k : ℕ) (_hk : 4 ≤ k),
    letI := S.completion.ambientCharts;
    letI := S.completion.ambientManifold;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    let X := fun p k => originalNativeSobolevSubmodule S p k;
    let Tensor := ASDAdjoint.CovariantTensor S.bundle;
    let Core := fun p k => ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k;
    let coreJet := fun p k (a : Core p k) => ASDDomains.jetMap S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k a;
    let enc := fun p k (x : X p k) =>
      (⟨x.val,by
        rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k]
        exact x.property⟩ : ASDDomains.Sobolev S.bundle S.adjoint S.atlas
          S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k);
    let Phys := fun p k (x : X p k) (a : Tensor p) =>
      ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k (fun _ => 1) (enc p k x) a;
    ∃ B : X 1 k →L[ℝ] X 1 k →L[ℝ] X 2 k,
      ∃ block : Tensor 1 → Tensor 1 → Tensor 2,
        (∀ (a : Tensor 1) (b : Tensor 1) (q : ASDGeometry.Complement S.completion)
          (v : Fin 1 → TangentSpace (𝓡 4) q) (w : Fin 1 → TangentSpace (𝓡 4) q),
          block a b q (Fin.append v w) =
            originalAdjointCommutator (S.bundle.Fiber q) (a q v) (b q w)) ∧
        (∀ (a : Core 1 k) (b : Core 1 k) (x : X 1 k) (y : X 1 k),
          x.val = coreJet 1 k a → y.val = coreJet 1 k b →
          ∃ c : Core 2 k, (B x y).val = coreJet 2 k c ∧
            c.val.val = block a.val.val b.val.val) ∧
        (∀ (x : X 1 k) (y : X 1 k) (a : Tensor 1) (b : Tensor 1),
          Phys 1 k x a → Phys 1 k y b → Phys 2 k (B x y) (block a b)) := by
  intro K disk ν omega S hGeom q₀ k hk
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  dsimp only
  apply same_original_bracket_from_its_bounded_literal_slot_products
    S hGeom (fun p k => originalNativeSobolevSubmodule S p k)
    (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S)
    1 1 k k k (Nat.le_refl k) (Nat.le_refl k)
  intro i j hij α β
  obtain ⟨L,hL⟩ := equal_order_slot_product S hGeom q₀ k i j hk hij
      (EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension))
      (fixedCFCBracketTerm ASDDomains.coefficientDimension 1 1 i j
        ASDDomains.coefficientBasis α β)
  refine ⟨L,?_⟩
  intro x y
  have hi : i ≤ k := by omega
  have hj : j ≤ k := by omega
  simpa only [dite_eq_left hi, dite_eq_left hj, ContinuousLinearMap.coe_domRestrict, Set.domRestrict_apply,
    PiLp.proj_apply] using hL x y

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions)
    (_q₀ : ASDGeometry.Complement S.completion)
    (k : ℕ) (_hk : 4 ≤ k),
    letI := S.completion.ambientCharts;
    letI := S.completion.ambientManifold;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    let X := fun p k => originalNativeSobolevSubmodule S p k;
    let Tensor := ASDAdjoint.CovariantTensor S.bundle;
    let Core := fun p k => ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k;
    let coreJet := fun p k (a : Core p k) => ASDDomains.jetMap S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k a;
    let enc := fun p k (x : X p k) =>
      (⟨x.val,by
        rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k]
        exact x.property⟩ : ASDDomains.Sobolev S.bundle S.adjoint S.atlas
          S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k);
    let Phys := fun p k (x : X p k) (a : Tensor p) =>
      ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k (fun _ => 1) (enc p k x) a;
    ∃ B : X 1 k →L[ℝ] X 1 k →L[ℝ] X 2 k,
      ∃ block : Tensor 1 → Tensor 1 → Tensor 2,
        (∀ (a : Tensor 1) (b : Tensor 1) (q : ASDGeometry.Complement S.completion)
          (v : Fin 1 → TangentSpace (𝓡 4) q) (w : Fin 1 → TangentSpace (𝓡 4) q),
          block a b q (Fin.append v w) =
            originalAdjointCommutator (S.bundle.Fiber q) (a q v) (b q w)) ∧
        (∀ (a : Core 1 k) (b : Core 1 k) (x : X 1 k) (y : X 1 k),
          x.val = coreJet 1 k a → y.val = coreJet 1 k b →
          ∃ c : Core 2 k, (B x y).val = coreJet 2 k c ∧
            c.val.val = block a.val.val b.val.val) ∧
        (∀ (x : X 1 k) (y : X 1 k) (a : Tensor 1) (b : Tensor 1),
          Phys 1 k x a → Phys 1 k y b → Phys 2 k (B x y) (block a b)) := two_actual_one_form_jets_at_equal_order_supply_every_top_bracket_slot.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTwoActualOneFormJetsAtEqualOrderSupplyEveryTopBracketSlot
