import KnotHolonomy.ProofExecution20261113.OriginalTwoActualOneFormJetsAtEqualOrderSupplyEveryTopBracketSlot

noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalTwoActualOneFormJetsAtEqualOrderSupplyEveryTopBracketSlot
open scoped Topology ContDiff Manifold ENNReal NNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheCompletedEqualOrderBracketReadsBothActualDiagonalDirections

universe u

theorem the_completed_equal_order_bracket_reads_both_actual_diagonal_directions :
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
          Phys 1 k x a → Phys 1 k y b → Phys 2 k (B x y) (block a b)) ∧
        ∀ (x y : X 1 k) (a b : Tensor 1),
          Phys 1 k x a → Phys 1 k y b →
          ∃ c : Tensor 2, Phys 2 k (B x y) c ∧
            (∀ (q : ASDGeometry.Complement S.completion) (v w : TangentSpace (𝓡 4) q),
              c q ![v,w] = originalAdjointCommutator (S.bundle.Fiber q)
                (a q ![v]) (b q ![w])) ∧
            ∀ φ : ASDGeometry.Complement S.completion → ℝ,
              a = (fun q => φ q • b q) →
              (∀ (q : ASDGeometry.Complement S.completion) (v : TangentSpace (𝓡 4) q),
                c q ![v,v] = 0) ∧
              ∀ (q : ASDGeometry.Complement S.completion) (v w : TangentSpace (𝓡 4) q),
                c q ![v,w] - c q ![w,v] =
                  (2 * φ q) • originalAdjointCommutator (S.bundle.Fiber q)
                    (b q ![v]) (b q ![w]) := by
  intro K disk ν omega S hGeom q₀ k hk
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  obtain ⟨B,block,hblock,hcore,hphys⟩ :=
    two_actual_one_form_jets_at_equal_order_supply_every_top_bracket_slot S hGeom q₀ k hk
  refine ⟨B,block,hblock,hcore,hphys,?_⟩
  intro x y a b ha hb
  have readPair (q : ASDGeometry.Complement S.completion) (v w : TangentSpace (𝓡 4) q) :
      block a b q ![v,w] =
        originalAdjointCommutator (S.bundle.Fiber q) (a q ![v]) (b q ![w]) := by
    have hArgs : Fin.append ![v] ![w] = ![v,w] := by
      funext l
      fin_cases l <;> rfl
    have h := hblock a b q ![v] ![w]
    rw [hArgs] at h
    exact h
  refine ⟨block a b,hphys x y a b ha hb,readPair,?_⟩
  intro φ hφ
  let W := ASDAdjoint.Fiber S.bundle
  have swapBr (q : ASDGeometry.Complement S.completion) (u v : W q) :
      originalAdjointCommutator (S.bundle.Fiber q) u v =
        -originalAdjointCommutator (S.bundle.Fiber q) v u := by
    apply Subtype.ext
    change (ASDAdjoint.AdjointFiber.toEnd _ u).comp (ASDAdjoint.AdjointFiber.toEnd _ v) -
      (ASDAdjoint.AdjointFiber.toEnd _ v).comp (ASDAdjoint.AdjointFiber.toEnd _ u) = -(_ - _)
    rw [neg_sub]
  have selfBr (q : ASDGeometry.Complement S.completion) (u : W q) :
      originalAdjointCommutator (S.bundle.Fiber q) u u = 0 := by
    apply Subtype.ext
    change (ASDAdjoint.AdjointFiber.toEnd _ u).comp (ASDAdjoint.AdjointFiber.toEnd _ u) -
      (ASDAdjoint.AdjointFiber.toEnd _ u).comp (ASDAdjoint.AdjointFiber.toEnd _ u) = 0
    exact sub_self _
  have scaleBr (q : ASDGeometry.Complement S.completion) (u v : W q) :
      originalAdjointCommutator (S.bundle.Fiber q) (φ q • u) v =
        φ q • originalAdjointCommutator (S.bundle.Fiber q) u v := by
    rw [swapBr q (φ q • u) v, swapBr q u v, smul_neg]
    let L := originalAdjointCommutatorLinear (S.bundle.Fiber q) v
    change -(L (φ q • u)) = -(φ q • L u)
    rw [map_smul]
  have scaled (q : ASDGeometry.Complement S.completion) (v w : TangentSpace (𝓡 4) q) :
      block a b q ![v,w] =
        φ q • originalAdjointCommutator (S.bundle.Fiber q) (b q ![v]) (b q ![w]) := by
    rw [readPair, hφ]
    exact scaleBr q (b q ![v]) (b q ![w])
  constructor
  · intro q v
    rw [scaled, selfBr, smul_zero]
  · intro q v w
    rw [scaled, scaled, swapBr q (b q ![w]) (b q ![v]), smul_neg,
      sub_neg_eq_add, two_mul, add_smul]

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
          Phys 1 k x a → Phys 1 k y b → Phys 2 k (B x y) (block a b)) ∧
        ∀ (x y : X 1 k) (a b : Tensor 1),
          Phys 1 k x a → Phys 1 k y b →
          ∃ c : Tensor 2, Phys 2 k (B x y) c ∧
            (∀ (q : ASDGeometry.Complement S.completion) (v w : TangentSpace (𝓡 4) q),
              c q ![v,w] = originalAdjointCommutator (S.bundle.Fiber q)
                (a q ![v]) (b q ![w])) ∧
            ∀ φ : ASDGeometry.Complement S.completion → ℝ,
              a = (fun q => φ q • b q) →
              (∀ (q : ASDGeometry.Complement S.completion) (v : TangentSpace (𝓡 4) q),
                c q ![v,v] = 0) ∧
              ∀ (q : ASDGeometry.Complement S.completion) (v w : TangentSpace (𝓡 4) q),
                c q ![v,w] - c q ![w,v] =
                  (2 * φ q) • originalAdjointCommutator (S.bundle.Fiber q)
                    (b q ![v]) (b q ![w]) := the_completed_equal_order_bracket_reads_both_actual_diagonal_directions.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheCompletedEqualOrderBracketReadsBothActualDiagonalDirections
