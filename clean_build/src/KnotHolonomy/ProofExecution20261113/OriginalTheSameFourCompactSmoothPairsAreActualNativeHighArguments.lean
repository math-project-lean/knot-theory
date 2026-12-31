import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002CompactSmoothNativeReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherPhysicalRowRepresentatives

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDMeasuredPRO002CompactSmoothNativeReturn
open OriginalASDRegularSourcePRO002HigherOriginalBracketRows
open scoped Topology ContDiff Manifold ENNReal Classical

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 30000
set_option maxHeartbeats 90000000
set_option synthInstance.maxHeartbeats 900000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameFourCompactSmoothPairsAreActualNativeHighArguments

universe u

/-- Both entries are actual order-m core jets. The kernel test is needed
only on realizations of the first four prescribed tensors. -/
theorem the_same_four_compact_smooth_pairs_are_actual_native_high_arguments :
    ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      S.GeometryConditions → ActualSourceFrameReads S → 0 < ν →
      let G := S.completion
      let P := ASDGeometry.Complement G
      letI := G.ambientCharts
      letI := G.ambientManifold
      letI := S.adjoint.fiberBundle
      letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      letI : MeasurableSpace P := borel P
      let g := S.metricData.metric
      let μ := S.measure
      let ad := ASDAdjoint.AdjointModel
      let m := S.order
      ∀ (X : Submodule ℝ (ASDLinearization.SourceSpace μ m))
        (hX : (X : Set (ASDLinearization.SourceSpace μ m)) =
          ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas g μ
            S.reference.val.val S.nativeAdjoint 1 m),
      let Tensor := ASDAdjoint.CovariantTensor S.bundle 1
      let Core := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas g μ
        S.reference.val.val S.nativeAdjoint 1 m
      let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas g μ
        S.reference.val.val S.nativeAdjoint 1 m
      let enc := fun x : X =>
        (⟨x.val, by
          rw [← hX]
          exact x.property⟩ : ASDDomains.Sobolev S.bundle S.adjoint S.atlas g μ
            S.reference.val.val S.nativeAdjoint 1 m)
      let PhysOne := fun (x : X) (U : Tensor) =>
        ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas g μ
          S.reference.val.val S.nativeAdjoint 1 m (fun _ => 1) (enc x) U
      ∀ (P₁ : X →L[ℝ] X) (Pz Zz : Fin 4 → Tensor),
        (∀ i, CovariantSobolev.SmoothTensor ad (Pz i)) →
        (∀ i, CovariantSobolev.SmoothTensor ad (Zz i)) →
        ∀ L : Set P, IsCompact L →
        (∀ i, ∀ q ∉ L, Pz i q = 0 ∧ Zz i q = 0) →
        (∀ (i : Fin 4) (x : X), PhysOne x (Pz i) → P₁ x = 0) →
        ∃ p z : Fin 4 → X, (∀ i, P₁ (p i) = 0) ∧
          ∀ i, PhysOne (p i) (Pz i) ∧ PhysOne (z i) (Zz i) ∧
            ∃ b c : Core, b.val.val = Pz i ∧ c.val.val = Zz i ∧
              (p i).val = jet b ∧ (z i).val = jet c := by
  intro Knot disk ν omega S hGeom hFrame hν G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro g μ ad m X hX Tensor Core jet enc PhysOne P₁ Pz Zz hPz hZz L hL hzero hP₁
  have hCarrier : (X : Set (ASDDomains.JetSpace μ 1 m)) = closure (Set.range jet) :=
    hX
  let lift (b : Core) : X := ⟨jet b, by
    change jet b ∈ (X : Set _)
    rw [hCarrier]
    exact subset_closure (Set.mem_range_self b)⟩
  have hReal (b : Core) : PhysOne (lift b) b.val.val :=
    same_original_core_has_its_literal_unweighted_physical_realization
      S 1 m b (enc (lift b)) rfl
  have realizeCompact (U : Tensor) (hU : CovariantSobolev.SmoothTensor ad U)
      (hs : ∀ q ∉ L, U q = 0) : ∃ b : Core, b.val.val = U :=
    actual_source_frames_return_every_same_compact_smooth_native_tensor
      S hFrame hGeom hν.ne' 1 m U hU L hL hs
  choose b hb using fun i : Fin 4 =>
    realizeCompact (Pz i) (hPz i) (fun q hq => (hzero i q hq).1)
  choose c hc using fun i : Fin 4 =>
    realizeCompact (Zz i) (hZz i) (fun q hq => (hzero i q hq).2)
  have hp (i : Fin 4) : PhysOne (lift (b i)) (Pz i) :=
    (hb i) ▸ hReal (b i)
  have hz (i : Fin 4) : PhysOne (lift (c i)) (Zz i) :=
    (hc i) ▸ hReal (c i)
  exact ⟨fun i => lift (b i), fun i => lift (c i),
    fun i => hP₁ i (lift (b i)) (hp i),
    fun i => ⟨hp i, hz i, b i, c i, hb i, hc i, rfl, rfl⟩⟩

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      S.GeometryConditions → ActualSourceFrameReads S → 0 < ν →
      let G := S.completion
      let P := ASDGeometry.Complement G
      letI := G.ambientCharts
      letI := G.ambientManifold
      letI := S.adjoint.fiberBundle
      letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      letI : MeasurableSpace P := borel P
      let g := S.metricData.metric
      let μ := S.measure
      let ad := ASDAdjoint.AdjointModel
      let m := S.order
      ∀ (X : Submodule ℝ (ASDLinearization.SourceSpace μ m))
        (hX : (X : Set (ASDLinearization.SourceSpace μ m)) =
          ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas g μ
            S.reference.val.val S.nativeAdjoint 1 m),
      let Tensor := ASDAdjoint.CovariantTensor S.bundle 1
      let Core := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas g μ
        S.reference.val.val S.nativeAdjoint 1 m
      let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas g μ
        S.reference.val.val S.nativeAdjoint 1 m
      let enc := fun x : X =>
        (⟨x.val, by
          rw [← hX]
          exact x.property⟩ : ASDDomains.Sobolev S.bundle S.adjoint S.atlas g μ
            S.reference.val.val S.nativeAdjoint 1 m)
      let PhysOne := fun (x : X) (U : Tensor) =>
        ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas g μ
          S.reference.val.val S.nativeAdjoint 1 m (fun _ => 1) (enc x) U
      ∀ (P₁ : X →L[ℝ] X) (Pz Zz : Fin 4 → Tensor),
        (∀ i, CovariantSobolev.SmoothTensor ad (Pz i)) →
        (∀ i, CovariantSobolev.SmoothTensor ad (Zz i)) →
        ∀ L : Set P, IsCompact L →
        (∀ i, ∀ q ∉ L, Pz i q = 0 ∧ Zz i q = 0) →
        (∀ (i : Fin 4) (x : X), PhysOne x (Pz i) → P₁ x = 0) →
        ∃ p z : Fin 4 → X, (∀ i, P₁ (p i) = 0) ∧
          ∀ i, PhysOne (p i) (Pz i) ∧ PhysOne (z i) (Zz i) ∧
            ∃ b c : Core, b.val.val = Pz i ∧ c.val.val = Zz i ∧
              (p i).val = jet b ∧ (z i).val = jet c := the_same_four_compact_smooth_pairs_are_actual_native_high_arguments.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameFourCompactSmoothPairsAreActualNativeHighArguments
