import KnotHolonomy.ProofExecution20261113.OriginalTheSameFastCorrectionHasItsActualSlowZeroRow

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 14000000
set_option linter.style.haveILetI false

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113.OriginalTheSameFastCorrectionHasItsActualSlowZeroRow

namespace KnotHolonomy.ProofExecution20261113.OriginalBothEndRatesGiveTheSameSlowZeroRowInLp

universe u

/-- Both tail formulas are read at one point of the same original end.
On a nonreducible end both factors are identically one. -/
theorem both_end_rates_give_the_same_slow_zero_row_in_lp :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference
  let D := S.nativeAdjoint
  let μ := S.measure
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  0 < ν → S.GeometryConditions →
  let F := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  let V₄ := Model 4
  let Tan := TangentSpace (𝓡 4) (M := P)
  let FiberMap := F →L[ℝ] F
  let TangentMap := V₄ →L[ℝ] V₄
  (∀ a : P,
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt F W q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W a).symmL ℝ q)) ∧
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt F W a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W q).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt V₄ Tan q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt V₄ Tan a).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt V₄ Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt V₄ Tan q).symmL ℝ q))) →
  ∀ (T : ASDAdjoint.CovariantTensor E 1),
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 T →
    ∀ SX : Submodule ℝ (ASDLinearization.SourceSpace μ 4),
      (SX : Set _) = ASDLinearization.SourceSet E J S.atlas g μ A D 4 →
      ∀ isR : Bool → Prop,
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      let Z : ASDAdjoint.CovariantTensor E 1 := fun q => (S.weight q)⁻¹ • T q
      let row := fun (U : ASDAdjoint.CovariantTensor E 1) (j : ℕ) =>
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
          ASDDomains.coefficientBasis (fun _ => 1) U j
      ∀ (δ : Bool → ℝ) (ψ : P → ℝ),
        ASDDomains.EndRescalingCondition (G := G) isR δ ψ →
        (∀ e, isR e → S.delta e ≤ δ e) →
        MemLp (fun q => (ψ q)⁻¹ • row T 0 q) 2 μ →
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Z ∧
        ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 Z ∧
        (∀ q, row Z 0 q = (S.weight q)⁻¹ • row T 0 q) ∧
        (∃ h : MemLp (row Z 0) 2 μ,
          ⇑(h.toLp (row Z 0)) =ᵐ[μ] row Z 0 ∧
          ⇑(h.toLp (row Z 0)) =ᵐ[μ] fun q => (S.weight q)⁻¹ • row T 0 q) ∧
        MemLp (fun q => (S.weight q)⁻¹ • row T 0 q) 2 μ ∧
        ∃ x : SX, ∀ᵐ q ∂μ, actualCompletedHeight d q.val < 3 →
          x.val 0 q = row Z 0 q := by
  intro K d ν omega S G P E J g A D μ
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro hν hGeom _F _W _Z _Tan _FiberMap _TangentMap hBorel T hT hOrb
    SX hSX isR hRegular Z row δ ψ hFastWeight hRate hFast
  classical
  have hSlowWeight : ASDDomains.EndRescalingCondition (G := G) isR S.delta S.weight :=
    hRegular.1
  have hTail (q : P) (hq : 2 < actualCompletedHeight d q.val) : ψ q ≤ S.weight q := by
    obtain ⟨e, p, hp, he⟩ :=
      actual_completed_height_above_core_is_on_an_original_end d 2 (by norm_num) q.val hq
    have ht : 1 < p.2.val := lt_trans (by norm_num) hp
    have hoff : ASDGeometry.openEndMap (d := d) e p ∉ range (Completion.surfaceMap d) := by
      rw [he]
      exact q.property
    have hPoint : ASDGeometry.endPoint G e p hoff = q := Subtype.ext he
    have hψ := hFastWeight.2.2.2 e p ht hoff
    have hφ := hSlowWeight.2.2.2 e p ht hoff
    rw [hPoint] at hψ hφ
    rw [hψ, hφ]
    by_cases hr : isR e
    · simp only [ite_eq_left hr]
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (hRate e hr)) (le_trans (by norm_num) ht.le))
    · simp only [ite_eq_right hr, le_refl]
  obtain ⟨hZ, hOrbZ, hRead, hMem, hSlow, x, hx⟩ :=
    the_same_fast_correction_has_its_actual_slow_zero_row
      S hν hGeom hBorel T hT hOrb SX hSX isR hRegular ψ
      hFastWeight.1.continuous (fun q => (hFastWeight.2.1 q).1) hTail hFast
  have hRep : ⇑(hMem.toLp (row Z 0)) =ᵐ[μ] row Z 0 := hMem.coeFn_toLp
  refine ⟨hZ, hOrbZ, hRead, ⟨hMem, hRep, ?_⟩, hSlow, x, hx⟩
  exact hRep.trans (Eventually.of_forall hRead)

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference
  let D := S.nativeAdjoint
  let μ := S.measure
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  0 < ν → S.GeometryConditions →
  let F := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  let V₄ := Model 4
  let Tan := TangentSpace (𝓡 4) (M := P)
  let FiberMap := F →L[ℝ] F
  let TangentMap := V₄ →L[ℝ] V₄
  (∀ a : P,
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt F W q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W a).symmL ℝ q)) ∧
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt F W a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W q).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt V₄ Tan q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt V₄ Tan a).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt V₄ Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt V₄ Tan q).symmL ℝ q))) →
  ∀ (T : ASDAdjoint.CovariantTensor E 1),
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 T →
    ∀ SX : Submodule ℝ (ASDLinearization.SourceSpace μ 4),
      (SX : Set _) = ASDLinearization.SourceSet E J S.atlas g μ A D 4 →
      ∀ isR : Bool → Prop,
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      let Z : ASDAdjoint.CovariantTensor E 1 := fun q => (S.weight q)⁻¹ • T q
      let row := fun (U : ASDAdjoint.CovariantTensor E 1) (j : ℕ) =>
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
          ASDDomains.coefficientBasis (fun _ => 1) U j
      ∀ (δ : Bool → ℝ) (ψ : P → ℝ),
        ASDDomains.EndRescalingCondition (G := G) isR δ ψ →
        (∀ e, isR e → S.delta e ≤ δ e) →
        MemLp (fun q => (ψ q)⁻¹ • row T 0 q) 2 μ →
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Z ∧
        ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 Z ∧
        (∀ q, row Z 0 q = (S.weight q)⁻¹ • row T 0 q) ∧
        (∃ h : MemLp (row Z 0) 2 μ,
          ⇑(h.toLp (row Z 0)) =ᵐ[μ] row Z 0 ∧
          ⇑(h.toLp (row Z 0)) =ᵐ[μ] fun q => (S.weight q)⁻¹ • row T 0 q) ∧
        MemLp (fun q => (S.weight q)⁻¹ • row T 0 q) 2 μ ∧
        ∃ x : SX, ∀ᵐ q ∂μ, actualCompletedHeight d q.val < 3 →
          x.val 0 q = row Z 0 q := both_end_rates_give_the_same_slow_zero_row_in_lp.{u}

end KnotHolonomy.ProofExecution20261113.OriginalBothEndRatesGiveTheSameSlowZeroRowInLp
