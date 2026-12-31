import KnotHolonomy.ProofExecution20261113.OriginalEveryBodyCutUsesTheSameSmoothLiftInEveryClosedSourceSpace
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators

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
open KnotHolonomy.ProofExecution20261113.OriginalEveryBodyCutUsesTheSameSmoothLiftInEveryClosedSourceSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameFastCorrectionHasItsActualSlowZeroRow

universe u

/-- The scalar in the zero row acts through the actual linear fiber readout. -/
private theorem zero_row_of_rescaled_tensor
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (T : ASDAdjoint.CovariantTensor S.bundle 1) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let row := fun (U : ASDAdjoint.CovariantTensor S.bundle 1) =>
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) U 0
    ∀ q : ASDGeometry.Complement G,
      row (fun p => (S.weight p)⁻¹ • T p) q = (S.weight q)⁻¹ • row T q := by
  intro G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro row q
  unfold row
  erw [actual_original_native_zero_jet_readout S 1 (fun p => (S.weight p)⁻¹ • T p) q,
    actual_original_native_zero_jet_readout S 1 T q]
  exact map_smul (CFCMetricReadout.originalTensorReadout
    (V := ASDAdjoint.Fiber S.bundle) (p := 1) ASDAdjoint.AdjointModel
    S.metricData.metric q ASDDomains.coefficientBasis) (S.weight q)⁻¹ (T q)

/-- A local representative on the plateau and the fast row on the tails
supply one integrable majorant. Neither the scalar ratio nor the inverse
of the slow weight needs to be bounded on the deleted compact body. -/
private theorem transfer_with_body_representative
    {P : Type u} [MeasurableSpace P] (μ : Measure P)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (height φ ψ : P → ℝ) (v body : P → Y)
    (hφ : ∀ q, 0 < φ q) (hψ : ∀ q, 0 < ψ q)
    (hiφ : AEStronglyMeasurable (fun q => (φ q)⁻¹) μ)
    (hmψ : AEStronglyMeasurable ψ μ)
    (hTail : ∀ q, 2 < height q → ψ q ≤ φ q)
    (hFast : MemLp (fun q => (ψ q)⁻¹ • v q) 2 μ)
    (hBody : MemLp body 2 μ)
    (hLocal : ∀ᵐ q ∂μ, height q < 3 → body q = (φ q)⁻¹ • v q) :
    MemLp (fun q => (φ q)⁻¹ • v q) 2 μ := by
  let fast : P → Y := fun q => (ψ q)⁻¹ • v q
  let slow : P → Y := fun q => (φ q)⁻¹ • v q
  have hRecover (q : P) : ψ q • fast q = v q := by
    unfold fast
    rw [smul_smul, mul_inv_cancel₀ (hψ q).ne', one_smul]
  have hv : AEStronglyMeasurable v μ :=
    (hmψ.smul hFast.aestronglyMeasurable).congr (Eventually.of_forall hRecover)
  have hSlow : AEStronglyMeasurable slow μ := hiφ.smul hv
  have hBound (q : P) (ht : 2 < height q) : ‖slow q‖ ≤ ‖fast q‖ := by
    have hInv : (φ q)⁻¹ ≤ (ψ q)⁻¹ :=
      by simpa only [one_div] using one_div_le_one_div_of_le (hψ q) (hTail q ht)
    unfold slow fast
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hφ q)), abs_of_pos (inv_pos.mpr (hψ q))]
    exact mul_le_mul_of_nonneg_right hInv (norm_nonneg _)
  have hSum : MemLp (fun q => ‖fast q‖ + ‖body q‖) 2 μ :=
    hFast.norm.add hBody.norm
  apply hSum.mono hSlow
  filter_upwards [hLocal] with q hq
  change ‖slow q‖ ≤ ‖‖fast q‖ + ‖body q‖‖
  rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  by_cases ht : 2 < height q
  · exact (hBound q ht).trans (le_add_of_nonneg_right (norm_nonneg _))
  · have hq' : body q = slow q := hq (lt_of_le_of_lt (le_of_not_gt ht) (by norm_num))
    rw [← hq']
    exact le_add_of_nonneg_left (norm_nonneg _)

/-- The correction is fixed before either of the two estimates. The closed
source element below only represents its slow read on the inner plateau. -/
theorem the_same_fast_correction_has_its_actual_slow_zero_row :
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
      ∀ ψ : P → ℝ, Continuous ψ → (∀ q, 0 < ψ q) →
        (∀ q, 2 < actualCompletedHeight d q.val → ψ q ≤ S.weight q) →
        MemLp (fun q => (ψ q)⁻¹ • row T 0 q) 2 μ →
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Z ∧
        ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 Z ∧
        (∀ q, row Z 0 q = (S.weight q)⁻¹ • row T 0 q) ∧
        MemLp (row Z 0) 2 μ ∧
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
    SX hSX isR hRegular Z row ψ hψ hPos hTail hFast
  have hWeight : ASDDomains.EndRescalingCondition (G := G) isR S.delta S.weight :=
    hRegular.1
  have hPositive : ∀ q : P, 0 < S.weight q := fun q => (hWeight.2.1 q).1
  have hInverse : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => (S.weight q)⁻¹) :=
    hWeight.1.inv₀ (fun q => (hPositive q).ne')
  have hScalar : ASDDomains.OrbifoldScalar E S.atlas (fun q => (S.weight q)⁻¹) :=
    (OriginalASDRegularSourcePRO002RealizationFirstOrderBounds.same_regular_weight_and_reciprocal_are_original_orbifold_scalars
      S isR hRegular).2
  have hZ : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Z :=
    actual_original_native_smooth_tensor_scalar_mul S 1 (fun q => (S.weight q)⁻¹)
      T hInverse hT
  have hZOrb : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 Z :=
    actual_original_orbifold_smooth_tensor_scalar_mul S 1 (fun q => (S.weight q)⁻¹)
      hScalar T hOrb
  have hZero : ∀ q, row Z 0 q = (S.weight q)⁻¹ • row T 0 q :=
    zero_row_of_rescaled_tensor S T
  have hLift : ∀ s : Completion.Surface d,
      let C := S.atlas.charts s
      ∃ f : Model 4 → (Model 4 [×1]→L[ℝ] ASDAdjoint.AdjointModel),
        ContDiffOn ℝ ∞ f (ASDGeometry.uniformizingSource G ν C.chart) ∧
        ∀ (z : ASDAdjoint.OffAxisSource ν C.chart) (v : Fin 1 → Model 4),
          f z.val v = C.fiberIsometry z (Z (ASDAdjoint.coverPoint ν C.chart z)
            (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))) := by
    intro s
    obtain ⟨f, hf, hread, _⟩ := hZOrb s
    exact ⟨f, hf, hread⟩
  obtain ⟨x, hx, hPlateau⟩ :=
    (every_body_cut_uses_the_same_smooth_lift_in_every_closed_source_space
      S hν hGeom hBorel Z hZ hLift).2 4 SX hSX 1
  have hBody : ∀ᵐ q ∂μ, actualCompletedHeight d q.val < 3 →
      x.val 0 q = row Z 0 q := by
    filter_upwards [hx 0] with q hq
    intro ht
    have ht' : actualCompletedHeight d q.val < ((1 : ℕ) : ℝ) + 2 := by
      norm_num
      exact ht
    exact hq.trans (hPlateau 0 q ht')
  have hLocal : ∀ᵐ q ∂μ, actualCompletedHeight d q.val < 3 →
      x.val 0 q = (S.weight q)⁻¹ • row T 0 q := by
    filter_upwards [hBody] with q hq
    exact fun ht => (hq ht).trans (hZero q)
  have hSlow : MemLp (fun q => (S.weight q)⁻¹ • row T 0 q) 2 μ :=
    transfer_with_body_representative μ (fun q => actualCompletedHeight d q.val)
      S.weight ψ (row T 0) (⇑(x.val 0)) hPositive hPos
      hInverse.continuous.aestronglyMeasurable hψ.aestronglyMeasurable
      hTail hFast (Lp.memLp (x.val 0)) hLocal
  have hRow : MemLp (row Z 0) 2 μ := by
    have hEq : row Z 0 = (fun q => (S.weight q)⁻¹ • row T 0 q) := funext hZero
    rw [hEq]
    exact hSlow
  exact ⟨hZ, hZOrb, hZero, hRow, hSlow, x, hBody⟩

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
      ∀ ψ : P → ℝ, Continuous ψ → (∀ q, 0 < ψ q) →
        (∀ q, 2 < actualCompletedHeight d q.val → ψ q ≤ S.weight q) →
        MemLp (fun q => (ψ q)⁻¹ • row T 0 q) 2 μ →
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Z ∧
        ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 Z ∧
        (∀ q, row Z 0 q = (S.weight q)⁻¹ • row T 0 q) ∧
        MemLp (row Z 0) 2 μ ∧
        MemLp (fun q => (S.weight q)⁻¹ • row T 0 q) 2 μ ∧
        ∃ x : SX, ∀ᵐ q ∂μ, actualCompletedHeight d q.val < 3 →
          x.val 0 q = row Z 0 q := the_same_fast_correction_has_its_actual_slow_zero_row.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameFastCorrectionHasItsActualSlowZeroRow
