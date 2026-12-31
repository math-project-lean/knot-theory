import Mathlib.Analysis.Calculus.LocalExtr.Basic
import KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeSourceH1Read
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCliffordProducts
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CoreRowSpan
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002L4FirstJetBound
import Mathlib.Analysis.Normed.Operator.Extend
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCutoffNorm
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CoreCommutatorFactorization
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002LocalSlabRellich

/-! PRO002 V003 canonical native H1 cutoff construction. Original unverified
fragments and their diagnostic history are preserved in the consolidation
manifest. A separate original CLI/kernel gate is required for this source. -/

noncomputable section

section NativeCutoffFragment1

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

open private cutoffTensor cutoffTensor_read native_scalar_product_first from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCutoffTensor

universe u

/-- The literal rank-two cutoff tensor is smooth before any native Sobolev
membership of the multiplied one-form is known. Its proof uses only the actual
original covariant product rule and the original smooth first-jet tensors. -/
theorem the_same_original_cutoff_product_tensor_is_smooth
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (χ : ASDGeometry.Complement S.completion → ℝ)
      (b : ASDAdjoint.CovariantTensor S.bundle 1),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel
        (fun q => cutoffTensor (mvfderiv (𝓡 4) χ q) (b q)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro χ b hχ hb
  let cb : ASDAdjoint.CovariantTensor S.bundle 1 := fun q => χ q • b q
  have hcb : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel cb :=
    actual_original_native_smooth_tensor_scalar_mul S 1 χ b hχ hb
  let Tb : ASDAdjoint.CovariantTensor S.bundle 2 :=
    AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint b hb 1
  let Tcb : ASDAdjoint.CovariantTensor S.bundle 2 :=
    AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint cb hcb 1
  have hTb : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Tb :=
    AdjointHigherCovariantJets.smoothJetTensor_smooth S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint b hb 1
  have hTcb : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Tcb :=
    AdjointHigherCovariantJets.smoothJetTensor_smooth S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint cb hcb 1
  have hScalar : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel
      (fun q => χ q • Tb q) :=
    actual_original_native_smooth_tensor_scalar_mul S 2 χ Tb hχ hTb
  have hDiff : actualOriginalNativeSmoothPredicate S 2
      (Tcb - (fun q => χ q • Tb q)) :=
    (actualOriginalNativeSmoothTensors S 2).sub_mem hTcb hScalar
  have hEq : Tcb - (fun q => χ q • Tb q) =
      (fun q => cutoffTensor (mvfderiv (𝓡 4) χ q) (b q)) := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro w
    have hw : w = ![w 0, w 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hw]
    change Tcb q ![w 0,w 1] - χ q • Tb q ![w 0,w 1] = _
    have hTbval : Tb q ![w 0,w 1] = CovariantSobolev.jetAt
        ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val b 1 q
          ![w 0,w 1] :=
      congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint
        S.metricData.metric S.reference.val.val S.nativeAdjoint b hb 1 q) ![w 0,w 1]
    have hTcbval : Tcb q ![w 0,w 1] = CovariantSobolev.jetAt
        ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val cb 1 q
          ![w 0,w 1] :=
      congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint
        S.metricData.metric S.reference.val.val S.nativeAdjoint cb hcb 1 q) ![w 0,w 1]
    rw [hTcbval, hTbval, cutoffTensor_read]
    have hp := native_scalar_product_first S hGeom χ b hχ hb q (w 0) (w 1)
    change CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val cb 1 q ![w 0,w 1] = _ at hp
    rw [hp]
    exact add_sub_cancel_right _ _
  rw [hEq] at hDiff
  exact hDiff

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCutoffTensor

end NativeCutoffFragment1

section NativeCutoffFragment2

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCliffordRecovery
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCliffordProducts
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

open private modelRows native_scalar_product_first from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows
open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCutoffJet

universe u

/-- The same literal product, with its original first-source-jet type exposed. -/
abbrev nativeSourceFirstJetProduct : EuclideanSpace ℝ (Fin 4) →L[ℝ]
    CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 0 →L[ℝ]
    CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 1 :=
  nativeFirstJetProduct

/-- Literal unweighted first-jet identity in the original moving metric and
adjoint coordinates. The derivative slot is the first ordered tensor slot. -/
theorem the_same_original_scalar_cutoff_has_its_literal_first_jet
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (χ : ASDGeometry.Complement S.completion → ℝ)
      (b : ASDAdjoint.CovariantTensor S.bundle 1),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b →
      ∀ q : ASDGeometry.Complement S.completion,
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
            (fun p => χ p • b p) 1 q =
          nativeSourceFirstJetProduct (WithLp.toLp 2 (fun i : Fin 4 =>
            mvfderiv (𝓡 4) χ q (CovariantSobolev.metricFrame S.metricData.metric q i)))
            (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b 0 q) +
          χ q • CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b 1 q := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro χ b hχ hb q
  let e := CovariantSobolev.metricFrame S.metricData.metric q
  let I := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber S.bundle)
    ASDAdjoint.AdjointModel q ASDDomains.coefficientBasis
  rw [actual_original_native_zero_jet_readout S 1 b q]
  apply PiLp.ext
  intro idx
  let U := e (idx.1 (0 : Fin 2))
  let V := e (idx.1 (1 : Fin 2))
  have hw : (fun j : Fin 2 => e (idx.1 j)) = ![U,V] := by
    funext j
    fin_cases j <;> rfl
  have hv : (fun j : Fin 1 => e ((![idx.1 (1 : Fin 2)] : Fin 1 → Fin 4) j)) = ![V] := by
    funext j
    fin_cases j <;> rfl
  simp only [CovariantSobolev.weightedJet, PiLp.toLp_apply, one_mul,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  change I (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val (fun p => χ p • b p) 1 q (fun j => e (idx.1 j))) idx.2 =
    mvfderiv (𝓡 4) χ q U *
      I (b q (fun j => e ((![idx.1 (1 : Fin 2)] : Fin 1 → Fin 4) j))) idx.2 +
      χ q * I (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val b 1 q (fun j => e (idx.1 j))) idx.2
  erw [hw, hv, native_scalar_product_first S hGeom χ b hχ hb q U V]
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rfl

/-- The zero jet remains the literal scalar product in the original frame. -/
theorem the_same_original_scalar_cutoff_has_its_literal_zero_jet
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (χ : ASDGeometry.Complement S.completion → ℝ)
      (b : ASDAdjoint.CovariantTensor S.bundle 1)
      (q : ASDGeometry.Complement S.completion),
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
          (fun p => χ p • b p) 0 q =
      χ q • CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b 0 q := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro χ b q
  rw [actual_original_native_zero_jet_readout S 1 (fun p => χ p • b p) q,
    actual_original_native_zero_jet_readout S 1 b q]
  exact map_smul (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
    S.metricData.metric q ASDDomains.coefficientBasis) (χ q) (b q)

/-- Existing native zero and first reads together with the actual measurable
cutoff symbol imply measurability of the same multiplied first jet. No native
core or SourceSet membership of the multiplied tensor is assumed. -/
theorem the_same_measurable_cutoff_rows_supply_the_original_multiplied_first_jet
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (χ : ASDGeometry.Complement S.completion → ℝ)
      (b : ASDAdjoint.CovariantTensor S.bundle 1),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b →
      let b0 := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b 0
      let b1 := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b 1
      AEStronglyMeasurable b0 S.measure → AEStronglyMeasurable b1 S.measure →
      AEStronglyMeasurable (fun q =>
        modelRows (preferredOrientationSign S.completion q)
          (fun i => mvfderiv (𝓡 4) χ q (CovariantSobolev.metricFrame S.metricData.metric q i))
          (b0 q)) S.measure →
      AEStronglyMeasurable
        (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
            (fun q => χ q • b q) 1) S.measure := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro χ b hχ hb b0 b1 hb0 hb1 hRows
  let d := fun q (i : Fin 4) =>
    mvfderiv (𝓡 4) χ q (CovariantSobolev.metricFrame S.metricData.metric q i)
  have hProduct := the_same_native_cutoff_rows_supply_all_their_bilinear_products
    S.measure (preferredOrientationSign S.completion) d b0
    (fun q => modelRows (preferredOrientationSign S.completion q) (d q) (b0 q))
    hb0 hRows (Filter.EventuallyEq.refl _ _) nativeSourceFirstJetProduct
  have hScalar := hχ.continuous.measurable.aestronglyMeasurable.smul hb1
  apply (hProduct.add hScalar).congr
  exact Filter.Eventually.of_forall (fun q =>
    (the_same_original_scalar_cutoff_has_its_literal_first_jet S hGeom χ b hχ hb q).symm)

/-- A bounded smooth orbifold cutoff with bounded intrinsic differential
preserves the exact original rank-one H1 core. Integrability comes from the
existing two L2 jets, so no compact-support assumption is used here. The only
measurability premise left is the actual scalar/self-dual cutoff symbol. -/
theorem the_same_actual_cutoff_returns_the_existing_native_core
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let P := ASDGeometry.Complement S.completion
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint 1
    ∀ (χ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ →
      ASDDomains.OrbifoldScalar S.bundle S.atlas χ →
      ∀ (B0 B1 : ℝ),
      (∀ q, ‖χ q‖ ≤ B0) →
      (∀ q, ‖(WithLp.toLp 2 (fun i : Fin 4 =>
        mvfderiv (𝓡 4) χ q (CovariantSobolev.metricFrame S.metricData.metric q i)) :
        EuclideanSpace ℝ (Fin 4))‖ ≤ B1) →
      ∀ (b : Core),
      AEStronglyMeasurable (fun q =>
        modelRows (preferredOrientationSign S.completion q)
          (fun i => mvfderiv (𝓡 4) χ q (CovariantSobolev.metricFrame S.metricData.metric q i))
          (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val 0 q)) S.measure →
      ∃ bχ : Core, bχ.val.val = (fun q => χ q • b.val.val q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro P Core χ hχ hOrb B0 B1 hB0 hB1 b hRows
  let b0 := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
    S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val 0
  let b1 := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
    S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val 1
  let d := fun q (i : Fin 4) =>
    mvfderiv (𝓡 4) χ q (CovariantSobolev.metricFrame S.metricData.metric q i)
  have hb0 : MemLp b0 2 S.measure := b.val.property.2 (0 : Fin 2)
  have hb1 : MemLp b1 2 S.measure := b.val.property.2 (1 : Fin 2)
  have hc : AEStronglyMeasurable χ S.measure :=
    hχ.continuous.measurable.aestronglyMeasurable
  have hProdMeas := the_same_native_cutoff_rows_supply_all_their_bilinear_products
    S.measure (preferredOrientationSign S.completion) d b0
    (fun q => modelRows (preferredOrientationSign S.completion q) (d q) (b0 q))
    hb0.aestronglyMeasurable hRows (Filter.EventuallyEq.refl _ _) nativeSourceFirstJetProduct
  have hProd : MemLp
      (fun q => nativeSourceFirstJetProduct (WithLp.toLp 2 (d q)) (b0 q)) 2 S.measure := by
    apply hb0.of_le_mul hProdMeas
    exact Filter.Eventually.of_forall (fun q =>
      (nativeSourceFirstJetProduct.le_opNorm₂ _ _).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hB1 q) (norm_nonneg nativeSourceFirstJetProduct))
          (norm_nonneg (b0 q))))
  have hScalar0 : MemLp (fun q => χ q • b0 q) 2 S.measure := by
    apply hb0.of_le_mul (c := B0) (hc.smul hb0.aestronglyMeasurable)
    filter_upwards [] with q
    change ‖χ q • b0 q‖ ≤ B0 * ‖b0 q‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hB0 q) (norm_nonneg (b0 q))
  have hScalar1 : MemLp (fun q => χ q • b1 q) 2 S.measure := by
    apply hb1.of_le_mul (c := B0) (hc.smul hb1.aestronglyMeasurable)
    filter_upwards [] with q
    change ‖χ q • b1 q‖ ≤ B0 * ‖b1 q‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hB0 q) (norm_nonneg (b1 q))
  let cb : ASDAdjoint.CovariantTensor S.bundle 1 := fun q => χ q • b.val.val q
  have hcb : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel cb :=
    actual_original_native_smooth_tensor_scalar_mul S 1 χ b.val.val hχ b.val.property.1
  have hcOrb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 cb :=
    actual_original_orbifold_smooth_tensor_scalar_mul S 1 χ hOrb b.val.val b.property
  have hzero : MemLp (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) cb 0) 2 S.measure :=
    MemLp.ae_eq (Filter.Eventually.of_forall (fun q =>
      (the_same_original_scalar_cutoff_has_its_literal_zero_jet S χ b.val.val q).symm)) hScalar0
  have hfirst : MemLp (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) cb 1) 2 S.measure :=
    MemLp.ae_eq (Filter.Eventually.of_forall (fun q =>
      (the_same_original_scalar_cutoff_has_its_literal_first_jet S hGeom χ b.val.val
        hχ b.val.property.1 q).symm)) (hProd.add hScalar1)
  let bχ : Core := ⟨⟨cb, hcb, by
    intro j
    fin_cases j
    · exact hzero
    · exact hfirst⟩, hcOrb⟩
  exact ⟨bχ, rfl⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCutoffJet

end NativeCutoffFragment2

section NativeCutoffFragment3

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCliffordRecovery
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCliffordProducts
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCutoffJet
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CoreRowSpan
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002L4FirstJetBound
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

open private modelRows from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows
open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCutoffOperator

universe u

private theorem actual_pair_norm_le_sum {A B : Type*}
    [NormedAddCommGroup A] [NormedAddCommGroup B] (a : A) (b : B) :
    ‖WithLp.toLp 2 (a,b)‖ ≤ ‖a‖ + ‖b‖ := by
  have he : (WithLp.toLp 2 (a,b) : WithLp 2 (A × B)) =
      WithLp.toLp 2 (a,(0 : B)) + WithLp.toLp 2 ((0 : A),b) := by
    apply (WithLp.equiv 2 _).injective
    simp
  rw [he]
  simpa only [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd] using
    norm_add_le (WithLp.toLp 2 (a,(0 : B))) (WithLp.toLp 2 ((0 : A),b))

/-- Extend the literal two-jet cutoff relation in the same original SourceSet.
Only the original core symbol is measured; its coefficient matrix need not be
measurable on the whole ambient L2 space. No replacement native carrier occurs. -/
theorem the_same_native_core_cutoff_extends_on_its_original_source_set
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let P := ASDGeometry.Complement S.completion
    let μ := S.measure
    let XT := ASDLinearization.SourceSpace μ 1
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      μ S.reference S.nativeAdjoint 1
    ∀ (χ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ →
      ASDDomains.OrbifoldScalar S.bundle S.atlas χ →
      ∀ (B0 B1 : ℝ), 0 ≤ B0 → 0 ≤ B1 →
      (∀ q, ‖χ q‖ ≤ B0) →
      (∀ q, ‖(WithLp.toLp 2 (fun i : Fin 4 =>
        mvfderiv (𝓡 4) χ q (CovariantSobolev.metricFrame S.metricData.metric q i)) :
        EuclideanSpace ℝ (Fin 4))‖ ≤ B1) →
      (∀ b : Core, AEStronglyMeasurable (fun q =>
        modelRows (preferredOrientationSign S.completion q)
          (fun i => mvfderiv (𝓡 4) χ q (CovariantSobolev.metricFrame S.metricData.metric q i))
          (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val 0 q)) μ) →
      ∀ (SX : Submodule ℝ XT)
        (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
          S.metricData.metric μ S.reference S.nativeAdjoint 1),
      ∃ MX : SX →L[ℝ] SX,
        (∀ b : Core, ∃ bχ : Core,
          bχ.val.val = (fun q => χ q • b.val.val q) ∧
          MX (actualOriginalCoreInSourceSubmodule S 1 SX hSX b) =
            actualOriginalCoreInSourceSubmodule S 1 SX hSX bχ) ∧
        (∀ x : SX, (fun q => (MX x : XT) (0 : Fin 2) q) =ᵐ[μ]
          fun q => χ q • (x : XT) (0 : Fin 2) q) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro P μ XT Core χ hχ hOrb B0 B1 hB0n hB1n hB0 hB1 hRows SX hSX
  have hClosed : IsClosed (SX : Set XT) := by
    rw [hSX]
    exact isClosed_closure
  letI : CompleteSpace SX := hClosed.completeSpace_coe
  let U0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 0
  let U1 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 1
  let J0 : SX →L[ℝ] Lp U0 2 μ :=
    (PiLp.proj (p := 2) (𝕜 := ℝ)
      (β := fun j : Fin 2 => Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 1 j.val) 2 μ) (0 : Fin 2)).comp SX.subtypeL
  let J1 : SX →L[ℝ] Lp U1 2 μ :=
    (PiLp.proj (p := 2) (𝕜 := ℝ)
      (β := fun j : Fin 2 => Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 1 j.val) 2 μ) (1 : Fin 2)).comp SX.subtypeL
  let d := fun q (i : Fin 4) =>
    mvfderiv (𝓡 4) χ q (CovariantSobolev.metricFrame S.metricData.metric q i)
  let AL (q : P) : (U0 × U1) →ₗ[ℝ] (U0 × U1) :=
    ((χ q) • LinearMap.fst ℝ U0 U1).prod
      (((nativeSourceFirstJetProduct (WithLp.toLp 2 (d q))).toLinearMap.comp
        (LinearMap.fst ℝ U0 U1)) + (χ q) • LinearMap.snd ℝ U0 U1)
  let R := actualRowRelation μ J0 J1 J0 J1 AL
  let up := actualOriginalCoreInSourceSubmodule S 1 SX hSX
  have hData (b : Core) := the_same_actual_cutoff_returns_the_existing_native_core
    S hGeom χ hχ hOrb B0 B1 hB0 hB1 b (hRows b)
  choose cb hcb using hData
  have hCore (b : Core) : (up b, up (cb b)) ∈ R := by
    change ∀ᵐ q ∂μ,
      (J0 (up (cb b)) q, J1 (up (cb b)) q) = AL q (J0 (up b) q, J1 (up b) q)
    filter_upwards [(b.val.property.2 (0 : Fin 2)).coeFn_toLp,
      (b.val.property.2 (1 : Fin 2)).coeFn_toLp,
      ((cb b).val.property.2 (0 : Fin 2)).coeFn_toLp,
      ((cb b).val.property.2 (1 : Fin 2)).coeFn_toLp] with q hb0 hb1 hc0 hc1
    change J0 (up b) q = _ at hb0
    change J1 (up b) q = _ at hb1
    change J0 (up (cb b)) q = _ at hc0
    change J1 (up (cb b)) q = _ at hc1
    change (J0 (up (cb b)) q, J1 (up (cb b)) q) =
      (χ q • J0 (up b) q,
       nativeSourceFirstJetProduct (WithLp.toLp 2 (d q)) (J0 (up b) q) +
         χ q • J1 (up b) q)
    erw [hb0, hb1, hc0, hc1, hcb b]
    exact Prod.ext
      (the_same_original_scalar_cutoff_has_its_literal_zero_jet S χ b.val.val q)
      (the_same_original_scalar_cutoff_has_its_literal_first_jet S hGeom χ b.val.val
        hχ b.val.property.1 q)
  let D : ℝ := ‖nativeSourceFirstJetProduct‖ * B1
  have hD : 0 ≤ D := mul_nonneg (norm_nonneg nativeSourceFirstJetProduct) hB1n
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨C, hC, hBound⟩ :=
    paired_rows_have_a_uniform_bound_from_the_same_L4_and_first_jet_reads
      (V0 := U0) (V2 := U1) μ (0 : SX →L[ℝ] Lp U0 4 μ) J0 J1
        (fun _ => (0 : ℝ)) MemLp.zero (B0 + D) B0 (add_nonneg hB0n hD) hB0n
  have hPairNorm (x : SX) :
      ‖WithLp.toLp 2 (J0 x, J1 x)‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖(x : XT).ofLp (0 : Fin 2)‖ ^ 2 +
      ‖(x : XT).ofLp (1 : Fin 2)‖ ^ 2 = ‖(x : XT)‖ ^ 2
    have h := PiLp.norm_sq_eq_of_L2
      (fun j : Fin 2 => Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 1 j.val) 2 μ) (x : XT)
    simpa only [Fin.sum_univ_two] using h.symm
  have hNorm (z : R) : ‖z.val.2‖ ≤ C * ‖z.val.1‖ := by
    rw [← hPairNorm z.val.2]
    apply hBound z.val.1 (J0 z.val.2) (J1 z.val.2)
    filter_upwards [z.property] with q hq
    change (J0 z.val.2 q, J1 z.val.2 q) =
      (χ q • J0 z.val.1 q,
       nativeSourceFirstJetProduct (WithLp.toLp 2 (d q)) (J0 z.val.1 q) + χ q • J1 z.val.1 q) at hq
    have hp : ‖nativeSourceFirstJetProduct (WithLp.toLp 2 (d q)) (J0 z.val.1 q)‖ ≤
        D * ‖J0 z.val.1 q‖ :=
      (nativeSourceFirstJetProduct.le_opNorm₂ _ _).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hB1 q) (norm_nonneg nativeSourceFirstJetProduct)) (norm_nonneg _))
    have hs0 : ‖χ q • J0 z.val.1 q‖ ≤ B0 * ‖J0 z.val.1 q‖ := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hB0 q) (norm_nonneg _)
    have hs1 : ‖χ q • J1 z.val.1 q‖ ≤ B0 * ‖J1 z.val.1 q‖ := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hB0 q) (norm_nonneg _)
    have hp1 := (norm_add_le _ _).trans (add_le_add hp hs1)
    have hh := actual_pair_norm_le_sum (χ q • J0 z.val.1 q)
      (nativeSourceFirstJetProduct (WithLp.toLp 2 (d q)) (J0 z.val.1 q) + χ q • J1 z.val.1 q)
    rw [hq]
    simp only [abs_zero, zero_mul, add_zero]
    exact hh.trans (by nlinarith [hs0, hp1])
  let e : R →ₗ[ℝ] SX := (LinearMap.fst ℝ SX SX).comp R.subtype
  let f : R →ₗ[ℝ] SX := (LinearMap.snd ℝ SX SX).comp R.subtype
  have hDense : DenseRange e := by
    apply (actual_original_core_in_source_submodule_denseRange S 1 SX hSX).mono
    rintro _ ⟨b,rfl⟩
    exact ⟨⟨(up b,up (cb b)),hCore b⟩,rfl⟩
  let MX : SX →L[ℝ] SX := f.extendOfNorm e
  have hMX (z : R) : MX z.val.1 = z.val.2 :=
    LinearMap.extendOfNorm_eq hDense ⟨C,hNorm⟩ z
  have hLp : MemLp χ ∞ μ := memLp_top_of_bound
    hχ.continuous.measurable.aestronglyMeasurable B0 (Eventually.of_forall hB0)
  letI : ENNReal.HolderTriple ∞ 2 2 := ⟨by simp⟩
  let SM : ℝ →L[ℝ] U0 →L[ℝ] U0 := ContinuousLinearMap.lsmul ℝ ℝ
  let MC : Lp U0 2 μ →L[ℝ] Lp U0 2 μ := SM.holderL μ ∞ 2 2 (hLp.toLp χ)
  have hMC (v : Lp U0 2 μ) : (fun q => MC v q) =ᵐ[μ] fun q => χ q • v q := by
    filter_upwards [SM.coeFn_holder (r := 2) (hLp.toLp χ) v, hLp.coeFn_toLp] with q hq hc
    change SM.holder 2 (hLp.toLp χ) v q = _
    rw [hq,hc]
    rfl
  have hRead (x : SX) : J0 (MX x) = MC (J0 x) := by
    refine hDense.induction_on x
      (isClosed_eq (J0.continuous.comp MX.continuous) (MC.continuous.comp J0.continuous)) ?_
    intro z
    change J0 (MX z.val.1) = MC (J0 z.val.1)
    rw [hMX z]
    apply Lp.ext
    filter_upwards [z.property, hMC (J0 z.val.1)] with q hz hm
    exact (congrArg Prod.fst hz).trans hm.symm
  refine ⟨MX, ?_, ?_⟩
  · intro b
    exact ⟨cb b,hcb b,hMX ⟨(up b,up (cb b)),hCore b⟩⟩
  · intro x
    change (fun q => J0 (MX x) q) =ᵐ[μ] _
    rw [hRead]
    exact hMC (J0 x)

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCutoffOperator

end NativeCutoffFragment3

section NativeCutoffFragment4
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCutoffNorm
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CoreCommutatorFactorization
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

open private nativeTargetEquiv from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCutoffCommutator

universe u

private theorem paired_lp_sub_read
    {P A B : Type*} [MeasurableSpace P]
    [NormedAddCommGroup A] [NormedAddCommGroup B]
    (μ : Measure P) (y z : WithLp 2 (Lp A 2 μ × Lp B 2 μ)) :
    (fun q => WithLp.toLp 2 ((y-z).ofLp.1 q,(y-z).ofLp.2 q)) =ᵐ[μ]
      fun q => WithLp.toLp 2 (y.ofLp.1 q,y.ofLp.2 q) -
        WithLp.toLp 2 (z.ofLp.1 q,z.ofLp.2 q) := by
  filter_upwards [Lp.coeFn_sub y.ofLp.1 z.ofLp.1,
    Lp.coeFn_sub y.ofLp.2 z.ofLp.2] with q h0 h2
  change WithLp.toLp 2 ((y.ofLp.1-z.ofLp.1) q,(y.ofLp.2-z.ofLp.2) q) = _
  rw [h0,h2]
  rfl

private theorem paired_norm_le_sum {A B : Type*}
    [NormedAddCommGroup A] [NormedAddCommGroup B] (a : A) (b : B) :
    ‖WithLp.toLp 2 (a,b)‖ ≤ ‖a‖ + ‖b‖ := by
  have he : (WithLp.toLp 2 (a,b) : WithLp 2 (A × B)) =
      WithLp.toLp 2 (a,(0 : B)) + WithLp.toLp 2 ((0 : A),b) := by
    apply (WithLp.equiv 2 _).injective
    simp
  rw [he]
  simpa only [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd] using
    norm_add_le (WithLp.toLp 2 (a,(0 : B))) (WithLp.toLp 2 ((0 : A),b))

/-- The literal native cutoff commutator factors through the same compact
physical zero read. The two cutoffs are required to have their actual native
core/read actions, not a separately measurable full coefficient matrix. The
given operator realizes the unchanged original CoreGraph. -/
theorem the_same_actual_native_cutoff_commutator_factors_through_its_compact_read
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    let μ := S.measure;
    let φ := S.weight;
    let XT := ASDLinearization.SourceSpace μ 1;
    let YT := ASDLinearization.TargetSpace μ 1;
    let U0 := CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 1 0;
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      μ S.reference S.nativeAdjoint 1;
    let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      μ S.reference.val.val S.nativeAdjoint 1 1;
    let CG := ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric
      μ S.reference S.nativeAdjoint 1 φ;
    let R := fun (y : YT) (q : P) => WithLp.toLp 2
      (y.ofLp.1 (0 : Fin 1) q,y.ofLp.2 (0 : Fin 1) q);
    0 < (ν : ℝ) → S.GeometryConditions →
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ → (∀ q, 0 < φ q) →
    ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1)
      (SX : Submodule ℝ XT) (TY : Submodule ℝ YT) (Pop : SX →L[ℝ] TY)
      (hPop : ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        μ S.reference S.nativeAdjoint 1 φ a SX TY Pop),
      (∀ b : Core, ∃ y : YT, (jet b,y) ∈ CG a) →
      ∀ (χ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ →
      ∀ (MX : SX →L[ℝ] SX) (MY : TY →L[ℝ] TY),
        (∀ b : Core, ∃ bχ : Core,
          bχ.val.val = (fun q => χ q • b.val.val q) ∧
          MX (actualOriginalCoreInSourceSubmodule S 1 SX hPop.1 b) =
            actualOriginalCoreInSourceSubmodule S 1 SX hPop.1 bχ) →
        (∀ y : TY, R (MY y) =ᵐ[μ] fun q => χ q • R y q) →
        ∀ (B : Set P), MeasurableSet B →
          IsCompact (closure ((fun q : P => q.val) '' B)) →
        ∀ (Bd : ℝ), 0 ≤ Bd →
          (∀ q, ‖fun i : Fin 4 => mvfderiv (𝓡 4) χ q
            (CovariantSobolev.metricFrame S.metricData.metric q i)‖ ≤ Bd) →
          (∀ q ∉ B, (fun i : Fin 4 => mvfderiv (𝓡 4) χ q
            (CovariantSobolev.metricFrame S.metricData.metric q i)) = 0) →
        ∃ (JB : SX →L[ℝ] Lp U0 2 μ) (Dcut : Lp U0 2 μ →L[ℝ] TY),
          IsCompactOperator JB ∧
          (∀ x : SX, (fun q => JB x q) =ᵐ[μ]
            B.indicator (fun q => (x : XT) (0 : Fin 2) q)) ∧
          Dcut.comp JB = Pop.comp MX - MY.comp Pop ∧
          IsCompactOperator (Pop.comp MX - MY.comp Pop) ∧
          MY.comp Pop = Pop.comp MX - Dcut.comp JB ∧
          Pop.comp MX = MY.comp Pop + Dcut.comp JB := by
  classical
  intro G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro μ φ XT YT U0 Core jet CG R hν hGeom hφ hpos a SX TY Pop hPop hOutputs
    χ hχ MX MY hMX hMY B hB hCompact Bd hBd hdBound hdOff
  letI : CompleteSpace TY := hPop.2.2.2.1.completeSpace_coe
  let up := actualOriginalCoreInSourceSubmodule S 1 SX hPop.1
  have hDense : DenseRange up :=
    actual_original_core_in_source_submodule_denseRange S 1 SX hPop.1
  have hGraph (b : Core) : (jet b,(Pop (up b) : YT)) ∈ CG a := by
    obtain ⟨y,hy⟩ := hOutputs b
    have hm : (jet b,y) ∈ ASDLinearization.ClosedGraph S.bundle S.adjoint S.atlas
        S.metricData.metric μ S.reference S.nativeAdjoint 1 φ a := subset_closure hy
    rw [← hPop.2.2.2.2] at hm
    obtain ⟨z,hz⟩ := hm
    have hz' : z = up b := Subtype.ext (congrArg Prod.fst hz)
    have hy' : (Pop (up b) : YT) = y := by
      simpa only [hz'] using congrArg Prod.snd hz
    rwa [hy']
  let A := closure ((fun q : P => q.val) '' B)
  have hBA : B ⊆ (fun q : P => q.val) ⁻¹' A := by
    intro q hq
    exact subset_closure ⟨q,hq,rfl⟩
  obtain ⟨JB,_hJNorm,hJCompact,hJRead⟩ :=
    OriginalASDLinearizationToNativeFredholmPRO002LocalSlabRellich.sharp_native_zero_read_below_actual_physical_compact
      S hν hGeom SX hPop.1 A hCompact B hB hBA
  obtain ⟨C0,hC0,hCoreNorm⟩ :=
    actual_core_cutoff_has_the_same_uniform_norm_majorant S hGeom hφ hpos
  let C : SX →L[ℝ] TY := Pop.comp MX - MY.comp Pop
  let I := nativeTargetEquiv μ
  let read := I.toContinuousLinearEquiv.toContinuousLinearMap.comp (TY.subtypeL.comp C)
  have hReadNorm (x : SX) : ‖read x‖ = ‖C x‖ := I.norm_map (C x).val
  have hOn (b : Core) : ‖C (up b)‖ ≤ (2 * (C0 * Bd)) * ‖JB (up b)‖ := by
    obtain ⟨bχ,hbχ,hMχ⟩ := hMX b
    have hCeq : (C (up b) : YT) =
        (Pop (up bχ) : YT) - (MY (Pop (up b)) : YT) := by
      change (Pop (MX (up b)) : YT) - (MY (Pop (up b)) : YT) = _
      rw [hMχ]
    have hReadEq : read (up b) = I (Pop (up bχ) : YT) - I (MY (Pop (up b)) : YT) := by
      change I (C (up b) : YT) = _
      rw [hCeq,map_sub]
    have hRows : ∀ᵐ q ∂μ,
        ‖WithLp.toLp 2 ((read (up b)).ofLp.1 q,(read (up b)).ofLp.2 q)‖ ≤
          (C0 * Bd) * ‖JB (up b) q‖ := by
      filter_upwards [hCoreNorm χ hχ a b bχ (Pop (up bχ)) (Pop (up b))
        hbχ (hGraph bχ) (hGraph b), hMY (Pop (up b)), hJRead (up b),
        paired_lp_sub_read μ (I (Pop (up bχ) : YT)) (I (MY (Pop (up b)) : YT))]
        with q hn hm hj hs
      rw [hReadEq,hs]
      change ‖R (Pop (up bχ)) q - R (MY (Pop (up b))) q‖ ≤ _
      rw [hm]
      apply hn.trans
      rw [hj]
      by_cases hq : q ∈ B
      · rw [Set.indicator_of_mem hq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hdBound q) hC0.le) (norm_nonneg _)
      · change C0 * ‖fun i : Fin 4 => mvfderiv (𝓡 4) χ q
            (CovariantSobolev.metricFrame S.metricData.metric q i)‖ * _ ≤ _
        simp only [hdOff q hq, norm_zero, mul_zero, zero_mul,
          Set.indicator_of_notMem hq, le_refl]
    have h0 : ‖(read (up b)).ofLp.1‖ ≤ (C0 * Bd) * ‖JB (up b)‖ :=
      Lp.norm_le_mul_norm_of_ae_le_mul (hRows.mono fun q hq =>
        (WithLp.norm_fst_le _ (WithLp.toLp 2
          ((read (up b)).ofLp.1 q,(read (up b)).ofLp.2 q))).trans hq)
    have h2 : ‖(read (up b)).ofLp.2‖ ≤ (C0 * Bd) * ‖JB (up b)‖ :=
      Lp.norm_le_mul_norm_of_ae_le_mul (hRows.mono fun q hq =>
        (WithLp.norm_snd_le _ (WithLp.toLp 2
          ((read (up b)).ofLp.1 q,(read (up b)).ofLp.2 q))).trans hq)
    rw [← hReadNorm]
    exact (paired_norm_le_sum (read (up b)).ofLp.1 (read (up b)).ofLp.2).trans
      (by nlinarith [h0,h2])
  obtain ⟨Dcut,_hDNorm,hD,hComp⟩ :=
    same_dense_core_bound_factors_through_the_actual_hilbert_read
      (Set.range up) hDense JB C (2 * (C0 * Bd))
        (mul_nonneg (by norm_num) (mul_nonneg hC0.le hBd))
        (by rintro x ⟨b,rfl⟩; exact hOn b)
  refine ⟨JB,Dcut,hJCompact,hJRead,hD,hComp hJCompact,?_,?_⟩
  · rw [hD]
    change MY.comp Pop = Pop.comp MX - (Pop.comp MX - MY.comp Pop)
    abel
  · rw [hD]
    change Pop.comp MX = MY.comp Pop + (Pop.comp MX - MY.comp Pop)
    abel

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCutoffCommutator

end NativeCutoffFragment4
