import KnotHolonomy.ProofExecution20261113.OriginalTheActualLowReferenceOperatorHasOneErrorFormulaForEveryCut
import KnotHolonomy.ProofExecution20261113.OriginalHeightCutoffsHaveTheirUniformPhysicalFirstDerivative

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationNormalizedRowNorm
open scoped Topology ContDiff Manifold BigOperators Classical
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000
set_option synthInstance.maxHeartbeats 900000

open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
open OriginalASDRegularSourcePRO002RealizationConnectionSpan
open OriginalTheActualLowReferenceOperatorHasOneErrorFormulaForEveryCut
open OriginalHeightCutoffsHaveTheirUniformPhysicalFirstDerivative
open OriginalASDDataToCoulombQuotient
open KnotHolonomy.Dots.Development.GaugeGeometry

namespace KnotHolonomy.ProofExecution20261113.OriginalOneUniformPhysicalCutoffEstimateDominatesTheTwoLowRows

universe u

theorem one_uniform_physical_cutoff_estimate_dominates_the_two_low_rows :
    ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      letI := G.ambientT2
      letI := G.ambientCharts
      letI := G.ambientManifold
      let P := ASDGeometry.Complement G
      letI := S.adjoint.fiberBundle
      letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      let g := S.metricData.metric
      let ad := ASDAdjoint.AdjointModel
      S.GeometryConditions →
      ∀ T : ASDAdjoint.CovariantTensor S.bundle 1,
        CovariantSobolev.SmoothTensor ad T →
        ∀ (j : ASDAdjoint.CovariantTensor S.bundle 0)
          (γ : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
          (∀ q : P,
            let J := CovariantSobolev.jetAt ad g S.nativeAdjoint.val T 1 q;
            -(∑ i : Fin 4, J ![CovariantSobolev.metricFrame g q i,
              CovariantSobolev.metricFrame g q i]) = 0) →
          (∀ q : P,
            let J := CovariantSobolev.jetAt ad g S.nativeAdjoint.val T 1 q
            ∃ a : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
              a + ASDGeometry.hodgeAt G g q a = 0 ∧
              ∀ u v, J ![u,v] - J ![v,u] + γ q ![u,v] • j q 0 = a ![u,v] • j q 0) →
          let F : ASDClosedGraph.TwoForm S.bundle := fun q => (γ q).smulRight (j q 0)
          let W : ASDAdjoint.CovariantTensor S.bundle 2 := fun q =>
            -(ASDClosedGraph.selfDualPart S.bundle g F q).toContinuousMultilinearMap
          let val := fun (q : P) (p : ℕ) (X : ASDAdjoint.CovariantTensor S.bundle p) =>
            CFCMetricReadout.originalTensorReadout ad g q ASDDomains.coefficientBasis (X q)
          let target := fun q => (WithLp.toLp 2 (0, val q 2 W) : NativePointRows)
          let φ := S.weight
          let z := fun q => (φ q)⁻¹ • val q 1 T
          let _e := CovariantSobolev.metricFrame g
          letI : MeasurableSpace P := borel P
          let μ := S.measure
          let XT := ASDLinearization.SourceSpace μ 1
          let YT := ASDLinearization.TargetSpace μ 1
          let _d : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
            fun q => (S.weight q)⁻¹ • mfderiv (𝓡 4) 𝓘(ℝ,ℝ) S.weight q
          ∀ (isR : Bool → Prop),
            KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
            ∀ (endRegion : Bool → Set P),
              (∀ e, IsOpen (endRegion e)) →
              (∀ e p, p ∈ endRegion e ↔
                ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
                  (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
                  1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
          ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT)
            (hTY : (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
              S.metricData.metric μ S.reference S.nativeAdjoint 1),
          ∀ (Pref : SX →L[ℝ] TY),
            ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
              μ S.reference S.nativeAdjoint 1 S.weight 0 SX TY Pref →
            let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
            let nativeRead : YT → P → NativePointRows := fun y q =>
              WithLp.toLp 2 ((WithLp.ofLp y).1 0 q, (WithLp.ofLp y).2 0 q)
            ∀ (IY : H ≃L[ℝ] TY)
              (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
              (∀ y : H, nativeRead (IY y) =ᵐ[μ] fun q => targetFrame q (y q)) →
              ∀ f : H, (nativeRead (IY f) =ᵐ[μ] fun q => (φ q)⁻¹ • target q) →
              let κ := fun (n : ℕ) (q : P) =>
                1 - Real.smoothTransition (actualCompletedHeight disk q.val - ((n : ℝ) + 2))
              let b : ℕ → ASDAdjoint.CovariantTensor S.bundle 1 := fun n q =>
                (φ q)⁻¹ • (κ n q • T q)
              let J := fun (n l : ℕ) (q : P) =>
                CovariantSobolev.weightedJet ad g S.nativeAdjoint.val
                  ASDDomains.coefficientBasis (fun _ => 1) (b n) l q
              let P₀ := fun x : SX => IY.symm (Pref x)
              ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
                (∀ q, 0 ≤ κ n q ∧ κ n q ≤ 1) ∧
                (∀ q : P, actualCompletedHeight disk q.val < (n : ℝ) + 2 → κ n q = 1) ∧
                ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (κ n) ∧
                CovariantSobolev.SmoothTensor ad (b n) ∧
                ∀ x : SX, (∀ i : Fin 2, ⇑((x : XT) i) =ᵐ[μ] J n i.val) →
                  ∀ᵐ q ∂μ, (actualCompletedHeight disk q.val < (n : ℝ) + 2 → P₀ x q = f q) ∧
                    ‖P₀ x q - f q‖ ≤ ‖f q‖ + C * ‖z q‖ := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro g ad hG T hT j γ hdiag hcurl F W val target φ z e
  let _ : MeasurableSpace P := borel P
  intro μ XT YT _d isR hReg endRegion hOpen hRegion SX TY hTY Pref hPref
    H nativeRead IY targetFrame hframe f htarget κ b J P₀
  obtain ⟨M, hM, hcut⟩ :=
    the_actual_height_cutoffs_have_their_uniform_physical_first_derivative S hG
  let A := max ‖actualOriginalCutoffRows 1‖ ‖actualOriginalCutoffRows (-1)‖
  have hA : 0 ≤ A := (norm_nonneg (actualOriginalCutoffRows 1)).trans
    (le_max_left ‖actualOriginalCutoffRows 1‖ ‖actualOriginalCutoffRows (-1)‖)
  let R := fun q => actualOriginalCutoffRows (preferredOrientationSign G q)
  have hR (q : P) : ‖R q‖ ≤ A := by
    unfold R preferredOrientationSign A
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  let height := fun q : P => actualCompletedHeight disk q.val
  have hc : Continuous height :=
    (actualCompletedHeight_continuous disk).comp continuous_subtype_val
  refine ⟨A * M, mul_nonneg hA hM.le, ?_⟩
  intro n
  obtain ⟨_, hsmooth, hunit, _, hgrad⟩ := hcut n
  have hone (q : P) (hq : height q < (n : ℝ) + 2) : κ n q = 1 := by
    change 1 - Real.smoothTransition (height q - ((n : ℝ) + 2)) = 1
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hq.le), sub_zero]
  let D : P → Fin 4 → ℝ := fun q i => mfderiv (𝓡 4) 𝓘(ℝ,ℝ) (κ n) q (e q i)
  have hflat (q : P) (hq : height q < (n : ℝ) + 2) : D q = 0 := by
    have he : κ n =ᶠ[𝓝 q] fun _ => (1 : ℝ) := by
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hq)] with p hp
      exact hone p hp
    funext i
    change mfderiv (𝓡 4) 𝓘(ℝ,ℝ) (κ n) q (e q i) = 0
    rw [he.mfderiv_eq, mfderiv_const]
    rfl
  have hD (q : P) : ‖D q‖ ≤ M := by
    apply (pi_norm_le_iff_of_nonneg hM.le).mpr
    intro i
    rw [Real.norm_eq_abs]
    exact hgrad q i
  obtain ⟨hb, herr⟩ :=
    the_actual_low_reference_operator_has_one_error_formula_for_every_cut S hG T hT j γ
      hdiag hcurl isR hReg endRegion hOpen hRegion SX TY hTY Pref hPref IY targetFrame
      hframe f htarget (κ n) hsmooth
  refine ⟨hunit, hone, hsmooth, hb, ?_⟩
  intro x hx
  filter_upwards [herr x hx] with q hq
  change targetFrame q (P₀ x q - f q) =
    (κ n q - 1) • targetFrame q (f q) + R q (D q) (z q) at hq
  constructor
  · intro hlow
    apply sub_eq_zero.mp
    apply (targetFrame q).injective
    rw [map_zero, hq, hone q hlow, hflat q hlow, sub_self, zero_smul, map_zero, zero_add]
    rfl
  have hscalar : ‖κ n q - 1‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    have hq' : 0 ≤ κ n q ∧ κ n q ≤ 1 := hunit q
    constructor <;> linarith [hq'.1, hq'.2]
  have hfirst : ‖(κ n q - 1) • targetFrame q (f q)‖ ≤ ‖f q‖ := by
    rw [norm_smul, (targetFrame q).norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) hscalar
  have hsecond : ‖R q (D q) (z q)‖ ≤ (A * M) * ‖z q‖ :=
    ((R q).le_opNorm₂ _ _).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul (hR q) (hD q) (norm_nonneg _) hA) (norm_nonneg _))
  rw [← (targetFrame q).norm_map (P₀ x q - f q), hq]
  exact (norm_add_le _ _).trans (add_le_add hfirst hsecond)

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      letI := G.ambientT2
      letI := G.ambientCharts
      letI := G.ambientManifold
      let P := ASDGeometry.Complement G
      letI := S.adjoint.fiberBundle
      letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      let g := S.metricData.metric
      let ad := ASDAdjoint.AdjointModel
      S.GeometryConditions →
      ∀ T : ASDAdjoint.CovariantTensor S.bundle 1,
        CovariantSobolev.SmoothTensor ad T →
        ∀ (j : ASDAdjoint.CovariantTensor S.bundle 0)
          (γ : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
          (∀ q : P,
            let J := CovariantSobolev.jetAt ad g S.nativeAdjoint.val T 1 q;
            -(∑ i : Fin 4, J ![CovariantSobolev.metricFrame g q i,
              CovariantSobolev.metricFrame g q i]) = 0) →
          (∀ q : P,
            let J := CovariantSobolev.jetAt ad g S.nativeAdjoint.val T 1 q
            ∃ a : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
              a + ASDGeometry.hodgeAt G g q a = 0 ∧
              ∀ u v, J ![u,v] - J ![v,u] + γ q ![u,v] • j q 0 = a ![u,v] • j q 0) →
          let F : ASDClosedGraph.TwoForm S.bundle := fun q => (γ q).smulRight (j q 0)
          let W : ASDAdjoint.CovariantTensor S.bundle 2 := fun q =>
            -(ASDClosedGraph.selfDualPart S.bundle g F q).toContinuousMultilinearMap
          let val := fun (q : P) (p : ℕ) (X : ASDAdjoint.CovariantTensor S.bundle p) =>
            CFCMetricReadout.originalTensorReadout ad g q ASDDomains.coefficientBasis (X q)
          let target := fun q => (WithLp.toLp 2 (0, val q 2 W) : NativePointRows)
          let φ := S.weight
          let z := fun q => (φ q)⁻¹ • val q 1 T
          let _e := CovariantSobolev.metricFrame g
          letI : MeasurableSpace P := borel P
          let μ := S.measure
          let XT := ASDLinearization.SourceSpace μ 1
          let YT := ASDLinearization.TargetSpace μ 1
          let _d : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
            fun q => (S.weight q)⁻¹ • mfderiv (𝓡 4) 𝓘(ℝ,ℝ) S.weight q
          ∀ (isR : Bool → Prop),
            KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
            ∀ (endRegion : Bool → Set P),
              (∀ e, IsOpen (endRegion e)) →
              (∀ e p, p ∈ endRegion e ↔
                ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
                  (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
                  1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
          ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT)
            (hTY : (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
              S.metricData.metric μ S.reference S.nativeAdjoint 1),
          ∀ (Pref : SX →L[ℝ] TY),
            ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
              μ S.reference S.nativeAdjoint 1 S.weight 0 SX TY Pref →
            let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
            let nativeRead : YT → P → NativePointRows := fun y q =>
              WithLp.toLp 2 ((WithLp.ofLp y).1 0 q, (WithLp.ofLp y).2 0 q)
            ∀ (IY : H ≃L[ℝ] TY)
              (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
              (∀ y : H, nativeRead (IY y) =ᵐ[μ] fun q => targetFrame q (y q)) →
              ∀ f : H, (nativeRead (IY f) =ᵐ[μ] fun q => (φ q)⁻¹ • target q) →
              let κ := fun (n : ℕ) (q : P) =>
                1 - Real.smoothTransition (actualCompletedHeight disk q.val - ((n : ℝ) + 2))
              let b : ℕ → ASDAdjoint.CovariantTensor S.bundle 1 := fun n q =>
                (φ q)⁻¹ • (κ n q • T q)
              let J := fun (n l : ℕ) (q : P) =>
                CovariantSobolev.weightedJet ad g S.nativeAdjoint.val
                  ASDDomains.coefficientBasis (fun _ => 1) (b n) l q
              let P₀ := fun x : SX => IY.symm (Pref x)
              ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
                (∀ q, 0 ≤ κ n q ∧ κ n q ≤ 1) ∧
                (∀ q : P, actualCompletedHeight disk q.val < (n : ℝ) + 2 → κ n q = 1) ∧
                ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (κ n) ∧
                CovariantSobolev.SmoothTensor ad (b n) ∧
                ∀ x : SX, (∀ i : Fin 2, ⇑((x : XT) i) =ᵐ[μ] J n i.val) →
                  ∀ᵐ q ∂μ, (actualCompletedHeight disk q.val < (n : ℝ) + 2 → P₀ x q = f q) ∧
                    ‖P₀ x q - f q‖ ≤ ‖f q‖ + C * ‖z q‖ := one_uniform_physical_cutoff_estimate_dominates_the_two_low_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneUniformPhysicalCutoffEstimateDominatesTheTwoLowRows
