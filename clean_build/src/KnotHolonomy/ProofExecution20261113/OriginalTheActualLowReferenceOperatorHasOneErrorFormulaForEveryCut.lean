import KnotHolonomy.ProofExecution20261113.OriginalTheInverseWeightReadsExactlyTheSameTwoNativeRows
import Pro002V004.OriginalReferenceRealizedRowsWithoutTargetFrame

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
open OriginalTheInverseWeightReadsExactlyTheSameTwoNativeRows
open Pro002V004.OriginalReferenceRealizedRowsWithoutTargetFrame

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualLowReferenceOperatorHasOneErrorFormulaForEveryCut

universe u

theorem the_actual_low_reference_operator_has_one_error_formula_for_every_cut :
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
          let e := CovariantSobolev.metricFrame g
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
              ∀ κ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ κ →
                let b : ASDAdjoint.CovariantTensor S.bundle 1 := fun q =>
                  (φ q)⁻¹ • (κ q • T q)
                let J := fun (n : ℕ) (q : P) =>
                  CovariantSobolev.weightedJet ad g S.nativeAdjoint.val
                    ASDDomains.coefficientBasis (fun _ => 1) b n q
                let P₀ := fun x : SX => IY.symm (Pref x)
                CovariantSobolev.SmoothTensor ad b ∧
                  ∀ x : SX, (∀ i : Fin 2, ⇑((x : XT) i) =ᵐ[μ] J i.val) →
                    ∀ᵐ q ∂μ, targetFrame q (P₀ x q - f q) =
                      (κ q - 1) • targetFrame q (f q) +
                        actualOriginalCutoffRows (preferredOrientationSign G q)
                          (fun i => mfderiv (𝓡 4) 𝓘(ℝ,ℝ) κ q (e q i)) (z q) := by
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
  intro μ XT YT d isR hReg endRegion hOpen hRegion SX TY hTY Pref hPref
    H nativeRead IY targetFrame hframe f htarget κ hκ b J P₀
  obtain ⟨_, hpos, hφ, _, _⟩ :=
    OriginalASDRegularSourcePRO002Realizations.regular_source_has_the_actual_all_order_weight_and_reciprocal_bounds
      S hG isR hReg endRegion hOpen hRegion
  obtain ⟨hb, hcut⟩ :=
    the_inverse_weight_reads_exactly_the_same_two_native_rows S hG T hT j γ hdiag hcurl
      φ hφ hpos κ hκ
  refine ⟨hb, ?_⟩
  intro x hx
  have href :=
    same_original_reference_realization_has_its_actual_native_two_term_rows
      S hG isR hReg endRegion hOpen hRegion SX TY hTY Pref hPref x
  have hout : nativeRead (Pref x) =ᵐ[μ] fun q => targetFrame q (P₀ x q) := by
    have hr := hframe (P₀ x)
    have he : IY (P₀ x) = Pref x := IY.apply_symm_apply _
    rw [he] at hr
    exact hr
  have hread : (fun q => targetFrame q (f q)) =ᵐ[μ] fun q => (φ q)⁻¹ • target q :=
    (hframe f).symm.trans htarget
  let C := fun q => actualOriginalCutoffRows (preferredOrientationSign G q)
  let D := fun (q : P) (i : Fin 4) => mfderiv (𝓡 4) 𝓘(ℝ,ℝ) κ q (e q i)
  have hidentity (q : P) :
      nativeFirstRows (preferredOrientationSign G q) (J 1 q) +
          C q (fun i => d q (e q i)) (J 0 q) =
        κ q • ((φ q)⁻¹ • target q) + C q (D q) (z q) :=
    hcut q
  filter_upwards [hout.symm.trans href, hread, hx 0, hx 1] with q ho hf h₀ h₁
  change targetFrame q (P₀ x q) =
    nativeFirstRows (preferredOrientationSign G q) ((x : XT) 1 q) +
      C q (fun i => d q (e q i)) ((x : XT) 0 q) at ho
  change (x : XT) 0 q = J 0 q at h₀
  change (x : XT) 1 q = J 1 q at h₁
  change targetFrame q (f q) = (φ q)⁻¹ • target q at hf
  rw [h₀, h₁, hidentity q, ← hf] at ho
  rw [map_sub, ho, sub_smul, one_smul]
  exact add_sub_right_comm _ _ _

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
          let e := CovariantSobolev.metricFrame g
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
              ∀ κ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ κ →
                let b : ASDAdjoint.CovariantTensor S.bundle 1 := fun q =>
                  (φ q)⁻¹ • (κ q • T q)
                let J := fun (n : ℕ) (q : P) =>
                  CovariantSobolev.weightedJet ad g S.nativeAdjoint.val
                    ASDDomains.coefficientBasis (fun _ => 1) b n q
                let P₀ := fun x : SX => IY.symm (Pref x)
                CovariantSobolev.SmoothTensor ad b ∧
                  ∀ x : SX, (∀ i : Fin 2, ⇑((x : XT) i) =ᵐ[μ] J i.val) →
                    ∀ᵐ q ∂μ, targetFrame q (P₀ x q - f q) =
                      (κ q - 1) • targetFrame q (f q) +
                        actualOriginalCutoffRows (preferredOrientationSign G q)
                          (fun i => mfderiv (𝓡 4) 𝓘(ℝ,ℝ) κ q (e q i)) (z q) := the_actual_low_reference_operator_has_one_error_formula_for_every_cut.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualLowReferenceOperatorHasOneErrorFormulaForEveryCut
