import KnotHolonomy.ProofExecution20261113.OriginalTheActualBackgroundQuotientKillsEveryCommutingCartanLoad
import KnotHolonomy.ProofExecution20261113.OriginalFourNativeContractionsLeaveOnlyTheActualScalarHodgeLoad
import KnotHolonomy.ProofExecution20261113.OriginalTheFourPhysicalHodgeRowsEnterTheSameContinuousLowQuotient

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

open OriginalASDDataToCoulombQuotient
open KnotHolonomy.Dots.Development.GaugeGeometry
open Pro002V004.OriginalActualCutoffLocalSlot
open OriginalFourNativeContractionsLeaveOnlyTheActualScalarHodgeLoad
open OriginalTheActualBackgroundQuotientKillsEveryCommutingCartanLoad
open scoped Matrix Matrix.Norms.Elementwise
open private pass_to_native_rows from KnotHolonomy.ProofExecution20261113.OriginalTheFourPhysicalHodgeRowsEnterTheSameContinuousLowQuotient

namespace KnotHolonomy.ProofExecution20261113.OriginalTheFourNativeContractionsLandInTheSelectedBackgroundRange

universe u v w

theorem the_four_native_contractions_land_in_the_selected_background_range :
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
      0 < ν → S.GeometryConditions →
      let F := ASDAdjoint.AdjointModel
      let W := ASDAdjoint.Fiber S.bundle
      let Ztan := Model 4
      let Tan := TangentSpace (𝓡 4) (M := P)
      let FiberMap := F →L[ℝ] F
      let TangentMap := Ztan →L[ℝ] Ztan
      (∀ a : P,
        @Measurable P FiberMap (borel P) (borel FiberMap)
          (fun q => ((trivializationAt F W q).continuousLinearMapAt ℝ q).comp
            ((trivializationAt F W a).symmL ℝ q)) ∧
        @Measurable P FiberMap (borel P) (borel FiberMap)
          (fun q => ((trivializationAt F W a).continuousLinearMapAt ℝ q).comp
            ((trivializationAt F W q).symmL ℝ q)) ∧
        @Measurable P TangentMap (borel P) (borel TangentMap)
          (fun q => ((trivializationAt Ztan Tan q).continuousLinearMapAt ℝ q).comp
            ((trivializationAt Ztan Tan a).symmL ℝ q)) ∧
        @Measurable P TangentMap (borel P) (borel TangentMap)
          (fun q => ((trivializationAt Ztan Tan a).continuousLinearMapAt ℝ q).comp
            ((trivializationAt Ztan Tan q).symmL ℝ q))) →
      ∀ T : ASDAdjoint.CovariantTensor S.bundle 1,
        CovariantSobolev.SmoothTensor ad T →
        ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 T →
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
          letI : MeasurableSpace P := borel P
          let μ := S.measure
          let XT := ASDLinearization.SourceSpace μ 1
          let YT := ASDLinearization.TargetSpace μ 1
          MemLp z 2 μ →
          ∀ (isR : Bool → Prop),
            KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
            ∀ (endRegion : Bool → Set P),
              (∀ e, IsOpen (endRegion e)) →
              (∀ e p, p ∈ endRegion e ↔
                ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
                  (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
                  1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
          ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT),
             (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
              S.metricData.metric μ S.reference S.nativeAdjoint 1 →
          (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas g μ
            S.reference S.nativeAdjoint 1 →
          ∀ (Pref : SX →L[ℝ] TY),
            ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
              μ S.reference S.nativeAdjoint 1 S.weight 0 SX TY Pref →
            let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
            let nativeRead : YT → P → NativePointRows := fun y q =>
              WithLp.toLp 2 ((WithLp.ofLp y).1 0 q, (WithLp.ofLp y).2 0 q)
            ∀ (IY : H ≃L[ℝ] TY)
              (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
              (∀ y : H, nativeRead (IY y) =ᵐ[μ] fun q => targetFrame q (y q)) →
              ∀ sourceIndex : CovariantSobolev.JetIndex
                  (n := 4) (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12,
              let re := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ sourceIndex
              ∀ value : SX →L[ℝ] H,
                (∀ x : SX, ⇑(value x) =ᵐ[μ] fun q => re (x.val 0 q)) →
      ∀ (β : ASDAdjoint.CovariantTensor S.bundle 1) (Pa : SX →L[ℝ] TY),
        ASDLinearization.Realizes S.bundle S.adjoint S.atlas g μ
          S.reference S.nativeAdjoint 1 S.weight β SX TY Pa →
      (∀ᵐ q ∂μ, ∀ v : TangentSpace (𝓡 4) q, ∃ r : ℝ, β q ![v] = r • j q 0) →
      (∀ᵐ q ∂μ, ∀ v : TangentSpace (𝓡 4) q, ∃ r : ℝ, T q ![v] = r • j q 0) →
              ∀ (X : Type v) (Y : Type w) [NormedAddCommGroup X] [NormedSpace ℝ X]
                [NormedAddCommGroup Y] [NormedSpace ℝ Y]
                (P₁ J₁ : X →L[ℝ] X) (A : Y →L[ℝ] H)
                (B : X →L[ℝ] X →L[ℝ] Y) (y : Y) (η ξ : P → ℝ),
                let Good := fun m : P → ℝ =>
                  ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ m ∧ ∀ q, m q ∈ Icc (0 : ℝ) 1
                Good η → Good ξ →
                ∀ p z : Fin 4 → X, (∀ i, P₁ (p i) = 0) →
                let a := fun q => η q ^ 2 * ξ q
                ∀ (F : ASDClosedGraph.TwoForm S.bundle)
                  (R Y₁ : Fin 4 → ASDClosedGraph.TwoForm S.bundle),
                let read := fun (q : P) (U : ASDClosedGraph.TwoForm S.bundle) =>
                  (WithLp.toLp 2 (0, val q 2 (fun r => (U r).toContinuousMultilinearMap)) :
                    NativePointRows)
                (∀ᵐ q ∂μ, targetFrame q ((A y) q) = read q F) →
                (∀ i, ∀ᵐ q ∂μ,
                  targetFrame q ((A (-B (p i) (J₁ (z i)))) q) = read q (Y₁ i)) →
                (∀ᵐ q ∂μ,
                  let V := TangentSpace (𝓡 4) q
                  let Wq := ASDAdjoint.Fiber S.bundle q
                  ∃ (I : Wq ≃ₗ[ℝ] SU2HilbertTrace.HilbertSU2)
                    (E : Module.Basis (Fin 4) ℝ V),
                  let j₀ := I (j q 0)
                  let sd := fun U : V [⋀^Fin 2]→L[ℝ] Wq =>
                    (1 / 2 : ℝ) • (U + ASDGeometry.hodgeAt G g q U)
                  let C := fun (b c : SU2HilbertTrace.HilbertSU2) =>
                    SU2HilbertTrace.adjoint (SU2HilbertTrace.toActual b) c
                  let K := fun b : SU2HilbertTrace.HilbertSU2 => (1 / 2 : ℝ) • C j₀ b
                  let Q := fun b : SU2HilbertTrace.HilbertSU2 => -K (K b)
                  let p₀ := fun (i : Fin 4) (v : V) => (η q * E.repr v i) • j₀
                  let z₀ := fun (i : Fin 4) (v : V) =>
                    (η q * ξ q / (4 * φ q)) • I (F q ![E i,v])
                  SU2HilbertTrace.toMatrix j₀ * SU2HilbertTrace.toMatrix j₀ = -1 ∧
                  φ q ≠ 0 ∧ sd (F q) = F q ∧
                  (∀ i x w, I (R i q ![x,w]) =
                    φ q • (C (p₀ i x) (z₀ i w) - C (p₀ i w) (z₀ i x))) ∧
                  (∀ i x w, I (Y₁ i q ![x,w]) = -K (I (sd (R i q) ![x,w]))) ∧
                  (∀ x w, γ q ![x,w] • j₀ =
                    -(φ q * a q) • (I (F q ![x,w]) - Q (I (F q ![x,w]))))) →
                ∃ f : H, (∀ᵐ q ∂μ, f q = a q • ((A y) q)) ∧
                  (∀ i, P₁ (p i) = 0) ∧
                  ∀ (W₀ : Type) [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
                    (π₀ : H →L[ℝ] W₀), (∀ x, π₀ (IY.symm (Pa x)) = 0) →
                    π₀ (f - A (∑ i, -B (p i) (J₁ (z i)))) = 0 := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro g ad hν hG _F _W _Ztan _Tan _FiberMap _TangentMap hBorel T hT hOrbT
    j γ hdiag hcurl F₀ W val target φ z
  let _ : MeasurableSpace P := borel P
  intro μ XT YT hz isR hReg endRegion hOpen hRegion SX TY hTY hSX Pref hPref
    H nativeRead IY targetFrame hframe sourceIndex re value hvalue
    β Pa hPa hβ hTline X Y _ _ _ _ P₁ J₁ A B y η ξ Good hη hξ p v hp a F R Y₁ read hF hY hphys
  have hload : ∀ᵐ q ∂μ, a q • targetFrame q ((A y) q) -
      (∑ i, targetFrame q ((A (-B (p i) (J₁ (v i)))) q)) = (φ q)⁻¹ • target q := by
    filter_upwards [hF, ae_all_iff.mpr hY, hphys] with q hq hy h
    obtain ⟨I, E, hj, hφ, hsd, hR, hrot, hγ⟩ := h
    have hm := four_native_contractions_leave_only_the_actual_scalar_hodge_load
      S q I E (j q 0) hj (η q) (ξ q) (φ q) hφ (F q) (γ q)
      (fun i => R i q) (fun i => Y₁ i q) hsd hR hrot hγ
    change targetFrame q ((A y) q) = read q F at hq
    change ∀ i, targetFrame q ((A (-B (p i) (J₁ (v i)))) q) = read q (Y₁ i) at hy
    rw [hq]
    simp only [hy]
    exact pass_to_native_rows
      (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
        (p := 2) ad g q ASDDomains.coefficientBasis)
      (a q) (φ q)⁻¹ (F q) (-(ASDClosedGraph.selfDualPart S.bundle g F₀ q))
      (fun i => Y₁ i q) hm
  let _ : BorelSpace P := ⟨rfl⟩
  have ha : Measurable a :=
    (hη.1.continuous.measurable.pow_const (2 : ℕ)).mul hξ.1.continuous.measurable
  have ha01 : ∀ q, a q ∈ Icc (0 : ℝ) 1 := by
    intro q
    obtain ⟨hη₀, hη₁⟩ := hη.2 q
    obtain ⟨hξ₀, hξ₁⟩ := hξ.2 q
    exact ⟨mul_nonneg (sq_nonneg _) hξ₀,
      (mul_le_of_le_one_right (sq_nonneg (η q)) hξ₁).trans
        (by rw [pow_two]; exact (mul_le_of_le_one_right hη₀ hη₁).trans hη₁)⟩
  let c : Fin 4 → Y := fun i => -B (p i) (J₁ (v i))
  have hsum : ∀ᵐ q ∂μ, (A (∑ i, c i)) q = ∑ i, (A (c i)) q := by
    rw [map_sum]
    exact Lp.coeFn_fun_finsetSum Finset.univ (fun i => A (c i))
  have hrow : ∀ᵐ q ∂μ, a q • targetFrame q ((A y) q) -
      targetFrame q ((A (∑ i, c i)) q) = (φ q)⁻¹ • target q := by
    filter_upwards [hsum, hload] with q hs he
    change (A (∑ i, c i)) q = ∑ i, (A (c i)) q at hs
    rw [hs, map_sum]
    exact he
  let h := A y
  let b₀ := A (∑ i, c i)
  have hm : MemLp (fun q => a q • h q) 2 μ := by
    apply (Lp.memLp h).norm.mono'
      (ha.aestronglyMeasurable.smul (Lp.memLp h).aestronglyMeasurable)
    apply Eventually.of_forall
    intro q
    change ‖a q • h q‖ ≤ ‖h q‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha01 q).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (ha01 q).2
  let f : H := hm.toLp _
  have hf : ∀ᵐ q ∂μ, f q = a q • h q := hm.coeFn_toLp
  have htarget : nativeRead (IY (f - b₀)) =ᵐ[μ] fun q => (φ q)⁻¹ • target q := by
    refine (hframe (f - b₀)).trans ?_
    filter_upwards [Lp.coeFn_sub f b₀, hf, hrow] with q hs hq he
    change f q = a q • h q at hq
    change (f - b₀) q = f q - b₀ q at hs
    rw [hs, hq, map_sub, map_smul]
    exact he
  obtain ⟨_, _, _, htest⟩ :=
    the_actual_background_quotient_kills_every_commuting_cartan_load
      S hν hG hBorel T hT hOrbT j γ hdiag hcurl hz isR hReg endRegion hOpen hRegion
      SX TY hTY hSX Pref hPref IY targetFrame hframe sourceIndex value hvalue
      β Pa hPa hβ hTline (f - b₀) htarget
  exact ⟨f, hf, hp, htest⟩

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
      0 < ν → S.GeometryConditions →
      let F := ASDAdjoint.AdjointModel
      let W := ASDAdjoint.Fiber S.bundle
      let Ztan := Model 4
      let Tan := TangentSpace (𝓡 4) (M := P)
      let FiberMap := F →L[ℝ] F
      let TangentMap := Ztan →L[ℝ] Ztan
      (∀ a : P,
        @Measurable P FiberMap (borel P) (borel FiberMap)
          (fun q => ((trivializationAt F W q).continuousLinearMapAt ℝ q).comp
            ((trivializationAt F W a).symmL ℝ q)) ∧
        @Measurable P FiberMap (borel P) (borel FiberMap)
          (fun q => ((trivializationAt F W a).continuousLinearMapAt ℝ q).comp
            ((trivializationAt F W q).symmL ℝ q)) ∧
        @Measurable P TangentMap (borel P) (borel TangentMap)
          (fun q => ((trivializationAt Ztan Tan q).continuousLinearMapAt ℝ q).comp
            ((trivializationAt Ztan Tan a).symmL ℝ q)) ∧
        @Measurable P TangentMap (borel P) (borel TangentMap)
          (fun q => ((trivializationAt Ztan Tan a).continuousLinearMapAt ℝ q).comp
            ((trivializationAt Ztan Tan q).symmL ℝ q))) →
      ∀ T : ASDAdjoint.CovariantTensor S.bundle 1,
        CovariantSobolev.SmoothTensor ad T →
        ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 T →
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
          letI : MeasurableSpace P := borel P
          let μ := S.measure
          let XT := ASDLinearization.SourceSpace μ 1
          let YT := ASDLinearization.TargetSpace μ 1
          MemLp z 2 μ →
          ∀ (isR : Bool → Prop),
            KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
            ∀ (endRegion : Bool → Set P),
              (∀ e, IsOpen (endRegion e)) →
              (∀ e p, p ∈ endRegion e ↔
                ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
                  (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
                  1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
          ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT),
             (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
              S.metricData.metric μ S.reference S.nativeAdjoint 1 →
          (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas g μ
            S.reference S.nativeAdjoint 1 →
          ∀ (Pref : SX →L[ℝ] TY),
            ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
              μ S.reference S.nativeAdjoint 1 S.weight 0 SX TY Pref →
            let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
            let nativeRead : YT → P → NativePointRows := fun y q =>
              WithLp.toLp 2 ((WithLp.ofLp y).1 0 q, (WithLp.ofLp y).2 0 q)
            ∀ (IY : H ≃L[ℝ] TY)
              (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
              (∀ y : H, nativeRead (IY y) =ᵐ[μ] fun q => targetFrame q (y q)) →
              ∀ sourceIndex : CovariantSobolev.JetIndex
                  (n := 4) (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12,
              let re := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ sourceIndex
              ∀ value : SX →L[ℝ] H,
                (∀ x : SX, ⇑(value x) =ᵐ[μ] fun q => re (x.val 0 q)) →
      ∀ (β : ASDAdjoint.CovariantTensor S.bundle 1) (Pa : SX →L[ℝ] TY),
        ASDLinearization.Realizes S.bundle S.adjoint S.atlas g μ
          S.reference S.nativeAdjoint 1 S.weight β SX TY Pa →
      (∀ᵐ q ∂μ, ∀ v : TangentSpace (𝓡 4) q, ∃ r : ℝ, β q ![v] = r • j q 0) →
      (∀ᵐ q ∂μ, ∀ v : TangentSpace (𝓡 4) q, ∃ r : ℝ, T q ![v] = r • j q 0) →
              ∀ (X : Type v) (Y : Type w) [NormedAddCommGroup X] [NormedSpace ℝ X]
                [NormedAddCommGroup Y] [NormedSpace ℝ Y]
                (P₁ J₁ : X →L[ℝ] X) (A : Y →L[ℝ] H)
                (B : X →L[ℝ] X →L[ℝ] Y) (y : Y) (η ξ : P → ℝ),
                let Good := fun m : P → ℝ =>
                  ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ m ∧ ∀ q, m q ∈ Icc (0 : ℝ) 1
                Good η → Good ξ →
                ∀ p z : Fin 4 → X, (∀ i, P₁ (p i) = 0) →
                let a := fun q => η q ^ 2 * ξ q
                ∀ (F : ASDClosedGraph.TwoForm S.bundle)
                  (R Y₁ : Fin 4 → ASDClosedGraph.TwoForm S.bundle),
                let read := fun (q : P) (U : ASDClosedGraph.TwoForm S.bundle) =>
                  (WithLp.toLp 2 (0, val q 2 (fun r => (U r).toContinuousMultilinearMap)) :
                    NativePointRows)
                (∀ᵐ q ∂μ, targetFrame q ((A y) q) = read q F) →
                (∀ i, ∀ᵐ q ∂μ,
                  targetFrame q ((A (-B (p i) (J₁ (z i)))) q) = read q (Y₁ i)) →
                (∀ᵐ q ∂μ,
                  let V := TangentSpace (𝓡 4) q
                  let Wq := ASDAdjoint.Fiber S.bundle q
                  ∃ (I : Wq ≃ₗ[ℝ] SU2HilbertTrace.HilbertSU2)
                    (E : Module.Basis (Fin 4) ℝ V),
                  let j₀ := I (j q 0)
                  let sd := fun U : V [⋀^Fin 2]→L[ℝ] Wq =>
                    (1 / 2 : ℝ) • (U + ASDGeometry.hodgeAt G g q U)
                  let C := fun (b c : SU2HilbertTrace.HilbertSU2) =>
                    SU2HilbertTrace.adjoint (SU2HilbertTrace.toActual b) c
                  let K := fun b : SU2HilbertTrace.HilbertSU2 => (1 / 2 : ℝ) • C j₀ b
                  let Q := fun b : SU2HilbertTrace.HilbertSU2 => -K (K b)
                  let p₀ := fun (i : Fin 4) (v : V) => (η q * E.repr v i) • j₀
                  let z₀ := fun (i : Fin 4) (v : V) =>
                    (η q * ξ q / (4 * φ q)) • I (F q ![E i,v])
                  SU2HilbertTrace.toMatrix j₀ * SU2HilbertTrace.toMatrix j₀ = -1 ∧
                  φ q ≠ 0 ∧ sd (F q) = F q ∧
                  (∀ i x w, I (R i q ![x,w]) =
                    φ q • (C (p₀ i x) (z₀ i w) - C (p₀ i w) (z₀ i x))) ∧
                  (∀ i x w, I (Y₁ i q ![x,w]) = -K (I (sd (R i q) ![x,w]))) ∧
                  (∀ x w, γ q ![x,w] • j₀ =
                    -(φ q * a q) • (I (F q ![x,w]) - Q (I (F q ![x,w]))))) →
                ∃ f : H, (∀ᵐ q ∂μ, f q = a q • ((A y) q)) ∧
                  (∀ i, P₁ (p i) = 0) ∧
                  ∀ (W₀ : Type) [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
                    (π₀ : H →L[ℝ] W₀), (∀ x, π₀ (IY.symm (Pa x)) = 0) →
                    π₀ (f - A (∑ i, -B (p i) (J₁ (z i)))) = 0 := the_four_native_contractions_land_in_the_selected_background_range.{u,v,w}

end KnotHolonomy.ProofExecution20261113.OriginalTheFourNativeContractionsLandInTheSelectedBackgroundRange
