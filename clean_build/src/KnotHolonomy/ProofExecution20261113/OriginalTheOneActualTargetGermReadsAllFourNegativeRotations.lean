import KnotHolonomy.ProofExecution20261113.OriginalTheFourNativeContractionsLandInTheSelectedBackgroundRange
import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalTurnOnCoefficientSlotsForcesTheExactNegativeHighRow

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
open OriginalTheFourNativeContractionsLandInTheSelectedBackgroundRange
open OriginalOnePhysicalTurnOnCoefficientSlotsForcesTheExactNegativeHighRow
open scoped Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofExecution20261113.OriginalTheOneActualTargetGermReadsAllFourNegativeRotations

universe u v w

private theorem negative_turn_ae
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (u : Ω → NativePointRows →ₗ[ℝ] NativePointRows)
    (U : Germ (ae μ) NativePointRows →ₗ[ℝ] Germ (ae μ) NativePointRows)
    (hU : ∀ g : Ω → NativePointRows, U (↑g) = ↑(fun q => u q (g q)))
    (r s : Ω → NativePointRows)
    (he : (↑s : Germ (ae μ) NativePointRows) =
      -U ((1 / 2 : ℝ) • ((↑r : Germ (ae μ) NativePointRows) - U (U (↑r))))) :
    ∀ᵐ q ∂μ, s q = -u q ((1 / 2 : ℝ) • (r q - u q (u q (r q)))) := by
  rw [hU r, hU (fun q => u q (r q))] at he
  let b := fun q => (1 / 2 : ℝ) • (r q - u q (u q (r q)))
  change (↑s : Germ (ae μ) NativePointRows) = -U (↑b) at he
  rw [hU b] at he
  change (↑s : Germ (ae μ) NativePointRows) = ↑(fun q => -u q (b q)) at he
  exact Germ.coe_eq.mp he

theorem the_one_actual_target_germ_reads_all_four_negative_rotations :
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
          let val := fun (q : P) (p : ℕ) (X : ASDAdjoint.CovariantTensor S.bundle p) =>
            CFCMetricReadout.originalTensorReadout ad g q ASDDomains.coefficientBasis (X q)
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
                ∀ u : P → NativePointRows →ₗ[ℝ] NativePointRows,
                let readY := fun (b : Y) (q : P) => targetFrame q ((A b) q)
                let Z := Filter.Germ (ae μ) NativePointRows
                ∀ (ι : Y →ₗ[ℝ] Z) (U : Z →ₗ[ℝ] Z),
                let Q₁ : Z →ₗ[ℝ] Z := (1 / 2 : ℝ) • ((LinearMap.id : Z →ₗ[ℝ] Z) - U.comp U)
                let K₁ := U.comp Q₁
                (∀ b, ι b = ↑(readY b)) →
                (∀ g : P → NativePointRows, U (↑g) = ↑(fun q => u q (g q))) →
                (∀ i, ι (B (p i) (J₁ (z i))) = K₁ (ι (B (p i) (z i)))) →
                (∀ i, ∀ᵐ q ∂μ, targetFrame q ((A (B (p i) (z i))) q) =
                  read q (ASDClosedGraph.selfDualPart S.bundle g (R i))) →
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
                  let σ := fun b => b - Q b + K b
                  let L := (CFCMetricReadout.originalFiberIsometry
                    (V := ASDAdjoint.Fiber S.bundle) ad q ASDDomains.coefficientBasis).toLinearMap.comp
                    I.symm.toLinearMap
                  let pack := fun D : (Fin 2 → Fin 4) → SU2HilbertTrace.HilbertSU2 =>
                    (WithLp.toLp 2 (0, WithLp.toLp 2 (fun idx => L (D idx.1) idx.2)) : NativePointRows)
                  let p₀ := fun (i : Fin 4) (v : V) => (η q * E.repr v i) • j₀
                  let z₀ := fun (i : Fin 4) (v : V) =>
                    (η q * ξ q / (4 * φ q)) • I (F q ![E i,v])
                  SU2HilbertTrace.toMatrix j₀ * SU2HilbertTrace.toMatrix j₀ = -1 ∧
                  (∀ D, u q (pack D) = pack (fun s => σ (D s))) ∧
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
    j γ hdiag hcurl val φ z
  let _ : MeasurableSpace P := borel P
  intro μ XT YT hz isR hReg endRegion hOpen hRegion SX TY hTY hSX Pref hPref
    H nativeRead IY targetFrame hframe sourceIndex re value hvalue
    β Pa hPa hβ hTline X Y _ _ _ _ P₁ J₁ A B y η ξ Good hη hξ p v hp a F R Y₁ read hF
    u readY Z ι U Q₁ K₁ hι hU hK hraw hphys
  have hY : ∀ i, ∀ᵐ q ∂μ,
      targetFrame q ((A (-B (p i) (J₁ (v i)))) q) = read q (Y₁ i) := by
    intro i
    let b := B (p i) (v i)
    let d := B (p i) (J₁ (v i))
    have he : (↑(readY (-d)) : Z) = -K₁ (↑(readY b)) := by
      rw [← hι (-d), ← hι b, map_neg]
      exact congrArg Neg.neg (hK i)
    have hneg := negative_turn_ae μ u U hU (readY b) (readY (-d)) he
    filter_upwards [hneg, hraw i, hphys] with q hn hr h
    obtain ⟨I, E, hj, ht, _, _, _, hrot, _⟩ := h
    change readY (-d) q = -u q ((1 / 2 : ℝ) • (readY b q - u q (u q (readY b q)))) at hn
    change readY b q = read q (ASDClosedGraph.selfDualPart S.bundle g (R i)) at hr
    change readY (-d) q = read q (Y₁ i)
    rw [hn, hr]
    exact one_physical_turn_on_coefficient_slots_forces_the_exact_negative_high_row
      S q I (I (j q 0)) hj (u q) ht (ASDClosedGraph.selfDualPart S.bundle g (R i) q)
      (Y₁ i q) (hrot i)
  refine the_four_native_contractions_land_in_the_selected_background_range
    S hν hG hBorel T hT hOrbT j γ hdiag hcurl hz isR hReg endRegion hOpen hRegion
    SX TY hTY hSX Pref hPref IY targetFrame hframe sourceIndex value hvalue
    β Pa hPa hβ hTline X Y P₁ J₁ A B y η ξ hη hξ p v hp F R Y₁ hF hY ?_
  filter_upwards [hphys] with q h
  obtain ⟨I, E, hj, _, hrest⟩ := h
  exact ⟨I, E, hj, hrest⟩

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
          let val := fun (q : P) (p : ℕ) (X : ASDAdjoint.CovariantTensor S.bundle p) =>
            CFCMetricReadout.originalTensorReadout ad g q ASDDomains.coefficientBasis (X q)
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
                ∀ u : P → NativePointRows →ₗ[ℝ] NativePointRows,
                let readY := fun (b : Y) (q : P) => targetFrame q ((A b) q)
                let Z := Filter.Germ (ae μ) NativePointRows
                ∀ (ι : Y →ₗ[ℝ] Z) (U : Z →ₗ[ℝ] Z),
                let Q₁ : Z →ₗ[ℝ] Z := (1 / 2 : ℝ) • ((LinearMap.id : Z →ₗ[ℝ] Z) - U.comp U)
                let K₁ := U.comp Q₁
                (∀ b, ι b = ↑(readY b)) →
                (∀ g : P → NativePointRows, U (↑g) = ↑(fun q => u q (g q))) →
                (∀ i, ι (B (p i) (J₁ (z i))) = K₁ (ι (B (p i) (z i)))) →
                (∀ i, ∀ᵐ q ∂μ, targetFrame q ((A (B (p i) (z i))) q) =
                  read q (ASDClosedGraph.selfDualPart S.bundle g (R i))) →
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
                  let σ := fun b => b - Q b + K b
                  let L := (CFCMetricReadout.originalFiberIsometry
                    (V := ASDAdjoint.Fiber S.bundle) ad q ASDDomains.coefficientBasis).toLinearMap.comp
                    I.symm.toLinearMap
                  let pack := fun D : (Fin 2 → Fin 4) → SU2HilbertTrace.HilbertSU2 =>
                    (WithLp.toLp 2 (0, WithLp.toLp 2 (fun idx => L (D idx.1) idx.2)) : NativePointRows)
                  let p₀ := fun (i : Fin 4) (v : V) => (η q * E.repr v i) • j₀
                  let z₀ := fun (i : Fin 4) (v : V) =>
                    (η q * ξ q / (4 * φ q)) • I (F q ![E i,v])
                  SU2HilbertTrace.toMatrix j₀ * SU2HilbertTrace.toMatrix j₀ = -1 ∧
                  (∀ D, u q (pack D) = pack (fun s => σ (D s))) ∧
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
                    π₀ (f - A (∑ i, -B (p i) (J₁ (z i)))) = 0 := the_one_actual_target_germ_reads_all_four_negative_rotations.{u,v,w}

end KnotHolonomy.ProofExecution20261113.OriginalTheOneActualTargetGermReadsAllFourNegativeRotations
