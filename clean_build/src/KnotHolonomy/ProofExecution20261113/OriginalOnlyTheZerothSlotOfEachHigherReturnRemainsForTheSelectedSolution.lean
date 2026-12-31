import KnotHolonomy.ProofExecution20261113.OriginalEveryReciprocalCoreGivesBothInputsOfTheVerySameSelectedSolution
import KnotHolonomy.ProofExecution20261113.OriginalTheSignedEquationAndEveryHigherReturnAreInTheirVerySameCores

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
open OriginalEveryReciprocalCoreGivesBothInputsOfTheVerySameSelectedSolution
open OriginalTheSignedEquationAndEveryHigherReturnAreInTheirVerySameCores

namespace KnotHolonomy.ProofExecution20261113.OriginalOnlyTheZerothSlotOfEachHigherReturnRemainsForTheSelectedSolution

universe u

theorem only_the_zeroth_slot_of_each_higher_return_remains_for_the_selected_solution :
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
          ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val
            (fun q => (γ q).smulRight (j q 0)) →
          ∀ α : ∀ q : P, Tan q →L[ℝ] ℝ,
          (∀ q : P, ∀ v : Fin 1 → Tan q, T q v = α q (v 0) • j q 0) →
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
          let SD : ASDAdjoint.CovariantTensor S.bundle 2 := fun q =>
            (ASDClosedGraph.selfDualPart S.bundle g F q).toContinuousMultilinearMap
          CovariantSobolev.SmoothTensor ad SD →
          ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2 SD →
          (∃ K₀ : Set (Completion.Ambient disk), IsCompact K₀ ∧
            ∀ q : P, q.val ∉ K₀ → SD q = 0) →
          let W : ASDAdjoint.CovariantTensor S.bundle 2 := fun q => -(SD q)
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
              let κ := fun (n : ℕ) (q : P) =>
                1 - Real.smoothTransition (actualCompletedHeight disk q.val - ((n : ℝ) + 2))
              let b : ℕ → ASDAdjoint.CovariantTensor S.bundle 1 := fun n q =>
                (φ q)⁻¹ • (κ n q • T q)
              let _J := fun (n l : ℕ) (q : P) =>
                CovariantSobolev.weightedJet ad g S.nativeAdjoint.val
                  ASDDomains.coefficientBasis (fun _ => 1) (b n) l q
              let P₀ := IY.symm.toContinuousLinearMap.comp Pref
              ∀ sourceIndex : CovariantSobolev.JetIndex
                  (n := 4) (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12,
              let re := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ sourceIndex
              ∀ value : SX →L[ℝ] H,
                (∀ x : SX, ⇑(value x) =ᵐ[μ] fun q => re (x.val 0 q)) →
                Injective value →
              let h := fun q : P => actualCompletedHeight disk q.val
              let Z : ASDAdjoint.CovariantTensor S.bundle 1 := fun q => (φ q)⁻¹ • T q
              let row := fun (l : ℕ) (q : P) =>
                CovariantSobolev.weightedJet ad g S.nativeAdjoint.val
                  ASDDomains.coefficientBasis (fun _ => 1) Z l q
              ∀ (B : Set P), (∃ b : ℝ, ∀ p ∈ B, h p ≤ b) →
              ∀ (χ : Bool → P → ℝ), (∀ p, 3 ≤ h p → ∃ e, χ e p = 1 ∧ χ (!e) p = 0) →
              ∀ (XL YL : Bool → Type)
                [∀ e, NormedAddCommGroup (XL e)] [∀ e, NormedSpace ℝ (XL e)]
                [∀ e, NormedAddCommGroup (YL e)] [∀ e, NormedSpace ℝ (YL e)]
                (Pi : ∀ e, XL e →L[ℝ] YL e) (Ai : ∀ e, YL e →L[ℝ] XL e)
                (sIn : ∀ e, SX →L[ℝ] XL e) (sOut : ∀ e, XL e →L[ℝ] SX)
                (tIn : ∀ e, H →L[ℝ] YL e) (tOut : ∀ e, YL e →L[ℝ] H)
                (readL : ∀ e, XL e →L[ℝ] H) (readN : ∀ e, YL e →L[ℝ] H)
                (Jg : Bool → SX →L[ℝ] H) (Jh : ∀ e, XL e →L[ℝ] H)
                (Dg : ∀ e, H →L[ℝ] YL e) (Dh : Bool → H →L[ℝ] H),
                (∀ e, LocalRows μ value P₀ (χ e) B (Pi e) (sIn e) (sOut e) (tIn e)
                  (tOut e) (readL e) (readN e) (Jg e) (Jh e) (Dg e) (Dh e)) →
                (∀ e, (Ai e).comp (Pi e) = ContinuousLinearMap.id ℝ (XL e)) →
                ∃ w : SX,
                  (nativeRead (Pref w) =ᵐ[μ] fun q => (φ q)⁻¹ • target q) ∧
                  (⇑(w.val 0) =ᵐ[μ] z) ∧
                  (∀ i : Fin 2, ⇑(w.val i) =ᵐ[μ] row i.val) ∧
                  (∀ (l : ℕ) (SX' : Submodule ℝ (ASDLinearization.SourceSpace μ l)),
                    (SX' : Set _) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas g μ
                      S.reference S.nativeAdjoint l →
                    ∀ x : SX', (⇑(x.val 0) =ᵐ[μ] z) →
                      (∀ i : Fin (l + 1), (⇑(x.val i) =ᵐ[μ] row i.val) ∧
                        MemLp (row i.val) 2 μ) ∧
                      ∀ z₁ : ASDDomains.Sobolev S.bundle S.adjoint S.atlas g μ
                          S.reference.val.val S.nativeAdjoint 1 l,
                        z₁.val = x.val →
                        (∀ i : Fin (l + 1), MemLp (fun q => (S.weight q)⁻¹ •
                          CovariantSobolev.weightedJet ad g S.nativeAdjoint.val
                            ASDDomains.coefficientBasis (fun _ => 1) T i.val q) 2 μ) ∧
                        ∃ X : ASDClosedGraph.OriginalSolution S.bundle S.adjoint S.atlas g μ
                            S.reference S.nativeAdjoint l,
                          ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas g μ
                            S.reference.val.val S.nativeAdjoint 1 (l - 1) (fun _ => 1) X.val T ∧
                          ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas g μ
                            S.reference.val.val S.nativeAdjoint 1 l S.weight z₁ T ∧
                          ∃ a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas g μ
                              S.reference.val.val S.nativeAdjoint 1 (l - 1),
                            a.val.val = T ∧
                            X.val = ASDDomains.ofCore S.bundle S.adjoint S.atlas g μ
                              S.reference.val.val S.nativeAdjoint 1 (l - 1) a) ∧
                  ∀ m : ℕ, ∃ y : ASDLinearization.TargetSpace μ m,
                    y ∈ ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas g μ
                      S.reference S.nativeAdjoint m ∧
                    (⇑((WithLp.ofLp y).1 0) =ᵐ[μ] fun _ => 0) ∧
                    ∀ i : Fin (m - 1 + 1), ⇑((WithLp.ofLp y).2 i) =ᵐ[μ]
                      CovariantSobolev.weightedJet ad g S.nativeAdjoint.val
                        ASDDomains.coefficientBasis (fun _ => 1)
                        (fun q => (φ q)⁻¹ • W q) i.val := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro g ad hν hG _F _W _Ztan _Tan _FiberMap _TangentMap hBorel T hT hOrbT
    j γ hF α haxis hdiag hcurl _F₂ _SD hSD hOrbSD hSupp _W₂ _val _target _φ _z _e
  let _ : MeasurableSpace P := borel P
  intro μ _XT _YT _d hz isR hReg endRegion hOpen hRegion SX TY hTY hSX Pref hPref
    _H _nativeRead IY targetFrame hframe _κ _b _J _P₀ sourceIndex _re value hvalue
    hInject _h _Z _row B hB χ hχ XL YL _ _ _ _ Pi Ai sIn sOut tIn tOut readL readN
    Jg Jh Dg Dh hLocal hInv
  obtain ⟨w, hw, hw₀, hwRows, _, hReturn, hTarget⟩ :=
    the_signed_equation_and_every_higher_return_are_in_their_very_same_cores
      S hν hG hBorel T hT hOrbT j γ hdiag hcurl hSD hOrbSD hSupp
      hz isR hReg endRegion hOpen hRegion SX TY hTY hSX Pref hPref
      IY targetFrame hframe sourceIndex value hvalue hInject B hB χ hχ XL YL
      Pi Ai sIn sOut tIn tOut readL readN Jg Jh Dg Dh hLocal hInv
  refine ⟨w, hw, hw₀, hwRows, ?_, hTarget⟩
  intro l SX' hSX' x hx
  obtain ⟨hRows, b', hb', hJet⟩ := hReturn l SX' hSX' x hx
  refine ⟨hRows, ?_⟩
  intro z₁ hz₁
  exact every_reciprocal_core_gives_both_inputs_of_the_very_same_selected_solution
    S j γ hF α T hT haxis hcurl hG isR hReg endRegion hOpen hRegion
    TY hTY IY targetFrame hframe l b' hb' z₁ (hz₁.trans hJet.symm)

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
          ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val
            (fun q => (γ q).smulRight (j q 0)) →
          ∀ α : ∀ q : P, Tan q →L[ℝ] ℝ,
          (∀ q : P, ∀ v : Fin 1 → Tan q, T q v = α q (v 0) • j q 0) →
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
          let SD : ASDAdjoint.CovariantTensor S.bundle 2 := fun q =>
            (ASDClosedGraph.selfDualPart S.bundle g F q).toContinuousMultilinearMap
          CovariantSobolev.SmoothTensor ad SD →
          ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2 SD →
          (∃ K₀ : Set (Completion.Ambient disk), IsCompact K₀ ∧
            ∀ q : P, q.val ∉ K₀ → SD q = 0) →
          let W : ASDAdjoint.CovariantTensor S.bundle 2 := fun q => -(SD q)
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
              let κ := fun (n : ℕ) (q : P) =>
                1 - Real.smoothTransition (actualCompletedHeight disk q.val - ((n : ℝ) + 2))
              let b : ℕ → ASDAdjoint.CovariantTensor S.bundle 1 := fun n q =>
                (φ q)⁻¹ • (κ n q • T q)
              let _J := fun (n l : ℕ) (q : P) =>
                CovariantSobolev.weightedJet ad g S.nativeAdjoint.val
                  ASDDomains.coefficientBasis (fun _ => 1) (b n) l q
              let P₀ := IY.symm.toContinuousLinearMap.comp Pref
              ∀ sourceIndex : CovariantSobolev.JetIndex
                  (n := 4) (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12,
              let re := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ sourceIndex
              ∀ value : SX →L[ℝ] H,
                (∀ x : SX, ⇑(value x) =ᵐ[μ] fun q => re (x.val 0 q)) →
                Injective value →
              let h := fun q : P => actualCompletedHeight disk q.val
              let Z : ASDAdjoint.CovariantTensor S.bundle 1 := fun q => (φ q)⁻¹ • T q
              let row := fun (l : ℕ) (q : P) =>
                CovariantSobolev.weightedJet ad g S.nativeAdjoint.val
                  ASDDomains.coefficientBasis (fun _ => 1) Z l q
              ∀ (B : Set P), (∃ b : ℝ, ∀ p ∈ B, h p ≤ b) →
              ∀ (χ : Bool → P → ℝ), (∀ p, 3 ≤ h p → ∃ e, χ e p = 1 ∧ χ (!e) p = 0) →
              ∀ (XL YL : Bool → Type)
                [∀ e, NormedAddCommGroup (XL e)] [∀ e, NormedSpace ℝ (XL e)]
                [∀ e, NormedAddCommGroup (YL e)] [∀ e, NormedSpace ℝ (YL e)]
                (Pi : ∀ e, XL e →L[ℝ] YL e) (Ai : ∀ e, YL e →L[ℝ] XL e)
                (sIn : ∀ e, SX →L[ℝ] XL e) (sOut : ∀ e, XL e →L[ℝ] SX)
                (tIn : ∀ e, H →L[ℝ] YL e) (tOut : ∀ e, YL e →L[ℝ] H)
                (readL : ∀ e, XL e →L[ℝ] H) (readN : ∀ e, YL e →L[ℝ] H)
                (Jg : Bool → SX →L[ℝ] H) (Jh : ∀ e, XL e →L[ℝ] H)
                (Dg : ∀ e, H →L[ℝ] YL e) (Dh : Bool → H →L[ℝ] H),
                (∀ e, LocalRows μ value P₀ (χ e) B (Pi e) (sIn e) (sOut e) (tIn e)
                  (tOut e) (readL e) (readN e) (Jg e) (Jh e) (Dg e) (Dh e)) →
                (∀ e, (Ai e).comp (Pi e) = ContinuousLinearMap.id ℝ (XL e)) →
                ∃ w : SX,
                  (nativeRead (Pref w) =ᵐ[μ] fun q => (φ q)⁻¹ • target q) ∧
                  (⇑(w.val 0) =ᵐ[μ] z) ∧
                  (∀ i : Fin 2, ⇑(w.val i) =ᵐ[μ] row i.val) ∧
                  (∀ (l : ℕ) (SX' : Submodule ℝ (ASDLinearization.SourceSpace μ l)),
                    (SX' : Set _) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas g μ
                      S.reference S.nativeAdjoint l →
                    ∀ x : SX', (⇑(x.val 0) =ᵐ[μ] z) →
                      (∀ i : Fin (l + 1), (⇑(x.val i) =ᵐ[μ] row i.val) ∧
                        MemLp (row i.val) 2 μ) ∧
                      ∀ z₁ : ASDDomains.Sobolev S.bundle S.adjoint S.atlas g μ
                          S.reference.val.val S.nativeAdjoint 1 l,
                        z₁.val = x.val →
                        (∀ i : Fin (l + 1), MemLp (fun q => (S.weight q)⁻¹ •
                          CovariantSobolev.weightedJet ad g S.nativeAdjoint.val
                            ASDDomains.coefficientBasis (fun _ => 1) T i.val q) 2 μ) ∧
                        ∃ X : ASDClosedGraph.OriginalSolution S.bundle S.adjoint S.atlas g μ
                            S.reference S.nativeAdjoint l,
                          ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas g μ
                            S.reference.val.val S.nativeAdjoint 1 (l - 1) (fun _ => 1) X.val T ∧
                          ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas g μ
                            S.reference.val.val S.nativeAdjoint 1 l S.weight z₁ T ∧
                          ∃ a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas g μ
                              S.reference.val.val S.nativeAdjoint 1 (l - 1),
                            a.val.val = T ∧
                            X.val = ASDDomains.ofCore S.bundle S.adjoint S.atlas g μ
                              S.reference.val.val S.nativeAdjoint 1 (l - 1) a) ∧
                  ∀ m : ℕ, ∃ y : ASDLinearization.TargetSpace μ m,
                    y ∈ ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas g μ
                      S.reference S.nativeAdjoint m ∧
                    (⇑((WithLp.ofLp y).1 0) =ᵐ[μ] fun _ => 0) ∧
                    ∀ i : Fin (m - 1 + 1), ⇑((WithLp.ofLp y).2 i) =ᵐ[μ]
                      CovariantSobolev.weightedJet ad g S.nativeAdjoint.val
                        ASDDomains.coefficientBasis (fun _ => 1)
                        (fun q => (φ q)⁻¹ • W q) i.val := only_the_zeroth_slot_of_each_higher_return_remains_for_the_selected_solution.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOnlyTheZerothSlotOfEachHigherReturnRemainsForTheSelectedSolution
