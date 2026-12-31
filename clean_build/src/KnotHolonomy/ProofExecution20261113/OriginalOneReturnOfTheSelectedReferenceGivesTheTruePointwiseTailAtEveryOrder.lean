import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalJetNormIsContinuousAndEverySelectedSlotVanishes
import KnotHolonomy.ProofExecution20261113.OriginalTheActualSignedReturnProvidesEverySelectedSolutionWithoutANewRightHandSide
import KnotHolonomy.ProofExecution20261113.OriginalTheReciprocalCoreCutsHaveTheirActualTwelveCoordinatesAtEveryOrder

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
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalTheReciprocalCoreCutsHaveTheirActualTwelveCoordinatesAtEveryOrder
open OriginalTheActualSignedReturnProvidesEverySelectedSolutionWithoutANewRightHandSide
open OriginalThePhysicalJetNormIsContinuousAndEverySelectedSlotVanishes

namespace KnotHolonomy.ProofExecution20261113.OriginalOneReturnOfTheSelectedReferenceGivesTheTruePointwiseTailAtEveryOrder

universe u

theorem one_return_of_the_selected_reference_gives_the_true_pointwise_tail_at_every_order :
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
              ∀ (χ₀ : Bool → P → ℝ), (∀ p, 3 ≤ h p → ∃ e, χ₀ e p = 1 ∧ χ₀ (!e) p = 0) →
              ∀ (XL YL : Bool → Type)
                [∀ e, NormedAddCommGroup (XL e)] [∀ e, NormedSpace ℝ (XL e)]
                [∀ e, NormedAddCommGroup (YL e)] [∀ e, NormedSpace ℝ (YL e)]
                (Pi : ∀ e, XL e →L[ℝ] YL e) (Ai : ∀ e, YL e →L[ℝ] XL e)
                (sIn : ∀ e, SX →L[ℝ] XL e) (sOut : ∀ e, XL e →L[ℝ] SX)
                (tIn : ∀ e, H →L[ℝ] YL e) (tOut : ∀ e, YL e →L[ℝ] H)
                (readL : ∀ e, XL e →L[ℝ] H) (readN : ∀ e, YL e →L[ℝ] H)
                (Jg : Bool → SX →L[ℝ] H) (Jh : ∀ e, XL e →L[ℝ] H)
                (Dg : ∀ e, H →L[ℝ] YL e) (Dh : Bool → H →L[ℝ] H),
                (∀ e, LocalRows μ value P₀ (χ₀ e) B (Pi e) (sIn e) (sOut e) (tIn e)
                  (tOut e) (readL e) (readN e) (Jg e) (Jh e) (Dg e) (Dh e)) →
                (∀ e, (Ai e).comp (Pi e) = ContinuousLinearMap.id ℝ (XL e)) →
                ActualSourceFrameReads S →
                ∀ (n : ℕ) (V : Fin n → Set P) (chi : (Fin n ⊕ Bool) → P → ℝ),
                  (∀ i, IsCompact (closure ((fun p : P => p.val) '' V i))) →
                  (∀ i, tsupport (chi (.inl i)) ⊆ V i) →
                  (∀ p : P, (∑ i : Fin n ⊕ Bool, (chi i p) ^ 2) = 1) →
                  (∀ e : Bool, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (chi (.inr e))) →
                  (∀ e : Bool, ASDDomains.OrbifoldScalar S.bundle S.atlas (chi (.inr e))) →
                ∀ r : Bool → P → ℝ,
                (∀ (e : Bool) (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
                  (hz : ASDGeometry.openEndMap (d := disk) e z ∉
                    Set.range (Completion.surfaceMap disk)),
                  1 < z.2.val → r e (ASDGeometry.endPoint G e z hz) = z.2.val) →
                (∀ e, tsupport (chi (.inr e)) ⊆ endRegion e) →
                (∀ e q, q ∈ endRegion e →
                  chi (.inr e) q = Real.sin ((Real.pi/2)*Real.smoothTransition (r e q-2))) →
                ∀ _q₀ : P,
                ∃ w : SX,
                  (nativeRead (Pref w) =ᵐ[μ] fun q => (φ q)⁻¹ • target q) ∧
                  (⇑(w.val 0) =ᵐ[μ] z) ∧
                  (∀ i : Fin 2, ⇑(w.val i) =ᵐ[μ] row i.val) ∧
                  (∀ (l : ℕ) (hl : 1 ≤ l),
                    ∃ z₁ : ASDDomains.Sobolev S.bundle S.adjoint S.atlas g μ
                        S.reference.val.val S.nativeAdjoint 1 l,
                      (⇑(z₁.val 0) =ᵐ[μ] z) ∧
                      w.val = actualOriginalJetRestriction S 1 1 l hl z₁.val ∧
                      (∀ i : Fin (l + 1), (⇑(z₁.val i) =ᵐ[μ] row i.val) ∧
                        MemLp (row i.val) 2 μ) ∧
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
                  (∀ j : ℕ, Continuous (fun q => ‖row j q‖)) ∧
                  ∀ (n : ℕ) (ε : ℝ), 0 < ε →
                    ∃ H : ℝ, 3 ≤ H ∧
                      ∀ q : P, H < h q → ∀ i : Fin (n + 1), ‖row i.val q‖ < ε := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro _g _ad hν hG _F _W _Ztan _Tan _FiberMap _TangentMap hBorel T hT hOrbT
    j γ hF α haxis hdiag hcurl _F₂ _SD hSD hOrbSD hSupp _Wneg _val _target _φ _z _e
  let _ : MeasurableSpace P := borel P
  intro _μ _XT _YT _d hz isR hReg endRegion hOpen hRegion SX TY hTY hSX Pref hPref
    _H _nativeRead IY targetFrame hframe _κ _b _J _P₀ sourceIndex _re value hvalue
    hInject _h Z _row B hB χ₀ hχ₀ XL YL _ _ _ _ Pi Ai sIn sOut tIn tOut readL readN
    Jg Jh Dg Dh hLocal hInv
    hFrame n V chi hCompact hSuppChi hSum hSmooth hScalar r hr hSupport hProfile q₀
  obtain ⟨w, hw, hw₀, hwRows, hAll⟩ :=
    the_actual_signed_return_provides_every_selected_solution_without_a_new_right_hand_side
      S hν hG hBorel T hT hOrbT j γ hF α haxis hdiag hcurl hSD hOrbSD hSupp
      hz isR hReg endRegion hOpen hRegion SX TY hTY hSX Pref hPref
      IY targetFrame hframe sourceIndex value hvalue hInject B hB χ₀ hχ₀ XL YL
      Pi Ai sIn sOut tIn tOut readL readN Jg Jh Dg Dh hLocal hInv
      hFrame n V chi hCompact hSuppChi hSum hSmooth hScalar r hr hSupport hProfile
  refine ⟨w, hw, hw₀, hwRows, hAll, ?_⟩
  obtain ⟨_, _, _, hφ, _⟩ :=
    OriginalASDRegularSourcePRO002Realizations.regular_source_has_the_actual_all_order_weight_and_reciprocal_bounds
      S hG isR hReg endRegion hOpen hRegion
  obtain ⟨hZ, _, _⟩ :=
    the_reciprocal_core_cuts_have_their_actual_twelve_coordinates_at_every_order
      S hν hG hBorel isR hReg hφ T hT hOrbT hz sourceIndex
  obtain ⟨hc, htail⟩ :=
    the_physical_jet_norm_is_continuous_and_every_selected_slot_vanishes
      S hG (fun a => (hBorel a).1) (fun a => (hBorel a).2.2.2) q₀ Z hZ
  refine ⟨hc, htail ?_⟩
  intro l hl
  obtain ⟨z₁, _, _, hrows, _⟩ := hAll l hl
  exact ⟨z₁, fun i => (hrows i).1⟩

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
              ∀ (χ₀ : Bool → P → ℝ), (∀ p, 3 ≤ h p → ∃ e, χ₀ e p = 1 ∧ χ₀ (!e) p = 0) →
              ∀ (XL YL : Bool → Type)
                [∀ e, NormedAddCommGroup (XL e)] [∀ e, NormedSpace ℝ (XL e)]
                [∀ e, NormedAddCommGroup (YL e)] [∀ e, NormedSpace ℝ (YL e)]
                (Pi : ∀ e, XL e →L[ℝ] YL e) (Ai : ∀ e, YL e →L[ℝ] XL e)
                (sIn : ∀ e, SX →L[ℝ] XL e) (sOut : ∀ e, XL e →L[ℝ] SX)
                (tIn : ∀ e, H →L[ℝ] YL e) (tOut : ∀ e, YL e →L[ℝ] H)
                (readL : ∀ e, XL e →L[ℝ] H) (readN : ∀ e, YL e →L[ℝ] H)
                (Jg : Bool → SX →L[ℝ] H) (Jh : ∀ e, XL e →L[ℝ] H)
                (Dg : ∀ e, H →L[ℝ] YL e) (Dh : Bool → H →L[ℝ] H),
                (∀ e, LocalRows μ value P₀ (χ₀ e) B (Pi e) (sIn e) (sOut e) (tIn e)
                  (tOut e) (readL e) (readN e) (Jg e) (Jh e) (Dg e) (Dh e)) →
                (∀ e, (Ai e).comp (Pi e) = ContinuousLinearMap.id ℝ (XL e)) →
                ActualSourceFrameReads S →
                ∀ (n : ℕ) (V : Fin n → Set P) (chi : (Fin n ⊕ Bool) → P → ℝ),
                  (∀ i, IsCompact (closure ((fun p : P => p.val) '' V i))) →
                  (∀ i, tsupport (chi (.inl i)) ⊆ V i) →
                  (∀ p : P, (∑ i : Fin n ⊕ Bool, (chi i p) ^ 2) = 1) →
                  (∀ e : Bool, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (chi (.inr e))) →
                  (∀ e : Bool, ASDDomains.OrbifoldScalar S.bundle S.atlas (chi (.inr e))) →
                ∀ r : Bool → P → ℝ,
                (∀ (e : Bool) (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
                  (hz : ASDGeometry.openEndMap (d := disk) e z ∉
                    Set.range (Completion.surfaceMap disk)),
                  1 < z.2.val → r e (ASDGeometry.endPoint G e z hz) = z.2.val) →
                (∀ e, tsupport (chi (.inr e)) ⊆ endRegion e) →
                (∀ e q, q ∈ endRegion e →
                  chi (.inr e) q = Real.sin ((Real.pi/2)*Real.smoothTransition (r e q-2))) →
                ∀ _q₀ : P,
                ∃ w : SX,
                  (nativeRead (Pref w) =ᵐ[μ] fun q => (φ q)⁻¹ • target q) ∧
                  (⇑(w.val 0) =ᵐ[μ] z) ∧
                  (∀ i : Fin 2, ⇑(w.val i) =ᵐ[μ] row i.val) ∧
                  (∀ (l : ℕ) (hl : 1 ≤ l),
                    ∃ z₁ : ASDDomains.Sobolev S.bundle S.adjoint S.atlas g μ
                        S.reference.val.val S.nativeAdjoint 1 l,
                      (⇑(z₁.val 0) =ᵐ[μ] z) ∧
                      w.val = actualOriginalJetRestriction S 1 1 l hl z₁.val ∧
                      (∀ i : Fin (l + 1), (⇑(z₁.val i) =ᵐ[μ] row i.val) ∧
                        MemLp (row i.val) 2 μ) ∧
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
                  (∀ j : ℕ, Continuous (fun q => ‖row j q‖)) ∧
                  ∀ (n : ℕ) (ε : ℝ), 0 < ε →
                    ∃ H : ℝ, 3 ≤ H ∧
                      ∀ q : P, H < h q → ∀ i : Fin (n + 1), ‖row i.val q‖ < ε := one_return_of_the_selected_reference_gives_the_true_pointwise_tail_at_every_order.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneReturnOfTheSelectedReferenceGivesTheTruePointwiseTailAtEveryOrder
