import KnotHolonomy.ProofExecution20261113.OriginalTheSameFourCompactSmoothPairsAreActualNativeHighArguments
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
set_option maxHeartbeats 120000000
set_option synthInstance.maxHeartbeats 900000

open OriginalASDDataToCoulombQuotient
open KnotHolonomy.Dots.Development.GaugeGeometry
open Pro002V004.OriginalActualCutoffLocalSlot
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalTheSameFourCompactSmoothPairsAreActualNativeHighArguments
open OriginalTheFourPhysicalHodgeRowsEnterTheSameContinuousLowQuotient
open scoped Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofExecution20261113.OriginalFourActualCompactSmoothPairsSufficeForTheLowQuotientCut

universe u

/-- Only the actual physical representatives of the given compact pairs
are tested in the bilinear row. The low quotient sees their original sum. -/
theorem four_actual_compact_smooth_pairs_suffice_for_the_low_quotient_cut :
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
          let low := fun q => (φ q)⁻¹ • val q 1 T
          letI : MeasurableSpace P := borel P
          let μ := S.measure
          let XT := ASDLinearization.SourceSpace μ 1
          let YT := ASDLinearization.TargetSpace μ 1
          MemLp low 2 μ →
          ∀ (isR : Bool → Prop),
            KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
            ∀ (endRegion : Bool → Set P),
              (∀ e, IsOpen (endRegion e)) →
              (∀ e p, p ∈ endRegion e ↔
                ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
                  (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
                  1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
          ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT)
            (_hTY : (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
              S.metricData.metric μ S.reference S.nativeAdjoint 1),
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
              let P₀ := IY.symm.toContinuousLinearMap.comp Pref
              ∀ sourceIndex : CovariantSobolev.JetIndex
                  (n := 4) (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12,
              let re := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ sourceIndex
              ∀ value : SX →L[ℝ] H,
                (∀ x : SX, ⇑(value x) =ᵐ[μ] fun q => re (x.val 0 q)) →
              ∀ (W₀ : Type) [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
                (π₀ : H →L[ℝ] W₀), (∀ x, π₀ (P₀ x) = 0) →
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
              ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
                (P₁ J₁ : X →L[ℝ] X) (A : Y →L[ℝ] H)
                (B : X →L[ℝ] X →L[ℝ] Y) (y : Y) (η ξ : P → ℝ),
                let Good := fun χ : P → ℝ =>
                  ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ ∧ ∀ q, χ q ∈ Icc (0 : ℝ) 1
                Good η → Good ξ →
                ∀ (Pz Zz : Fin 4 → Tensor),
                (∀ i, CovariantSobolev.SmoothTensor ad (Pz i)) →
                (∀ i, CovariantSobolev.SmoothTensor ad (Zz i)) →
                ∀ L : Set P, IsCompact L →
                (∀ i, ∀ q ∉ L, Pz i q = 0 ∧ Zz i q = 0) →
                (∀ (i : Fin 4) (x : X), PhysOne x (Pz i) → P₁ x = 0) →
                let a := fun q => η q ^ 2 * ξ q
                ∀ (F : ASDClosedGraph.TwoForm S.bundle)
                  (R Y₁ : Fin 4 → ASDClosedGraph.TwoForm S.bundle),
                let read := fun (q : P) (U : ASDClosedGraph.TwoForm S.bundle) =>
                  (WithLp.toLp 2 (0, val q 2 (fun r => (U r).toContinuousMultilinearMap)) :
                    NativePointRows)
                (∀ᵐ q ∂μ, targetFrame q ((A y) q) = read q F) →
                (∀ (i : Fin 4) (p' z' : X),
                  PhysOne p' (Pz i) → PhysOne z' (Zz i) →
                  ∀ᵐ q ∂μ, targetFrame q ((A (-B p' (J₁ z'))) q) = read q (Y₁ i)) →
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
                ∃ p z : Fin 4 → X, (∀ i, P₁ (p i) = 0) ∧
                  (∀ i, PhysOne (p i) (Pz i) ∧ PhysOne (z i) (Zz i) ∧
                    ∃ b c : Core, b.val.val = Pz i ∧ c.val.val = Zz i ∧
                      (p i).val = jet b ∧ (z i).val = jet c) ∧
                ∃ f : H, (∀ᵐ q ∂μ, f q = a q • ((A y) q)) ∧
                  (∀ i, P₁ (p i) = 0) ∧ π₀ (f - A (∑ i, -B (p i) (J₁ (z i)))) = 0 := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro g ad hν hG _F _W _Ztan _Tan _FiberMap _TangentMap hBorel T hT hOrbT
    j γ hdiag hcurl F₀ W val target φ low
  let _ : MeasurableSpace P := borel P
  intro μ XT YT hz isR hReg endRegion hOpen hRegion SX TY hTY hSX Pref hPref
    H nativeRead IY targetFrame hframe P₀ sourceIndex re value hvalue
    W₀ _ _ π₀ hπ₀ m X hX Tensor Core jet enc PhysOne Y _ _ P₁ J₁ A B y η ξ Good hη hξ
    Pz Zz hPz hZz L hL hzero hP₁ a F R Y₁ read hF hY hphys
  have hSource : ActualSourceFrameReads S := hBorel
  obtain ⟨p, z, hp, hpairs⟩ :=
    the_same_four_compact_smooth_pairs_are_actual_native_high_arguments
      S hG hSource hν X hX P₁ Pz Zz hPz hZz L hL hzero hP₁
  refine ⟨p, z, hp, hpairs, ?_⟩
  -- The previous quotient theorem places both high spaces in Type u.
  -- Transport the two endomorphisms and precompose both inputs of B.
  let U := ULift.{u} X
  let e : U ≃L[ℝ] X := ContinuousLinearEquiv.ulift
  let up := e.symm.toContinuousLinearMap
  let down := e.toContinuousLinearMap
  let Pu : U →L[ℝ] U := up.comp (P₁.comp down)
  let Ju : U →L[ℝ] U := up.comp (J₁.comp down)
  let Bu : U →L[ℝ] U →L[ℝ] Y := B.bilinearComp down down
  let pu : Fin 4 → U := fun i => up (p i)
  let zu : Fin 4 → U := fun i => up (z i)
  have hpu (i : Fin 4) : Pu (pu i) = 0 := by
    change up (P₁ (p i)) = 0
    rw [hp i, map_zero]
  have hu (i : Fin 4) : ∀ᵐ q ∂μ,
      targetFrame q ((A (-Bu (pu i) (Ju (zu i)))) q) = read q (Y₁ i) :=
    hY i (p i) (z i) (hpairs i).1 (hpairs i).2.1
  obtain ⟨f, hf, _, hcut⟩ :=
    the_four_physical_hodge_rows_enter_the_same_continuous_low_quotient
      S hν hG hBorel T hT hOrbT j γ hdiag hcurl hz isR hReg endRegion hOpen hRegion
      SX TY hTY hSX Pref hPref IY targetFrame hframe sourceIndex value hvalue
      W₀ π₀ hπ₀ U Y Pu Ju A Bu y η ξ hη hξ pu zu hpu F R Y₁ hF hu hphys
  exact ⟨f, hf, hp, hcut⟩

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
          let low := fun q => (φ q)⁻¹ • val q 1 T
          letI : MeasurableSpace P := borel P
          let μ := S.measure
          let XT := ASDLinearization.SourceSpace μ 1
          let YT := ASDLinearization.TargetSpace μ 1
          MemLp low 2 μ →
          ∀ (isR : Bool → Prop),
            KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
            ∀ (endRegion : Bool → Set P),
              (∀ e, IsOpen (endRegion e)) →
              (∀ e p, p ∈ endRegion e ↔
                ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
                  (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
                  1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
          ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT)
            (_hTY : (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
              S.metricData.metric μ S.reference S.nativeAdjoint 1),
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
              let P₀ := IY.symm.toContinuousLinearMap.comp Pref
              ∀ sourceIndex : CovariantSobolev.JetIndex
                  (n := 4) (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12,
              let re := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ sourceIndex
              ∀ value : SX →L[ℝ] H,
                (∀ x : SX, ⇑(value x) =ᵐ[μ] fun q => re (x.val 0 q)) →
              ∀ (W₀ : Type) [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
                (π₀ : H →L[ℝ] W₀), (∀ x, π₀ (P₀ x) = 0) →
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
              ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
                (P₁ J₁ : X →L[ℝ] X) (A : Y →L[ℝ] H)
                (B : X →L[ℝ] X →L[ℝ] Y) (y : Y) (η ξ : P → ℝ),
                let Good := fun χ : P → ℝ =>
                  ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ ∧ ∀ q, χ q ∈ Icc (0 : ℝ) 1
                Good η → Good ξ →
                ∀ (Pz Zz : Fin 4 → Tensor),
                (∀ i, CovariantSobolev.SmoothTensor ad (Pz i)) →
                (∀ i, CovariantSobolev.SmoothTensor ad (Zz i)) →
                ∀ L : Set P, IsCompact L →
                (∀ i, ∀ q ∉ L, Pz i q = 0 ∧ Zz i q = 0) →
                (∀ (i : Fin 4) (x : X), PhysOne x (Pz i) → P₁ x = 0) →
                let a := fun q => η q ^ 2 * ξ q
                ∀ (F : ASDClosedGraph.TwoForm S.bundle)
                  (R Y₁ : Fin 4 → ASDClosedGraph.TwoForm S.bundle),
                let read := fun (q : P) (U : ASDClosedGraph.TwoForm S.bundle) =>
                  (WithLp.toLp 2 (0, val q 2 (fun r => (U r).toContinuousMultilinearMap)) :
                    NativePointRows)
                (∀ᵐ q ∂μ, targetFrame q ((A y) q) = read q F) →
                (∀ (i : Fin 4) (p' z' : X),
                  PhysOne p' (Pz i) → PhysOne z' (Zz i) →
                  ∀ᵐ q ∂μ, targetFrame q ((A (-B p' (J₁ z'))) q) = read q (Y₁ i)) →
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
                ∃ p z : Fin 4 → X, (∀ i, P₁ (p i) = 0) ∧
                  (∀ i, PhysOne (p i) (Pz i) ∧ PhysOne (z i) (Zz i) ∧
                    ∃ b c : Core, b.val.val = Pz i ∧ c.val.val = Zz i ∧
                      (p i).val = jet b ∧ (z i).val = jet c) ∧
                ∃ f : H, (∀ᵐ q ∂μ, f q = a q • ((A y) q)) ∧
                  (∀ i, P₁ (p i) = 0) ∧ π₀ (f - A (∑ i, -B (p i) (J₁ (z i)))) = 0 := four_actual_compact_smooth_pairs_suffice_for_the_low_quotient_cut.{u}

end KnotHolonomy.ProofExecution20261113.OriginalFourActualCompactSmoothPairsSufficeForTheLowQuotientCut
