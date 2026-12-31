import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalAxisGivesFourLoadsForEveryActualBackgroundQuotient
import KnotHolonomy.ProofExecution20261113.OriginalEveryCompactlySupportedOrdinaryCutHasOneActualSmoothTangentFrame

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
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open scoped Matrix Matrix.Norms.Elementwise
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002HigherOriginalBracketRows
open OriginalThePhysicalAxisGivesFourLoadsForEveryActualBackgroundQuotient
open OriginalEveryCompactlySupportedOrdinaryCutHasOneActualSmoothTangentFrame

namespace KnotHolonomy.ProofExecution20261113.OriginalOneLocalFrameTestsAllFourLoadsAgainstTheEntireLowQuotient

universe u v

theorem one_local_frame_tests_all_four_loads_against_the_entire_low_quotient :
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
      let FiberModel := ASDAdjoint.AdjointModel
      let W := ASDAdjoint.Fiber S.bundle
      let Ztan := Model 4
      let Tan := TangentSpace (𝓡 4) (M := P)
      let FiberMap := FiberModel →L[ℝ] FiberModel
      let TangentMap := Ztan →L[ℝ] Ztan
      (∀ a : P,
        @Measurable P FiberMap (borel P) (borel FiberMap)
          (fun q => ((trivializationAt FiberModel W q).continuousLinearMapAt ℝ q).comp
            ((trivializationAt FiberModel W a).symmL ℝ q)) ∧
        @Measurable P FiberMap (borel P) (borel FiberMap)
          (fun q => ((trivializationAt FiberModel W a).continuousLinearMapAt ℝ q).comp
            ((trivializationAt FiberModel W q).symmL ℝ q)) ∧
        @Measurable P TangentMap (borel P) (borel TangentMap)
          (fun q => ((trivializationAt Ztan Tan q).continuousLinearMapAt ℝ q).comp
            ((trivializationAt Ztan Tan a).symmL ℝ q)) ∧
        @Measurable P TangentMap (borel P) (borel TangentMap)
          (fun q => ((trivializationAt Ztan Tan a).continuousLinearMapAt ℝ q).comp
            ((trivializationAt Ztan Tan q).symmL ℝ q))) →
        ∀ (j : ASDAdjoint.CovariantTensor S.bundle 0),
          let val := fun (q : P) (p : ℕ) (X : ASDAdjoint.CovariantTensor S.bundle p) =>
            CFCMetricReadout.originalTensorReadout ad g q ASDDomains.coefficientBasis (X q)
          let φ := S.weight
          letI : MeasurableSpace P := borel P
          let μ := S.measure
          let XT := ASDLinearization.SourceSpace μ 1
          let YT := ASDLinearization.TargetSpace μ 1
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
      let m := S.order
      let X := originalNativeSobolevSubmodule S 1 m
      let Tensor := ASDAdjoint.CovariantTensor S.bundle 1
      let enc := fun x : X =>
        (⟨x.val, by
          rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 m]
          exact x.property⟩ : ASDDomains.Sobolev S.bundle S.adjoint S.atlas g μ
            S.reference.val.val S.nativeAdjoint 1 m)
      let PhysOne := fun (x : X) (U : Tensor) =>
        ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas g μ
          S.reference.val.val S.nativeAdjoint 1 m (fun _ => 1) (enc x) U
      ∀ R₁ : X →L[ℝ] X,
      let P₁ := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ X - R₁.comp R₁)
      let J₁ := R₁.comp P₁
      ∀ (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
        (Aall : Y →L[ℝ] H)
        (B : X →L[ℝ] X →L[ℝ] Y) (y : Y),
        let Good := fun m : P → ℝ =>
          ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ m ∧ ∀ q, m q ∈ Icc (0 : ℝ) 1
      ∀ (F : ASDClosedGraph.TwoForm S.bundle),
      let VF := ∀ q : P, TangentSpace (𝓡 4) q
      let smooth := fun (V : VF) (q : P) =>
        ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
          (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 4) P)) q
      let good := fun (f : ∀ q : P, ASDAdjoint.Fiber S.bundle q) (q : P) =>
        ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ad)) ∞
          (fun x => (⟨x, f x⟩ : TotalSpace ad (ASDAdjoint.Fiber S.bundle))) q
      (∀ q : P, good (fun x => j x 0) q) →
      (∀ q : P, ∀ V W : VF, smooth V q → smooth W q →
        good (fun x => F x ![V x,W x]) q) →
      ∀ (color : ∀ q : P, ASDAdjoint.Fiber S.bundle q ≃ₗ[ℝ] SU2HilbertTrace.HilbertSU2)
        (readX : X → ∀ q : P, TangentSpace (𝓡 4) q → SU2HilbertTrace.HilbertSU2),
        let jRead := fun q => color q (j q 0)
        let w := fun q => (Real.sqrt 2)⁻¹ • ((1 : Matrix2) + SU2HilbertTrace.toMatrix (jRead q))
        let w' := fun q => (Real.sqrt 2)⁻¹ • ((1 : Matrix2) - SU2HilbertTrace.toMatrix (jRead q))
        (∀ x y, (∀ᵐ q ∂μ, ∀ v, readX x q v = readX y q v) → x = y) →
        (∀ x, ∀ᵐ q ∂μ, ∀ v, SU2HilbertTrace.toMatrix (readX (R₁ x) q v) =
          w q * SU2HilbertTrace.toMatrix (readX x q v) * w' q) →
        (∀ (x : X) (D : Tensor), PhysOne x D →
          ∀ᵐ q ∂μ, ∀ v, readX x q v = color q (D q ![v])) →
        (∀ p z : X, ∀ᵐ q ∂μ,
          let C := fun (b c : SU2HilbertTrace.HilbertSU2) =>
            SU2HilbertTrace.adjoint (SU2HilbertTrace.toActual b) c
          let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q =>
            (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout ad g q
              ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : NativePointRows)
          let sd := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q =>
            (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt G g q W)
          ∃ F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q,
            targetFrame q ((Aall (B p z)) q) = r (sd F) ∧
            (∀ x w, color q (F ![x,w]) =
              φ q • (C (readX p q x) (readX z q w) -
                C (readX p q w) (readX z q x)))) →
                let read := fun (q : P) (U : ASDClosedGraph.TwoForm S.bundle) =>
                  (WithLp.toLp 2 (0, val q 2 (fun r => (U r).toContinuousMultilinearMap)) :
                    NativePointRows)
                (∀ᵐ q ∂μ, targetFrame q ((Aall y) q) = read q F) →
                ∀ u : P → NativePointRows →ₗ[ℝ] NativePointRows,
                let readY := fun (b : Y) (q : P) => targetFrame q ((Aall b) q)
                let Z := Filter.Germ (ae μ) NativePointRows
                ∀ (ι : Y →ₗ[ℝ] Z) (U : Z →ₗ[ℝ] Z),
                let Q₁ : Z →ₗ[ℝ] Z := (1 / 2 : ℝ) • ((LinearMap.id : Z →ₗ[ℝ] Z) - U.comp U)
                let K₁ := U.comp Q₁
                (∀ b, ι b = ↑(readY b)) →
                (∀ g : P → NativePointRows, U (↑g) = ↑(fun q => u q (g q))) →
                (∀ p z : X, P₁ p = 0 → K₁ (ι (B p z)) = ι (B p (J₁ z))) →
                (∀ᵐ q ∂μ,
                  let V := TangentSpace (𝓡 4) q
                  let Wq := ASDAdjoint.Fiber S.bundle q
                  let I := color q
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
                  SU2HilbertTrace.toMatrix j₀ * SU2HilbertTrace.toMatrix j₀ = -1 ∧
                  (∀ D, u q (pack D) = pack (fun s => σ (D s))) ∧
                  sd (F q) = F q) →
            (∀ η ξ : P → ℝ,
            ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ η →
            HasCompactSupport η →
            ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ξ →
                  ∃ (T : ASDAdjoint.CovariantTensor S.bundle 1)
                    (γ : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
                    CovariantSobolev.SmoothTensor ad T ∧
                    ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 T ∧
                    (∀ q : P,
                      let J := CovariantSobolev.jetAt ad g S.nativeAdjoint.val T 1 q;
                      -(∑ i : Fin 4, J ![CovariantSobolev.metricFrame g q i,
                        CovariantSobolev.metricFrame g q i]) = 0) ∧
                    (∀ q : P,
                      let J := CovariantSobolev.jetAt ad g S.nativeAdjoint.val T 1 q
                      ∃ a : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
                        a + ASDGeometry.hodgeAt G g q a = 0 ∧
                        ∀ u v, J ![u,v] - J ![v,u] + γ q ![u,v] • j q 0 = a ![u,v] • j q 0) ∧
                    MemLp (fun q => (φ q)⁻¹ • CFCMetricReadout.originalTensorReadout
                      (V := ASDAdjoint.Fiber S.bundle) ad g q ASDDomains.coefficientBasis (T q)) 2 μ ∧
                    (∀ᵐ q ∂μ, ∀ v : TangentSpace (𝓡 4) q, ∃ c : ℝ, T q ![v] = c • j q 0) ∧
                    ∀ᵐ q ∂μ,
                      let Wq := ASDAdjoint.Fiber S.bundle q
                      let I : Wq ≃ₗ[ℝ] SU2HilbertTrace.HilbertSU2 := color q
                      let j₀ := I (j q 0)
                      let C := fun (b c : SU2HilbertTrace.HilbertSU2) =>
                        SU2HilbertTrace.adjoint (SU2HilbertTrace.toActual b) c
                      let K := fun b : SU2HilbertTrace.HilbertSU2 => (1 / 2 : ℝ) • C j₀ b
                      let Q := fun b : SU2HilbertTrace.HilbertSU2 => -K (K b)
                      ∀ x w, γ q ![x,w] • j₀ =
                        -(φ q * (η q ^ 2 * ξ q)) • (I (F q ![x,w]) - Q (I (F q ![x,w])))) →
            ∀ x : P, ∃ η : P → ℝ, Good η ∧ (∀ᶠ q in 𝓝 x, η q = 1) ∧
              ∀ ξ : P → ℝ, Good ξ →
                ∃ (g : H) (p z : Fin 4 → X),
                  (∀ᵐ q ∂μ, g q = (η q ^ 2 * ξ q) • ((Aall y) q)) ∧
                  (∀ i, P₁ (p i) = 0) ∧
                  ∀ (W₀ : Type) [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
                    (π₀ : H →L[ℝ] W₀), (∀ x, π₀ (IY.symm (Pa x)) = 0) →
                    π₀ (g - Aall (∑ i, -B (p i) (J₁ (z i)))) = 0 := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro g ad hν hG _F _W _Ztan _Tan _FiberMap _TangentMap hBorel j val φ
  let _ : MeasurableSpace P := borel P
  intro μ XT YT isR hReg endRegion hOpen hRegion SX TY hTY hSX Pref hPref
    H nativeRead IY targetFrame hframe sourceIndex re value hvalue
    β Pa hPa hβ m X Tensor enc PhysOne R₁ P₁ J₁ Y _ _ Aall B y Good F
    VF smooth good hj hlocal color readX jRead w w'
    hsep hrot hslot hraw read hF u readY Z ι U Q₁ K₁ hι hU hK hphys hsupply x
  obtain ⟨V, hV, _, _, _, E, hE, hcoord, hc, η, hη, hb, hsub, hone⟩ :=
    every_compactly_supported_ordinary_cut_has_one_actual_smooth_tangent_frame
      S x Set.univ isOpen_univ (Set.mem_univ x)
  refine ⟨η, ⟨hη, hb⟩, hone, ?_⟩
  intro ξ hξ
  have hcompact : HasCompactSupport η := hc η hsub
  obtain ⟨T, γ, hT, hOrbT, hdiag, hcurl, hz, hTline, hγ⟩ :=
    hsupply η ξ hη hcompact hξ.1
  obtain ⟨p, z, f, hf, hp, htest⟩ :=
    the_physical_axis_gives_four_loads_for_every_actual_background_quotient
      S hν hG hBorel T hT hOrbT j γ hdiag hcurl hz isR hReg endRegion hOpen hRegion
      SX TY hTY hSX Pref hPref IY targetFrame hframe sourceIndex value hvalue
      β Pa hPa hβ hTline R₁ Y Aall B y η ξ ⟨hη, hb⟩ hξ V hV hcompact hsub
      F E hE hcoord (fun q _ => hj q) (fun q _ => hlocal q)
      color readX hsep hrot hslot hraw hF u ι U hι hU hK (by
        filter_upwards [hphys, hγ] with q hq hγq
        obtain ⟨hs, ht, hsd⟩ := hq
        exact ⟨hs, ht, hsd, hγq⟩)
  exact ⟨f, p, z, hf, hp, htest⟩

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
      let FiberModel := ASDAdjoint.AdjointModel
      let W := ASDAdjoint.Fiber S.bundle
      let Ztan := Model 4
      let Tan := TangentSpace (𝓡 4) (M := P)
      let FiberMap := FiberModel →L[ℝ] FiberModel
      let TangentMap := Ztan →L[ℝ] Ztan
      (∀ a : P,
        @Measurable P FiberMap (borel P) (borel FiberMap)
          (fun q => ((trivializationAt FiberModel W q).continuousLinearMapAt ℝ q).comp
            ((trivializationAt FiberModel W a).symmL ℝ q)) ∧
        @Measurable P FiberMap (borel P) (borel FiberMap)
          (fun q => ((trivializationAt FiberModel W a).continuousLinearMapAt ℝ q).comp
            ((trivializationAt FiberModel W q).symmL ℝ q)) ∧
        @Measurable P TangentMap (borel P) (borel TangentMap)
          (fun q => ((trivializationAt Ztan Tan q).continuousLinearMapAt ℝ q).comp
            ((trivializationAt Ztan Tan a).symmL ℝ q)) ∧
        @Measurable P TangentMap (borel P) (borel TangentMap)
          (fun q => ((trivializationAt Ztan Tan a).continuousLinearMapAt ℝ q).comp
            ((trivializationAt Ztan Tan q).symmL ℝ q))) →
        ∀ (j : ASDAdjoint.CovariantTensor S.bundle 0),
          let val := fun (q : P) (p : ℕ) (X : ASDAdjoint.CovariantTensor S.bundle p) =>
            CFCMetricReadout.originalTensorReadout ad g q ASDDomains.coefficientBasis (X q)
          let φ := S.weight
          letI : MeasurableSpace P := borel P
          let μ := S.measure
          let XT := ASDLinearization.SourceSpace μ 1
          let YT := ASDLinearization.TargetSpace μ 1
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
      let m := S.order
      let X := originalNativeSobolevSubmodule S 1 m
      let Tensor := ASDAdjoint.CovariantTensor S.bundle 1
      let enc := fun x : X =>
        (⟨x.val, by
          rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 m]
          exact x.property⟩ : ASDDomains.Sobolev S.bundle S.adjoint S.atlas g μ
            S.reference.val.val S.nativeAdjoint 1 m)
      let PhysOne := fun (x : X) (U : Tensor) =>
        ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas g μ
          S.reference.val.val S.nativeAdjoint 1 m (fun _ => 1) (enc x) U
      ∀ R₁ : X →L[ℝ] X,
      let P₁ := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ X - R₁.comp R₁)
      let J₁ := R₁.comp P₁
      ∀ (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
        (Aall : Y →L[ℝ] H)
        (B : X →L[ℝ] X →L[ℝ] Y) (y : Y),
        let Good := fun m : P → ℝ =>
          ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ m ∧ ∀ q, m q ∈ Icc (0 : ℝ) 1
      ∀ (F : ASDClosedGraph.TwoForm S.bundle),
      let VF := ∀ q : P, TangentSpace (𝓡 4) q
      let smooth := fun (V : VF) (q : P) =>
        ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
          (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 4) P)) q
      let good := fun (f : ∀ q : P, ASDAdjoint.Fiber S.bundle q) (q : P) =>
        ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ad)) ∞
          (fun x => (⟨x, f x⟩ : TotalSpace ad (ASDAdjoint.Fiber S.bundle))) q
      (∀ q : P, good (fun x => j x 0) q) →
      (∀ q : P, ∀ V W : VF, smooth V q → smooth W q →
        good (fun x => F x ![V x,W x]) q) →
      ∀ (color : ∀ q : P, ASDAdjoint.Fiber S.bundle q ≃ₗ[ℝ] SU2HilbertTrace.HilbertSU2)
        (readX : X → ∀ q : P, TangentSpace (𝓡 4) q → SU2HilbertTrace.HilbertSU2),
        let jRead := fun q => color q (j q 0)
        let w := fun q => (Real.sqrt 2)⁻¹ • ((1 : Matrix2) + SU2HilbertTrace.toMatrix (jRead q))
        let w' := fun q => (Real.sqrt 2)⁻¹ • ((1 : Matrix2) - SU2HilbertTrace.toMatrix (jRead q))
        (∀ x y, (∀ᵐ q ∂μ, ∀ v, readX x q v = readX y q v) → x = y) →
        (∀ x, ∀ᵐ q ∂μ, ∀ v, SU2HilbertTrace.toMatrix (readX (R₁ x) q v) =
          w q * SU2HilbertTrace.toMatrix (readX x q v) * w' q) →
        (∀ (x : X) (D : Tensor), PhysOne x D →
          ∀ᵐ q ∂μ, ∀ v, readX x q v = color q (D q ![v])) →
        (∀ p z : X, ∀ᵐ q ∂μ,
          let C := fun (b c : SU2HilbertTrace.HilbertSU2) =>
            SU2HilbertTrace.adjoint (SU2HilbertTrace.toActual b) c
          let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q =>
            (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout ad g q
              ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : NativePointRows)
          let sd := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q =>
            (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt G g q W)
          ∃ F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q,
            targetFrame q ((Aall (B p z)) q) = r (sd F) ∧
            (∀ x w, color q (F ![x,w]) =
              φ q • (C (readX p q x) (readX z q w) -
                C (readX p q w) (readX z q x)))) →
                let read := fun (q : P) (U : ASDClosedGraph.TwoForm S.bundle) =>
                  (WithLp.toLp 2 (0, val q 2 (fun r => (U r).toContinuousMultilinearMap)) :
                    NativePointRows)
                (∀ᵐ q ∂μ, targetFrame q ((Aall y) q) = read q F) →
                ∀ u : P → NativePointRows →ₗ[ℝ] NativePointRows,
                let readY := fun (b : Y) (q : P) => targetFrame q ((Aall b) q)
                let Z := Filter.Germ (ae μ) NativePointRows
                ∀ (ι : Y →ₗ[ℝ] Z) (U : Z →ₗ[ℝ] Z),
                let Q₁ : Z →ₗ[ℝ] Z := (1 / 2 : ℝ) • ((LinearMap.id : Z →ₗ[ℝ] Z) - U.comp U)
                let K₁ := U.comp Q₁
                (∀ b, ι b = ↑(readY b)) →
                (∀ g : P → NativePointRows, U (↑g) = ↑(fun q => u q (g q))) →
                (∀ p z : X, P₁ p = 0 → K₁ (ι (B p z)) = ι (B p (J₁ z))) →
                (∀ᵐ q ∂μ,
                  let V := TangentSpace (𝓡 4) q
                  let Wq := ASDAdjoint.Fiber S.bundle q
                  let I := color q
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
                  SU2HilbertTrace.toMatrix j₀ * SU2HilbertTrace.toMatrix j₀ = -1 ∧
                  (∀ D, u q (pack D) = pack (fun s => σ (D s))) ∧
                  sd (F q) = F q) →
            (∀ η ξ : P → ℝ,
            ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ η →
            HasCompactSupport η →
            ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ξ →
                  ∃ (T : ASDAdjoint.CovariantTensor S.bundle 1)
                    (γ : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
                    CovariantSobolev.SmoothTensor ad T ∧
                    ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 T ∧
                    (∀ q : P,
                      let J := CovariantSobolev.jetAt ad g S.nativeAdjoint.val T 1 q;
                      -(∑ i : Fin 4, J ![CovariantSobolev.metricFrame g q i,
                        CovariantSobolev.metricFrame g q i]) = 0) ∧
                    (∀ q : P,
                      let J := CovariantSobolev.jetAt ad g S.nativeAdjoint.val T 1 q
                      ∃ a : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
                        a + ASDGeometry.hodgeAt G g q a = 0 ∧
                        ∀ u v, J ![u,v] - J ![v,u] + γ q ![u,v] • j q 0 = a ![u,v] • j q 0) ∧
                    MemLp (fun q => (φ q)⁻¹ • CFCMetricReadout.originalTensorReadout
                      (V := ASDAdjoint.Fiber S.bundle) ad g q ASDDomains.coefficientBasis (T q)) 2 μ ∧
                    (∀ᵐ q ∂μ, ∀ v : TangentSpace (𝓡 4) q, ∃ c : ℝ, T q ![v] = c • j q 0) ∧
                    ∀ᵐ q ∂μ,
                      let Wq := ASDAdjoint.Fiber S.bundle q
                      let I : Wq ≃ₗ[ℝ] SU2HilbertTrace.HilbertSU2 := color q
                      let j₀ := I (j q 0)
                      let C := fun (b c : SU2HilbertTrace.HilbertSU2) =>
                        SU2HilbertTrace.adjoint (SU2HilbertTrace.toActual b) c
                      let K := fun b : SU2HilbertTrace.HilbertSU2 => (1 / 2 : ℝ) • C j₀ b
                      let Q := fun b : SU2HilbertTrace.HilbertSU2 => -K (K b)
                      ∀ x w, γ q ![x,w] • j₀ =
                        -(φ q * (η q ^ 2 * ξ q)) • (I (F q ![x,w]) - Q (I (F q ![x,w])))) →
            ∀ x : P, ∃ η : P → ℝ, Good η ∧ (∀ᶠ q in 𝓝 x, η q = 1) ∧
              ∀ ξ : P → ℝ, Good ξ →
                ∃ (g : H) (p z : Fin 4 → X),
                  (∀ᵐ q ∂μ, g q = (η q ^ 2 * ξ q) • ((Aall y) q)) ∧
                  (∀ i, P₁ (p i) = 0) ∧
                  ∀ (W₀ : Type) [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
                    (π₀ : H →L[ℝ] W₀), (∀ x, π₀ (IY.symm (Pa x)) = 0) →
                    π₀ (g - Aall (∑ i, -B (p i) (J₁ (z i)))) = 0 := one_local_frame_tests_all_four_loads_against_the_entire_low_quotient.{u,v}

end KnotHolonomy.ProofExecution20261113.OriginalOneLocalFrameTestsAllFourLoadsAgainstTheEntireLowQuotient
