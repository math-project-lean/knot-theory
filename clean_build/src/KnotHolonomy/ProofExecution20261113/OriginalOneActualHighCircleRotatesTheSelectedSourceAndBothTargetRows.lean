import KnotHolonomy.ProofExecution20261113.OriginalTheActualHighAxisCriterionAndCoreActionShareOneQuarterTurn
import KnotHolonomy.ProofExecution20261113.OriginalTheSelectedClosedRealizationRotatesWithoutAnyHigherTargetAction

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDLinearizationToNativeFredholm
open ASDSectors
open scoped Bundle
open OriginalASDPhysicalSmallGaugeAndCoulombSlice
open OriginalASDDataToCoulombQuotient

namespace KnotHolonomy.ProofExecution20261113.OriginalOneActualHighCircleRotatesTheSelectedSourceAndBothTargetRows

universe u

theorem one_actual_high_circle_rotates_the_selected_source_and_both_target_rows :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let m := S.order
    let φ := S.weight
    let Dref := S.nativeAdjoint
    let Aref := S.reference
    let ad := ASDAdjoint.AdjointModel
    let Adj := ASDAdjoint.Fiber E
    let Tan := TangentSpace (𝓡 4) (M := P)
    let TanMap := Model 4 →L[ℝ] Model 4
    let fixedTan := fun a q : P =>
      ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q)
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
    let AdjMap := ad →L[ℝ] ad
    (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
      (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt ad Adj a).symmL ℝ q))) →
    (let H := S.endGeometry
     letI := H.fiberBundle
     letI := H.vectorBundle
     let F := ASDWeightedGauge.EndModel
     let V := ASDWeightedGauge.EndFiber E
     ∀ a : P, @Measurable P (F →L[ℝ] F) (borel P) (borel (F →L[ℝ] F))
       (fun q => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
         ((trivializationAt F V a).symmL ℝ q))) →
    (∀ side : Bool,
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (S.boundary side) ∧
      ∀ p v, ∃ t : ℝ, (S.boundary side).val p v = t • BoundaryModel.generator) →
    ∀ (a : S.Solution) (U : ASDConfiguration.SmoothSU2Connection E)
      (L : ASDSectors.LineSector.{u} disk G (fun _ => -(0 : ℤ)))
      (e : ASDSectors.SplitBundleIso G L.toFramedLine E),
    let pr := fun (q : Completion.Ambient disk) (w : E.AmbientFiber q) =>
      e.val q (((e.val q).symm w).1, 0)
    (∀ q : S.normalReduction.neighborhood, ∀ w : E.AmbientFiber q.val,
      pr q.val w = S.normalReduction.projection q w) →
    (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ∀ (q : P) (v : Tan q),
        U.val.val (fun p => pr p.val (s p)) q v = pr q.val (U.val.val s q v)) →
    ∀ b : ASDAdjoint.CovariantTensor E 1,
    ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m a.val b →
    U.val.val = ASDAdjoint.addToConnection E Aref.val.val b →
    let inter := ASDWeightedGauge.Intertwines E S.endGeometry S.atlas g μ m S.adjoint Aref Dref S.nativeEnd (fun _ => 1)
    let central := ASDWeightedGauge.IsCentral E S.endGeometry S.atlas g μ m Aref S.nativeEnd
    ∀ J : ASDAdjoint.CovariantTensor E 0,
    (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from pr q.val w) - w)) →
    let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k
    let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E S.adjoint S.atlas g μ Aref.val.val Dref p k
    let X : (p k : ℕ) → Submodule ℝ (Jet p k) := originalNativeSobolevSubmodule S
    let _hX : ∀ p k, (X p k : Set (Jet p k)) = Native p k :=
      originalNativeSobolevSubmodule_has_exactly_the_original_carrier S
    let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E S.adjoint S.atlas g μ Aref.val.val Dref p k :=
      ⟨x.val, by
        rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k]
        exact x.property⟩
    let Ah := X 1 m
    let PhysOne := fun (x : Ah) (D : ASDAdjoint.CovariantTensor E 1) =>
      ASDDomains.PhysicalRealization E S.adjoint S.atlas g μ Aref.val.val Dref 1 m
        (fun _ => 1) (enc 1 m x) D
    ∀ incl : Ah → S.Configuration,
    (∀ x T, PhysOne x T → ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ
      Aref Dref m (incl x) (fun q => b q + φ q • T q)) →
    ∀ (_q₀ : P),
    let YT := fun m => ASDLinearization.TargetSpace S.measure m;
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e q, q ∈ endRegion e ↔
          ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    ∀ (TY₁ : Submodule ℝ (YT 1))
      (_hTY₁ : (TY₁ : Set (YT 1)) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY₁)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : YT 1)).1 0 q,(WithLp.ofLp (IY f : YT 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q)) →
  ∀ (aHigher : ASDDomains.Sobolev E S.adjoint S.atlas g μ Aref.val.val Dref 1 m),
    (∀ᵐ q ∂μ,
      ASDDomains.zeroJet E S.adjoint S.atlas g μ Aref.val.val Dref 1 (m-1) a.val q =
        φ q • ASDDomains.zeroJet E S.adjoint S.atlas g μ Aref.val.val Dref 1 m aHigher q) →
    ∀ (Y : Submodule ℝ (YT m)) (T : Ah →L[ℝ] Y),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint m S.weight b Ah Y T →
    ∀ (Aall : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure),
      (∀ y : Y, ∀ᵐ q ∂S.measure, targetFrame q (Aall y q) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 q, (WithLp.ofLp y.val).2 0 q)) →
    ∃ (δ : ℂ → S.Gauge) (ρ : ℂ → Ah →L[ℝ] Ah),
      Continuous (fun p : Circle × Ah => ρ p.1 p.2) ∧
      (∀ w v : Circle, ∀ x, ρ (w * v : Circle) x = ρ w (ρ v x)) ∧
      (∀ w : ℂ, ‖w‖ = 1 →
      (∀ (q : P) (s : E.Fiber q), (δ w).val.1.map q s =
        w.re • s + w.im • ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s) ∧
      inter (δ w) a.val a.val ∧
      (central (δ w) ↔ w = 1 ∨ w = -1) ∧
      (∀ x, inter (δ w) (incl x) (incl (ρ w x)))) ∧
      let w₀ : ℂ := ⟨(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹⟩
      ‖w₀‖ = 1 ∧
      let R₁ := ρ w₀
      (∀ x, S.Equivalent (incl x) (incl (R₁ x))) ∧
      (∀ (x : Ah) (D D' : ASDAdjoint.CovariantTensor E 1), PhysOne x D → PhysOne (R₁ x) D' →
        ∀ᵐ q ∂μ, ∀ v : Tan q,
          let op := ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q)
          let x := D q ![v]
          let z := D' q ![v]
          ∀ t : S.bundle.Fiber q, (2 : ℂ) • op z t =
            (op x t - op x (op (J q 0) t)) +
              (op (J q 0) (op x t) - op (J q 0) (op x (op (J q 0) t)))) ∧
      let P₁ := (1/2:ℝ) • (ContinuousLinearMap.id ℝ Ah - R₁.comp R₁)
      let J₁ := R₁.comp P₁
      (∀ x, R₁ (R₁ (R₁ (R₁ x))) = x) ∧
      (∀ x, R₁ (R₁ x) = x → R₁ x = x) ∧
      (∀ x, P₁ (P₁ x) = P₁ x) ∧
      (∀ x, P₁ (J₁ x) = J₁ x) ∧
      (∀ x, J₁ (P₁ x) = J₁ x) ∧
      (∀ x, J₁ (J₁ x) = -P₁ x) ∧
      (∀ w : ℂ, ‖w‖ = 1 → ∀ x,
        ρ w x = x - P₁ x + (w*w).re • P₁ x + (w*w).im • J₁ x) ∧
      (∀ (x : Ah) (T : ASDAdjoint.CovariantTensor E 1), PhysOne x T →
        (P₁ x = 0 ↔ ∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
          ASDAdjoint.AdjointFiber.toEnd _ (J q 0)
            (ASDAdjoint.AdjointFiber.toEnd _ (T q ![v]) s) =
          ASDAdjoint.AdjointFiber.toEnd _ (T q ![v])
            (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s))) ∧
      (∀ x, P₁ x = 0 ↔ ∀ w : ℂ, ‖w‖ = 1 → ρ w x = x) ∧
      let rot := fun (q : P) (x z : ASDAdjoint.Fiber E q) =>
        let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
        ∀ t : E.Fiber q, (2 : ℂ) • op z t =
          (op x t - op x (op (J q 0) t)) +
            (op (J q 0) (op x t) - op (J q 0) (op x (op (J q 0) t)))
      let pair := fun (q : P) (a : ASDAdjoint.CovariantTensor E 0)
          (F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q) =>
        (WithLp.toLp 2
          (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
            (p := 0) ad g q ASDDomains.coefficientBasis (a q),
           CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
            (p := 2) ad g q ASDDomains.coefficientBasis
            ((1 / 2 : ℝ) • (F + ASDGeometry.hodgeAt G g q F)).toContinuousMultilinearMap) :
              NativePointRows)
      let read := fun (y : Y) (q : P) => targetFrame q ((Aall y) q)
      let test := fun x : Ah => ∀ᵐ q ∂μ, ∃ (a a' : ASDAdjoint.CovariantTensor E 0)
        (F F' : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q),
        read (T x) q = pair q a F ∧ read (T (R₁ x)) q = pair q a' F' ∧
        rot q (a q 0) (a' q 0) ∧
        ∀ v w, rot q (F ![v,w]) (F' ![v,w]);
      ∀ x, test x := by
  classical
  intro K disk ν omega S hGeom G P μ E g m φ Dref Aref ad Adj Tan TanMap
    fixedTan hTan AdjMap hAdj hEnd hAb a U L e pr hN hpar b hrep hA
    inter central J hAct Jet Native X hX enc Ah PhysOne incl hPlace q₀ YT hRegular endRegion hOpen
    hRegion TY₁ hTY₁ IY targetFrame hTarget aHigher hZero Y T hT Aall hRead
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  let encAh : Ah ≃ₜ ASDDomains.Sobolev E S.adjoint S.atlas g μ Aref.val.val Dref 1 m :=
    Homeomorph.setCongr (hX 1 m)
  have hEnc (x : Ah) : (encAh x).val = x.val := rfl
  have hm : 4 ≤ m := hGeom.order_admissible
  have hWeight : S.EndWeightConditions (fun _ => True) :=
    ⟨hRegular.1,
      KnotHolonomy.ContractRevision20261020.ASDDomains.positiveOrbifoldScalar_to_original
        S.bundle S.atlas hRegular.2⟩
  have hPhys : ASDDomains.PhysicalRealization E S.adjoint S.atlas g μ Aref.val.val
      Dref 1 m φ aHigher b := by
    have hLow :
        (fun q => CovariantWeakSobolev.weightedTensor ad g ASDDomains.coefficientBasis
          (fun _ => 1) b q) =ᵐ[μ] fun q => (1 : ℝ) •
            ASDDomains.zeroJet E S.adjoint S.atlas g μ Aref.val.val Dref 1 (m-1) a.val q :=
      hrep
    have hScaled :
        (fun q => (1 : ℝ) • ASDDomains.zeroJet E S.adjoint S.atlas g μ
          Aref.val.val Dref 1 (m-1) a.val q) =ᵐ[μ]
          fun q => φ q • ASDDomains.zeroJet E S.adjoint S.atlas g μ
            Aref.val.val Dref 1 m aHigher q := by
      filter_upwards [hZero] with q hq
      exact (one_smul ℝ _).trans hq
    exact hLow.trans hScaled
  obtain ⟨δ, ρ, hcont, hprod, hδ, hw, hequiv, hturn, hfour, hhalf, hPP, hPJ, hJP,
      hJJ, hrot, haxis, hfixed, hCore⟩ :=
    @OriginalTheActualHighAxisCriterionAndCoreActionShareOneQuarterTurn.the_actual_high_axis_criterion_and_core_action_share_one_quarter_turn
      K disk ν omega S hGeom hTan hAdj hEnd hAb hWeight a U (fun _ => 0) L e
      hN hpar b hrep hA J hAct Ah (hX 1 m) encAh hEnc incl hPlace q₀ hm
  refine ⟨δ, ρ, hcont, hprod, hδ, ?_⟩
  intro w₀
  refine ⟨hw, ?_⟩
  intro R₁
  refine ⟨hequiv, hturn, ?_⟩
  intro P₁ J₁
  refine ⟨hfour, hhalf, hPP, hPJ, hJP, hJJ, hrot, haxis, hfixed, ?_⟩
  exact OriginalTheSelectedClosedRealizationRotatesWithoutAnyHigherTargetAction.the_selected_closed_realization_rotates_without_any_higher_target_action.{u}
    S hGeom hWeight a U b hrep hA (fun _ => True) hRegular endRegion hOpen hRegion
    TY₁ hTY₁ IY targetFrame hTarget hm aHigher hPhys Ah Y T hT Aall hRead (hX 1 m)
    (fun _ => 0) L e J δ hAct (fun w hu => (hδ w hu).1) (hδ w₀ hw).2.1 R₁ hCore

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let m := S.order
    let φ := S.weight
    let Dref := S.nativeAdjoint
    let Aref := S.reference
    let ad := ASDAdjoint.AdjointModel
    let Adj := ASDAdjoint.Fiber E
    let Tan := TangentSpace (𝓡 4) (M := P)
    let TanMap := Model 4 →L[ℝ] Model 4
    let fixedTan := fun a q : P =>
      ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q)
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
    let AdjMap := ad →L[ℝ] ad
    (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
      (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt ad Adj a).symmL ℝ q))) →
    (let H := S.endGeometry
     letI := H.fiberBundle
     letI := H.vectorBundle
     let F := ASDWeightedGauge.EndModel
     let V := ASDWeightedGauge.EndFiber E
     ∀ a : P, @Measurable P (F →L[ℝ] F) (borel P) (borel (F →L[ℝ] F))
       (fun q => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
         ((trivializationAt F V a).symmL ℝ q))) →
    (∀ side : Bool,
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (S.boundary side) ∧
      ∀ p v, ∃ t : ℝ, (S.boundary side).val p v = t • BoundaryModel.generator) →
    ∀ (a : S.Solution) (U : ASDConfiguration.SmoothSU2Connection E)
      (L : ASDSectors.LineSector.{u} disk G (fun _ => -(0 : ℤ)))
      (e : ASDSectors.SplitBundleIso G L.toFramedLine E),
    let pr := fun (q : Completion.Ambient disk) (w : E.AmbientFiber q) =>
      e.val q (((e.val q).symm w).1, 0)
    (∀ q : S.normalReduction.neighborhood, ∀ w : E.AmbientFiber q.val,
      pr q.val w = S.normalReduction.projection q w) →
    (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ∀ (q : P) (v : Tan q),
        U.val.val (fun p => pr p.val (s p)) q v = pr q.val (U.val.val s q v)) →
    ∀ b : ASDAdjoint.CovariantTensor E 1,
    ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m a.val b →
    U.val.val = ASDAdjoint.addToConnection E Aref.val.val b →
    let inter := ASDWeightedGauge.Intertwines E S.endGeometry S.atlas g μ m S.adjoint Aref Dref S.nativeEnd (fun _ => 1)
    let central := ASDWeightedGauge.IsCentral E S.endGeometry S.atlas g μ m Aref S.nativeEnd
    ∀ J : ASDAdjoint.CovariantTensor E 0,
    (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from pr q.val w) - w)) →
    let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k
    let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E S.adjoint S.atlas g μ Aref.val.val Dref p k
    let X : (p k : ℕ) → Submodule ℝ (Jet p k) := originalNativeSobolevSubmodule S
    let _hX : ∀ p k, (X p k : Set (Jet p k)) = Native p k :=
      originalNativeSobolevSubmodule_has_exactly_the_original_carrier S
    let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E S.adjoint S.atlas g μ Aref.val.val Dref p k :=
      ⟨x.val, by
        rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k]
        exact x.property⟩
    let Ah := X 1 m
    let PhysOne := fun (x : Ah) (D : ASDAdjoint.CovariantTensor E 1) =>
      ASDDomains.PhysicalRealization E S.adjoint S.atlas g μ Aref.val.val Dref 1 m
        (fun _ => 1) (enc 1 m x) D
    ∀ incl : Ah → S.Configuration,
    (∀ x T, PhysOne x T → ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ
      Aref Dref m (incl x) (fun q => b q + φ q • T q)) →
    ∀ (_q₀ : P),
    let YT := fun m => ASDLinearization.TargetSpace S.measure m;
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e q, q ∈ endRegion e ↔
          ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    ∀ (TY₁ : Submodule ℝ (YT 1))
      (_hTY₁ : (TY₁ : Set (YT 1)) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY₁)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : YT 1)).1 0 q,(WithLp.ofLp (IY f : YT 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q)) →
  ∀ (aHigher : ASDDomains.Sobolev E S.adjoint S.atlas g μ Aref.val.val Dref 1 m),
    (∀ᵐ q ∂μ,
      ASDDomains.zeroJet E S.adjoint S.atlas g μ Aref.val.val Dref 1 (m-1) a.val q =
        φ q • ASDDomains.zeroJet E S.adjoint S.atlas g μ Aref.val.val Dref 1 m aHigher q) →
    ∀ (Y : Submodule ℝ (YT m)) (T : Ah →L[ℝ] Y),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint m S.weight b Ah Y T →
    ∀ (Aall : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure),
      (∀ y : Y, ∀ᵐ q ∂S.measure, targetFrame q (Aall y q) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 q, (WithLp.ofLp y.val).2 0 q)) →
    ∃ (δ : ℂ → S.Gauge) (ρ : ℂ → Ah →L[ℝ] Ah),
      Continuous (fun p : Circle × Ah => ρ p.1 p.2) ∧
      (∀ w v : Circle, ∀ x, ρ (w * v : Circle) x = ρ w (ρ v x)) ∧
      (∀ w : ℂ, ‖w‖ = 1 →
      (∀ (q : P) (s : E.Fiber q), (δ w).val.1.map q s =
        w.re • s + w.im • ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s) ∧
      inter (δ w) a.val a.val ∧
      (central (δ w) ↔ w = 1 ∨ w = -1) ∧
      (∀ x, inter (δ w) (incl x) (incl (ρ w x)))) ∧
      let w₀ : ℂ := ⟨(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹⟩
      ‖w₀‖ = 1 ∧
      let R₁ := ρ w₀
      (∀ x, S.Equivalent (incl x) (incl (R₁ x))) ∧
      (∀ (x : Ah) (D D' : ASDAdjoint.CovariantTensor E 1), PhysOne x D → PhysOne (R₁ x) D' →
        ∀ᵐ q ∂μ, ∀ v : Tan q,
          let op := ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q)
          let x := D q ![v]
          let z := D' q ![v]
          ∀ t : S.bundle.Fiber q, (2 : ℂ) • op z t =
            (op x t - op x (op (J q 0) t)) +
              (op (J q 0) (op x t) - op (J q 0) (op x (op (J q 0) t)))) ∧
      let P₁ := (1/2:ℝ) • (ContinuousLinearMap.id ℝ Ah - R₁.comp R₁)
      let J₁ := R₁.comp P₁
      (∀ x, R₁ (R₁ (R₁ (R₁ x))) = x) ∧
      (∀ x, R₁ (R₁ x) = x → R₁ x = x) ∧
      (∀ x, P₁ (P₁ x) = P₁ x) ∧
      (∀ x, P₁ (J₁ x) = J₁ x) ∧
      (∀ x, J₁ (P₁ x) = J₁ x) ∧
      (∀ x, J₁ (J₁ x) = -P₁ x) ∧
      (∀ w : ℂ, ‖w‖ = 1 → ∀ x,
        ρ w x = x - P₁ x + (w*w).re • P₁ x + (w*w).im • J₁ x) ∧
      (∀ (x : Ah) (T : ASDAdjoint.CovariantTensor E 1), PhysOne x T →
        (P₁ x = 0 ↔ ∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
          ASDAdjoint.AdjointFiber.toEnd _ (J q 0)
            (ASDAdjoint.AdjointFiber.toEnd _ (T q ![v]) s) =
          ASDAdjoint.AdjointFiber.toEnd _ (T q ![v])
            (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s))) ∧
      (∀ x, P₁ x = 0 ↔ ∀ w : ℂ, ‖w‖ = 1 → ρ w x = x) ∧
      let rot := fun (q : P) (x z : ASDAdjoint.Fiber E q) =>
        let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
        ∀ t : E.Fiber q, (2 : ℂ) • op z t =
          (op x t - op x (op (J q 0) t)) +
            (op (J q 0) (op x t) - op (J q 0) (op x (op (J q 0) t)))
      let pair := fun (q : P) (a : ASDAdjoint.CovariantTensor E 0)
          (F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q) =>
        (WithLp.toLp 2
          (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
            (p := 0) ad g q ASDDomains.coefficientBasis (a q),
           CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
            (p := 2) ad g q ASDDomains.coefficientBasis
            ((1 / 2 : ℝ) • (F + ASDGeometry.hodgeAt G g q F)).toContinuousMultilinearMap) :
              NativePointRows)
      let read := fun (y : Y) (q : P) => targetFrame q ((Aall y) q)
      let test := fun x : Ah => ∀ᵐ q ∂μ, ∃ (a a' : ASDAdjoint.CovariantTensor E 0)
        (F F' : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q),
        read (T x) q = pair q a F ∧ read (T (R₁ x)) q = pair q a' F' ∧
        rot q (a q 0) (a' q 0) ∧
        ∀ v w, rot q (F ![v,w]) (F' ![v,w]);
      ∀ x, test x := one_actual_high_circle_rotates_the_selected_source_and_both_target_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneActualHighCircleRotatesTheSelectedSourceAndBothTargetRows
