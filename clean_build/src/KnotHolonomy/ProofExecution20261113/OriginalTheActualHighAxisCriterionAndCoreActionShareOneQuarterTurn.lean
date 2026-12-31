import KnotHolonomy.ProofExecution20261113.OriginalOneAndTheSameQuarterTurnCarriesEveryActualInputCore
import KnotHolonomy.ProofExecution20261113.OriginalTheSameQuarterTurnProjectsTheAxisAndRotatesEveryNormalDirection

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 23000000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Bundle
open OriginalASDPhysicalSmallGaugeAndCoulombSlice
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open private originalTensorReadout_bijective from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualHighAxisCriterionAndCoreActionShareOneQuarterTurn

universe u

private theorem fixedCriterion {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ρ : ℂ → V →L[ℝ] V) (w₀ : ℂ) (hw : ‖w₀‖ = 1) :
    let R := ρ w₀
    let P := (1/2:ℝ) • (ContinuousLinearMap.id ℝ V - R.comp R)
    let J := R.comp P
    (∀ w : ℂ, ‖w‖ = 1 → ∀ x,
      ρ w x = x - P x + (w*w).re • P x + (w*w).im • J x) →
    (∀ x, R (R x) = x → R x = x) ∧
    (∀ x, P x = 0 ↔ ∀ w : ℂ, ‖w‖ = 1 → ρ w x = x) := by
  intro R P J hrot
  have hzero (x : V) (hx : R (R x) = x) : P x = 0 := by
    change (1/2:ℝ) • (x - R (R x)) = 0
    rw [hx, sub_self, smul_zero]
  have hfix (x : V) (hp : P x = 0) (w : ℂ) (hu : ‖w‖ = 1) : ρ w x = x := by
    have hj : J x = 0 := by
      change R (P x) = 0
      rw [hp, map_zero]
    rw [hrot w hu, hp, hj, smul_zero, smul_zero, sub_zero, add_zero, add_zero]
  refine ⟨fun x hx => hfix x (hzero x hx) w₀ hw, fun x => ⟨hfix x, ?_⟩⟩
  intro hall
  have hr : R x = x := hall w₀ hw
  apply hzero
  rw [hr, hr]

private theorem commuteScaled {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Z D T : V →L[ℝ] V) (c : ℝ) (hc : c ≠ 0) (h : D = c • T) (s : V) :
    Z (D s) = D (Z s) ↔ Z (T s) = T (Z s) := by
  rw [h]
  change Z (c • T s) = c • T (Z s) ↔ _
  rw [map_smul]
  exact (smul_right_injective V hc).eq_iff

theorem the_actual_high_axis_criterion_and_core_action_share_one_quarter_turn :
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
    S.EndWeightConditions (fun _ => True) →
    ∀ (a : S.Solution) (U : ASDConfiguration.SmoothSU2Connection E)
      (n : ASDSectors.IntegerClass disk)
      (L : ASDSectors.LineSector.{u} disk G (fun p => -n p))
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
    ∀ Ah : Submodule ℝ (ASDLinearization.SourceSpace μ m),
    (Ah : Set _) = ASDLinearization.SourceSet E S.adjoint S.atlas g μ Aref Dref m →
    ∀ (encAh : Ah ≃ₜ ASDDomains.Sobolev E S.adjoint S.atlas g μ Aref.val.val Dref 1 m),
    (∀ x, (encAh x).val = x.val) →
    let PhysOne := fun (x : Ah) (D : ASDAdjoint.CovariantTensor E 1) =>
      ASDDomains.PhysicalRealization E S.adjoint S.atlas g μ Aref.val.val Dref 1 m
        (fun _ => 1) (encAh x) D
    ∀ incl : Ah → S.Configuration,
    (∀ x T, PhysOne x T → ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ
      Aref Dref m (incl x) (fun q => b q + φ q • T q)) →
    ∀ (_q₀ : P), 4 ≤ m →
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
      let Core := ASDLinearization.InputCore E S.adjoint S.atlas g μ Aref Dref m
      let jt := ASDDomains.jetMap E S.adjoint S.atlas g μ Aref.val.val Dref 1 m
      let γ := (δ w₀).val.1.map
      ∀ (v : Core) (x : Ah), x.val = jt v → ∃ t : Core, (R₁ x).val = jt t ∧
        ∀ (q : P) (d : Tan q) (s : E.Fiber q),
          ASDAdjoint.AdjointFiber.toEnd _ (t.val.val q ![d]) (γ q s) =
            γ q (ASDAdjoint.AdjointFiber.toEnd _ (v.val.val q ![d]) s) := by
  classical
  intro K disk ν omega S hGeom G P μ E g m φ Dref Aref ad Adj Tan TanMap
    fixedTan hTan AdjMap hAdj hEnd hAb hWeight a U n L e pr hN hpar b hrep hA
    inter central J hAct Ah hX encAh hEnc PhysOne incl hPlace q₀ hm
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
  obtain ⟨δ, ρ, hcont, hprod, hδ, hw, hequiv, hturn, readAh, hReal, hconj, hcore⟩ :=
    @OriginalOneAndTheSameQuarterTurnCarriesEveryActualInputCore.one_and_the_same_quarter_turn_carries_every_actual_input_core
      K disk ν omega S hGeom hTan hAdj hEnd hAb hWeight a U n L e hN hpar b hrep hA
      J hAct Ah hX encAh hEnc incl hPlace q₀ hm
  obtain ⟨hfour, hPP, hPJ, hJP, hJJ, haxis, hrot⟩ :=
    @OriginalTheSameQuarterTurnProjectsTheAxisAndRotatesEveryNormalDirection.the_same_quarter_turn_projects_the_axis_and_rotates_every_normal_direction
      K disk ν omega S hGeom hWeight n L e J hAct Ah hX encAh readAh hEnc hReal
      δ ρ (fun w hu => (hδ w hu).1) hconj hprod
  refine ⟨δ, ρ, hcont, hprod, hδ, ?_⟩
  intro w₀
  refine ⟨hw, ?_⟩
  intro R₁
  refine ⟨hequiv, hturn, ?_⟩
  intro P₁ J₁
  obtain ⟨hhalf, hfixed⟩ := fixedCriterion ρ w₀ hw hrot
  refine ⟨hfour, hhalf, hPP, hPJ, hJP, hJJ, hrot, ?_, hfixed, hcore⟩
  let basis := ASDDomains.coefficientBasis
  have hread (D : ASDAdjoint.CovariantTensor E 1) (q : P) :
      CovariantWeakSobolev.weightedTensor ad g basis (fun _ => 1) D q =
        CFCMetricReadout.originalTensorReadout (V := Adj) (p := 1) ad g q basis (D q) := by
    apply PiLp.ext
    intro i
    simp only [CovariantWeakSobolev.weightedTensor,
      CFCMetricReadout.originalTensorReadout_full_value, one_mul]
    rfl
  have hmatch (x : Ah) (D : ASDAdjoint.CovariantTensor E 1) (hD : PhysOne x D) :
      ∀ᵐ q ∂μ, readAh x q = φ q • D q := by
    filter_upwards [hReal x, hD] with q hr hd
    change CovariantWeakSobolev.weightedTensor ad g basis (fun _ => 1) (readAh x) q =
      φ q • (encAh x).val.ofLp 0 q at hr
    change CovariantWeakSobolev.weightedTensor ad g basis (fun _ => 1) D q =
      (1 : ℝ) • (encAh x).val.ofLp 0 q at hd
    rw [hread] at hr
    rw [hread, one_smul] at hd
    apply (originalTensorReadout_bijective E S.adjoint g q 1).1
    erw [map_smul, hd, hr]
  intro x T hT
  refine (haxis x).trans ?_
  have hlocal (q : P) (hq : readAh x q = φ q • T q) (v : Tan q) (s : E.Fiber q) :
      ASDAdjoint.AdjointFiber.toEnd _ (J q 0)
        (ASDAdjoint.AdjointFiber.toEnd _ (readAh x q ![v]) s) =
      ASDAdjoint.AdjointFiber.toEnd _ (readAh x q ![v])
        (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s) ↔
      ASDAdjoint.AdjointFiber.toEnd _ (J q 0)
        (ASDAdjoint.AdjointFiber.toEnd _ (T q ![v]) s) =
      ASDAdjoint.AdjointFiber.toEnd _ (T q ![v])
        (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s) := by
    let I := ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)
    have he : I (readAh x q ![v]) = φ q • I (T q ![v]) := by
      rw [hq]
      exact I.map_smul (φ q) (T q ![v])
    exact commuteScaled (I (J q 0)) (I (readAh x q ![v])) (I (T q ![v]))
      (φ q) (hWeight.1.2.1 q).1.ne' he s
  constructor
  · intro h
    filter_upwards [hmatch x T hT, h] with q hq hz
    exact fun v s => (hlocal q hq v s).mp (hz v s)
  · intro h
    filter_upwards [hmatch x T hT, h] with q hq hz
    exact fun v s => (hlocal q hq v s).mpr (hz v s)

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
    S.EndWeightConditions (fun _ => True) →
    ∀ (a : S.Solution) (U : ASDConfiguration.SmoothSU2Connection E)
      (n : ASDSectors.IntegerClass disk)
      (L : ASDSectors.LineSector.{u} disk G (fun p => -n p))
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
    ∀ Ah : Submodule ℝ (ASDLinearization.SourceSpace μ m),
    (Ah : Set _) = ASDLinearization.SourceSet E S.adjoint S.atlas g μ Aref Dref m →
    ∀ (encAh : Ah ≃ₜ ASDDomains.Sobolev E S.adjoint S.atlas g μ Aref.val.val Dref 1 m),
    (∀ x, (encAh x).val = x.val) →
    let PhysOne := fun (x : Ah) (D : ASDAdjoint.CovariantTensor E 1) =>
      ASDDomains.PhysicalRealization E S.adjoint S.atlas g μ Aref.val.val Dref 1 m
        (fun _ => 1) (encAh x) D
    ∀ incl : Ah → S.Configuration,
    (∀ x T, PhysOne x T → ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ
      Aref Dref m (incl x) (fun q => b q + φ q • T q)) →
    ∀ (_q₀ : P), 4 ≤ m →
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
      let Core := ASDLinearization.InputCore E S.adjoint S.atlas g μ Aref Dref m
      let jt := ASDDomains.jetMap E S.adjoint S.atlas g μ Aref.val.val Dref 1 m
      let γ := (δ w₀).val.1.map
      ∀ (v : Core) (x : Ah), x.val = jt v → ∃ t : Core, (R₁ x).val = jt t ∧
        ∀ (q : P) (d : Tan q) (s : E.Fiber q),
          ASDAdjoint.AdjointFiber.toEnd _ (t.val.val q ![d]) (γ q s) =
            γ q (ASDAdjoint.AdjointFiber.toEnd _ (v.val.val q ![d]) s) := the_actual_high_axis_criterion_and_core_action_share_one_quarter_turn.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualHighAxisCriterionAndCoreActionShareOneQuarterTurn
