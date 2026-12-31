import KnotHolonomy.ProofExecution20261113.OriginalTheSameUnweightedPlacementReceivesTheEntireSplitCircleAndItsRotation

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 35000000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Bundle
open OriginalASDPhysicalSmallGaugeAndCoulombSlice
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open private originalTensorReadout_bijective from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration

open private conjAdjointFiber conjAdjointTensor conjAdjointFiber_toEnd core_conjugation_and_bound from KnotHolonomy.ProofExecution20261113.OriginalASDNativeStabilizerActsOnItsWeightedHighChart

namespace KnotHolonomy.ProofExecution20261113.OriginalOneAndTheSameQuarterTurnCarriesEveryActualInputCore

universe u

theorem one_and_the_same_quarter_turn_carries_every_actual_input_core :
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
      ∃ readAh : Ah → ASDAdjoint.CovariantTensor E 1,
        (∀ x, ASDDomains.PhysicalRealization E S.adjoint S.atlas g μ Aref.val.val Dref
          1 m φ (encAh x) (readAh x)) ∧
        (∀ w : ℂ, ‖w‖ = 1 → ∀ x, ∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
          ASDAdjoint.AdjointFiber.toEnd _ (readAh (ρ w x) q ![v]) s =
            (δ w).val.1.map q
              (ASDAdjoint.AdjointFiber.toEnd _ (readAh x q ![v]) (((δ w).val.1.map q).symm s))) ∧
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
  obtain ⟨δ, ρ, hcont, hprod, hδ, hw, hequiv, hturn, readAh, hReal, hconj⟩ :=
    @OriginalTheSameUnweightedPlacementReceivesTheEntireSplitCircleAndItsRotation.the_same_unweighted_placement_receives_the_entire_split_circle_and_its_rotation
      K disk ν omega S hGeom hTan hAdj hEnd hAb hWeight a U n L e hN hpar b hrep hA
      J hAct Ah hX encAh hEnc incl hPlace q₀ hm
  refine ⟨δ, ρ, hcont, hprod, hδ, ?_⟩
  intro w₀
  refine ⟨hw, ?_⟩
  intro R₁
  refine ⟨hequiv, hturn, readAh, hReal, hconj, ?_⟩
  intro Core jt γ
  let basis := ASDDomains.coefficientBasis
  let phys := fun (t : Core) => (fun q => φ q • t.val.val q : ASDAdjoint.CovariantTensor E 1)
  let T := fun (x : Ah) (q : P) (v : Tan q) =>
    ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q) (readAh x q ![v])
  have hConj (x : Ah) :
      ∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
        T (R₁ x) q v s = γ q (T x q v ((γ q).symm s)) :=
    hconj w₀ hw x
  have hread {p : ℕ} (D : ASDAdjoint.CovariantTensor E p) (q : P) :
      CovariantWeakSobolev.weightedTensor ad g basis (fun _ => 1) D q =
        CFCMetricReadout.originalTensorReadout (V := Adj) (p := p) ad g q basis (D q) := by
    apply PiLp.ext
    intro i
    simp only [CovariantWeakSobolev.weightedTensor,
      CFCMetricReadout.originalTensorReadout_full_value, one_mul]
    rfl
  have hEq (x y : Ah) (heq : ∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
      T x q v s = T y q v s) : x = y := by
    apply encAh.injective
    apply AdjointZeroJetFaithfulness.zeroJet_injective E S.adjoint S.atlas g μ Aref.val.val Dref 1 m
      hGeom.volume
    change (encAh x).val.ofLp 0 = (encAh y).val.ofLp 0
    apply Lp.ext
    filter_upwards [heq, hReal x, hReal y] with q hq hx hy
    have hr : readAh x q = readAh y q := by
      apply ContinuousMultilinearMap.ext
      intro f
      have hf : f = ![f 0] := by funext i; fin_cases i; rfl
      rw [hf]
      apply Subtype.ext
      apply (ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)).injective
      apply ContinuousLinearMap.ext
      exact hq (f 0)
    change CovariantWeakSobolev.weightedTensor ad g basis (fun _ => 1) (readAh x) q =
      φ q • (encAh x).val.ofLp 0 q at hx
    change CovariantWeakSobolev.weightedTensor ad g basis (fun _ => 1) (readAh y) q =
      φ q • (encAh y).val.ofLp 0 q at hy
    have hφ : φ q ≠ 0 := (hWeight.1.2.1 q).1.ne'
    apply smul_right_injective _ hφ
    dsimp only
    rw [← hx, ← hy, hread (readAh x) q,
      hread (readAh y) q, hr]
  let Tensor := ASDAdjoint.CovariantTensor E
  let V := ASDAdjoint.Fiber E
  let Phys := ASDDomains.PhysicalRealization E S.adjoint S.atlas g μ Aref.val.val Dref 1 m φ
  let Val (p : ℕ) := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p 0
  let readLin (p : ℕ) (q : P) :=
    CFCMetricReadout.originalTensorReadout (V := V) (p := p) ad g q basis
  let coeff {p : ℕ} (T : Tensor p) := CovariantWeakSobolev.weightedTensor ad g basis (fun _ => 1) T
  have coeff_eq {p : ℕ} (T : Tensor p) (q : P) : coeff T q = readLin p q (T q) :=
    hread T q
  have jet_zero {p : ℕ} (T : Tensor p) (q : P) :
      CovariantSobolev.weightedJet ad g Dref.val basis (fun _ => 1) T 0 q = coeff T q := by
    apply PiLp.ext
    intro i
    simp only [coeff, CovariantSobolev.weightedJet, CovariantWeakSobolev.weightedTensor, one_mul]
    change CovariantSobolev.metricFiberCoefficient ad basis q
        (T q (fun j => FiberBundle.extend (Model 4) (CovariantSobolev.metricFrame g q (i.1 j)) q)) i.2 =
      CovariantSobolev.metricFiberCoefficient ad basis q
        (T q (fun j => CovariantSobolev.metricFrame g q (i.1 j))) i.2
    simp only [FiberBundle.extend_apply_self]
  have nativeClosure : (Ah : Set _) = closure (Set.range jt) := hX
  let core (v : Core) : Ah := ⟨jt v, by
    change jt v ∈ (Ah : Set _)
    rw [nativeClosure]
    exact subset_closure (mem_range_self v)⟩
  have physCore (v : Core) : Phys (encAh (core v)) (phys v) := by
    have hread : (fun q => (jt v).ofLp 0 q) =ᵐ[μ]
      CovariantSobolev.weightedJet ad g Dref.val basis (fun _ => 1) v.val.val 0 :=
      (v.val.property.2 0).coeFn_toLp
    change coeff (phys v) =ᵐ[μ] (fun q => φ q • (encAh (core v)).val.ofLp 0 q)
    rw [hEnc]
    filter_upwards [hread] with q hq
    have hh := hq.trans ((jet_zero v.val.val q).trans (coeff_eq v.val.val q))
    calc
      coeff (phys v) q = readLin 1 q (φ q • v.val.val q) := coeff_eq (phys v) q
      _ = φ q • readLin 1 q (v.val.val q) := map_smul (readLin 1 q) _ _
      _ = φ q • (jt v).ofLp 0 q := congrArg (fun z : Val 1 => φ q • z) hh.symm
  have readCore (v : Core) : ∀ᵐ q ∂μ, readAh (core v) q = phys v q := by
    have hh := (hReal (core v)).trans (physCore v).symm
    filter_upwards [hh] with q hq
    exact (originalTensorReadout_bijective E S.adjoint g q 1).1
      ((coeff_eq (readAh (core v)) q).symm.trans (hq.trans (coeff_eq (phys v) q)))
  let H := S.endGeometry
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  -- Both gauge representatives have the same pointwise formula in J.
  obtain ⟨δ₀,hδ₀⟩ :=
    @KnotHolonomy.ProofExecution20261113.OriginalSplitCircleEntersItsActualWeightedGaugeStabilizer.the_original_split_circle_stabilizes_its_same_actual_gauge_class_with_exact_center
      K disk ν omega S hGeom hTan hAdj hEnd hAb hWeight a U n L e hN hpar b hrep hA J hAct
  obtain ⟨u,hu⟩ := (hδ₀ w₀ hw).1
  let γ₀ := ASDWeightedGauge.ContinuousGauge.ofSmooth E u.val
  have hu₀ : (δ₀ w₀).val.1 = γ₀ := congrArg Prod.fst hu
  have haxis (q : P) (s : E.Fiber q) : γ₀.map q s = γ q s := by
    rw [← hu₀]
    exact ((hδ₀ w₀ hw).2.2.1 q s).trans ((hδ w₀ hw).1 q s).symm
  obtain ⟨_,_,hcore⟩ := core_conjugation_and_bound S hGeom hTan hAdj hEnd q₀
  let op (v : Core) (q : P) (d : Tan q) :=
    ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q) (v.val.val q ![d])
  have readOp (v : Core) : ∀ᵐ q ∂μ, ∀ (d : Tan q) (s : E.Fiber q),
      T (core v) q d s = φ q • op v q d s := by
    filter_upwards [readCore v] with q hq
    intro d s
    dsimp only [T]
    rw [hq]
    change ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q) (φ q • v.val.val q ![d]) s = _
    rw [map_smul,_root_.smul_apply]
  intro v x hx
  have hxv : x = core v := Subtype.ext hx
  subst x
  obtain ⟨t, ht, _⟩ := hcore u v
  have hslot (q : P) (d : Tan q) (s : E.Fiber q) :
      op t q d (γ q s) = γ q (op v q d s) := by
    change ASDAdjoint.AdjointFiber.toEnd _ (t.val.val q ![d]) (γ q s) = _
    rw [ht, ← haxis q s]
    change ASDAdjoint.AdjointFiber.toEnd _ (conjAdjointFiber E γ₀ q (v.val.val q ![d]))
      (γ₀.map q s) = _
    rw [conjAdjointFiber_toEnd, ContinuousLinearEquiv.symm_apply_apply, haxis]
    rfl
  have htR : core t = R₁ (core v) := by
    apply hEq
    filter_upwards [readOp t, readOp v, hConj (core v)] with q ht' hv hi
    intro d s
    obtain ⟨r, rfl⟩ := (γ q).surjective s
    rw [hi, ContinuousLinearEquiv.symm_apply_apply, ht', hv, hslot]
    exact (((γ q).toContinuousLinearMap.restrictScalars ℝ).map_smul (φ q) (op v q d r)).symm
  exact ⟨t, congrArg (fun z : Ah => z.val) htR.symm, hslot⟩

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
      ∃ readAh : Ah → ASDAdjoint.CovariantTensor E 1,
        (∀ x, ASDDomains.PhysicalRealization E S.adjoint S.atlas g μ Aref.val.val Dref
          1 m φ (encAh x) (readAh x)) ∧
        (∀ w : ℂ, ‖w‖ = 1 → ∀ x, ∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
          ASDAdjoint.AdjointFiber.toEnd _ (readAh (ρ w x) q ![v]) s =
            (δ w).val.1.map q
              (ASDAdjoint.AdjointFiber.toEnd _ (readAh x q ![v]) (((δ w).val.1.map q).symm s))) ∧
        let Core := ASDLinearization.InputCore E S.adjoint S.atlas g μ Aref Dref m
        let jt := ASDDomains.jetMap E S.adjoint S.atlas g μ Aref.val.val Dref 1 m
        let γ := (δ w₀).val.1.map
        ∀ (v : Core) (x : Ah), x.val = jt v → ∃ t : Core, (R₁ x).val = jt t ∧
          ∀ (q : P) (d : Tan q) (s : E.Fiber q),
            ASDAdjoint.AdjointFiber.toEnd _ (t.val.val q ![d]) (γ q s) =
              γ q (ASDAdjoint.AdjointFiber.toEnd _ (v.val.val q ![d]) s) := one_and_the_same_quarter_turn_carries_every_actual_input_core.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneAndTheSameQuarterTurnCarriesEveryActualInputCore
