import KnotHolonomy.ProofExecution20261113.OriginalSplitCircleEntersItsActualWeightedGaugeStabilizer
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeStabilizerActsOnItsWeightedHighChart
import KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness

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
open private gauge_conjugation_equiv stabilizer_action_on_chart_intertwines from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeStabilizerActsOnItsWeightedHighChart

namespace KnotHolonomy.ProofExecution20261113.OriginalSplitCircleActsOnItsActualWeightedChart
universe u

/-- On the two actual summands the Cartan generator squares to minus identity. -/
private theorem axisSquare {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (p : V → V) (hp : ∀ s, p (p s) = p s) (Z : V →L[ℂ] V)
    (hZ : ∀ s, Z s = Complex.I • ((2 : ℂ) • p s - s)) :
    ∀ s, Z (Z s) = -s := by
  intro s
  have haux : Z ((2 : ℂ) • p s - s) = Complex.I • s := by
    rw [map_sub, map_smul, hZ (p s), hp, hZ s]
    all_goals module
  rw [hZ s, map_smul, haux, smul_smul, Complex.I_mul_I, neg_one_smul]

private theorem phaseProduct {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] (Z : V →L[ℝ] V) (hZ : ∀ s, Z (Z s) = -s)
    (G : ℂ → V ≃L[ℂ] V) (hG : ∀ w : ℂ, ‖w‖ = 1 → ∀ s, G w s = w.re • s + w.im • Z s)
    (w z : ℂ) (hw : ‖w‖ = 1) (hz : ‖z‖ = 1) (s : V) :
    G (w*z) s = G w (G z s) := by
  rw [hG (w*z) (by rw [norm_mul, hw, hz, mul_one]), hG w hw, hG z hz,
    Complex.mul_re, Complex.mul_im, map_add, map_smul, map_smul, hZ]
  all_goals module

private theorem phaseInverse {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] (Z : V →L[ℝ] V) (hZ : ∀ s, Z (Z s) = -s)
    (G : ℂ → V ≃L[ℂ] V) (hG : ∀ w : ℂ, ‖w‖ = 1 → ∀ s, G w s = w.re • s + w.im • Z s)
    (w : ℂ) (hw : ‖w‖ = 1) (s : V) :
    (G w).symm s = w.re • s - w.im • Z s := by
  have hstar : ‖star w‖ = 1 := by rw [norm_star, hw]
  have hone : w * star w = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hw]
    all_goals norm_num
  have hr : w.re • s - w.im • Z s = G (star w) s := by
    rw [hG (star w) hstar, Complex.star_def, Complex.conj_re, Complex.conj_im, neg_smul, sub_eq_add_neg]
  apply (G w).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, hr, ← phaseProduct Z hZ G hG w _ hw hstar, hone]
  simp only [hG 1 (norm_one), Complex.one_re, Complex.one_im, one_smul, zero_smul, add_zero]

private theorem auxiliaryUnit : ‖(⟨3 / 5, 4 / 5⟩ : ℂ)‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  change Real.sqrt ((3/5)*(3/5)+(4/5)*(4/5)) = 1
  rw [show (3/5:ℝ)*(3/5)+(4/5)*(4/5) = 1 by norm_num, Real.sqrt_one]

/-- A finite real interpolation recovers the whole conjugation polynomial.
It requires no continuity of any choice of a representative in the gauge jet. -/
private theorem threeConjugates {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] (Z : V →L[ℝ] V) (hZ : ∀ s, Z (Z s) = -s)
    (G : ℂ → V ≃L[ℂ] V) (hG : ∀ w : ℂ, ‖w‖ = 1 → ∀ s, G w s = w.re • s + w.im • Z s)
    (T : V →L[ℝ] V) (w : ℂ) (hw : ‖w‖ = 1) (s : V) :
    let c : ℂ := ⟨3/5,4/5⟩
    G w (T ((G w).symm s)) =
      (w.re ^ 2 - 3/4 * w.re * w.im) • G 1 (T ((G 1).symm s)) +
      (w.im ^ 2 - 4/3 * w.re * w.im) • G Complex.I (T ((G Complex.I).symm s)) +
      (25/12 * w.re * w.im) • G c (T ((G c).symm s)) := by
  intro c
  have hc : ‖c‖ = 1 := auxiliaryUnit
  have hrew (z : ℂ) (h : ‖z‖ = 1) :
      G z (T ((G z).symm s)) =
        z.re • (z.re • T s - z.im • T (Z s)) +
          z.im • (z.re • Z (T s) - z.im • Z (T (Z s))) := by
    rw [phaseInverse Z hZ G hG z h, hG z h, map_sub, map_smul, map_smul,
      map_sub, map_smul, map_smul]
  rw [hrew w hw, hrew 1 norm_one, hrew Complex.I Complex.norm_I, hrew c hc]
  simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    show c.re = 3/5 from rfl, show c.im = 4/5 from rfl, one_smul, zero_smul,
    sub_zero, zero_sub, add_zero, zero_add, map_neg]
  all_goals module

theorem the_same_original_split_circle_acts_continuously_on_its_actual_weighted_chart :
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
    let basis := ASDDomains.coefficientBasis
    let Adj := ASDAdjoint.Fiber E
    let Read := fun (q : P) => CFCMetricReadout.originalTensorReadout (p := 0) (V := Adj) ad g q basis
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
    ∀ (encAh : Ah ≃ₜ ASDDomains.Sobolev E S.adjoint S.atlas g μ Aref.val.val Dref 1 m)
      (readAh : Ah → ASDAdjoint.CovariantTensor E 1) (incl : Ah → S.Configuration),
    (∀ x, (encAh x).val = x.val) →
    (∀ x, ASDDomains.PhysicalRealization E S.adjoint S.atlas g μ Aref.val.val Dref 1 m φ (encAh x) (readAh x)) →
    (∀ x, ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m (incl x) (b + readAh x)) →
    ∃ (δ : ℂ → S.Gauge) (ρ : ℂ → Ah →L[ℝ] Ah),
      Continuous (fun p : Circle × Ah => ρ p.1 p.2) ∧
      (∀ w v : Circle, ∀ x, ρ (w * v : Circle) x = ρ w (ρ v x)) ∧
      ∀ w : ℂ, ‖w‖ = 1 →
      (∀ (q : P) (s : E.Fiber q), (δ w).val.1.map q s =
        w.re • s + w.im • ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s) ∧
      inter (δ w) a.val a.val ∧
      (central (δ w) ↔ w = 1 ∨ w = -1) ∧
      (∀ x, inter (δ w) (incl x) (incl (ρ w x))) ∧
      (∀ x, ∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (readAh (ρ w x) q ![v]) s =
          (δ w).val.1.map q
            (ASDAdjoint.AdjointFiber.toEnd _ (readAh x q ![v]) (((δ w).val.1.map q).symm s))) := by
  classical
  intro K disk ν omega S hGeom G P μ E g m φ Dref Aref ad basis Adj Read Tan TanMap
    fixedTan hTan AdjMap hAdj hEnd hAb hWeight a U n L e pr hN hpar b hrep hA
    inter central J hAct Ah hX encAh readAh incl hEnc hReal hIncl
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
  have hn : Nonempty P := by
    obtain ⟨y⟩ := KnotHolonomy.Family.KnotComplement.complement_nonempty
      (ASDGeometry.endKnot (K := K) false)
    let z : UnitS3 × Completion.PositiveTime := ⟨y.val,⟨2,by change (0 : ℝ) < 2; norm_num⟩⟩
    refine ⟨⟨Completion.innerOpenEnd disk z,?_⟩⟩
    change Completion.innerOpenEnd disk z ∉ Set.range (Completion.surfaceMap disk)
    intro hz
    change z ∈ Completion.innerOpenEnd disk ⁻¹' Set.range (Completion.surfaceMap disk) at hz
    rw [G.innerOpenEnd_surface_preimage] at hz
    exact y.property hz
  obtain ⟨q₀⟩ := hn
  let H := S.endGeometry
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  obtain ⟨δ,hδ⟩ :=
    @KnotHolonomy.ProofExecution20261113.OriginalSplitCircleEntersItsActualWeightedGaugeStabilizer.the_original_split_circle_stabilizes_its_same_actual_gauge_class_with_exact_center
      K disk ν omega S hGeom hTan hAdj hEnd hAb hWeight a U n L e hN hpar b hrep hA J hAct
  obtain ⟨tabAll,hTabZero⟩ := gauge_conjugation_equiv S hGeom hTan hAdj hEnd q₀ Ah hX
  have hStab := stabilizer_action_on_chart_intertwines S Ah a b hrep encAh readAh incl tabAll
    hEnc hReal hIncl hTabZero
  let ρ : ℂ → Ah →L[ℝ] Ah := fun w => (tabAll (δ w)).toContinuousLinearMap
  let Z := fun q : P => ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q) (J q 0)
  let γ := fun (q : P) (w : ℂ) => (δ w).val.1.map q
  have hZ (q : P) : ∀ s, Z q (Z q s) = -s := by
    refine axisSquare (fun s : E.Fiber q => show E.Fiber q from pr q.val s) ?_
      (ASDAdjoint.AdjointFiber.toEnd _ (J q 0)) (hAct q)
    intro s
    simp only [pr,ContinuousLinearEquiv.symm_apply_apply]
  have hγ (q : P) (w : ℂ) (hw : ‖w‖ = 1) (s : E.Fiber q) :
      γ q w s = w.re • s + w.im • Z q s :=
    (hδ w hw).2.2.1 q s
  let T := fun (x : Ah) (q : P) (v : Tan q) =>
    ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q) (readAh x q ![v])
  have hConj (w : ℂ) (hw : ‖w‖ = 1) (x : Ah) :
      ∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
        T (ρ w x) q v s = γ q w (T x q v ((γ q w).symm s)) :=
    hStab.1 ⟨δ w,(hδ w hw).2.2.2.1⟩ x
  have hR (x : Ah) : ∀ᵐ q ∂μ,
      CFCMetricReadout.originalTensorReadout (V := Adj) (p := 1) ad g q basis
        (readAh x q) = φ q • x.val.ofLp 0 q := by
    filter_upwards [hReal x] with q hq
    change CovariantWeakSobolev.weightedTensor ad g basis (fun _ => 1) (readAh x) q =
      φ q • (encAh x).val.ofLp 0 q at hq
    have hr : CovariantWeakSobolev.weightedTensor ad g basis (fun _ => 1) (readAh x) q =
        CFCMetricReadout.originalTensorReadout (V := Adj) (p := 1) ad g q basis
          (readAh x q) := by
      apply PiLp.ext
      intro i
      simp only [CovariantWeakSobolev.weightedTensor, CFCMetricReadout.originalTensorReadout_full_value,
        one_mul]
      rfl
    rw [hr, hEnc] at hq
    exact hq
  -- Pass from the same a.e. point evaluations back to the entire original high space.
  have hLift (t x y z : Ah) (l d r : ℝ)
      (hh : ∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
        T t q v s = l • T x q v s + d • T y q v s + r • T z q v s) :
      t = l • x + d • y + r • z := by
    apply encAh.injective
    apply AdjointZeroJetFaithfulness.zeroJet_injective E S.adjoint S.atlas g μ Aref.val.val Dref 1 m
      hGeom.volume
    change (encAh t).val.ofLp 0 = (encAh (l • x + d • y + r • z)).val.ofLp 0
    rw [hEnc,hEnc]
    change t.val.ofLp 0 =
      l • x.val.ofLp 0 + d • y.val.ofLp 0 + r • z.val.ofLp 0
    apply Lp.ext
    filter_upwards [hh, hR t, hR x, hR y, hR z,
      Lp.coeFn_add (l • x.val.ofLp 0 + d • y.val.ofLp 0) (r • z.val.ofLp 0),
      Lp.coeFn_add (l • x.val.ofLp 0) (d • y.val.ofLp 0),
      Lp.coeFn_smul l (x.val.ofLp 0), Lp.coeFn_smul d (y.val.ofLp 0), Lp.coeFn_smul r (z.val.ofLp 0)]
      with q ht hrt hrx hry hrz habc hab hl hd hr
    have hTensor : readAh t q = l • readAh x q + d • readAh y q + r • readAh z q := by
      apply ContinuousMultilinearMap.ext
      intro f
      have hf : f = ![f 0] := by funext i; fin_cases i; rfl
      rw [hf]
      apply Subtype.ext
      apply (ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)).injective
      apply ContinuousLinearMap.ext
      intro s
      let I := ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)
      change I (readAh t q ![f 0]) s =
        I (l • readAh x q ![f 0] + d • readAh y q ![f 0] + r • readAh z q ![f 0]) s
      simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
      exact ht (f 0) s
    rw [habc, Pi.add_apply, hab, Pi.add_apply, hl, hd, hr,
      Pi.smul_apply, Pi.smul_apply, Pi.smul_apply]
    change CFCMetricReadout.originalTensorReadout (V := Adj) (p := 1) ad g q basis
      (readAh t q) = φ q • t.val.ofLp 0 q at hrt
    change CFCMetricReadout.originalTensorReadout (V := Adj) (p := 1) ad g q basis
      (readAh x q) = φ q • x.val.ofLp 0 q at hrx
    change CFCMetricReadout.originalTensorReadout (V := Adj) (p := 1) ad g q basis
      (readAh y q) = φ q • y.val.ofLp 0 q at hry
    change CFCMetricReadout.originalTensorReadout (V := Adj) (p := 1) ad g q basis
      (readAh z q) = φ q • z.val.ofLp 0 q at hrz
    erw [hTensor, map_add, map_add, map_smul, map_smul, map_smul, hrx, hry, hrz] at hrt
    have hnq : φ q ≠ 0 := (hWeight.1.2.1 q).1.ne'
    apply smul_right_injective _ hnq
    dsimp only
    rw [smul_add, smul_add, smul_comm (φ q) l, smul_comm (φ q) d, smul_comm (φ q) r]
    exact hrt.symm
  have hProduct (w v : Circle) (x : Ah) : ρ (w * v : Circle) x = ρ w (ρ v x) := by
    suffices h : ρ (w * v : Circle) x =
        (1 : ℝ) • ρ w (ρ v x) + (0 : ℝ) • x + (0 : ℝ) • x by simpa using h
    apply hLift
    filter_upwards [hConj (w*v : Circle) (Circle.norm_coe _) x,
      hConj w (Circle.norm_coe w) (ρ v x), hConj v (Circle.norm_coe v) x] with q hwv hw hv
    intro d t
    rw [hwv, hw, hv, one_smul, zero_smul, add_zero, add_zero]
    have hMul (s : E.Fiber q) :
        γ q (w * v : Circle) s = γ q w (γ q v s) :=
      phaseProduct (Z q) (hZ q) (γ q) (hγ q) w v (Circle.norm_coe _) (Circle.norm_coe _) s
    have hinv : (γ q (w * v : Circle)).symm t = (γ q v).symm ((γ q w).symm t) := by
      apply (γ q (w * v : Circle)).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, hMul,
        ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    rw [hinv, hMul]
  have hContinuous : Continuous (fun p : Circle × Ah => ρ p.1 p.2) := by
    let c : ℂ := ⟨3/5,4/5⟩
    let re : Circle × Ah → ℝ := fun p => (p.1 : ℂ).re
    let im : Circle × Ah → ℝ := fun p => (p.1 : ℂ).im
    have hRe : Continuous re := Complex.continuous_re.comp (continuous_subtype_val.comp continuous_fst)
    have hIm : Continuous im := Complex.continuous_im.comp (continuous_subtype_val.comp continuous_fst)
    have h : (fun p : Circle × Ah => ρ p.1 p.2) = fun p =>
        (re p ^ 2 - 3/4 * re p * im p) • ρ 1 p.2 +
        (im p ^ 2 - 4/3 * re p * im p) • ρ Complex.I p.2 +
        (25/12 * re p * im p) • ρ c p.2 := by
      funext p
      apply hLift
      filter_upwards [hConj p.1 (Circle.norm_coe _) p.2, hConj 1 norm_one p.2,
        hConj Complex.I Complex.norm_I p.2, hConj c auxiliaryUnit p.2] with q hw h1 hi hc
      intro v s
      rw [hw,h1,hi,hc]
      exact threeConjugates (Z q) (hZ q) (γ q) (hγ q) (T p.2 q v) p.1 (Circle.norm_coe _) s
    rw [h]
    have heval (w : ℂ) : Continuous (fun p : Circle × Ah => ρ w p.2) :=
      (ρ w).continuous.comp continuous_snd
    have hmix (c : ℝ) : Continuous (fun p => c * re p * im p) :=
      (continuous_const.mul hRe).mul hIm
    exact ((((hRe.pow 2).sub (hmix (3/4))).smul (heval 1)).add
      (((hIm.pow 2).sub (hmix (4/3))).smul (heval Complex.I))).add
      ((hmix (25/12)).smul (heval c))
  refine ⟨δ,ρ,hContinuous,hProduct,?_⟩
  intro w hw
  obtain ⟨_,_,hphase,hfix,hcenter⟩ := hδ w hw
  exact ⟨hphase,hfix,hcenter,hStab.2 ⟨δ w,hfix⟩,hConj w hw⟩

end KnotHolonomy.ProofExecution20261113.OriginalSplitCircleActsOnItsActualWeightedChart
