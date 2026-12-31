import KnotHolonomy.ProofExecution20261113.OriginalSplitCircleActsOnItsActualWeightedChart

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
open OriginalSplitCircleActsOnItsActualWeightedChart
open private axisSquare phaseInverse from KnotHolonomy.ProofExecution20261113.OriginalSplitCircleActsOnItsActualWeightedChart

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalCircleAlreadyDeterminesEveryHighAxisAndNormalRead

universe u

private theorem quarterParameters :
    let a := (Real.sqrt 2)⁻¹
    let c : ℂ := ⟨a,a⟩
    ‖c‖ = 1 ∧ c * c = Complex.I ∧ a * a = 1 / 2 := by
  intro a c
  have ha : a * a = 1 / 2 := by
    dsimp only [a]
    rw [← pow_two, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  refine ⟨?_, ?_, ha⟩
  · rw [Complex.norm_def, Complex.normSq_apply]
    change Real.sqrt (a * a + a * a) = 1
    rw [ha, show (1/2:ℝ) + 1/2 = 1 by norm_num, Real.sqrt_one]
  · apply Complex.ext
    · change a * a - a * a = 0
      exact sub_self _
    · change a * a + a * a = 1
      rw [ha]
      norm_num

private theorem conjugatePolynomial {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] (Z : V →L[ℝ] V) (hZ : ∀ s, Z (Z s) = -s)
    (G : ℂ → V ≃L[ℂ] V) (hG : ∀ w : ℂ, ‖w‖ = 1 → ∀ s, G w s = w.re • s + w.im • Z s)
    (T : V →L[ℝ] V) (w : ℂ) (hw : ‖w‖ = 1) (s : V) :
    G w (T ((G w).symm s)) =
      w.re ^ 2 • T s - w.im ^ 2 • Z (T (Z s)) +
        (w.re * w.im) • (Z (T s) - T (Z s)) := by
  rw [phaseInverse Z hZ G hG w hw, hG w hw, map_sub, map_smul, map_smul,
    map_sub, map_smul, map_smul]
  all_goals module

private theorem quarterInterpolation {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] (Z : V →L[ℝ] V) (hZ : ∀ s, Z (Z s) = -s)
    (G : ℂ → V ≃L[ℂ] V) (hG : ∀ w : ℂ, ‖w‖ = 1 → ∀ s, G w s = w.re • s + w.im • Z s)
    (T : V →L[ℝ] V) (w : ℂ) (hw : ‖w‖ = 1) (s : V) :
    let a := (Real.sqrt 2)⁻¹
    let c : ℂ := ⟨a,a⟩
    G w (T ((G w).symm s)) =
      (w.re ^ 2 - w.re * w.im) • T s +
      (w.im ^ 2 - w.re * w.im) • G Complex.I (T ((G Complex.I).symm s)) +
      (2 * w.re * w.im) • G c (T ((G c).symm s)) := by
  intro a c
  have hc : ‖c‖ = 1 := quarterParameters.1
  have ha : a * a = 1 / 2 := quarterParameters.2.2
  have he := conjugatePolynomial Z hZ G hG T
  rw [he w hw s, he Complex.I Complex.norm_I s, he c hc s]
  simp only [Complex.I_re, Complex.I_im, show c.re = a from rfl, show c.im = a from rfl,
    pow_two, ha, zero_mul, one_mul, zero_smul, one_smul, add_zero, zero_sub]
  all_goals module

private theorem axisCriterion {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] (Z : V →L[ℝ] V)
    (G : ℂ → V ≃L[ℂ] V) (hG : ∀ w : ℂ, ‖w‖ = 1 → ∀ s, G w s = w.re • s + w.im • Z s)
    (T : V →L[ℝ] V) :
    (∀ s, G Complex.I (T ((G Complex.I).symm s)) = T s) ↔
      ∀ s, Z (T s) = T (Z s) := by
  have hi (s : V) : G Complex.I s = Z s := by
    rw [hG Complex.I Complex.norm_I, Complex.I_re, Complex.I_im, zero_smul, one_smul, zero_add]
  constructor
  · intro h s
    have e := h (G Complex.I s)
    rw [ContinuousLinearEquiv.symm_apply_apply, hi, hi] at e
    exact e
  · intro h s
    rw [hi, h, ← hi ((G Complex.I).symm s), ContinuousLinearEquiv.apply_symm_apply]

theorem one_physical_circle_already_determines_every_high_axis_and_normal_read :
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
    let Tan := TangentSpace (𝓡 4) (M := P)
    S.EndWeightConditions (fun _ => True) →
    ∀ (n : ASDSectors.IntegerClass disk)
      (L : ASDSectors.LineSector.{u} disk G (fun p => -n p))
      (e : ASDSectors.SplitBundleIso G L.toFramedLine E),
    let pr := fun (q : Completion.Ambient disk) (w : E.AmbientFiber q) =>
      e.val q (((e.val q).symm w).1, 0)
    ∀ J : ASDAdjoint.CovariantTensor E 0,
    (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from pr q.val w) - w)) →
    ∀ Ah : Submodule ℝ (ASDLinearization.SourceSpace μ m),
    (Ah : Set _) = ASDLinearization.SourceSet E S.adjoint S.atlas g μ Aref Dref m →
    ∀ (encAh : Ah ≃ₜ ASDDomains.Sobolev E S.adjoint S.atlas g μ Aref.val.val Dref 1 m)
      (readAh : Ah → ASDAdjoint.CovariantTensor E 1),
    (∀ x, (encAh x).val = x.val) →
    (∀ x, ASDDomains.PhysicalRealization E S.adjoint S.atlas g μ Aref.val.val Dref 1 m φ (encAh x) (readAh x)) →
    ∀ (δ : ℂ → S.Gauge) (ρ : ℂ → Ah →L[ℝ] Ah),
    (∀ w : ℂ, ‖w‖ = 1 →
      (∀ (q : P) (s : E.Fiber q), (δ w).val.1.map q s =
        w.re • s + w.im • ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s)) →
    (∀ w : ℂ, ‖w‖ = 1 →
      (∀ x, ∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (readAh (ρ w x) q ![v]) s =
          (δ w).val.1.map q
            (ASDAdjoint.AdjointFiber.toEnd _ (readAh x q ![v]) (((δ w).val.1.map q).symm s)))) →
    let w₀ : ℂ := ⟨(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹⟩
    let R := ρ w₀
    ‖w₀‖ = 1 ∧ w₀ * w₀ = Complex.I ∧ (∀ x, ρ (-1) x = x) ∧
    (∀ x, ρ Complex.I x = x ↔
      ∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (J q 0)
          (ASDAdjoint.AdjointFiber.toEnd _ (readAh x q ![v]) s) =
        ASDAdjoint.AdjointFiber.toEnd _ (readAh x q ![v])
          (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s)) ∧
    ∀ w : ℂ, ‖w‖ = 1 → ∀ x, ρ w x =
      (w.re ^ 2 - w.re * w.im) • x +
      (w.im ^ 2 - w.re * w.im) • ρ Complex.I x +
      (2 * w.re * w.im) • R x := by
  classical
  intro K disk ν omega S hGeom G P μ E g m φ Dref Aref Tan hWeight
    n L e pr J hAct Ah hX encAh readAh hEnc hReal δ ρ hδ hPhysical w₀ R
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
  let ad := ASDAdjoint.AdjointModel
  let basis := ASDDomains.coefficientBasis
  let Adj := ASDAdjoint.Fiber E
  let Z := fun q : P => ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q) (J q 0)
  let γ := fun (q : P) (w : ℂ) => (δ w).val.1.map q
  have hZ (q : P) : ∀ s, Z q (Z q s) = -s := by
    refine axisSquare (fun s : E.Fiber q => show E.Fiber q from pr q.val s) ?_
      (ASDAdjoint.AdjointFiber.toEnd _ (J q 0)) (hAct q)
    intro s
    simp only [pr,ContinuousLinearEquiv.symm_apply_apply]
  have hγ (q : P) (w : ℂ) (hw : ‖w‖ = 1) (s : E.Fiber q) :
      γ q w s = w.re • s + w.im • Z q s :=
    hδ w hw q s
  let T := fun (x : Ah) (q : P) (v : Tan q) =>
    ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q) (readAh x q ![v])
  have hConj (w : ℂ) (hw : ‖w‖ = 1) (x : Ah) :
      ∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
        T (ρ w x) q v s = γ q w (T x q v ((γ q w).symm s)) :=
    hPhysical w hw x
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
      simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply]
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
  have hw₀ : ‖w₀‖ = 1 := quarterParameters.1
  have hFormula (w : ℂ) (hw : ‖w‖ = 1) (x : Ah) :
      ρ w x = (w.re ^ 2 - w.re * w.im) • x +
        (w.im ^ 2 - w.re * w.im) • ρ Complex.I x +
        (2 * w.re * w.im) • R x := by
    apply hLift
    filter_upwards [hConj w hw x, hConj Complex.I Complex.norm_I x, hConj w₀ hw₀ x]
      with q hwq hiq hcq
    intro v s
    change T (ρ w x) q v s = (w.re ^ 2 - w.re * w.im) • T x q v s +
      (w.im ^ 2 - w.re * w.im) • T (ρ Complex.I x) q v s +
      (2 * w.re * w.im) • T (ρ w₀ x) q v s
    rw [hwq, hiq, hcq]
    exact quarterInterpolation (Z q) (hZ q) (γ q) (hγ q) (T x q v) w hw s
  refine ⟨hw₀, quarterParameters.2.1, ?_, ?_, hFormula⟩
  · intro x
    have hm := hFormula (-1) (by rw [norm_neg, norm_one]) x
    simpa [Complex.neg_re, Complex.neg_im] using hm
  · intro x
    constructor
    · intro hx
      have hi := hConj Complex.I Complex.norm_I x
      rw [hx] at hi
      filter_upwards [hi] with q hq
      intro v
      exact (axisCriterion (Z q) (γ q) (hγ q) (T x q v)).mp (fun s => (hq v s).symm)
    · intro hx
      suffices h : ρ Complex.I x = (1 : ℝ) • x + (0 : ℝ) • x + (0 : ℝ) • x by
        simpa using h
      apply hLift
      filter_upwards [hConj Complex.I Complex.norm_I x, hx] with q hq hcomm
      intro v s
      rw [hq, one_smul, zero_smul, add_zero, add_zero]
      exact (axisCriterion (Z q) (γ q) (hγ q) (T x q v)).mpr (hcomm v) s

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
    let Tan := TangentSpace (𝓡 4) (M := P)
    S.EndWeightConditions (fun _ => True) →
    ∀ (n : ASDSectors.IntegerClass disk)
      (L : ASDSectors.LineSector.{u} disk G (fun p => -n p))
      (e : ASDSectors.SplitBundleIso G L.toFramedLine E),
    let pr := fun (q : Completion.Ambient disk) (w : E.AmbientFiber q) =>
      e.val q (((e.val q).symm w).1, 0)
    ∀ J : ASDAdjoint.CovariantTensor E 0,
    (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from pr q.val w) - w)) →
    ∀ Ah : Submodule ℝ (ASDLinearization.SourceSpace μ m),
    (Ah : Set _) = ASDLinearization.SourceSet E S.adjoint S.atlas g μ Aref Dref m →
    ∀ (encAh : Ah ≃ₜ ASDDomains.Sobolev E S.adjoint S.atlas g μ Aref.val.val Dref 1 m)
      (readAh : Ah → ASDAdjoint.CovariantTensor E 1),
    (∀ x, (encAh x).val = x.val) →
    (∀ x, ASDDomains.PhysicalRealization E S.adjoint S.atlas g μ Aref.val.val Dref 1 m φ (encAh x) (readAh x)) →
    ∀ (δ : ℂ → S.Gauge) (ρ : ℂ → Ah →L[ℝ] Ah),
    (∀ w : ℂ, ‖w‖ = 1 →
      (∀ (q : P) (s : E.Fiber q), (δ w).val.1.map q s =
        w.re • s + w.im • ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s)) →
    (∀ w : ℂ, ‖w‖ = 1 →
      (∀ x, ∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (readAh (ρ w x) q ![v]) s =
          (δ w).val.1.map q
            (ASDAdjoint.AdjointFiber.toEnd _ (readAh x q ![v]) (((δ w).val.1.map q).symm s)))) →
    let w₀ : ℂ := ⟨(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹⟩
    let R := ρ w₀
    ‖w₀‖ = 1 ∧ w₀ * w₀ = Complex.I ∧ (∀ x, ρ (-1) x = x) ∧
    (∀ x, ρ Complex.I x = x ↔
      ∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (J q 0)
          (ASDAdjoint.AdjointFiber.toEnd _ (readAh x q ![v]) s) =
        ASDAdjoint.AdjointFiber.toEnd _ (readAh x q ![v])
          (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s)) ∧
    ∀ w : ℂ, ‖w‖ = 1 → ∀ x, ρ w x =
      (w.re ^ 2 - w.re * w.im) • x +
      (w.im ^ 2 - w.re * w.im) • ρ Complex.I x +
      (2 * w.re * w.im) • R x := one_physical_circle_already_determines_every_high_axis_and_normal_read.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalCircleAlreadyDeterminesEveryHighAxisAndNormalRead
