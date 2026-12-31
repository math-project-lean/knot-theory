import KnotHolonomy.ProofExecution20261113.OriginalASDCoreGraphEqualsItsSameWeakPhysicalEquation
import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryWeakCartanRowsGlueOnTheirNativeMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 12000000
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 340000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalZeroReadIsInvariantUnderItsActualGauge

universe u

private theorem pair_eta {V : Type*} (w : Fin 2 → V) : ![w 0, w 1] = w := by
  funext i
  fin_cases i <;> rfl

/-- The unitary conjugacy acts on the Frobenius norm of the actual adjoint fiber. -/
private theorem adjoint_norm_of_conjugacy {V : Type u}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [CompleteSpace V]
    (U : V ≃ₗᵢ[ℂ] V) (a b : ASDAdjoint.AdjointFiber V)
    (h : ∀ x : V, ASDAdjoint.AdjointFiber.toEnd V b (U x) =
      U (ASDAdjoint.AdjointFiber.toEnd V a x)) : ‖a‖ = ‖b‖ := by
  let A := ASDAdjoint.AdjointFiber.toEnd V a
  let B := ASDAdjoint.AdjointFiber.toEnd V b
  have hB : B = U.conjStarAlgEquiv A := by
    ext x
    simpa only [LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.conjStarAlgEquiv_apply_apply] using h (U.symm x)
  have hStar : (U.conjStarAlgEquiv A).adjoint = U.conjStarAlgEquiv A.adjoint := by
    simpa only [ContinuousLinearMap.star_eq_adjoint] using (map_star U.conjStarAlgEquiv A).symm
  have hComp : (U.conjStarAlgEquiv A).adjoint.comp (U.conjStarAlgEquiv A) =
      U.conjStarAlgEquiv (A.adjoint.comp A) := by
    rw [hStar]
    simpa only [ContinuousLinearMap.mul_def] using (map_mul U.conjStarAlgEquiv A.adjoint A).symm
  have hLin : (U.conjStarAlgEquiv (A.adjoint.comp A)).toLinearMap =
      U.toLinearEquiv.conj (A.adjoint.comp A).toLinearMap := by
    ext x
    rfl
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [ASDAdjoint.AdjointFiber.norm_sq_trace, ASDAdjoint.AdjointFiber.norm_sq_trace]
  change (1 / 2 : ℝ) * (LinearMap.trace ℂ V (A.adjoint.comp A).toLinearMap).re =
    (1 / 2 : ℝ) * (LinearMap.trace ℂ V (B.adjoint.comp B).toLinearMap).re
  rw [hB, hComp, hLin, LinearMap.trace_conj']

/-- Both conclusions use the same physical equation, measure and actual gauge witnesses. -/
theorem the_same_actual_selfdual_zero_read_norm_and_native_solution_are_gauge_invariant :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let H := S.endGeometry;
  let m := S.order;
  let TForm := ASDClosedGraph.TwoForm E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let inter := ASDWeightedGauge.Intertwines E H S.atlas g μ m J S.reference Dref S.nativeEnd (fun _ => 1);
  let gm := ASDWeightedGauge.gaugeMap E H S.atlas g μ Aref S.nativeEnd m;
  let represents := ASDClosedGraph.OriginalCurvatureRepresents E J S.atlas g μ S.reference Dref m;
  let weak := ASDClosedGraph.WeakASD E J S.atlas g μ S.reference Dref m (fun _ => 1);
  let conj := fun (u : S.Gauge) (Fa Fb : TForm) (q : P) =>
    ∀ (v w : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (Fb q ![v,w]) ((gm u).map q s) =
        (gm u).map q (ASDAdjoint.AdjointFiber.toEnd _ (Fa q ![v,w]) s);
  let Y := ASDClosedGraph.EquationSpace E J S.atlas g μ S.reference Dref m;
  let zeroRead := ASDDomains.zeroJet E J S.atlas g μ Aref Dref 2 (m-2);
  let Phys := fun (y : Y) (F : TForm) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 2 (m-2) (fun _ => 1) y
      (fun q => (ASDClosedGraph.selfDualPart E g F q).toContinuousMultilinearMap);
  ∀ Φ : S.Configuration → Y,
    (∀ a : S.Configuration, ∃ F : TForm, represents a F ∧ Phys (Φ a) F) →
    (∀ (a b : S.Configuration), S.Equivalent a b →
      ∃ u : S.Gauge, inter u a b ∧
        (∀ Fa Fb : TForm, represents a Fa → represents b Fb →
          ∀ᵐ q ∂μ, conj u (ASDClosedGraph.selfDualPart E g Fa) (ASDClosedGraph.selfDualPart E g Fb) q) ∧
        (weak a ↔ weak b)) →
    ASDClosedGraph.OriginalPDEAgreementGoal E J S.atlas g μ S.reference Dref m (fun _ => 1) →
    (∀ a b : S.Configuration, S.Equivalent a b → ‖zeroRead (Φ a)‖ = ‖zeroRead (Φ b)‖) ∧
    ASDWeightedGauge.ASDInvariantGoal E H S.atlas g μ m J S.reference Dref S.nativeEnd (fun _ => 1) := by
  classical
  intro K disk ν omega S G P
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
  intro E J g Aref Dref μ ad _hGeom H m TForm Tan inter gm represents weak conj
    Y zeroRead Phys Φ hPhys hGauge hPDE
  constructor
  · intro a b hab
    obtain ⟨Fa, haRep, haPhys⟩ := hPhys a
    obtain ⟨Fb, hbRep, hbPhys⟩ := hPhys b
    obtain ⟨u, _, hConj, _⟩ := hGauge a b hab
    let coeff := ASDDomains.coefficientBasis
    let read (F : TForm) := fun q : P =>
      (ASDClosedGraph.selfDualPart E g F q).toContinuousMultilinearMap
    let weighted (F : TForm) :=
      CovariantWeakSobolev.weightedTensor ad g coeff (fun _ => 1) (read F)
    have physical_read (y : Y) (F : TForm) (h : Phys y F) :
        ∀ᵐ q ∂μ, weighted F q = (zeroRead y) q := by
      change ∀ᵐ q ∂μ, weighted F q = (1 : ℝ) • (zeroRead y) q at h
      simpa only [one_smul] using h
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable (zeroRead (Φ a)))
      (Lp.aestronglyMeasurable (zeroRead (Φ b)))
    filter_upwards [physical_read (Φ a) Fa haPhys, physical_read (Φ b) Fb hbPhys,
      hConj Fa Fb haRep hbRep] with q hqa hqb hq
    change ‖(zeroRead (Φ a)) q‖ = ‖(zeroRead (Φ b)) q‖
    rw [← hqa, ← hqb]
    let R := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2)
      ad g q coeff
    have hRead (F : TForm) : weighted F q = R (read F q) := by
      ext i
      change 1 * CovariantSobolev.metricFiberCoefficient ad coeff q
          (read F q (fun j => CovariantSobolev.metricFrame g q (i.1 j))) i.2 =
        CovariantSobolev.metricFiberCoefficient ad coeff q
          (read F q (fun j => CovariantSobolev.metricFrame g q (i.1 j))) i.2
      rw [one_mul]
    have hArray (F : TForm) : ‖weighted F q‖ ^ 2 =
        ∑ i : Fin 2 → Fin 4, ‖read F q (fun j => CovariantSobolev.metricFrame g q (i j))‖ ^ 2 := by
      rw [hRead, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
      change (∑ i : Fin 2 → Fin 4, ∑ l : Fin ASDDomains.coefficientDimension,
        (CovariantSobolev.metricFiberCoefficient ad coeff q
          (read F q (fun j => CovariantSobolev.metricFrame g q (i j))) l) ^ 2) = _
      apply Finset.sum_congr rfl
      intro i _
      let x := read F q (fun j => CovariantSobolev.metricFrame g q (i j))
      let fiber := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q coeff
      have hf : ‖WithLp.toLp 2 (CovariantSobolev.metricFiberCoefficient ad coeff q x)‖ = ‖x‖ :=
        fiber.norm_map x
      have hs := congrArg (fun t : ℝ => t ^ 2) hf
      rw [EuclideanSpace.real_norm_sq_eq] at hs
      exact hs
    let U : E.Fiber q ≃ₗᵢ[ℂ] E.Fiber q :=
      { toLinearEquiv := ((gm u).map q).toLinearEquiv
        norm_map' := by
          intro x
          apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
          change ‖(gm u).map q x‖ ^ 2 = ‖x‖ ^ 2
          rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
          exact congrArg Complex.re ((gm u).hermitian q x x) }
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hArray, hArray]
    apply Finset.sum_congr rfl
    intro i _
    let v : Fin 2 → Tan q := fun j => CovariantSobolev.metricFrame g q (i j)
    have hValues : ‖read Fa q v‖ = ‖read Fb q v‖ := by
      apply adjoint_norm_of_conjugacy U
      intro x
      have he := hq (v 0) (v 1) x
      rw [pair_eta v] at he
      exact he
    change ‖read Fa q v‖ ^ 2 = ‖read Fb q v‖ ^ 2
    rw [hValues]
  · intro a b hab
    obtain ⟨_, _, _, hWeak⟩ := hGauge a b hab
    exact (hPDE a).trans (hWeak.trans (hPDE b).symm)

end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalZeroReadIsInvariantUnderItsActualGauge
