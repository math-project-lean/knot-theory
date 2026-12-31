import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeProfileHasItsExactProductHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarLaplacianPerturbationInActualCFCJets

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDEndWeightConjugatesItsNativeScalarLaplacianExactly

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1022:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_a6ef91b65afb_B1022_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B1022" then
    IO.FS.withFile "B1022_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

open OriginalASDEndTimeProfileHasItsExactProductHessian

private theorem exponentialTimeSecondDerivative (c x : ℝ) :
    deriv (deriv (fun y : ℝ => Real.exp (c * y))) x = c^2 * Real.exp (c*x) := by
  have hExp (y : ℝ) : HasDerivAt (fun z : ℝ => Real.exp (c*z)) (Real.exp (c*y)*c) y := by
    have hMul : HasDerivAt (fun z : ℝ => c*z) c y := by
      exact hasDerivAt_const_mul (x := y) c
    exact hMul.exp
  have hFirst : deriv (fun y : ℝ => Real.exp (c*y)) = fun y => Real.exp (c*y)*c :=
    funext fun y => (hExp y).deriv
  rw [hFirst, ((hExp x).mul_const c).deriv]
  ring

private theorem physicalMetricFrameExpansion
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    [IsManifold (𝓡 4) ∞ M] (g : SmoothMetric (n := 4) M) (q : M)
    (t : TangentSpace (𝓡 4) q) :
    (∑ i : Fin 4, g.tensor q (CovariantSobolev.metricFrame g q i) t •
      CovariantSobolev.metricFrame g q i) = t := by
  let B := CFCMetricReadout.originalMetricONB g q
  let N := PhysicalTangentMetric.PhysicalTangent.toNative g q
  let t₀ := N.symm t
  have hBasis (i : Fin 4) : N (B i) = CovariantSobolev.metricFrame g q i := by
    have h := congrFun (CFCMetricReadout.originalMetricONB_full_value g q) i
    change B i = N.symm (CovariantSobolev.metricFrame g q i) at h
    rw [h, N.apply_symm_apply]
  have ht : N t₀ = t := N.apply_symm_apply t
  have hCoeff (i : Fin 4) :
      inner ℝ (B i) t₀ = g.tensor q (CovariantSobolev.metricFrame g q i) t := by
    change g.tensor q (N (B i)) (N t₀) = _
    rw [hBasis, ht]
  calc
    _ = N (∑ i : Fin 4, (inner ℝ (B i) t₀) • B i) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, hBasis, hCoeff]
    _ = t := by rw [B.sum_repr', ht]

run_cmd recordBoundary "EXACT_EXPONENTIAL_SECOND_DERIVATIVE_AND_NATIVE_METRIC_FRAME_EXPANSION"

private abbrev EndCoordinates := Model 3 × ℝ

private theorem end_vector_pair_with_time {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (D : ASDGeometry.MetricData G) (ν : ℕ)
    (hD : ASDGeometry.MetricConditions G ν D) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ e (z : UnitS3 × Completion.PositiveTime) (_ht : 1 < z.2.val)
      (hz : ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk))
      (v : EndCoordinates),
      D.metric.tensor (ASDGeometry.endPoint G e z hz)
        (ASDGeometry.endVector G e z hz v) (ASDGeometry.endVector G e z hz (0,1)) = v.2 := by
  let := G.ambientCharts
  let := G.ambientManifold
  intro e z ht hz v
  have h0 : ASDGeometry.endSpatialVector G e z hz (0,1) = 0 := by
    unfold ASDGeometry.endSpatialVector
    exact map_zero _
  have hν : (ν : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hD.1
  let b := BoundaryConeMetric.metric (ASDGeometry.endKnot (K := K) e) (ν : ℝ) hν
  have h := hD.2.2 e z ht hz v (0,1)
  change _ = v.2 * 1 + b.tensor (ASDGeometry.endBoundaryPoint G e z hz)
    (ASDGeometry.endSpatialVector G e z hz v) (ASDGeometry.endSpatialVector G e z hz (0,1)) at h
  rw [h0, map_zero, mul_one, add_zero] at h
  exact h

set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
theorem same_two_ends_have_their_exact_literal_signed_weight_shift :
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
  let ad := ASDAdjoint.AdjointModel;
  let cyl := UnitS3 × Completion.PositiveTime;
  let off := fun e z => ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk);
  let φ := S.weight;
  let κ := fun e : Bool => if e then 0 else -S.delta false;
  let Δ := scalarNativeDeltaCore E J g Aref Dref;
  S.GeometryConditions → S.EndWeightConditions (fun e : Bool => e = false) →
  ∀ (e : Bool) (U : Set P), IsOpen U →
    (∀ q, q ∈ U ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
  ∀ (T : ASDAdjoint.CovariantTensor E 0), CovariantSobolev.SmoothTensor ad T →
    ∀ (z : cyl) (hz : off e z), 1 < z.2.val →
      let q := ASDGeometry.endPoint G e z hz;
      let t := ASDGeometry.endVector G e z hz (0,1);
      let d := fun (Y : ASDAdjoint.CovariantTensor E 0) =>
        CovariantSobolev.jetAt ad g Dref.val Y 1 q ![t];
      (φ q)⁻¹ • d (fun y : P => φ y • T y) = d T + (κ e) • T q 0 ∧
      (φ q)⁻¹ • Δ (fun y : P => φ y • T y) q 0 =
        Δ T q 0 - (2 * κ e) • d T - (κ e)^2 • T q 0 := by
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
  intro E J g Aref Dref ad cyl off φ κ Δ hGeom hW e U hU hRegion T hT z hz ht q t d
  have hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ := hW.1.1
  have hNonzero (p : P) : φ p ≠ 0 := (hW.1.2.1 p).1.ne'
  let profile (x : ℝ) := Real.exp ((κ e) * x)
  have hProfile : ContDiff ℝ ∞ profile :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hTail (p : cyl) (hp : off e p) (htp : 1 < p.2.val) :
      φ (ASDGeometry.endPoint G e p hp) = profile p.2.val := by
    have h := hW.1.2.2.2 e p htp hp
    cases e
    · simpa [profile, κ] using h
    · simpa [profile, κ] using h
  have hScalarLap := (actual_end_time_profile_has_its_native_product_hessian_and_negative_trace S
    hGeom e U hU hRegion φ hφ profile hProfile hTail z hz ht).2
  change originalRealScalarLaplacian g φ hφ q = -deriv (deriv profile) z.2.val at hScalarLap
  have hExpCalc : deriv (deriv profile) z.2.val = (κ e)^2 * profile z.2.val :=
    exponentialTimeSecondDerivative (κ e) z.2.val
  have hLap : originalRealScalarLaplacian g φ hφ q = (-(κ e)^2) * φ q := by
    rw [hScalarLap, hExpCalc, ← hTail z hz ht, neg_mul]
  have hEndDerivative (v : TangentSpace Completion.ambientEndModel z) :
      mvfderiv (𝓡 4) φ q (ASDGeometry.endVector G e z hz v) = ((κ e) * φ q) * v.2 := by
    have hp (p : cyl) (htp : 1 < p.2.val) (hp : off e p) :
        φ (ASDGeometry.endPoint G e p hp) = Real.exp (-(-(κ e)) * p.2.val) := by
      rw [neg_neg]
      exact hTail p hp htp
    have h := original_native_scalar_end_exponential_differential G φ hφ e (-(κ e)) hp z ht hz v
    simpa only [neg_neg] using h
  run_tac liftM (recordBoundary "SAME_ORIGINAL_END_WEIGHT_PROFILE_NATIVE_DERIVATIVE_AND_NEGATIVE_TRACE")
  obtain ⟨L, hL⟩ := original_actual_endVector_is_continuous_linear_equivalence G e z hz
  have hPair (v : TangentSpace Completion.ambientEndModel z) :
      g.tensor q (ASDGeometry.endVector G e z hz v) t = v.2 :=
    end_vector_pair_with_time G S.metricData ν hGeom.metric e z ht hz v
  have hTimeUnit : g.tensor q t t = 1 := hPair (0,1)
  have hMetricDerivative (v : TangentSpace (𝓡 4) q) :
      mvfderiv (𝓡 4) φ q v = ((κ e) * φ q) * g.tensor q v t := by
    let w := L.symm v
    have hV : ASDGeometry.endVector G e z hz w = v :=
      (hL w).symm.trans (L.apply_symm_apply v)
    have hDual := hPair w
    rw [hV] at hDual
    have h := hEndDerivative w
    rw [hV, ← hDual] at h
    exact h
  have hCancel (c : ℝ) : (φ q)⁻¹ * (c * φ q) = c := by
    calc
      _ = c * ((φ q)⁻¹ * φ q) := by ring
      _ = c := by rw [inv_mul_cancel₀ (hNonzero q), mul_one]
  have hNormalized (v : TangentSpace (𝓡 4) q) :
      (φ q)⁻¹ * mvfderiv (𝓡 4) φ q v = (κ e) * g.tensor q v t := by
    rw [hMetricDerivative, ← mul_assoc, hCancel]
  have hNormalizedLaplacian :
      (φ q)⁻¹ * originalRealScalarLaplacian g φ hφ q = -(κ e)^2 := by
    rw [hLap, hCancel]
  let basis := CovariantSobolev.metricFrame g q
  let DT := Dref.val (fun p => T p 0) q
  have hJet (v : TangentSpace (𝓡 4) q) :
      CovariantSobolev.jetAt ad g Dref.val T 1 q ![v] = DT v :=
    actual_scalar_first_jet_is_native_derivative E J g Aref Dref T q ![v]
  have hCross :
      (∑ i : Fin 4, ((φ q)⁻¹ * mvfderiv (𝓡 4) φ q (basis i)) •
        CovariantSobolev.jetAt ad g Dref.val T 1 q ![basis i]) = (κ e) • d T := by
    calc
      _ = ∑ i : Fin 4, (κ e) • (g.tensor q (basis i) t • DT (basis i)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hNormalized, hJet, smul_smul]
      _ = (κ e) • DT (∑ i : Fin 4, g.tensor q (basis i) t • basis i) := by
        simp only [map_sum, Finset.smul_sum, map_smul]
      _ = (κ e) • DT t := by rw [physicalMetricFrameExpansion g q t]
      _ = (κ e) • d T := congrArg (fun x : ASDAdjoint.Fiber E q => (κ e) • x) (hJet t).symm
  run_tac liftM (recordBoundary "ORIGINAL_UNIT_TIME_DUAL_AND_ACTUAL_METRIC_FRAME_MIXED_TRACE")
  refine ⟨?_, ?_⟩
  · have hFirst := actual_scalar_first_jet_weight_leibniz E J g Aref Dref φ hφ T hT q ![t]
    change d (fun p : P => φ p • T p) = φ q • d T + mvfderiv (𝓡 4) φ q t • T q 0 at hFirst
    have hTimeDerivative : mvfderiv (𝓡 4) φ q t = (κ e) * φ q := by
      rw [hMetricDerivative, hTimeUnit, mul_one]
    rw [hFirst, hTimeDerivative]
    simp only [smul_add, smul_smul, inv_mul_cancel₀ (hNonzero q), one_smul, hCancel]
  · have hDelta := original_scalar_weight_conjugated_native_delta_product E J g Aref Dref
      φ hφ hNonzero T hT q
    change (φ q)⁻¹ • Δ (fun p : P => φ p • T p) q 0 =
      Δ T q 0 + (-2 : ℝ) • (∑ i : Fin 4, ((φ q)⁻¹ * mvfderiv (𝓡 4) φ q (basis i)) •
        CovariantSobolev.jetAt ad g Dref.val T 1 q ![basis i]) +
      ((φ q)⁻¹ * originalRealScalarLaplacian g φ hφ q) • T q 0 at hDelta
    rw [hCross, hNormalizedLaplacian] at hDelta
    simpa only [smul_smul, neg_mul, neg_smul, sub_eq_add_neg] using hDelta

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDEndWeightConjugatesItsNativeScalarLaplacianExactly
