import KnotHolonomy.ProofExecution20261113.OriginalReducibleEndHasInfiniteTailAndUniqueScalarConstant
import KnotHolonomy.ProofExecution20261113.OriginalASDBothActualEndsHaveInfiniteVolumeTails

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDScalarConstantNormVanishesOnItsActualExtendedDomain

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1079:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_84b26bf77a95_B1079_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

-- Reuse the B998 result about the identical L² tail norm.
elab "scalarTail998Zero" : term => do
  let root := Lean.Name.num `_private.KnotHolonomy.ProofExecution20261113.OriginalReducibleEndHasInfiniteTailAndUniqueScalarConstant 0
  let ns := ((root.str "KnotHolonomy").str "ProofExecution20261113").str "OriginalReducibleEndHasInfiniteTailAndUniqueScalarConstant"
  Lean.Meta.mkConstWithFreshMVarLevels (ns.str "constant_zero_of_infinite_tail")

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem same_extended_original_scalar_with_constant_ae_fiber_norm_is_zero :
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
  let baseVol := fun e : Bool =>
    KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure
      (ASDGeometry.endKnot (K := K) e) (ν : ℝ);
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  S.GeometryConditions → S.EndWeightConditions (fun e : Bool => e = false) →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      (∀ e, Measurable (readTime e)) →
      Disjoint (region false) (region true) →
      ∀ (k : ℕ),
      let W := ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 0 k;
      let Tensor₀ := ASDAdjoint.CovariantTensor S.bundle 0;
      ∀ (ζ : Tensor₀) (χR : P → ℝ),
        (∀ q ∈ region false, ‖ζ q 0‖ = 1) →
        (∀ q ∉ region false, χR q = 0) →
        (∀ q ∈ region false, 3 ≤ readTime false q → χR q = 1) →
      ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
        (enc : X ≃ₜ W) (read : X → Tensor₀),
        (∀ x, ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint 0 k S.weight (enc x) (read x)) →
        (∀ x y (c : ℝ), read (x + c • y) = read x + c • read y) →
      let cR : Tensor₀ := fun q => χR q • ζ q;
      let D := WithLp 2 (X × ℝ);
      let readD : D → Tensor₀ := fun x => read (WithLp.ofLp x).1 + (WithLp.ofLp x).2 • cR;
      ∀ (x : D) (a : ℝ), (∀ᵐ q ∂S.measure, ‖readD x q 0‖ = a) →
        a = 0 ∧ (WithLp.ofLp x).1 = 0 ∧ (WithLp.ofLp x).2 = 0 ∧
          (∀ᵐ q ∂S.measure, readD x q 0 = 0)
:= by
  intro K disk ν omega S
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
  dsimp only
  intro hS hW region readTime hOpen hRegion hTime hTimeM hDisj k ζ χR hζ hχZero hχOne X _ _ enc read
    hImplementation hLinear x a hConst
  let μ := S.measure
  let φ := S.weight
  let Tensor₀ := ASDAdjoint.CovariantTensor S.bundle 0
  let D := WithLp 2 (X × ℝ)
  let cR : Tensor₀ := fun q => χR q • ζ q
  let readD : D → Tensor₀ := fun y => read (WithLp.ofLp y).1 + (WithLp.ofLp y).2 • cR
  let b : X := (WithLp.ofLp x).1
  let s : ℝ := (WithLp.ofLp x).2
  change (∀ᵐ q ∂μ, ‖readD x q 0‖ = a) at hConst
  have hFiberEval (q : P) :
      readD x q 0 = read b q 0 + (s * χR q) • ζ q 0 := by
    change read b q 0 + s • (χR q • ζ q 0) = _
    rw [smul_smul]
  have hφ (q : P) : 0 < φ q := (hW.1.2.1 q).1
  have hφOne (q : P) : φ q ≤ 1 := (hW.1.2.1 q).2
  let z := fun y : X => ASDDomains.zeroJet S.bundle S.adjoint S.atlas S.metricData.metric
    μ S.reference.val.val S.nativeAdjoint 0 k (enc y)
  let cfc := fun (U : Tensor₀) (q : P) => CFCMetricReadout.originalTensorReadout
    (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q
    ASDDomains.coefficientBasis (U q)
  have hCFCRead (U : Tensor₀) (q : P) :
      CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1) U q = cfc U q := by
    simp only [CovariantWeakSobolev.weightedTensor, cfc,
      CFCMetricReadout.originalTensorReadout_full_value, one_mul]
  have hRealization (y : X) : cfc (read y) =ᵐ[μ] (fun q => φ q • z y q) := by
    have he := hImplementation y
    change (fun q => CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
      ASDDomains.coefficientBasis (fun _ => 1) (read y) q) =ᵐ[μ] (fun q => φ q • z y q) at he
    filter_upwards [he] with q hq
    exact (hCFCRead (read y) q).symm.trans hq
  have hReadBound : ∀ᵐ q ∂μ, ‖read b q 0‖ ≤ ‖z b q‖ := by
    filter_upwards [hRealization b] with q hq
    calc
      ‖read b q 0‖ = ‖cfc (read b) q‖ :=
        (original_native_scalar_CFC_readout_norm_eq_actual_fiber_norm
          S.bundle S.adjoint S.metricData.metric q (read b q)).symm
      _ = ‖φ q • z b q‖ := congrArg norm hq
      _ = φ q * ‖z b q‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hφ q)]
      _ ≤ ‖z b q‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hφOne q) (norm_nonneg _)
  obtain ⟨_, hTail⟩ :=
    OriginalASDBothActualEndsHaveInfiniteVolumeTails.each_same_original_physical_end_tail_has_infinite_volume
      S hS region readTime hOpen hRegion hTime hTimeM
  let C := {q : P | q ∈ region true ∧ 3 ≤ readTime true q}
  let R := {q : P | q ∈ region false ∧ 3 ≤ readTime false q}
  have hC : MeasurableSet C ∧ μ C = ⊤ := hTail true 3
  have hR : MeasurableSet R ∧ μ R = ⊤ := hTail false 3
  have hCBound : ∀ᵐ q ∂(μ.restrict C), |a| ≤ ‖z b q‖ := by
    filter_upwards [hConst.filter_mono Measure.restrict_le_self.absolutelyContinuous.ae_le,
      hReadBound.filter_mono Measure.restrict_le_self.absolutelyContinuous.ae_le,
      ae_restrict_mem (μ := μ) hC.1] with q hNorm hBound hq
    have hnR : q ∉ region false := fun hr => Set.disjoint_left.mp hDisj hr hq.1
    have hRead : readD x q 0 = read b q 0 := by
      rw [hFiberEval, hχZero q hnR, mul_zero, zero_smul, add_zero]
    have he : ‖read b q 0‖ = a := (congrArg norm hRead).symm.trans hNorm
    calc
      |a| = ‖read b q 0‖ := by rw [← he, abs_of_nonneg (norm_nonneg _)]
      _ ≤ ‖z b q‖ := hBound
  have ha : a = 0 := scalarTail998Zero μ C hC.2 (z b) a hCBound
  have hExtendedZero : ∀ᵐ q ∂μ, readD x q 0 = 0 := by
    filter_upwards [hConst] with q hq
    exact norm_eq_zero.mp (hq.trans ha)
  run_tac liftM (recordBoundary "ACTUAL_C_TAIL_FORCES_THE_CONSTANT_FIBER_NORM_ZERO")
  have hRBound : ∀ᵐ q ∂(μ.restrict R), |s| ≤ ‖z b q‖ := by
    filter_upwards [hExtendedZero.filter_mono Measure.restrict_le_self.absolutelyContinuous.ae_le,
      hReadBound.filter_mono Measure.restrict_le_self.absolutelyContinuous.ae_le,
      ae_restrict_mem (μ := μ) hR.1] with q hZero hBound hq
    rw [hFiberEval, hχOne q hq.1 hq.2, mul_one] at hZero
    have hRead : read b q 0 = -(s • ζ q 0) := eq_neg_of_add_eq_zero_left hZero
    have hNorm : ‖read b q 0‖ = |s| := by
      rw [hRead, norm_neg, norm_smul, Real.norm_eq_abs, hζ q hq.1, mul_one]
    exact hNorm ▸ hBound
  have hs : s = 0 := scalarTail998Zero μ R hR.2 (z b) s hRBound
  run_tac liftM (recordBoundary "ACTUAL_R_TAIL_FORCES_THE_SAME_CARTAN_COORDINATE_ZERO")
  have hReadAEZero : ∀ᵐ q ∂μ, read b q 0 = 0 := by
    filter_upwards [hExtendedZero] with q hq
    rwa [hFiberEval, hs, zero_mul, zero_smul, add_zero] at hq
  have hRead0 : read (0 : X) = 0 := by
    have he : read (0 : X) = read 0 + read 0 := by
      simpa only [one_smul, add_zero] using hLinear 0 0 1
    exact add_left_cancel (show read 0 + read 0 = read 0 + 0 by simpa only [add_zero] using he.symm)
  have hJet : z b = z 0 := by
    apply Lp.ext
    filter_upwards [hRealization b, hRealization 0, hReadAEZero] with q hb h0 hq
    have hSame : read b q = read 0 q := by
      apply ContinuousMultilinearMap.ext
      intro v
      have hv : v = 0 := Subsingleton.elim _ _
      subst v
      rw [hq, hRead0]
      rfl
    have hCfc : cfc (read b) q = cfc (read 0) q :=
      congrArg (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
        ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis) hSame
    have heq : φ q • z b q = φ q • z 0 q := hb.symm.trans (hCfc.trans h0)
    calc
      z b q = (φ q)⁻¹ • (φ q • z b q) := by rw [smul_smul, inv_mul_cancel₀ (hφ q).ne', one_smul]
      _ = (φ q)⁻¹ • (φ q • z 0 q) := by rw [heq]
      _ = z 0 q := by rw [smul_smul, inv_mul_cancel₀ (hφ q).ne', one_smul]
  have hFaithful := AdjointZeroJetFaithfulness.zeroJet_injective S.bundle S.adjoint S.atlas
    S.metricData.metric μ S.reference.val.val S.nativeAdjoint 0 k hS.volume
  have hb : b = 0 := enc.injective (hFaithful hJet)
  exact ⟨ha, hb, hs, hExtendedZero⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDScalarConstantNormVanishesOnItsActualExtendedDomain
