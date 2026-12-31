import KnotHolonomy.ProofExecution20261113.OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff
import KnotHolonomy.ProofExecution20261113.OriginalASDHarmonicTimeCutoffGreenPassesFromActualCoreTests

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDScalarGreenPassesBothActualJetsToItsCutoff

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1071:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_f30fa15a5dfd_B1071_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem actual_L2_pairing_tends_to_limit
    {P F : Type*} [MeasurableSpace P] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (μ : Measure P) (a u : P → F) (w : ℕ → P → F)
    (ha : MemLp a 2 μ) (hu : MemLp u 2 μ) (hw : ∀ n, MemLp (w n) 2 μ)
    (hConv : Tendsto (fun n => eLpNorm (w n - u) 2 μ) atTop (𝓝 0)) :
    Integrable (fun p => inner ℝ (a p) (u p)) μ ∧
      Tendsto (fun n => ∫ p, inner ℝ (a p) (w n p) ∂μ) atTop
        (𝓝 (∫ p, inner ℝ (a p) (u p) ∂μ)) := by
  have hLp : Tendsto (fun n => (hw n).toLp (w n)) atTop (𝓝 (hu.toLp u)) := by
    apply tendsto_iff_edist_tendsto_0.mpr
    have hDist : (fun n => edist ((hw n).toLp (w n)) (hu.toLp u)) =
        (fun n => eLpNorm (w n - u) 2 μ) := by
      funext n
      exact Lp.edist_toLp_toLp (w n) u (hw n) hu
    rw [hDist]
    exact hConv
  have hLimit : Tendsto (fun n => inner ℝ (ha.toLp a) ((hw n).toLp (w n))) atTop
      (𝓝 (inner ℝ (ha.toLp a) (hu.toLp u))) := tendsto_const_nhds.inner hLp
  obtain ⟨hInt,hValue⟩ := (scalarGreen1050% "l2_inner_integral") μ a u ha hu
  refine ⟨hInt,?_⟩
  rw [hValue]
  exact hLimit.congr' (Eventually.of_forall fun n =>
    ((scalarGreen1050% "l2_inner_integral") μ a (w n) ha (hw n)).2.symm)

run_cmd recordBoundary "SAME_L2_COEFFICIENT_PAIRING_LIMIT"

set_option linter.style.haveILetI false in
theorem the_same_cutoff_Green_identity_is_the_limit_in_both_original_core_jets :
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
  let E := S.bundle;
  let J := S.adjoint;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  let fixedTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
  S.GeometryConditions →
  ∀ (A : ASDConfiguration.SmoothSU2Connection E)
    (DA : ASDAdjoint.NativeAdjointConnection E J A.val.val),
    let Core := ASDDomains.OrbifoldCore E J S.atlas g μ A.val.val DA 0 1;
    let Δ := scalarNativeDeltaCore E J g A.val.val DA;
    let ad := ASDAdjoint.AdjointModel;
    let β := ASDDomains.coefficientBasis;
    let r := ASDDomains.coefficientDimension;
    let iso := originalScalarGradientCoefficientIsometry r;
    let ambient := fun p : P => (p.val : Completion.Ambient disk);
    let zero := fun (T : ASDAdjoint.CovariantTensor E 0) =>
      CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) T (0 : ℕ);
    let grad := fun (T : ASDAdjoint.CovariantTensor E 0) (p : P) =>
      iso (CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) T (1 : ℕ) p);
    ∀ (T : ASDAdjoint.CovariantTensor E 0) (χ : P → ℝ),
      CovariantSobolev.SmoothTensor ad T →
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ →
      (∀ p, 0 ≤ χ p ∧ χ p ≤ 1) →
      MemLp (grad T) 2 μ →
      MemLp (zero (Δ T)) 2 μ →
      let U : ASDAdjoint.CovariantTensor E 0 := fun p => (χ p)^2 • T p;
      MemLp (zero U) 2 μ → MemLp (grad U) 2 μ →
      (∃ W : ℕ → Core,
        (∀ n, IsCompact (closure (ambient '' {p : P | (W n).val.val p 0 ≠ 0}))) ∧
        Tendsto (fun n => eLpNorm (zero (W n).val.val - zero U) 2 μ) atTop (𝓝 0) ∧
        Tendsto (fun n => eLpNorm (grad (W n).val.val - grad U) 2 μ) atTop (𝓝 0)) →
      let cut := fun p : P => iso (WithLp.toLp 2
        (fun i : CovariantSobolev.JetIndex (n := 4) (r := r) 0 1 =>
          mvfderiv (𝓡 4) χ p (CovariantSobolev.metricFrame g p (i.1 ⟨0, by decide⟩)) *
            zero T p ((fun j => Fin.elim0 j), i.2)));
      let energy := fun p : P => (χ p)^2 * ‖grad T p‖ ^ 2;
      let flux := fun p : P => χ p * inner ℝ (grad T p) (cut p);
      let pairing := fun p : P => inner ℝ (zero (Δ T) p) (zero U p);
      Integrable pairing μ ∧ Integrable (fun p => inner ℝ (grad T p) (grad U p)) μ ∧
      (∫ p : P, pairing p ∂μ) = ∫ p : P, inner ℝ (grad T p) (grad U p) ∂μ ∧
      Integrable flux μ ∧ Integrable energy μ ∧
      (∫ p : P, pairing p ∂μ) = (∫ p : P, energy p ∂μ) + 2 * ∫ p : P, flux p ∂μ := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g μ Tan TanMap fixedTan hTan hGeom A DA Core Δ ad β r iso ambient zero grad
    T χ hT hχ hBound hGradT hDelta U hZeroU hGradU hApprox cut energy flux pairing
  obtain ⟨W,hK,hConv0,hConv1⟩ := hApprox
  have hZeroInner (L R : ASDAdjoint.CovariantTensor E 0) (p : P) :
      inner ℝ (zero L p) (zero R p) = inner ℝ (L p 0) (R p 0) := by
    have hL := ((scalarGreen1050% "actual_scalar_zero_and_first_jet_coordinates") E J g DA.val L p).1
    have hR := ((scalarGreen1050% "actual_scalar_zero_and_first_jet_coordinates") E J g DA.val R p).1
    let F := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad p β
    change zero L p = WithLp.toLp 2 (fun i : (Fin 0 → Fin 4) × Fin r => F (L p 0) i.2) at hL
    change zero R p = WithLp.toLp 2 (fun i : (Fin 0 → Fin 4) × Fin r => F (R p 0) i.2) at hR
    rw [hL,hR]
    exact ((scalarGreen1050% "duplicate_unique_slot_inner") r (F (L p 0)) (F (R p 0))).trans
      (F.inner_map_map _ _)
  have hTest (n : ℕ) : (∫ p, inner ℝ (zero (Δ T) p) (zero (W n).val.val p) ∂μ) =
      ∫ p, inner ℝ (grad T p) (grad (W n).val.val p) ∂μ := by
    let K₀ := closure (ambient '' {p : P | (W n).val.val p 0 ≠ 0})
    let μK := μ.restrict (ambient ⁻¹' K₀)
    have hΔK : MemLp (zero (Δ T)) 2 μK := hDelta.mono_measure Measure.restrict_le_self
    have hTK : MemLp (grad T) 2 μK := hGradT.mono_measure Measure.restrict_le_self
    have hGreen : (∫ p : P, inner ℝ (Δ T p 0) ((W n).val.val p 0) ∂μ) =
        ∫ p : P, inner ℝ (grad T p) (grad (W n).val.val p) ∂μ :=
      (OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff.the_same_original_compact_orbifold_test_has_green_pairing_and_the_exact_cutoff_flux
        S hTan hGeom A DA T (W n) hT (hK n) hΔK hTK).2.2.1
    exact (congrArg (fun f : P → ℝ => ∫ p, f p ∂μ)
      (funext (hZeroInner (Δ T) (W n).val.val))).trans hGreen
  have hZeroW (n : ℕ) : MemLp (zero (W n).val.val) 2 μ := (W n).val.property.2 (0 : Fin 2)
  have hGradW (n : ℕ) : MemLp (grad (W n).val.val) 2 μ :=
    ((W n).val.property.2 (1 : Fin 2)).continuousLinearMap_comp
      iso.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨hPairInt,hPairLim⟩ := actual_L2_pairing_tends_to_limit μ (zero (Δ T)) (zero U)
    (fun n => zero (W n).val.val) hDelta hZeroU hZeroW hConv0
  obtain ⟨hGreenInt,hGradLim⟩ := actual_L2_pairing_tends_to_limit μ (grad T) (grad U)
    (fun n => grad (W n).val.val) hGradT hGradU hGradW hConv1
  have hPairToGrad : Tendsto
      (fun n => ∫ p, inner ℝ (zero (Δ T) p) (zero (W n).val.val p) ∂μ) atTop
      (𝓝 (∫ p, inner ℝ (grad T p) (grad U p) ∂μ)) :=
    hGradLim.congr' (Eventually.of_forall fun n => (hTest n).symm)
  have hGreenEq : (∫ p, pairing p ∂μ) = ∫ p, inner ℝ (grad T p) (grad U p) ∂μ :=
    tendsto_nhds_unique hPairLim hPairToGrad
  run_tac liftM (recordBoundary "ACTUAL_GREEN_LIMIT_IN_BOTH_JETS")
  let χ₂ : P → ℝ := fun p => (χ p)^2
  have hχ₂ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ₂ := hχ.pow 2
  have hSect := original_smooth_scalar_tensor_has_smooth_native_section E J T hT
  have hNative (p : P) (v : Tan p) :
      DA.val (fun q => U q 0) p v =
        χ₂ p • DA.val (fun q => T q 0) p v +
          (2 * χ p * mvfderiv (𝓡 4) χ p v) • T p 0 := by
    have hD := DA.val.isCovariantDerivativeOnUniv.leibniz
      ((hSect p).mdifferentiableAt (by simp)) (hχ₂.mdifferentiableAt (x := p) (by simp))
    have hL := DFunLike.congr_fun hD v
    change DA.val (fun q => U q 0) p v = _
    exact hL.trans (congrArg (fun c : ℝ => χ₂ p • DA.val (fun q => T q 0) p v + c • T p 0)
      ((scalarGreen1050% "same_smooth_scalar_square_differential") χ hχ p v))
  let first := fun (V : ASDAdjoint.CovariantTensor E 0) =>
    CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) V 1
  have hGradProduct (p : P) :
      grad U p = χ₂ p • grad T p + (2*χ p) • cut p := by
    let k := WithLp.toLp 2 (fun i : CovariantSobolev.JetIndex (n := 4) (r := r) 0 1 =>
      mvfderiv (𝓡 4) χ p (CovariantSobolev.metricFrame g p (i.1 ⟨0,by decide⟩)) *
        zero T p ((fun j => Fin.elim0 j),i.2))
    have hProduct : first U p = χ₂ p • first T p + (2*χ p) • k := by
      apply PiLp.ext
      intro i
      let v := CovariantSobolev.metricFrame g p (i.1 ⟨0,by decide⟩)
      let F := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad p β
      have hCoordT := (scalarGreen1050% "actual_scalar_zero_and_first_jet_coordinates") E J g DA.val T p
      have hCoordU := (scalarGreen1050% "actual_scalar_zero_and_first_jet_coordinates") E J g DA.val U p
      have hZ : zero T p ((fun j => Fin.elim0 j),i.2) = F (T p 0) i.2 :=
        congrArg (fun (a : CovariantSobolev.JetValue (n := 4) (r := r) 0 0) =>
          a ((fun j => Fin.elim0 j),i.2)) hCoordT.1
      have hT' := hCoordT.2 i
      have hU' := hCoordU.2 i
      have hP := congrArg (fun x => F x i.2) (hNative p v)
      change first T p i = F (DA.val (fun q => T q 0) p v) i.2 at hT'
      change first U p i = F (DA.val (fun q => U q 0) p v) i.2 at hU'
      rw [PiLp.add_apply,PiLp.smul_apply,PiLp.smul_apply,hT',hU']
      have hk : k i = mvfderiv (𝓡 4) χ p v * F (T p 0) i.2 :=
        congrArg (fun a => mvfderiv (𝓡 4) χ p v * a) hZ
      rw [hk]
      simp only [map_smul,map_add,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at hP ⊢
      exact hP.trans (by ring)
    exact (congrArg iso hProduct).trans (by rw [map_add,map_smul,map_smul])
  have hSplit (p : P) : inner ℝ (grad T p) (grad U p) = energy p + 2 * flux p := by
    rw [hGradProduct p,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    dsimp only [χ₂, energy, flux]
    ring
  have hEnergyI : Integrable energy μ := by
    have hPowInt : Integrable (fun p => ‖grad T p‖ ^ 2) μ :=
      hGradT.integrable_norm_pow (by norm_num)
    have hMeas : AEStronglyMeasurable energy μ :=
      ((hχ.continuous.measurable.pow_const 2).aemeasurable.mul
        (hGradT.aestronglyMeasurable.norm.aemeasurable.pow_const 2)).aestronglyMeasurable
    apply hPowInt.mono' hMeas
    exact Eventually.of_forall fun p => by
      change ‖energy p‖ ≤ ‖grad T p‖ ^ 2
      rw [Real.norm_of_nonneg (by dsimp only [energy]; positivity)]
      exact mul_le_of_le_one_left (sq_nonneg _) (by
        simpa only [one_pow] using pow_le_pow_left₀ (hBound p).1 (hBound p).2 2)
  have hfEq : flux = fun p => (1/2 : ℝ) * (inner ℝ (grad T p) (grad U p) - energy p) := by
    funext p
    linarith [hSplit p]
  have hFluxI : Integrable flux μ := hfEq.symm ▸ (hGreenInt.sub hEnergyI).const_mul (1/2 : ℝ)
  have hIntSplit : (∫ p : P, inner ℝ (grad T p) (grad U p) ∂μ) =
      (∫ p : P, energy p ∂μ) + 2 * (∫ p : P, flux p ∂μ) := by
    have hh := congrArg (fun f : P → ℝ => ∫ p, f p ∂μ) (funext hSplit)
    exact hh.trans (by rw [integral_add hEnergyI (hFluxI.const_mul 2), integral_const_mul])
  exact ⟨hPairInt,hGreenInt,hGreenEq,hFluxI,hEnergyI,hGreenEq.trans hIntSplit⟩

run_cmd recordBoundary "EXACT_ORIGINAL_BOTH_JETS_GREEN_AND_SIGNED_FLUX"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDScalarGreenPassesBothActualJetsToItsCutoff
