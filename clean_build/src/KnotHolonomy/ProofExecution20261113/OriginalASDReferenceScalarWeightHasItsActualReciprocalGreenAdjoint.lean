import KnotHolonomy.ProofExecution20261113.OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 18000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDReferenceScalarWeightHasItsActualReciprocalGreenAdjoint

universe u

open KnotHolonomy.ProofExecution20261113.OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1169:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_412b7c92413f_B1169_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

-- Keep the same explicitly inlined manifold and bundle instances as the Green theorem.
set_option linter.style.haveILetI false in

theorem the_actual_weighted_reference_operator_and_reciprocal_weight_have_their_same_volume_green_identity :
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
  let A := S.reference;
  let DA := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  let beta := ASDDomains.coefficientBasis;
  let r := ASDDomains.coefficientDimension;
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ A.val.val DA 0 1;
  let Δ := scalarNativeDeltaCore E J g A.val.val DA;
  let ambient := fun p : P => (p.val : Completion.Ambient disk);
  let zero := fun (T : ASDAdjoint.CovariantTensor E 0) =>
    CovariantSobolev.weightedJet ad g DA.val beta (fun _ => 1) T (0 : ℕ);
  let grad := fun (T : ASDAdjoint.CovariantTensor E 0) (p : P) =>
    originalScalarGradientCoefficientIsometry r
      (CovariantSobolev.weightedJet ad g DA.val beta (fun _ => 1) T (1 : ℕ) p);
  let W := S.weight;
  let K := fun (T : ASDAdjoint.CovariantTensor E 0) => closure (ambient '' {p : P | T p 0 ≠ 0});
  ∀ (T V : ASDAdjoint.CovariantTensor E 0) (a b : Core),
    a.val.val = (fun p => W p • T p) →
    b.val.val = (fun p => (W p)⁻¹ • V p) →
    IsCompact (K a.val.val) → IsCompact (K b.val.val) →
    let nu_a := μ.restrict (ambient ⁻¹' K a.val.val);
    let nu_b := μ.restrict (ambient ⁻¹' K b.val.val);
    MemLp (zero (Δ a.val.val)) 2 nu_b → MemLp (grad a.val.val) 2 nu_b →
    MemLp (zero (Δ b.val.val)) 2 nu_a → MemLp (grad b.val.val) 2 nu_a →
    let N := fun p : P => (W p)⁻¹ • Δ (fun q => W q • T q) p 0;
    let Nast := fun p : P => W p • Δ (fun q => (W q)⁻¹ • V q) p 0;
    Integrable (fun p : P => inner ℝ (N p) (V p 0)) μ ∧
    Integrable (fun p : P => inner ℝ (T p 0) (Nast p)) μ ∧
    (∫ p : P, inner ℝ (N p) (V p 0) ∂μ) =
      ∫ p : P, inner ℝ (T p 0) (Nast p) ∂μ
:= by
  classical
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
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let μ := S.measure
  dsimp only
  intro hB hGeometry T V a b ha hb hCa hCb hDa hGa hDb hGb
  let A := S.reference
  let DA := S.nativeAdjoint
  let ad := ASDAdjoint.AdjointModel
  let Δ := scalarNativeDeltaCore E J g A.val.val DA
  let W := S.weight
  let grad (U : ASDAdjoint.CovariantTensor E 0) (p : P) :=
    originalScalarGradientCoefficientIsometry ASDDomains.coefficientDimension
      (CovariantSobolev.weightedJet ad g DA.val ASDDomains.coefficientBasis (fun _ => 1) U (1 : ℕ) p)
  have haSmooth : CovariantSobolev.SmoothTensor ad a.val.val := a.val.property.1
  have hbSmooth : CovariantSobolev.SmoothTensor ad b.val.val := b.val.property.1
  obtain ⟨hIntAB,_hEnergyAB,hGreenAB,_hFluxAB⟩ :=
    the_same_original_compact_orbifold_test_has_green_pairing_and_the_exact_cutoff_flux
      S hB hGeometry A DA a.val.val b haSmooth hCb hDa hGa
  obtain ⟨hIntBA,_hEnergyBA,hGreenBA,_hFluxBA⟩ :=
    the_same_original_compact_orbifold_test_has_green_pairing_and_the_exact_cutoff_flux
      S hB hGeometry A DA b.val.val a hbSmooth hCa hDb hGb
  have hSymm :
      (∫ p : P, inner ℝ (grad a.val.val p) (grad b.val.val p) ∂μ) =
        ∫ p : P, inner ℝ (grad b.val.val p) (grad a.val.val p) ∂μ := by
    apply integral_congr_ae
    exact ae_of_all μ fun p => real_inner_comm _ _
  have hABBA :
      (∫ p : P, inner ℝ (Δ a.val.val p 0) (b.val.val p 0) ∂μ) =
        ∫ p : P, inner ℝ (Δ b.val.val p 0) (a.val.val p 0) ∂μ :=
    hGreenAB.trans (hSymm.trans hGreenBA.symm)
  have haRead (p : P) : a.val.val p 0 = W p • T p 0 :=
    congrArg (fun U : ASDAdjoint.CovariantTensor E 0 => U p 0) ha
  have hbRead (p : P) : b.val.val p 0 = (W p)⁻¹ • V p 0 :=
    congrArg (fun U : ASDAdjoint.CovariantTensor E 0 => U p 0) hb
  have hReadAB :
      (fun p : P => inner ℝ (Δ a.val.val p 0) (b.val.val p 0)) =ᵐ[μ]
        fun p : P => inner ℝ ((W p)⁻¹ • Δ (fun q => W q • T q) p 0) (V p 0) := by
    apply ae_of_all
    intro p
    change inner ℝ (Δ a.val.val p 0) (b.val.val p 0) =
      inner ℝ ((W p)⁻¹ • Δ (fun q => W q • T q) p 0) (V p 0)
    rw [hbRead p,← ha,real_inner_smul_right,real_inner_smul_left]
  have hReadBA :
      (fun p : P => inner ℝ (Δ b.val.val p 0) (a.val.val p 0)) =ᵐ[μ]
        fun p : P => inner ℝ (T p 0) (W p • Δ (fun q => (W q)⁻¹ • V q) p 0) := by
    apply ae_of_all
    intro p
    change inner ℝ (Δ b.val.val p 0) (a.val.val p 0) =
      inner ℝ (T p 0) (W p • Δ (fun q => (W q)⁻¹ • V q) p 0)
    rw [haRead p,← hb]
    simp only [real_inner_smul_right]
    exact congrArg (fun x : ℝ => W p * x) (real_inner_comm _ _)
  refine ⟨hIntAB.congr hReadAB,hIntBA.congr hReadBA,?_⟩
  exact (integral_congr_ae hReadAB).symm.trans (hABBA.trans (integral_congr_ae hReadBA))

run_cmd recordBoundary "ACTUAL_RECIPROCAL_WEIGHT_GREEN_IDENTITY_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDReferenceScalarWeightHasItsActualReciprocalGreenAdjoint
