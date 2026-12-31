import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeakHighSolutionReturnsItsActualNativePatch

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

open scoped InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularHighNativeReturnHasTheSameNormalizedCutoff

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1475:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_548cfcd474b0_B1475_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS"

private theorem cutoff_quotient_extends_smoothly
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W Q : Set V} {χ w : V → ℝ}
    (hW : IsOpen W) (hQ : IsCompact Q) (hQW : Q ⊆ W)
    (hχ : ContDiff ℝ ∞ χ) (hχQ : tsupport χ ⊆ Q)
    (hw : ContDiffOn ℝ ∞ w W) (hwn : ∀ z ∈ W, w z ≠ 0) :
    ContDiff ℝ ∞ (W.indicator (fun z => χ z / w z)) ∧
      tsupport (W.indicator (fun z => χ z / w z)) ⊆ Q := by
  let f := W.indicator (fun z => χ z / w z)
  have hOff (z : V) (hz : z ∉ Q) : f z = 0 := by
    have hχz := image_eq_zero_of_notMem_tsupport (f := χ) (fun hz' => hz (hχQ hz'))
    by_cases hzW : z ∈ W
    · simp [f, indicator_of_mem hzW, hχz]
    · exact indicator_of_notMem hzW _
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hzW : z ∈ W
    · apply (hχ.contDiffAt.div (hw.contDiffAt (hW.mem_nhds hzW)) (hwn z hzW)).congr_of_eventuallyEq
      filter_upwards [hW.mem_nhds hzW] with x hx
      exact indicator_of_mem hx _
    · have hzQ : z ∉ Q := fun h => hzW (hQW h)
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hQ.isClosed.isOpen_compl.mem_nhds hzQ] with x hx
      exact hOff x hx
  · apply closure_minimal _ hQ.isClosed
    intro z hz
    by_contra hzQ
    exact hz (hOff z hzQ)

run_cmd recordBoundary "SMOOTH_RECIPROCAL_CUTOFF"

set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
theorem the_actual_regular_high_native_return_has_the_same_normalized_zeroth_value :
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
  let μ := S.measure;
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  let adjPreferred := fun a q : P =>
    ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q);
  let tanFixed := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
  S.GeometryConditions →
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap) (adjPreferred a)) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (tanFixed a)) →
  ∀ a : P,
    let V := Model 4;
    let c := extChartAt (𝓡 4) a;
    let U := AdjointTensorChartReadout.chartDomain E J a;
    let I0 := TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0;
    let W0 := EuclideanSpace ℝ I0;
    let bF := stdOrthonormalBasis ℝ ad;
    let read0 := AdjointTensorChartReadout.localReadout E J (p := 0) g a bF;
    let r := Fintype.card I0;
    let A := EuclideanSpace ℝ (Fin r);
    let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let vol := (volume : Measure V);
    let box : Set V := {z | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
    let δ := fun (i : Fin 4) (f : V → A) x => fderiv ℝ f x (d i);
    let Tensor := ASDAdjoint.CovariantTensor E 0;
    let native0 := fun (T : Tensor) (q : P) =>
      CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0)
        ad g q ASDDomains.coefficientBasis (T q);
    ∀ (L : V ≃L[ℝ] V) (R : W0 ≃ₗᵢ[ℝ] A) (radius : ℝ), 0 < radius →
      let coord := fun z : V => c a + L z;
      let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
      0 < jac → Measure.map coord vol = ENNReal.ofReal (jac⁻¹) • vol →
      let W := Metric.ball (0 : V) radius;
      Metric.closedBall (0 : V) radius ⊆ box →
      coord '' Metric.closedBall (0 : V) radius ⊆ U →
      ContDiffOn ℝ ∞ (fun z : V => S.weight (c.symm (coord z))) W →
      Measurable S.weight → (∀ q : P, 0 < S.weight q) →
      ∀ Q : Set V, IsCompact Q → Q ⊆ W →
      let PhQ := c.symm '' (coord '' Q);
      ∀ (β : P → ℝ) (χ : V → ℝ),
        Measurable β → (∀ q ∉ PhQ, β q = 0) →
        ContDiff ℝ ∞ χ → tsupport χ ⊆ Q →
        (∀ z ∈ W, χ z = β (c.symm (coord z))) →
        let flat := vol.restrict W;
        ∀ k : ℕ,
          let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 k;
          let Jet := ASDDomains.JetSpace μ 0 k;
          let Native := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
          let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 k;
          ∀ X : Submodule ℝ Jet, (X : Set Jet) = Native →
            ∃ Q' : Set V, IsCompact Q' ∧ Q ⊆ Q' ∧ Q' ⊆ W ∧
              ∃ D > (0 : ℝ), ∀ T : Tensor,
                MemLp (native0 T) 2 μ →
                ∀ jets : List (Fin 4) → Lp A 2 flat,
                  (fun z : V => jets [] z) =ᵐ[flat] (fun z => R (read0 T (coord z))) →
                  (∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
                    ∀ v : V → A, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
                      (∫ z : V, inner ℝ (jets (i :: word) z) (v z) ∂flat) =
                        -(∫ z : V, inner ℝ (jets word z) (δ i v z) ∂flat)) →
                  ∃ (out : X) (seq : ℕ → Core),
                    Tendsto (fun n => coreJet (seq n)) atTop (𝓝 out.val) ∧
                    ‖out‖ ≤ D *
                      ∑ j : Fin (k+1), ∑ i : Fin j.val → Fin 4, ‖jets (List.ofFn i)‖ ∧
                    (∀ j : Fin (k+1), ∀ᵐ q ∂μ, q ∉ c.symm '' (coord '' Q') →
                      out.val.ofLp j q = 0) ∧
                    (fun q : P => out.val.ofLp 0 q) =ᵐ[μ]
                      native0 (fun q => β q • T q) := by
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
  intro E J g Aref Dref ad μ Adj Tan AdjMap TanMap adjPreferred tanFixed
    hGeom hadj htan a V c U I0 W0 bF read0 r A d vol box δ Tensor native0
    L R radius hr coord jac hjac hmap W hbox hchart hweight hweightM hweightPos
    Q hQ hQW PhQ β χ hβ hβzero hχ hχQ hχβ flat k Core Jet Native coreJet X hX
  let w (z : V) := S.weight (c.symm (coord z))
  let β' (q : P) := β q / S.weight q
  let χ' := W.indicator (fun z => χ z / w z)
  have hβ' : Measurable β' := hβ.div hweightM
  have hβ'zero (q : P) (hq : q ∉ PhQ) : β' q = 0 := by
    change β q / S.weight q = 0
    rw [hβzero q hq, zero_div]
  have hw (z : V) (_hz : z ∈ W) : w z ≠ 0 := (hweightPos (c.symm (coord z))).ne'
  have hχ' : ContDiff ℝ ∞ χ' ∧ tsupport χ' ⊆ Q :=
    cutoff_quotient_extends_smoothly Metric.isOpen_ball hQ hQW hχ hχQ hweight hw
  have hχ'β' (z : V) (hz : z ∈ W) : χ' z = β' (c.symm (coord z)) := by
    change W.indicator (fun x => χ x / w x) z = β (c.symm (coord z)) / w z
    rw [indicator_of_mem hz, hχβ z hz]
  have nativeReturn :=
    OriginalASDRegularWeakHighSolutionReturnsItsActualNativePatch.the_same_cutoff_regular_high_scalar_solution_returns_its_actual_native_patch
      S hGeom hadj htan a L R radius hr hjac hmap hbox hchart hweight
      Q hQ hQW β' χ' hβ' hβ'zero hχ'.1 hχ'.2 hχ'β' k X hX
  obtain ⟨Q', hQ', hQQ', hQ'W, D, hD, hNative⟩ := nativeReturn
  refine ⟨Q', hQ', hQQ', hQ'W, D, hD, ?_⟩
  intro T hT jets hJets hWeak
  obtain ⟨out, seq, hSeq, hNorm, hSupport, hValue⟩ :=
    hNative T hT jets hJets hWeak
  refine ⟨out, seq, hSeq, hNorm, hSupport, ?_⟩
  have hTensor : (fun q : P => (β' q * S.weight q) • T q) =
      (fun q : P => β q • T q) := by
    funext q
    exact congrArg (fun b : ℝ => b • T q)
      (div_mul_cancel₀ (β q) (hweightPos q).ne')
  exact hValue.trans (Eventually.of_forall (congrFun (congrArg native0 hTensor)))

run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_actual_regular_high_native_return_has_the_same_normalized_zeroth_value

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularHighNativeReturnHasTheSameNormalizedCutoff
