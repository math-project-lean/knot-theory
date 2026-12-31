import KnotHolonomy.ProofExecution20261113.OriginalASDRegularNativeZeroTargetReadsAndReturnsItsActualCutoff
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularLocalFunctionRestoresItsActualCompactCores
import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryChartRecoversItsActualFirstAndSecondJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularPeriodicEntranceAndReturnGiveItsActualPhysicalCutoffSquare

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularRankZeroReturnIsTheSamePhysicalSquareOnItsCore

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1260:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_ebbbd72e12c9_B1260_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev V := EuclideanSpace ℝ (Fin 4)

private theorem smooth_extension_on_compact {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U Q : Set V} (hU : IsOpen U) (hQ : IsCompact Q) (hQU : Q ⊆ U)
    {f : V → F} (hf : ContDiffOn ℝ ∞ f U) :
    ∃ θ : V → F, ContDiff ℝ ∞ θ ∧ EqOn θ f Q := by
  obtain ⟨A, hA, hQA, hcAU, hcA⟩ := exists_open_between_and_isCompact_closure hQ hU hQU
  obtain ⟨O, hO, hcAO, hcOU, _⟩ := exists_open_between_and_isCompact_closure hcA hU hcAU
  obtain ⟨ρ, hρ, _, hSupport, hOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hO hcA.isClosed hcAO
  have hρU : tsupport ρ ⊆ U := by
    change closure (Function.support ρ) ⊆ U
    rw [hSupport]
    exact hcOU
  refine ⟨fun z => ρ z • f z, ?_, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ U
    · exact (hρ.contDiffOn.smul hf).contDiffAt (hU.mem_nhds hz)
    · have hOutside : z ∈ (tsupport ρ)ᶜ := fun hz' => hz (hρU hz')
      have hNear : ∀ᶠ x in 𝓝 z, x ∈ (tsupport ρ)ᶜ :=
        (isClosed_tsupport ρ).isOpen_compl.mem_nhds hOutside
      have hZero : (fun x => ρ x • f x) =ᶠ[𝓝 z] fun _ => (0 : F) :=
        hNear.mono fun x hx => by
          have hρx : ρ x = 0 := by
            by_contra h
            exact hx (subset_closure h)
          change ρ x • f x = 0
          rw [hρx, zero_smul]
      exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : V => (0 : F)) z).congr_of_eventuallyEq hZero
  · intro z hz
    have hρz : ρ z = 1 := (hOne z).mp (subset_closure (hQA hz))
    simp only [hρz, one_smul]

private theorem cutoff_square_support {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Set V} (hQ : IsCompact Q) {χ : V → ℝ} (hχQ : tsupport χ ⊆ Q) (θ : V → F) :
    tsupport (fun z => (χ z)^2 • θ z) ⊆ Q := by
  apply closure_minimal _ hQ.isClosed
  intro z hz
  by_contra hzQ
  have hχz : χ z = 0 := by
    by_contra h
    exact hzQ (hχQ (subset_closure h))
  apply hz
  simp only [hχz, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_smul]

run_cmd recordBoundary "COMPACT_SMOOTH_EXTENSION_AND_LITERAL_SQUARE_SUPPORT"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_regular_target_return_is_the_same_original_physical_square_on_the_native_core :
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
    let tr := trivializationAt ad (ASDAdjoint.Fiber E) a;
    let U := AdjointTensorChartReadout.chartDomain E J a;
    let I0 := TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0;
    let W0 := EuclideanSpace ℝ I0;
    let bF := stdOrthonormalBasis ℝ ad;
    let decode := fun y : W0 =>
      ∑ j : Fin ASDDomains.coefficientDimension, y ((fun i : Fin 0 => Fin.elim0 i),j) • bF j;
    let fromLocal := fun (f : V → W0) (q : P) =>
      @ite (ASDAdjoint.Fiber E q) (q ∈ c.source ∧ q ∈ tr.baseSet)
        (Classical.propDecidable _) (tr.symmL ℝ q (decode (f (c q)))) 0;
    ∀ (Q : Set V), IsCompact Q → Q ⊆ U →
      let muHaar := (volume : Measure V).restrict Q;
      let L := Lp W0 2 muHaar;
      let read0 := AdjointTensorChartReadout.localReadout E J (p := 0) g a bF;
      let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 0;
      let Jnative := ASDDomains.JetSpace μ 0 0;
      let Ynative := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 0;
      let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 0;
      ∀ χ : V → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Q →
        let χphys := fun p : P =>
          @ite ℝ (p ∈ c.source ∧ p ∈ tr.baseSet) (Classical.propDecidable _) (χ (c p)) 0;
        let square := fun (θ : V → W0) (z : V) => (χ z)^2 • θ z;
        (∀ s : Core, ∃ θ : V → W0, ContDiff ℝ ∞ θ ∧ Set.EqOn θ (read0 s.val.val) Q ∧
          HasCompactSupport (square θ) ∧ tsupport (square θ) ⊆ Q ∧
          ∀ p v, fromLocal (square θ) p = (χphys p)^2 • s.val.val p v) ∧
        ∀ (Y : Submodule ℝ Jnative), (Y : Set Jnative) = Ynative →
          ∀ (readY : Y →L[ℝ] L) (CutY : Y →L[ℝ] Y),
            (∀ (s : Core) (y : Y), y.val = coreJet s →
              (fun z : V => readY y z) =ᵐ[muHaar] read0 s.val.val) →
            (∀ (s : Core) (y : Y), y.val = coreJet s →
              ∀ θ : V → W0, ContDiff ℝ ∞ θ →
                (fun z : V => readY y z) =ᵐ[muHaar] θ →
                ∃ b : Core, (∀ q v, b.val.val q v = fromLocal (square θ) q) ∧ (CutY y).val = coreJet b) →
            ∀ (s : Core) (y : Y), y.val = coreJet s →
              ∃ b : Core, b.val.val = (fun p : P => (χphys p)^2 • s.val.val p) ∧ (CutY y).val = coreJet b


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
  let Aref := S.reference.val.val
  let Dref := S.nativeAdjoint
  let ad := ASDAdjoint.AdjointModel
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.withContext do
      let target ← Lean.Meta.whnfR (← goal.getType)
      Lean.Elab.Tactic.replaceMainGoal [← goal.change target]
  intro _hGeom _hAdj _hTan a Vphys c tr U I0 W0 bF decode fromLocal
    Q hQ hQU muHaar L read0 Core Jnative Ynative coreJet χ _hχ hχQ χphys square
  have hU : IsOpen U := AdjointTensorLocalOperator.chartDomain_isOpen E J a
  have chooseCore (s : Core) :
      ∃ θ : V → W0, ContDiff ℝ ∞ θ ∧ EqOn θ (read0 s.val.val) Q ∧
        HasCompactSupport (square θ) ∧ tsupport (square θ) ⊆ Q ∧
        ∀ p v, fromLocal (square θ) p = (χphys p)^2 • s.val.val p v := by
    let f0 : V → W0 := read0 s.val.val
    have hf : ContDiffOn ℝ ∞ f0 U :=
      AdjointTensorChartReadout.localReadout_smooth E J g a bF s.val.val s.val.property.1
    obtain ⟨θ, hθ, hθQ⟩ := smooth_extension_on_compact hU hQ hQU hf
    have hSQ : tsupport (square θ) ⊆ Q := cutoff_square_support hQ hχQ θ
    have hCompact : HasCompactSupport (square θ) :=
      hQ.of_isClosed_subset (isClosed_tsupport (square θ)) hSQ
    refine ⟨θ, hθ, hθQ, hCompact, hSQ, ?_⟩
    run_tac liftM (recordBoundary "EXACT_SMOOTH_RANK_ZERO_REPRESENTATIVE_ON_SAME_Q")
    intro p v
    by_cases hp : p ∈ c.source ∧ p ∈ tr.baseSet
    · have hPhys : χphys p = χ (c p) := ite_eq_left hp
      have hLocal : fromLocal (square θ) p = tr.symmL ℝ p (decode (square θ (c p))) :=
        ite_eq_left hp
      rw [hPhys, hLocal]
      have hScale (k : ℝ) (y : W0) : decode (k • y) = k • decode y := by
        change (∑ j : Fin ASDDomains.coefficientDimension,
          (k * y ((fun i : Fin 0 => Fin.elim0 i), j)) • bF j) =
            k • ∑ j : Fin ASDDomains.coefficientDimension, y ((fun i : Fin 0 => Fin.elim0 i), j) • bF j
        rw [Finset.smul_sum]
        simp only [smul_smul]
      change tr.symmL ℝ p (decode ((χ (c p))^2 • θ (c p))) =
        (χ (c p))^2 • s.val.val p v
      rw [hScale, map_smul]
      by_cases hCut : χ (c p) = 0
      · simp [hCut]
      · have hAt : c p ∈ Q := hχQ (subset_closure hCut)
        have hValue : θ (c p) = f0 (c p) := hθQ hAt
        let reading (j : Fin ASDDomains.coefficientDimension) (q : P)
            (w : Fin 0 → TangentSpace (𝓡 4) q) : ℝ :=
          inner ℝ (tr.continuousLinearMapAt ℝ q (s.val.val q w)) (bF j)
        have hCoeff (j : Fin ASDDomains.coefficientDimension) :
            f0 (c p) ((fun i : Fin 0 => Fin.elim0 i), j) = reading j p v := by
          have hBefore :
              f0 (c p) ((fun i : Fin 0 => Fin.elim0 i), j) =
                reading j (c.symm (c p)) (fun i => Fin.elim0 i) := by
            change (AdjointTensorChartReadout.localReadout E J (p := 0) g a bF s.val.val)
              (c p) ((fun i : Fin 0 => Fin.elim0 i), j) = _
            rw [AdjointTensorChartReadout.localReadout_full_value]
            change reading j (c.symm (c p)) _ = reading j (c.symm (c p)) (fun i => Fin.elim0 i)
            exact congrArg (reading j (c.symm (c p))) (Subsingleton.elim _ _)
          exact hBefore.trans ((congrArg (fun q => reading j q (fun i => Fin.elim0 i))
            (c.left_inv hp.1)).trans (congrArg (reading j p) (Subsingleton.elim _ _)))
        let value := tr.continuousLinearMapAt ℝ p (s.val.val p v)
        have hDecode : decode (f0 (c p)) = value := by
          change (∑ j : Fin ASDDomains.coefficientDimension,
            f0 (c p) ((fun i : Fin 0 => Fin.elim0 i), j) • bF j) = value
          calc
            _ = ∑ j : Fin ASDDomains.coefficientDimension, inner ℝ (bF j) value • bF j := by
              apply Finset.sum_congr rfl
              intro j _
              rw [hCoeff]
              change inner ℝ value (bF j) • bF j = inner ℝ (bF j) value • bF j
              exact congrArg (fun t : ℝ => t • bF j) (real_inner_comm (bF j) value)
            _ = _ := bF.sum_repr' value
        rw [hValue, hDecode]
        change (χ (c p))^2 • tr.symmL ℝ p (tr.continuousLinearMapAt ℝ p (s.val.val p v)) = _
        rw [tr.symmL_continuousLinearMapAt hp.2]
    · have hPhys : χphys p = 0 := ite_eq_right hp
      have hLocal : fromLocal (square θ) p = 0 := ite_eq_right hp
      rw [hPhys, hLocal]
      simp
  run_tac liftM (recordBoundary "EXACT_ORTHONORMAL_RECONSTRUCTION_AND_PHYSICAL_SQUARE")
  refine ⟨chooseCore, ?_⟩
  intro Y _hY readY CutY hRead hReturn s y hy
  obtain ⟨θ, hθ, hθQ, _, _, hPhysical⟩ := chooseCore s
  have hLocalRead : (fun z : V => readY y z) =ᵐ[muHaar] θ :=
    (hRead s y hy).trans (hθQ.symm.aeEq_restrict hQ.measurableSet)
  obtain ⟨b, hb, hJet⟩ := hReturn s y hy θ hθ hLocalRead
  refine ⟨b, ?_, hJet⟩
  funext p
  apply ContinuousMultilinearMap.ext
  intro v
  change b.val.val p v = (χphys p)^2 • s.val.val p v
  exact (hb p v).trans (hPhysical p v)
  run_tac liftM (recordBoundary "ACTUAL_TARGET_CORE_AND_EXACT_COMPLETED_JET")

run_cmd recordBoundary "DECLARATION_DONE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularRankZeroReturnIsTheSamePhysicalSquareOnItsCore
