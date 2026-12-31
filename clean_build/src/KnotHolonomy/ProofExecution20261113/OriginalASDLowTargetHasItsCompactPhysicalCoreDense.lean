import KnotHolonomy.ProofExecution20261113.OriginalASDTargetSmoothCompactExhaustionMultipliers
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactScalarCutoffsPreserveNativeTargetTensors

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDLowTargetHasItsCompactPhysicalCoreDense

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B994:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_9e98d338aa7a_B994_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem representative_memLp {P E : Type*} [MeasurableSpace P]
    [NormedAddCommGroup E] {μ : Measure P} (u : Lp E 2 μ) (f : P → E)
    (h : (fun q => u q) =ᵐ[μ] f) : ∃ hf : MemLp f 2 μ, hf.toLp f = u := by
  have hf := (memLp_congr_ae h).mp (Lp.memLp u)
  exact ⟨hf, Lp.ext (hf.coeFn_toLp.trans h.symm)⟩

private def singleJet {β : Fin 1 → Type*} (x : β 0) : PiLp 2 β :=
  WithLp.toLp 2 (Fin.cases (motive := β) x (fun i => Fin.elim0 i))

private theorem singleJet_read {β : Fin 1 → Type*} (x : β 0) : singleJet x 0 = x := rfl

private theorem singleJet_tendsto {β : Fin 1 → Type*} [∀ j, TopologicalSpace (β j)]
    {f : ℕ → β 0} (v : PiLp 2 β) (hf : Tendsto f atTop (𝓝 (v 0))) :
    Tendsto (fun n => singleJet (f n)) atTop (𝓝 v) := by
  have h : Tendsto (fun n => Fin.cases (motive := β) (f n) (fun i => Fin.elim0 i) : ℕ → ∀ j : Fin 1, β j) atTop
      (𝓝 (WithLp.ofLp v)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    have hj := Fin.eq_zero j
    subst j
    exact hf
  exact (PiLp.continuous_toLp 2 β).continuousAt.tendsto.comp h

run_cmd recordBoundary "L2_AND_SINGLE_JET_DECLS_DONE"

theorem the_original_low_target_is_the_closure_of_its_actual_compact_core :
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
  let Y := ASDLinearization.TargetSpace S.measure 1;
  let C₀ := ASDLinearization.ScalarCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference S.nativeAdjoint 1;
  let C₂ := ASDLinearization.TwoFormCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference S.nativeAdjoint 1;
  let Kcore : Set Y :=
    {y | ∃ (b₀ : C₀) (b₂ : C₂) (F : ASDClosedGraph.TwoForm S.bundle) (K₀ : Set P),
      IsCompact K₀ ∧
      (∀ q ∉ K₀, b₀.val.val q = 0 ∧ b₂.val.val q = 0) ∧
      y = WithLp.toLp 2
        (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 0 0 b₀,
         ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 2 0 b₂) ∧
      ∀ q, b₂.val.val q = (F q).toContinuousMultilinearMap ∧
        ASDGeometry.hodgeAt (F := ASDAdjoint.Fiber S.bundle q) G S.metricData.metric q (F q) = F q};
  closure Kcore =
    ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint 1 := by
  intro K disk ν omega S G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : MeasurableSpace P := borel P
  intro Y C₀ C₂ Kcore
  classical
  change closure Kcore = closure (ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference S.nativeAdjoint 1)
  apply le_antisymm
  · apply closure_mono
    rintro y ⟨b₀, b₂, F, _, _, _, hy, hF⟩
    exact ⟨b₀, b₂, F, hy, hF⟩
  · apply closure_minimal _ isClosed_closure
    rintro y ⟨b₀, b₂, F, hy, hF⟩
    subst y
    obtain ⟨C, χ, hχ, _, hMultipliers⟩ :=
      OriginalASDTargetSmoothCompactExhaustionMultipliers.the_original_physical_target_has_smooth_compact_exhaustion_multipliers.{0}
        G S.measure
    let JValue (p j : ℕ) := CovariantSobolev.JetValue
      (n := 4) (r := ASDDomains.coefficientDimension) p j
    let L₂ (p : ℕ) := Lp (JValue p 0) 2 S.measure
    let core (p : ℕ) := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p 0
    let jet (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p) (j : ℕ) : P → JValue p j :=
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) T j
    let read (p : ℕ) (b : core p) : ASDDomains.JetSpace S.measure p 0 :=
      ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference.val.val
        S.nativeAdjoint p 0 b
    have makeCore (p : ℕ) (b : core p) (ρ : P → ℝ) (T : ASDAdjoint.CovariantTensor S.bundle p)
        (hSmooth : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
        (hOrb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p T)
        (hJet : ∀ q, jet p T 0 q = ρ q • jet p b.val.val 0 q)
        (mul : L₂ p →L[ℝ] L₂ p)
        (hValue : ∀ u : L₂ p, (fun q => mul u q) =ᵐ[S.measure] fun q => ρ q • u q) :
        ∃ b' : core p, b'.val.val = T ∧ read p b' 0 = mul (read p b 0) := by
      have hOld : (fun q => read p b 0 q) =ᵐ[S.measure] jet p b.val.val 0 :=
        (b.val.property.2 (0 : Fin 1)).coeFn_toLp
      have hAE : (fun q => mul (read p b 0) q) =ᵐ[S.measure] jet p T 0 := by
        filter_upwards [hValue (read p b 0), hOld] with q hc ho
        change mul (read p b 0) q = jet p T 0 q
        exact hc.trans ((congrArg (ρ q • ·) ho).trans (hJet q).symm)
      obtain ⟨hm, hEq⟩ := representative_memLp (mul (read p b 0)) (jet p T 0) hAE
      have hAll : ∀ j : Fin 1, MemLp (jet p T j.val) 2 S.measure := by
        intro j
        have hj := Fin.eq_zero j
        subst j
        exact hm
      let b' : core p := ⟨⟨T, hSmooth, hAll⟩, hOrb⟩
      exact ⟨b', rfl, hEq⟩
    obtain ⟨cut₀, _, hCut₀, hConv₀⟩ := hMultipliers (JValue 0 0)
    obtain ⟨cut₂, _, hCut₂, hConv₂⟩ := hMultipliers (JValue 2 0)
    let Ycut : ℕ → Y := fun n => WithLp.toLp 2
      (singleJet (cut₀ n (read 0 b₀ 0)), singleJet (cut₂ n (read 2 b₂ 0)))
    have hMem (n : ℕ) : Ycut n ∈ Kcore := by
      have hCompact : IsCompact (tsupport (χ n)) :=
        ((C.isCompact (n + 1)).of_isClosed_subset isClosed_closure (hχ n).2.1)
      obtain ⟨_, _, _, _, _, hTensor, hHodge⟩ :=
        OriginalASDCompactScalarCutoffsPreserveNativeTargetTensors.the_same_original_scalar_cutoff_preserves_compact_native_target_tensors
          S (χ n) (hχ n).1 hCompact
      obtain ⟨hs₀, ho₀, hz₀, hj₀⟩ := hTensor 0 b₀.val.val b₀.val.property.1 b₀.property
      obtain ⟨hs₂, ho₂, hz₂, hj₂⟩ := hTensor 2 b₂.val.val b₂.val.property.1 b₂.property
      obtain ⟨b'₀, hb'₀, hJet₀⟩ := makeCore 0 b₀ (χ n) _ hs₀ ho₀ hj₀ (cut₀ n) (hCut₀ n)
      obtain ⟨b'₂, hb'₂, hJet₂⟩ := makeCore 2 b₂ (χ n) _ hs₂ ho₂ hj₂ (cut₂ n) (hCut₂ n)
      let Fcut : ASDClosedGraph.TwoForm S.bundle := fun q => χ n q • F q
      obtain ⟨hAlternating, hSelfDual⟩ := hHodge F (fun q => (hF q).2)
      refine ⟨b'₀, b'₂, Fcut, tsupport (χ n), hCompact, ?_, ?_, ?_⟩
      · intro q hq
        exact ⟨(congrFun hb'₀ q).trans (hz₀ q hq), (congrFun hb'₂ q).trans (hz₂ q hq)⟩
      · change Ycut n = WithLp.toLp 2 (read 0 b'₀, read 2 b'₂)
        apply congrArg (WithLp.toLp 2)
        refine Prod.ext ?_ ?_
        · apply WithLp.ofLp_injective 2
          funext j
          have hj := Fin.eq_zero j
          subst j
          exact (singleJet_read _).trans hJet₀.symm
        · apply WithLp.ofLp_injective 2
          funext j
          have hj := Fin.eq_zero j
          subst j
          exact (singleJet_read _).trans hJet₂.symm
      · intro q
        refine ⟨?_, hSelfDual q⟩
        exact (congrFun hb'₂ q).trans ((congrArg (χ n q • ·) (hF q).1).trans (hAlternating q).symm)
    have h₀ := singleJet_tendsto (read 0 b₀) (hConv₀ (read 0 b₀ 0))
    have h₂ := singleJet_tendsto (read 2 b₂) (hConv₂ (read 2 b₂ 0))
    have hlimit : Tendsto Ycut atTop (𝓝 (WithLp.toLp 2 (read 0 b₀, read 2 b₂))) :=
      (WithLp.prod_continuous_toLp 2 _ _).continuousAt.tendsto.comp (h₀.prodMk_nhds h₂)
    exact mem_closure_of_tendsto hlimit (Eventually.of_forall hMem)

run_cmd recordBoundary "ORIGINAL_COMPACT_TARGET_CLOSURE_DECL_DONE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDLowTargetHasItsCompactPhysicalCoreDense
