import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryChartRecoversItsActualFirstAndSecondJets
import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryChartL2HasItsActualReadAndZeroExtension
import KnotHolonomy.ProofExecution20261113.AdjointLocalCoreCompletion

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeH2ReadsItsActualRegularChartOrdinaryJets

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1236:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_46a119d80fe2_B1236_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open KnotHolonomy.ProofExecution20261113
open scoped Matrix InnerProductSpace

private abbrev V4 := Model 4

private theorem realize_bounded_l2_map
    {P V A : Type*} [MeasurableSpace P] [MeasurableSpace V]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    {μ : Measure P} {haar : Measure V} (C : ℝ) (value : Lp A 2 μ → V → A)
    (hMem : ∀ f, MemLp (value f) 2 haar)
    (hAdd : ∀ f g, value (f + g) =ᵐ[haar] value f + value g)
    (hSmul : ∀ (r : ℝ) f, value (r • f) =ᵐ[haar] r • value f)
    (hBound : ∀ f, (eLpNorm (value f) 2 haar).toReal ≤ C * ‖f‖) :
    ∃ R : Lp A 2 μ →L[ℝ] Lp A 2 haar,
      (∀ f, (fun z => R f z) =ᵐ[haar] value f) ∧ ∀ f, ‖R f‖ ≤ C * ‖f‖ := by
  let Rl : Lp A 2 μ →ₗ[ℝ] Lp A 2 haar :=
    { toFun := fun f => (hMem f).toLp (value f)
      map_add' := by
        intro f g
        apply Lp.ext
        exact ((hMem (f + g)).coeFn_toLp.trans (hAdd f g)).trans
          ((Lp.coeFn_add _ _).trans ((hMem f).coeFn_toLp.add (hMem g).coeFn_toLp)).symm
      map_smul' := by
        intro r f
        apply Lp.ext
        exact ((hMem (r • f)).coeFn_toLp.trans (hSmul r f)).trans
          ((Lp.coeFn_smul r _).trans ((hMem f).coeFn_toLp.const_smul r)).symm }
  have hNorm (f : Lp A 2 μ) : ‖Rl f‖ ≤ C * ‖f‖ := by
    change ‖(hMem f).toLp (value f)‖ ≤ C * ‖f‖
    simpa only [Lp.norm_toLp] using hBound f
  exact ⟨Rl.mkContinuous C hNorm, fun f => (hMem f).coeFn_toLp, hNorm⟩

private theorem real_l2_bound {a b k : ℝ≥0∞} (hk : k ≠ ⊤) (hb : b ≠ ⊤)
    (h : a ≤ k ^ (1 / (2 : ℝ≥0∞)).toReal * b) :
    a.toReal ≤ (1 + (k ^ (1 / (2 : ℝ≥0∞)).toReal).toReal) * b.toReal := by
  have hPow := ENNReal.rpow_ne_top_of_nonneg (y := (1 / (2 : ℝ≥0∞)).toReal)
    ENNReal.toReal_nonneg hk
  have hReal := ENNReal.toReal_mono (ENNReal.mul_ne_top hPow hb) h
  rw [ENNReal.toReal_mul] at hReal
  exact hReal.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)) ENNReal.toReal_nonneg)

private theorem restricted_l2_map {V F : Type*} [MeasurableSpace V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ ν : Measure V} {c : ℝ≥0∞}
    (hc : c ≠ ⊤) (hμν : ν ≤ c • μ) :
    ∃ R : Lp F 2 μ →L[ℝ] Lp F 2 ν, ∀ f, (fun z => R f z) =ᵐ[ν] f := by
  have hAC := (Measure.absolutelyContinuous_of_le_smul hμν).ae_le
  let C := 1 + (c ^ (1 / (2 : ℝ≥0∞)).toReal).toReal
  obtain ⟨R, hR, _⟩ := realize_bounded_l2_map (μ := μ) (haar := ν) C
    (fun f : Lp F 2 μ => (f : V → F))
    (fun f => (Lp.memLp f).of_measure_le_smul hc hμν)
    (fun f g => (Lp.coeFn_add f g).filter_mono hAC)
    (fun r f => (Lp.coeFn_smul r f).filter_mono hAC)
    (fun f => by
      rw [Lp.norm_def]
      exact real_l2_bound hc (Lp.eLpNorm_ne_top f) (by
        simpa only [smul_eq_mul] using
          (eLpNorm_le_of_measure_le_smul (p := 2) (f := (f : V → F)) hμν)))
  exact ⟨R, hR⟩

private theorem linearity_on_dense_values {A X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (entry : A → X) (hd : DenseRange entry) (f : X → Y) (hf : Continuous f)
    (hAdd : ∀ a b, f (entry a + entry b) = f (entry a) + f (entry b))
    (hSmul : ∀ (r : ℝ) a, f (r • entry a) = r • f (entry a)) :
    ∃ R : X →L[ℝ] Y, ∀ x, R x = f x := by
  have ha : ∀ x y : X, f (x + y) = f x + f y :=
    hd.induction_on₂
      (p := fun x y => f (x + y) = f x + f y)
      (isClosed_eq (hf.comp (continuous_fst.add continuous_snd))
        ((hf.comp continuous_fst).add (hf.comp continuous_snd))) hAdd
  have hs (r : ℝ) (x : X) : f (r • x) = r • f x :=
    hd.induction_on x
      (isClosed_eq (hf.comp (continuous_const.smul continuous_id)) (hf.const_smul r))
      (hSmul r)
  exact ⟨⟨{ toFun := f, map_add' := ha, map_smul' := hs }, hf⟩, fun _ => rfl⟩

run_cmd recordBoundary "DENSE_REAL_LINEAR_AND_MEASURE_DOMINATED_L2_MAPS"

private theorem coefficient_multiplier {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Q : Set V4} (hQ : IsCompact Q)
    (a : V4 → F →L[ℝ] H) (ha : ContinuousOn a Q)
    (bound : ℝ) (hB : 0 ≤ bound) (hb : ∀ x ∈ Q, ‖a x‖ ≤ bound) :
    let μ := (volume : Measure V4).restrict Q
    ∃ M : Lp F 2 μ →L[ℝ] Lp H 2 μ,
      ∀ f : Lp F 2 μ, (fun x => M f x) =ᵐ[μ] fun x => a x (f x) := by
  intro μ
  have hA : ∀ᵐ x ∂μ, ‖a x‖ ≤ bound := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure V4)) hQ.measurableSet] with x hx
    exact hb x hx
  have hMeas : AEStronglyMeasurable a μ := ha.aestronglyMeasurable_of_isCompact hQ hQ.measurableSet
  have hNorm (f : Lp F 2 μ) : ∀ᵐ x ∂μ, ‖a x (f x)‖ ≤ bound * ‖f x‖ :=
    hA.mono fun x hx => ((a x).le_opNorm (f x)).trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hApply : Continuous (fun p : (F →L[ℝ] H) × F => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  let mapMem (f : Lp F 2 μ) : MemLp (fun x => a x (f x)) 2 μ :=
    (Lp.memLp f).of_le_mul
      (hApply.comp_aestronglyMeasurable
        (hMeas.prodMk (Lp.aestronglyMeasurable f))) (hNorm f)
  let mulLp (f : Lp F 2 μ) : Lp H 2 μ := (mapMem f).toLp (fun x => a x (f x))
  have hRead (f : Lp F 2 μ) : (fun x => mulLp f x) =ᵐ[μ] fun x => a x (f x) :=
    (mapMem f).coeFn_toLp
  let lin : Lp F 2 μ →ₗ[ℝ] Lp H 2 μ :=
    { toFun := mulLp
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [hRead (f + g), Lp.coeFn_add f g, hRead f, hRead g,
          Lp.coeFn_add (mulLp f) (mulLp g)] with x hfg hx hf hg hadd
        change mulLp (f + g) x = (mulLp f + mulLp g) x
        rw [hfg, hadd]
        change a x ((f + g) x) = mulLp f x + mulLp g x
        rw [hf, hg, show (f + g) x = f x + g x from hx, map_add]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [hRead (c • f), Lp.coeFn_smul c f, hRead f,
          Lp.coeFn_smul c (mulLp f)] with x hcf hx hf hc
        change mulLp (c • f) x = (c • mulLp f) x
        rw [hcf, hc]
        change a x ((c • f) x) = c • mulLp f x
        rw [show (c • f) x = c • f x from hx, hf, map_smul] }
  refine ⟨lin.mkContinuous bound (fun f => ?_), hRead⟩
  change ‖mulLp f‖ ≤ bound * ‖f‖
  rw [Lp.norm_def, eLpNorm_congr_ae (hRead f), Lp.norm_def]
  have hn := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (mapMem f).aestronglyMeasurable (hNorm f) 2
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) hn).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB])

section PairedLp

variable {V F H : Type*} [MeasurableSpace V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  (μ : Measure V)

private def pairLp : (Lp F 2 μ × Lp H 2 μ) →L[ℝ] Lp (F × H) 2 μ :=
  ((ContinuousLinearMap.inl ℝ F H).compLpL 2 μ).comp
    (ContinuousLinearMap.fst ℝ (Lp F 2 μ) (Lp H 2 μ)) +
  ((ContinuousLinearMap.inr ℝ F H).compLpL 2 μ).comp
    (ContinuousLinearMap.snd ℝ (Lp F 2 μ) (Lp H 2 μ))

private theorem pairLp_read (f : Lp F 2 μ) (g : Lp H 2 μ) :
    (fun z => pairLp μ (f,g) z) =ᵐ[μ] fun z => (f z,g z) := by
  let L := ContinuousLinearMap.inl ℝ F H
  let R := ContinuousLinearMap.inr ℝ F H
  have h0 : (fun z => L.compLpL 2 μ f z) =ᵐ[μ] fun z => L (f z) := L.coeFn_compLpL f
  have h1 : (fun z => R.compLpL 2 μ g z) =ᵐ[μ] fun z => R (g z) := R.coeFn_compLpL g
  change (fun z => (L.compLpL 2 μ f + R.compLpL 2 μ g) z) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_add (L.compLpL 2 μ f) (R.compLpL 2 μ g), h0, h1]
    with z hz ha hb
  change _ = (f z,g z)
  rw [show (L.compLpL 2 μ f + R.compLpL 2 μ g) z =
      L.compLpL 2 μ f z + R.compLpL 2 μ g z from hz, ha, hb]
  change (f z + 0, 0 + g z) = (f z,g z)
  rw [add_zero, zero_add]

end PairedLp

run_cmd recordBoundary "BOUNDED_ACTUAL_MULTIPLIERS_AND_PAIRED_REPRESENTATIVES"

section OrdinarySlots

variable {X F0 F1 F2 : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F0] [NormedSpace ℝ F0]
  [NormedAddCommGroup F1] [NormedSpace ℝ F1]
  [NormedAddCommGroup F2] [NormedSpace ℝ F2]

private theorem assemble_ordinary_jets {Q : Set V4} (hQ : IsCompact Q)
    (D : Fin 4 → V4 → (F0 × F1) →L[ℝ] F0)
    (H : Fin 4 → Fin 4 → V4 → (F0 × (F1 × F2)) →L[ℝ] F0)
    (hD : ∀ i, ContinuousOn (D i) Q) (hH : ∀ i j, ContinuousOn (H i j) Q)
    (bound : ℝ) (hB : 0 ≤ bound)
    (hBound : ∀ z ∈ Q, (∀ i, ‖D i z‖ ≤ bound) ∧ ∀ i j, ‖H i j z‖ ≤ bound) :
    let μ := (volume : Measure V4).restrict Q
    let L := Lp F0 2 μ
    ∀ (R0 : X →L[ℝ] L) (R1 : X →L[ℝ] Lp F1 2 μ) (R2 : X →L[ℝ] Lp F2 2 μ),
    ∃ R : X →L[ℝ] L × ((Fin 4 → L) × (Fin 4 → Fin 4 → L)),
      (∀ x : X, (R x).1 = R0 x) ∧
      (∀ x i, (fun z => (R x).2.1 i z) =ᵐ[μ] fun z => D i z (R0 x z,R1 x z)) ∧
      ∀ x i j, (fun z => (R x).2.2 i j z) =ᵐ[μ] fun z => H i j z (R0 x z,(R1 x z,R2 x z)) := by
  intro μ L R0 R1 R2
  choose Md hMd using fun i => coefficient_multiplier hQ (D i) (hD i) bound hB
    (fun z hz => (hBound z hz).1 i)
  choose Mh hMh using fun i j => coefficient_multiplier hQ (H i j) (hH i j) bound hB
    (fun z hz => (hBound z hz).2 i j)
  let C01 : X →L[ℝ] Lp (F0 × F1) 2 μ := (pairLp μ).comp (R0.prod R1)
  let C12 : X →L[ℝ] Lp (F1 × F2) 2 μ := (pairLp μ).comp (R1.prod R2)
  let C012 : X →L[ℝ] Lp (F0 × (F1 × F2)) 2 μ := (pairLp μ).comp (R0.prod C12)
  let R := R0.prod ((ContinuousLinearMap.pi fun i => (Md i).comp C01).prod
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j => (Mh i j).comp C012))
  refine ⟨R, fun _ => rfl, ?_, ?_⟩
  · intro x i
    change (fun z => Md i (C01 x) z) =ᵐ[μ] _
    exact (hMd i (C01 x)).trans
      ((pairLp_read μ (R0 x) (R1 x)).mono fun z hz => congrArg (D i z) hz)
  · intro x i j
    change (fun z => Mh i j (C012 x) z) =ᵐ[μ] _
    refine (hMh i j (C012 x)).trans ?_
    filter_upwards [pairLp_read μ (R0 x) (C12 x), pairLp_read μ (R1 x) (R2 x)] with z ha hb
    change H i j z (pairLp μ (R0 x, C12 x) z) = _
    change pairLp μ (R1 x, R2 x) z = (R1 x z,R2 x z) at hb
    rw [ha]
    exact congrArg (fun y => H i j z (R0 x z, y)) hb

end OrdinarySlots

run_cmd recordBoundary "SAME_21_L2_SLOTS_PACKED"

private def nativeCoreName (leaf : String) : Lean.Name :=
  (Lean.Name.mkNum `_private.KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace 0).append
    (Lean.Name.str `KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace leaf)

-- Exact algebraic operations and their jet-map laws in the frozen native parent closure.
local macro "nativeCoreAdd" : term => pure (Lean.mkIdent (nativeCoreName "core_add"))
local macro "nativeCoreSmul" : term => pure (Lean.mkIdent (nativeCoreName "core_smul"))
local macro "nativeJetAdd" : term => pure (Lean.mkIdent (nativeCoreName "jetMap_add"))
local macro "nativeJetSmul" : term => pure (Lean.mkIdent (nativeCoreName "jetMap_smul"))
local macro "nativeTensorAdd" : term => pure (Lean.mkIdent (nativeCoreName "jet_add"))
local macro "nativeTensorSmul" : term => pure (Lean.mkIdent (nativeCoreName "jet_smul"))

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_actual_native_H2_completion_has_the_same_bounded_regular_ordinary_jet_read :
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
  S.GeometryConditions →
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight →
  (∀ p : P, 0 < S.weight p) →
  ∀ a : P,
    let V := Model 4;
    let I := fun k : ℕ => TensorHSReadout.Index 4 ASDDomains.coefficientDimension k;
    let W := fun k : ℕ => EuclideanSpace ℝ (I k);
    let c := extChartAt (𝓡 4) a;
    let U := AdjointTensorChartReadout.chartDomain E J a;
    let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let bF := stdOrthonormalBasis ℝ ad;
    let A : V → Matrix (Fin 4) (Fin 4) ℝ := fun z => ((fun i j : Fin 4 =>
      (ChartSmoothMetricFrame.frameCoeff g a z i).ofLp j) : Matrix (Fin 4) (Fin 4) ℝ);
    let AI := fun z : V =>
      @Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (A z);
    let Zero := fun k z => AdjointTensorLocalOperator.zeroOrderMatrix E J g Aref Dref a bF k z;
    let Recover := fun (k : ℕ) (i : Fin 4) (z : V) (y : W k × W (k+1)) =>
      (WithLp.toLp 2 (fun q : I k => ∑ l : Fin 4, AI z i l *
        (y.2 (Fin.cons l q.1, q.2) - (Zero k z).mulVec (WithLp.ofLp y.1) (Fin.cons l q.1, q.2))) : W k);
    IsOpen U ∧ c a ∈ U ∧
    (∀ z ∈ U, (A z).det ≠ 0 ∧ AI z * A z = 1) ∧
    ∃ (D0 : Fin 4 → V → (W 0 × W 1) →L[ℝ] W 0)
      (D1 : Fin 4 → V → (W 1 × W 2) →L[ℝ] W 1)
      (H : Fin 4 → Fin 4 → V → (W 0 × (W 1 × W 2)) →L[ℝ] W 0),
      (∀ i, ContDiffOn ℝ ∞ (D0 i) U ∧ ContDiffOn ℝ ∞ (D1 i) U) ∧
      (∀ i j, ContDiffOn ℝ ∞ (H i j) U) ∧
      (∀ i z, z ∈ U →
        (∀ y : W 0 × W 1, D0 i z y = Recover 0 i z y) ∧
        (∀ y : W 1 × W 2, D1 i z y = Recover 1 i z y)) ∧
      (∀ i j z, z ∈ U → ∀ y : W 0 × (W 1 × W 2),
        H i j z y =
          (fderiv ℝ (D0 j) z (d i)) (y.1,y.2.1) +
            D0 j z (D0 i z (y.1,y.2.1), D1 i z y.2)) ∧
      (∀ (T : ASDAdjoint.CovariantTensor E 0)
        (hT : CovariantSobolev.SmoothTensor ad T),
        let f0 := AdjointTensorChartReadout.localReadout E J (p := 0) g a bF
          (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hT 0);
        let f1 := AdjointTensorChartReadout.localReadout E J (p := 1) g a bF
          (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hT 1);
        let f2 := AdjointTensorChartReadout.localReadout E J (p := 2) g a bF
          (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hT 2);
        ContDiffOn ℝ ∞ f0 U ∧ ContDiffOn ℝ ∞ f1 U ∧ ContDiffOn ℝ ∞ f2 U ∧
        ∀ z ∈ U,
          (∀ i, D0 i z (f0 z,f1 z) = fderiv ℝ f0 z (d i) ∧
            D1 i z (f1 z,f2 z) = fderiv ℝ f1 z (d i)) ∧
          ∀ i j, H i j z (f0 z,(f1 z,f2 z)) =
            fderiv ℝ (fun x => fderiv ℝ f0 x (d j)) z (d i)) ∧
      (∀ Q : Set V, IsCompact Q → Q ⊆ U →
        ∃ M > (0 : ℝ), ∀ z ∈ Q,
          (∀ i, ‖D0 i z‖ ≤ M ∧ ‖D1 i z‖ ≤ M) ∧
          ∀ i j, ‖H i j z‖ ≤ M) ∧
      let μ := S.measure;
      let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
      let Xjet := ASDDomains.JetSpace μ 0 2;
      let Xnative := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 2;
      let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2;
      ∀ (Q : Set V), IsCompact Q → Q ⊆ U →
        let muHaar := (volume : Measure V).restrict Q;
        let L := fun k : ℕ => Lp (W k) 2 muHaar;
        let JetOrd := L 0 × ((Fin 4 → L 0) × (Fin 4 → Fin 4 → L 0));
        ∀ (X : Submodule ℝ Xjet), (X : Set Xjet) = Xnative →
          ∃ Mx > (0 : ℝ), ∃ (R0 : X →L[ℝ] L 0) (R1 : X →L[ℝ] L 1)
            (R2 : X →L[ℝ] L 2) (R : X →L[ℝ] JetOrd),
            (∀ x : X, ‖R x‖ ≤ Mx * ‖x.val‖) ∧
            (∀ x : X, (R x).1 = R0 x) ∧
            (∀ (x : X) (i : Fin 4), (fun z : V => (R x).2.1 i z) =ᵐ[muHaar]
              fun z => D0 i z (R0 x z,R1 x z)) ∧
            (∀ (x : X) (i j : Fin 4), (fun z : V => (R x).2.2 i j z) =ᵐ[muHaar]
              fun z => H i j z (R0 x z,(R1 x z,R2 x z))) ∧
            ∀ (a' : Core) (x : X), x.val = coreJet a' →
              let T := a'.val.val;
              let hT := a'.val.property.1;
              let f0 := AdjointTensorChartReadout.localReadout E J (p := 0) g a bF
                (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hT 0);
              let f1 := AdjointTensorChartReadout.localReadout E J (p := 1) g a bF
                (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hT 1);
              let f2 := AdjointTensorChartReadout.localReadout E J (p := 2) g a bF
                (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hT 2);
              (fun z : V => R0 x z) =ᵐ[muHaar] f0 ∧
              (fun z : V => R1 x z) =ᵐ[muHaar] f1 ∧
              (fun z : V => R2 x z) =ᵐ[muHaar] f2 ∧
              (∀ i : Fin 4, (fun z : V => (R x).2.1 i z) =ᵐ[muHaar]
                (fun z => fderiv ℝ f0 z (d i))) ∧
              ∀ i j : Fin 4, (fun z : V => (R x).2.2 i j z) =ᵐ[muHaar]
                (fun z => fderiv ℝ (fun y => fderiv ℝ f0 y (d j)) z (d i))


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
  intro hGeom hw hwPos a V I Wd c U d bF A AI Zero Recover
  obtain ⟨hU, hCenter, hAI, D0, D1, H, hD, hH, hP, hHV, hJet, hBounds⟩ :=
    OriginalASDOrdinaryChartRecoversItsActualFirstAndSecondJets.the_actual_regular_frame_recovers_the_same_first_and_second_coordinate_jets
      S hGeom hw hwPos a
  refine ⟨hU, hCenter, hAI, D0, D1, H, hD, hH, hP, hHV, hJet, hBounds, ?_⟩
  intro μ Core Xjet Xnative coreJet Q hQ hQU muHaar L JetOrd X hX
  have hQt : Q ⊆ c.target := fun z hz => (hQU hz).1
  let ρ : V → ℝ := AdjointCoordinateDensity.density G g a
  let muW : Measure V := LocalWeightedMatrixIBP.localWeightedVolume U ρ
  obtain ⟨_, _, lo, _, hlo, _, _, hLo, _, _⟩ :=
    OriginalASDOrdinaryChartL2HasItsActualReadAndZeroExtension.the_actual_regular_chart_has_its_bounded_read_and_supported_zero_extension
      S hGeom a Q hQ hQt
  have hRestriction : muW.restrict Q = muHaar.withDensity (fun z => ENNReal.ofReal (ρ z)) := by
    change ((volume.restrict U).withDensity (fun z => ENNReal.ofReal (ρ z))).restrict Q =
      (volume.restrict Q).withDensity (fun z => ENNReal.ofReal (ρ z))
    rw [restrict_withDensity hQ.measurableSet, Measure.restrict_restrict_of_subset hQU]
  have hLower : ENNReal.ofReal lo • muHaar ≤ muW.restrict Q := hRestriction.symm ▸ hLo
  have hLo0 : ENNReal.ofReal lo ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hlo)
  have hLoTop : (ENNReal.ofReal lo)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hLo0
  have hDom : muHaar ≤ (ENNReal.ofReal lo)⁻¹ • muW := by
    calc
      _ = (ENNReal.ofReal lo)⁻¹ • (ENNReal.ofReal lo • muHaar) := by
        rw [smul_smul, ENNReal.inv_mul_cancel hLo0 ENNReal.ofReal_ne_top, one_smul]
      _ ≤ (ENNReal.ofReal lo)⁻¹ • muW.restrict Q := smul_le_smul_left _ hLower
      _ ≤ _ := smul_le_smul_left _ Measure.restrict_le_self
  have hAC : muHaar ≪ muW := Measure.absolutelyContinuous_of_le_smul hDom
  run_tac liftM (recordBoundary "ACTUAL_LOWER_DENSITY_DOMINATES_SAME_RESTRICTED_HAAR")
  let coreIn (v : Core) : X :=
    ⟨coreJet v, by
      change coreJet v ∈ (X : Set Xjet)
      rw [hX]
      exact (ASDDomains.ofCore E J S.atlas g μ Aref Dref 0 2 v).property⟩
  have hCoreRange : Subtype.val '' Set.range coreIn = Set.range coreJet := by
    ext y
    constructor
    · rintro ⟨x, ⟨v, rfl⟩, rfl⟩
      exact ⟨v,rfl⟩
    · rintro ⟨v,rfl⟩
      exact ⟨coreIn v, ⟨v,rfl⟩,rfl⟩
  have hDense : DenseRange coreIn := by
    intro x
    rw [closure_subtype, hCoreRange]
    have hx : x.val ∈ (X : Set Xjet) := x.property
    rw [hX] at hx
    exact hx
  let toSob (x : X) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 2 :=
    ⟨x.val, by
      change x.val ∈ Xnative
      rw [← hX]
      exact x.property⟩
  have hInto : Continuous toSob := (Isometry.of_dist_eq (f := toSob) (fun _ _ => rfl)).continuous
  have hOfCore (v : Core) : toSob (coreIn v) = ASDDomains.ofCore E J S.atlas g μ Aref Dref 0 2 v :=
    Subtype.ext rfl
  let plusCore : Core → Core → Core := nativeCoreAdd E J S.atlas g μ Aref Dref 0 2
  let smulCore : ℝ → Core → Core := nativeCoreSmul E J S.atlas g μ Aref Dref 0 2
  have hPlus (v w : Core) : coreIn (plusCore v w) = coreIn v + coreIn w :=
    Subtype.ext (nativeJetAdd E J S.atlas g μ Aref Dref 0 2 v w)
  have hSmul (k : ℝ) (v : Core) : coreIn (smulCore k v) = k • coreIn v :=
    Subtype.ext (nativeJetSmul E J S.atlas g μ Aref Dref 0 2 k v)
  let r := ASDDomains.coefficientDimension
  let rk (j : Fin 3) := CovariantSobolev.tensorRank 0 j.val
  let coreRead (j : Fin 3) (v : Core) : V → Wd (rk j) :=
    AdjointTensorChartReadout.localReadout E J g a bF
      (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref v.val.val v.val.property.1 j.val)
  have hPlusRead (j : Fin 3) (v w : Core) :
      coreRead j (plusCore v w) = coreRead j v + coreRead j w := by
    have h := nativeTensorAdd E J g Aref Dref v.val.val w.val.val v.val.property.1 w.val.property.1 j.val
    have h' := congrArg (fun t => AdjointTensorChartReadout.localReadout E J (p := rk j) g a bF t) h
    rw [map_add] at h'
    exact h'
  have hSmulRead (j : Fin 3) (k : ℝ) (v : Core) :
      coreRead j (smulCore k v) = k • coreRead j v := by
    have h := nativeTensorSmul E J g Aref Dref v.val.val v.val.property.1 k j.val
    have h' := congrArg (fun t => AdjointTensorChartReadout.localReadout E J (p := rk j) g a bF t) h
    rw [map_smul] at h'
    exact h'
  run_tac liftM (recordBoundary "ACTUAL_DENSE_CORE_AND_COVARIANT_READ_LINEAR_LAWS")
  let localRead (j : Fin 3) (x : X) : Lp (Wd (rk j)) 2 muW :=
    AdjointLocalCoreCompletion.sobolevLocalLp E J S.atlas g μ Aref Dref 0 2 hGeom.volume r bF a j
      (toSob x)
  have hLC (j : Fin 3) : Continuous (localRead j) :=
    (AdjointLocalCoreCompletion.sobolevLocalLp_lipschitz E J S.atlas g μ Aref Dref 0 2
      hGeom.volume r bF a j).continuous.comp hInto
  have hRd (j : Fin 3) : ∃ Rj : X →L[ℝ] L (rk j),
      ∀ v : Core, (fun z => Rj (coreIn v) z) =ᵐ[muHaar] coreRead j v := by
    obtain ⟨restrict, hRestrict⟩ := restricted_l2_map (F := Wd (rk j)) hLoTop hDom
    let read (x : X) : L (rk j) := restrict (localRead j x)
    have hRead : Continuous read := restrict.continuous.comp (hLC j)
    have hValue (v : Core) : (fun z => read (coreIn v) z) =ᵐ[muHaar] coreRead j v := by
      let old := AdjointLocalCoreCompletion.coreLocalLp E J S.atlas g μ Aref Dref 0 2 hGeom.volume r bF a j v
      have hLoc : localRead j (coreIn v) = old := by
        change AdjointLocalCoreCompletion.sobolevLocalLp E J S.atlas g μ Aref Dref 0 2
          hGeom.volume r bF a j (toSob (coreIn v)) = old
        rw [hOfCore]
        exact AdjointLocalCoreCompletion.sobolevLocalLp_ofCore E J S.atlas g μ Aref Dref 0 2
          hGeom.volume r bF a j v
      have hOld : (fun z => old z) =ᵐ[muW] coreRead j v :=
        (AdjointLocalCoreCompletion.coreLocal_memLp E J S.atlas g μ Aref Dref 0 2
          hGeom.volume r bF a j v).coeFn_toLp
      have hr := hRestrict (localRead j (coreIn v))
      exact hr.trans (hLoc.symm ▸ hOld.filter_mono hAC.ae_le)
    have hReadAdd (v w : Core) : read (coreIn v + coreIn w) = read (coreIn v) + read (coreIn w) := by
      rw [← hPlus]
      apply Lp.ext
      exact ((hValue (plusCore v w)).trans (ae_of_all muHaar
        fun z => congrFun (hPlusRead j v w) z)).trans
          ((Lp.coeFn_add _ _).trans ((hValue v).add (hValue w))).symm
    have hReadSmul (k : ℝ) (v : Core) : read (k • coreIn v) = k • read (coreIn v) := by
      rw [← hSmul]
      apply Lp.ext
      exact ((hValue (smulCore k v)).trans (ae_of_all muHaar
        fun z => congrFun (hSmulRead j k v) z)).trans
          ((Lp.coeFn_smul k _).trans ((hValue v).const_smul k)).symm
    obtain ⟨Rj, hRj⟩ := linearity_on_dense_values coreIn hDense read hRead hReadAdd hReadSmul
    exact ⟨Rj, fun v => (hRj (coreIn v)).symm ▸ hValue v⟩
  choose Rj hRj using hRd
  let R0 : X →L[ℝ] L 0 := Rj 0
  let R1 : X →L[ℝ] L 1 := Rj 1
  let R2 : X →L[ℝ] L 2 := Rj 2
  run_tac liftM (recordBoundary "SAME_THREE_NATIVE_COMPLETION_READS_ON_HAAR")
  obtain ⟨B, hB, hBQ⟩ := hBounds Q hQ hQU
  obtain ⟨R, hR0, hR1, hR2⟩ :=
    assemble_ordinary_jets hQ D0 H (fun i => (hD i).1.continuousOn.mono hQU)
      (fun i j => (hH i j).continuousOn.mono hQU) B hB.le
      (fun z hz => ⟨fun i => ((hBQ z hz).1 i).1, (hBQ z hz).2⟩) R0 R1 R2
  run_tac liftM (recordBoundary "SAME_B1232_BOUNDED_OPERATORS_ON_THE_COMPLETED_SLOTS")
  let Mx := max 1 ‖R‖
  have hMx : 0 < Mx := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hEst (x : X) : ‖R x‖ ≤ Mx * ‖x.val‖ :=
    (R.le_opNorm x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x))
  refine ⟨Mx, hMx, R0, R1, R2, R, hEst, hR0, hR1, hR2, ?_⟩
  intro a' x hx T hT f0 f1 f2
  have hCore : x = coreIn a' := Subtype.ext hx
  have h0 : (fun z => R0 x z) =ᵐ[muHaar] f0 := by
    rw [hCore]
    exact hRj (0 : Fin 3) a'
  have h1 : (fun z => R1 x z) =ᵐ[muHaar] f1 := by
    rw [hCore]
    exact hRj (1 : Fin 3) a'
  have h2 : (fun z => R2 x z) =ᵐ[muHaar] f2 := by
    rw [hCore]
    exact hRj (2 : Fin 3) a'
  have hValues := (hJet T hT).2.2.2
  refine ⟨h0, h1, h2, ?_, ?_⟩
  · intro i
    filter_upwards [ae_restrict_mem (μ := (volume : Measure V)) hQ.measurableSet,
      hR1 x i, h0, h1] with z hz hDz h0z h1z
    change (R x).2.1 i z = fderiv ℝ f0 z (d i)
    rw [hDz, h0z, h1z]
    exact ((hValues z (hQU hz)).1 i).1
  · intro i j
    filter_upwards [ae_restrict_mem (μ := (volume : Measure V)) hQ.measurableSet,
      hR2 x i j, h0, h1, h2] with z hz hHz h0z h1z h2z
    change (R x).2.2 i j z = fderiv ℝ (fun y => fderiv ℝ f0 y (d j)) z (d i)
    rw [hHz, h0z, h1z, h2z]
    exact (hValues z (hQU hz)).2 i j
  run_tac liftM (recordBoundary "ALL_21_ORIGINAL_REGULAR_JETS_ON_THE_SAME_DENSE_CORE")

run_cmd recordBoundary "DECLARATION_DONE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeH2ReadsItsActualRegularChartOrdinaryJets
