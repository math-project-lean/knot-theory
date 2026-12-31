import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryBodyChartHasItsActualWeightedScalarCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryChartRecoversItsActualFirstAndSecondJets

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularNativeScalarOperatorIsItsActualChartJetEvaluation

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1250:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_5e17fd8991b9_B1250_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open scoped InnerProductSpace

private abbrev M4 := Model 4
private abbrev Slots (X : Type*) [NormedAddCommGroup X] (μ : Measure M4) :=
  Lp X 2 μ × ((Fin 4 → Lp X 2 μ) × (Fin 4 → Fin 4 → Lp X 2 μ))

private theorem coefficient_multiplier {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Set M4} (hQ : IsCompact Q)
    (a : M4 → F →L[ℝ] F) (ha : ContinuousOn a Q) :
    let μ := (volume : Measure M4).restrict Q
    ∃ M : Lp F 2 μ →L[ℝ] Lp F 2 μ,
      ∀ f : Lp F 2 μ, (fun x => M f x) =ᵐ[μ] fun x => a x (f x) := by
  intro μ
  obtain ⟨b, hb⟩ := hQ.exists_bound_of_continuousOn ha
  let bound := max 0 b
  have hB : 0 ≤ bound := le_max_left _ _
  have hA : ∀ᵐ x ∂μ, ‖a x‖ ≤ bound := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure M4)) hQ.measurableSet] with x hx
    exact (hb x hx).trans (le_max_right _ _)
  have hMeas : AEStronglyMeasurable a μ := ha.aestronglyMeasurable_of_isCompact hQ hQ.measurableSet
  have hNorm (f : Lp F 2 μ) : ∀ᵐ x ∂μ, ‖a x (f x)‖ ≤ bound * ‖f x‖ :=
    hA.mono fun x hx => ((a x).le_opNorm (f x)).trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hApply : Continuous (fun p : (F →L[ℝ] F) × F => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  let mapMem (f : Lp F 2 μ) : MemLp (fun x => a x (f x)) 2 μ :=
    (Lp.memLp f).of_le_mul
      (hApply.comp_aestronglyMeasurable
        (hMeas.prodMk (Lp.aestronglyMeasurable f))) (hNorm f)
  let mulLp (f : Lp F 2 μ) : Lp F 2 μ := (mapMem f).toLp (fun x => a x (f x))
  have hRead (f : Lp F 2 μ) : (fun x => mulLp f x) =ᵐ[μ] fun x => a x (f x) :=
    (mapMem f).coeFn_toLp
  let lin : Lp F 2 μ →ₗ[ℝ] Lp F 2 μ :=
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

private theorem ae_lp_sum {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] {μ : Measure M4}
    (f : ι → Lp F 2 μ) (a : ι → M4 → F)
    (h : ∀ i, (fun x => f i x) =ᵐ[μ] a i) :
    (fun x => (∑ i, f i) x) =ᵐ[μ] fun x => ∑ i, a i x := by
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ f, ae_all_iff.mpr h] with x hx hax
  simpa only [hax] using hx

run_cmd recordBoundary "EXACT_COMPACT_HAAR_MULTIPLIER_AND_FINITE_SUM_HELPERS_CHECKED"

private theorem bounded_regular_evaluation {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    {Q : Set M4} (hQ : IsCompact Q)
    (K : M4 → Matrix (Fin 4) (Fin 4) ℝ)
    (lower : Fin 4 → M4 → A →L[ℝ] A) (zero : M4 → A →L[ℝ] A)
    (hK : ∀ i j, ContinuousOn (fun z => K z i j) Q)
    (hLower : ∀ i, ContinuousOn (lower i) Q) (hZero : ContinuousOn zero Q) :
    let μ := (volume : Measure M4).restrict Q
    ∃ Eval : Slots A μ →L[ℝ] Lp A 2 μ,
      ∀ v : Slots A μ, (fun z => Eval v z) =ᵐ[μ]
        fun z => -(∑ i : Fin 4, ∑ j : Fin 4, K z i j • v.2.2 i j z) +
          (∑ i : Fin 4, lower i z (v.2.1 i z)) + zero z (v.1 z) := by
  classical
  intro μ
  have hLead (i j : Fin 4) :
      ContinuousOn (fun z => K z i j • ContinuousLinearMap.id ℝ A) Q :=
    (hK i j).smul (continuousOn_const (c := ContinuousLinearMap.id ℝ A))
  choose M2 hM2 using fun (i j : Fin 4) => coefficient_multiplier (F := A) hQ _ (hLead i j)
  choose M1 hM1 using fun i : Fin 4 => coefficient_multiplier (F := A) hQ (lower i) (hLower i)
  obtain ⟨M0,hM0⟩ := coefficient_multiplier (F := A) hQ zero hZero
  let tail : Slots A μ →L[ℝ] ((Fin 4 → Lp A 2 μ) × (Fin 4 → Fin 4 → Lp A 2 μ)) :=
    ContinuousLinearMap.snd ℝ _ _
  let read1 (i : Fin 4) : Slots A μ →L[ℝ] Lp A 2 μ :=
    (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ _ _).comp tail)
  let read2 (i j : Fin 4) : Slots A μ →L[ℝ] Lp A 2 μ :=
    (ContinuousLinearMap.proj j).comp
      ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℝ _ _).comp tail))
  let Eval : Slots A μ →L[ℝ] Lp A 2 μ :=
    -(∑ i : Fin 4, ∑ j : Fin 4, (M2 i j).comp (read2 i j)) +
      (∑ i : Fin 4, (M1 i).comp (read1 i)) +
      M0.comp (ContinuousLinearMap.fst ℝ _ _)
  refine ⟨Eval,?_⟩
  intro v
  let second := ∑ i : Fin 4, ∑ j : Fin 4, M2 i j (v.2.2 i j)
  let first := ∑ i : Fin 4, M1 i (v.2.1 i)
  let zeroth := M0 v.1
  have hE : Eval v = -second + first + zeroth := by
    simp only [Eval, second, first, zeroth, add_apply, neg_apply, sum_apply,
      ContinuousLinearMap.comp_apply]
    rfl
  have h2 : (fun z => second z) =ᵐ[μ] fun z =>
      ∑ i : Fin 4, ∑ j : Fin 4, K z i j • v.2.2 i j z :=
    ae_lp_sum _ _ (fun i => ae_lp_sum _ _ fun j => hM2 i j (v.2.2 i j))
  have h1 : (fun z => first z) =ᵐ[μ] fun z =>
      ∑ i : Fin 4, lower i z (v.2.1 i z) :=
    ae_lp_sum _ _ (fun i => hM1 i (v.2.1 i))
  have h0 : (fun z => zeroth z) =ᵐ[μ] fun z => zero z (v.1 z) := hM0 v.1
  filter_upwards [Lp.coeFn_add (-second + first) zeroth, Lp.coeFn_add (-second) first,
    Lp.coeFn_neg second, h2, h1, h0] with z hOuter hInner hNeg hz₂ hz₁ hz₀
  rw [hE, show (-second + first + zeroth) z = (-second + first) z + zeroth z from hOuter,
    show (-second + first) z = (-second) z + first z from hInner,
    show (-second) z = -(second z) from hNeg, hz₂, hz₁, hz₀]

run_cmd recordBoundary "LITERAL_BOUNDED_EVALUATION_ON_ALL_21_RESTRICTED_HAAR_SLOTS_CHECKED"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_regular_native_scalar_operator_is_literal_compact_jet_evaluation :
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
    let locWeight := S.weight ∘ c.symm;
    let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let bF := stdOrthonormalBasis ℝ ad;
    let read0 := AdjointTensorChartReadout.localReadout E J (p := 0) g a bF;
    let op := fun k => AdjointTensorLocalOperator.tensorOperator E J g Aref Dref a bF k;
    let tr := fun (v : W 2) => (WithLp.toLp 2 (fun j : I 0 =>
      -(∑ l : Fin 4, v (![l,l], j.2))) : W 0);
    let N := fun (f : V → W 0) (z : V) =>
      (locWeight z)⁻¹ • tr (op 1 (op 0 (fun x => locWeight x • f x)) z);
    let C := fun (i j : Fin 4) (x : V) => (ChartSmoothMetricFrame.frameCoeff g a x i).ofLp j;
    let K := fun x : V => ((fun i j : Fin 4 =>
      ∑ l : Fin 4, C l i x * C l j x) : Matrix (Fin 4) (Fin 4) ℝ);
    let μ := S.measure;
    let Core := fun k => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 k;
    let Native := fun k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
    let Jet := fun k => ASDDomains.JetSpace μ 0 k;
    let coreJet := fun k (a : Core k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 k a;
    ∀ (lower : Fin 4 → V → W 0 →L[ℝ] W 0) (zero : V → W 0 →L[ℝ] W 0),
      (∀ i, ContDiffOn ℝ ∞ (lower i) U) → ContDiffOn ℝ ∞ zero U →
      (∀ (f : V → W 0), ContDiffOn ℝ ∞ f U → ∀ z ∈ U,
        N f z = -(∑ i : Fin 4, ∑ j : Fin 4, K z i j •
          fderiv ℝ (fun x => fderiv ℝ f x (d j)) z (d i)) +
          (∑ i : Fin 4, lower i z (fderiv ℝ f z (d i))) + zero z (f z)) →
      ∀ (Q : Set V), IsCompact Q → Q ⊆ U →
        let muHaar := (volume : Measure V).restrict Q;
        let L := Lp (W 0) 2 muHaar;
        let Z := L × ((Fin 4 → L) × (Fin 4 → Fin 4 → L));
        ∃ Eval : Z →L[ℝ] L,
          (∀ v : Z, (fun z : V => Eval v z) =ᵐ[muHaar]
            fun z => -(∑ i : Fin 4, ∑ j : Fin 4, K z i j • v.2.2 i j z) +
              (∑ i : Fin 4, lower i z (v.2.1 i z)) + zero z (v.1 z)) ∧
          ∀ (X : Submodule ℝ (Jet 2)) (Y : Submodule ℝ (Jet 0)),
            (X : Set (Jet 2)) = Native 2 → (Y : Set (Jet 0)) = Native 0 →
            ∀ (readX : X →L[ℝ] Z) (readY : Y →L[ℝ] L) (N0 : X →L[ℝ] Y),
              (∀ (a : Core 2) (x : X), x.val = coreJet 2 a →
                let f0 := read0
                  (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref
                    a.val.val a.val.property.1 0);
                (fun z : V => (readX x).1 z) =ᵐ[muHaar] f0 ∧
                (∀ i : Fin 4, (fun z : V => (readX x).2.1 i z) =ᵐ[muHaar]
                  fun z => fderiv ℝ f0 z (d i)) ∧
                ∀ i j : Fin 4, (fun z : V => (readX x).2.2 i j z) =ᵐ[muHaar]
                  fun z => fderiv ℝ (fun y => fderiv ℝ f0 y (d j)) z (d i)) →
              (∀ (b : Core 0) (y : Y), y.val = coreJet 0 b →
                (fun z : V => readY y z) =ᵐ[muHaar] read0 b.val.val) →
              (∀ a : Core 2, ∃ b : Core 0,
                b.val.val = (fun p => (S.weight p)⁻¹ • scalarNativeDeltaCore E J g Aref Dref
                  (fun q => S.weight q • a.val.val q) p) ∧
                ∀ x : X, x.val = coreJet 2 a → (N0 x).val = coreJet 0 b) →
              readY.comp N0 = Eval.comp readX
:= by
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
  letI := G.ambientT2
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref ad hGeom hWeight hWeightPos a V I W c U locWeight d bF read0 op tr N C Kmat
    μ Core Native Jet coreJet lower zero hLower hZero hFormula Q hQ hQU muHaar L Z
  run_tac liftM (recordBoundary "SAME_ORIGINAL_ORDINARY_CHART_AND_COEFFICIENTS_OPENED")
  have hBody :=
    @OriginalASDOrdinaryBodyChartHasItsActualWeightedScalarCoefficients.the_same_actual_ordinary_chart_reads_its_weighted_scalar_core_and_elliptic_coefficients.{u}
      K disk ν omega S hGeom hWeight hWeightPos a
  obtain ⟨_, _, _, _, hK, _, hCorePhysical, _⟩ := hBody
  have hRegular :=
    @OriginalASDOrdinaryChartRecoversItsActualFirstAndSecondJets.the_actual_regular_frame_recovers_the_same_first_and_second_coordinate_jets.{u}
      K disk ν omega S hGeom hWeight hWeightPos a
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hReadSmooth,_⟩ := hRegular
  have hEntry (i j : Fin 4) : ContinuousOn (fun z => Kmat z i j) Q :=
    ((continuous_id : Continuous (id : Matrix (Fin 4) (Fin 4) ℝ →
      Matrix (Fin 4) (Fin 4) ℝ)).matrix_elem i j).comp_continuousOn (hK.continuousOn.mono hQU)
  obtain ⟨Eval,hEval⟩ := bounded_regular_evaluation hQ Kmat lower zero hEntry
    (fun i => (hLower i).continuousOn.mono hQU) (hZero.continuousOn.mono hQU)
  refine ⟨Eval,hEval,?_⟩
  run_tac liftM (recordBoundary "SAME_COMPACT_EVALUATION_CONSTRUCTED_FROM_LITERAL_FIELDS")
  intro X Y hX hY readX readY N0 hXRead hYRead hN0
  let embed (t : Core 2) : X := ⟨coreJet 2 t, by
    change coreJet 2 t ∈ (X : Set (Jet 2))
    rw [hX]
    exact subset_closure (Set.mem_range_self t)⟩
  have hDense : DenseRange embed := by
    intro x
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    change x.val ∈ closure (Subtype.val '' Set.range embed)
    rw [← Set.range_comp]
    change x.val ∈ Native 2
    rw [← hX]
    exact x.property
  have hScaleRead (r : P → ℝ) (T : ASDAdjoint.CovariantTensor E 0) (z : V) :
      read0 (fun p => r p • T p) z = r (c.symm z) • read0 T z := by
    apply PiLp.ext
    intro j
    let p := c.symm z
    let fiberRead := (trivializationAt ad (ASDAdjoint.Fiber E) a).continuousLinearMapAt ℝ p
    let v : Fin 0 → TangentSpace (𝓡 4) p :=
      fun i => ChartSmoothMetricFrame.nativeFrame g a z (j.1 i)
    change inner ℝ (fiberRead (r p • T p v)) (bF j.2) =
      r p * inner ℝ (fiberRead (T p v)) (bF j.2)
    rw [map_smul,real_inner_smul_left]
  have hOnCore :
      ((readY.comp N0 : X →L[ℝ] L) : X → L) ∘ embed =
      ((Eval.comp readX : X →L[ℝ] L) : X → L) ∘ embed := by
    funext t
    let x := embed t
    have hx : x.val = coreJet 2 t := rfl
    let T := t.val.val
    have hT : CovariantSobolev.SmoothTensor ad T := t.val.property.1
    let f0 := read0 (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hT 0)
    have hSame : f0 = read0 T := congrArg read0
      (AdjointHigherCovariantJets.smoothJetTensor_zero E J g Aref Dref T hT)
    have hSmooth : ContDiffOn ℝ ∞ f0 U := (hReadSmooth T hT).1
    obtain ⟨b,hb,hbGraph⟩ := hN0 t
    have hNY := hYRead b (N0 x) (hbGraph x hx)
    obtain ⟨hValue,hFirst,hSecond⟩ := hXRead t x hx
    have hFirstAE : ∀ᵐ z ∂muHaar, ∀ i : Fin 4,
        (readX x).2.1 i z = fderiv ℝ f0 z (d i) := ae_all_iff.mpr hFirst
    have hSecondAE : ∀ᵐ z ∂muHaar, ∀ i j : Fin 4,
        (readX x).2.2 i j z = fderiv ℝ (fun y => fderiv ℝ f0 y (d j)) z (d i) :=
      ae_all_iff.mpr (fun i => ae_all_iff.mpr (hSecond i))
    change readY (N0 x) = Eval (readX x)
    apply Lp.ext
    filter_upwards [hNY,hValue,hFirstAE,hSecondAE,hEval (readX x),
      ae_restrict_mem hQ.measurableSet] with z hNYz hValuez hFirstz hSecondz hEvalz hz
    have hzU := hQU hz
    let weightedDelta :=
      scalarNativeDeltaCore E J g Aref Dref (fun q => S.weight q • T q)
    have hReadb : read0 b.val.val z = (locWeight z)⁻¹ • read0 weightedDelta z := by
      rw [hb]
      exact hScaleRead (fun q => (S.weight q)⁻¹) weightedDelta z
    calc
      readY (N0 x) z = read0 b.val.val z := hNYz
      _ = (locWeight z)⁻¹ • read0 weightedDelta z := hReadb
      _ = N (read0 T) z := (hCorePhysical T hT z hzU).symm
      _ = N f0 z := congrArg (fun f => N f z) hSame.symm
      _ = -(∑ i : Fin 4, ∑ j : Fin 4, Kmat z i j •
              fderiv ℝ (fun y => fderiv ℝ f0 y (d j)) z (d i)) +
          (∑ i : Fin 4, lower i z (fderiv ℝ f0 z (d i))) + zero z (f0 z) :=
        hFormula f0 hSmooth z hzU
      _ = Eval (readX x) z := by simpa only [hValuez,hFirstz,hSecondz] using hEvalz.symm
  run_tac liftM (recordBoundary "SAME_NORMALIZED_NATIVE_AND_CHART_EVALUATION_AGREE_ON_ACTUAL_CORE")
  apply ContinuousLinearMap.ext
  exact congrFun (hDense.equalizer (readY.comp N0).continuous (Eval.comp readX).continuous hOnCore)

run_cmd recordBoundary "ACTUAL_REGULAR_L2_EVALUATION_AND_NATIVE_INTERTWINING_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularNativeScalarOperatorIsItsActualChartJetEvaluation
