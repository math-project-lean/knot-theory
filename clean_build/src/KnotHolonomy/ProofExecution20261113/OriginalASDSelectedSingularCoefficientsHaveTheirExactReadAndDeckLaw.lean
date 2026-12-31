import KnotHolonomy.ProofExecution20261113.OriginalASDFiniteBodyAtlasUsesItsSameChosenRegularCells
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarOperatorIsTheSameLiteralLocalJetEvaluation
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianCommutesWithItsActualFullAxisDeck

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSelectedSingularCoefficientsHaveTheirExactReadAndDeckLaw

universe u

open _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1272:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_eb6ca044833f_B1272_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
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
  S.GeometryConditions →
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight →
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let pc := fun z : ASDAdjoint.OffAxisSource (G := G) ν C.chart =>
      ASDAdjoint.coverPoint ν C.chart z;
    let EndA := ad →L[ℝ] ad;
    let V := Model 4;
    let Mat := Matrix (Fin 4) (Fin 4) ℝ;
    let zi := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    let mi := fun (M : Mat) => @Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv M;
    ∀ (gram : V → Mat) (lower : Fin 4 → V → EndA) (zero : V → EndA),
      ContDiffOn ℝ ∞ gram U → (∀ x ∈ U, Matrix.PosDef (gram x)) →
      (∀ i, ContDiffOn ℝ ∞ (lower i) U) → ContDiffOn ℝ ∞ zero U →
      let Pcover := fun (θ : V → ad) (x : V) =>
        -(∑ i : Fin 4, ∑ j : Fin 4, mi (gram x) i j •
          fderiv ℝ (fun y => fderiv ℝ θ y (dir j)) x (dir i)) +
        (∑ i : Fin 4, lower i x (fderiv ℝ θ x (dir i))) + zero x (θ x);
      (∀ (T : ASDAdjoint.CovariantTensor E 0) (θ : Model 4 → ad),
        CovariantSobolev.SmoothTensor ad T → ContDiffOn ℝ ∞ θ U →
        (∀ z : zi, θ z.val = C.fiberIsometry z (T (pc z) 0)) →
        ∀ z : zi,
          C.fiberIsometry z (((S.weight (pc z))⁻¹) •
              scalarNativeDeltaCore E J g Aref Dref (fun p => S.weight p • T p) (pc z) 0) =
            Pcover θ z.val) →
      (∀ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) × (ad ≃ₗᵢ[ℝ] ad))) [Fintype Gamma],
        (∀ h : Gamma, MapsTo (h.val.1 : V → V) U U) →
        let IsActual := fun (h : Gamma) (j : ℤ) =>
          (∀ x : V, h.val.1 x = ASDAdjoint.deckCoordinates ν j x) ∧
          (∀ a : ad, h.val.2 a = C.isotropy j a);
        (∀ h : Gamma, ∃ j : ℤ, IsActual h j) →
        (∀ j : ℤ, ∃ h : Gamma, IsActual h j) →
        (∀ (z : zi) (h : Gamma), h.val.1 z.val = z.val → h = 1) →
        let act := fun (h : Gamma) (θ : V → ad) x => h.val.2 (θ (h.val.1.symm x));
        ∀ (f : V → ad), ContDiff ℝ ∞ f →
          ContDiffOn ℝ ∞ (Pcover f) U ∧ tsupport (Pcover f) ⊆ tsupport f ∧
          ∀ (h : Gamma) x, x ∈ U → Pcover (act h f) x = act h (Pcover f) x) ∧
      ∀ (Q : Set (Model 4)), IsCompact Q → Q ⊆ U →
      let Core := fun k => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 k;
      let Native := fun k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
      let Jet := fun k => ASDDomains.JetSpace μ 0 k;
      let coreJet := fun k (a : Core k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 k a;
      let Cf := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) ad;
      let muQ := (volume : Measure (Model 4)).restrict Q;
      let L := Lp Cf 2 muQ;
      let Z := L × ((Fin 4 → L) × (Fin 4 → Fin 4 → L));
      let lifts := fun k (a : Core k) (θ : Model 4 → Cf) =>
        ContDiffOn ℝ ∞ θ U ∧ ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart)
            (v : Fin 0 → Model 4),
          θ z.val v = C.fiberIsometry z
            (a.val.val (pc z) (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)));
      let eval0 := fun (f : L) (z : Model 4) => f z (0 : Fin 0 → Model 4);
      ∃ Eval : Z →L[ℝ] L,
        (∀ v : Z, (fun z => eval0 (Eval v) z) =ᵐ[muQ]
          (fun z => -(∑ i : Fin 4, ∑ j : Fin 4,
                ((@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram z)) i j) •
                  eval0 (v.2.2 i j) z) +
            (∑ i : Fin 4, lower i z (eval0 (v.2.1 i) z)) + zero z (eval0 v.1 z))) ∧
        ∀ (X : Submodule ℝ (Jet 2)) (Y : Submodule ℝ (Jet 0)),
          (X : Set (Jet 2)) = Native 2 → (Y : Set (Jet 0)) = Native 0 →
          ∀ (readX : X →L[ℝ] Z) (readY : Y →L[ℝ] L) (N0 : X →L[ℝ] Y),
            (∀ (a : Core 2) (x : X), x.val = coreJet 2 a →
              ∀ θ : Model 4 → Cf, lifts 2 a θ →
                (fun z => (readX x).1 z) =ᵐ[muQ] θ ∧
                (∀ i : Fin 4, (fun z => (readX x).2.1 i z) =ᵐ[muQ]
                  (fun z => fderiv ℝ θ z (dir i))) ∧
                ∀ i j : Fin 4, (fun z => (readX x).2.2 i j z) =ᵐ[muQ]
                  (fun z => fderiv ℝ (fun y => fderiv ℝ θ y (dir j)) z (dir i))) →
            (∀ (b : Core 0) (y : Y), y.val = coreJet 0 b →
              ∀ θ : Model 4 → Cf, lifts 0 b θ → (fun z => readY y z) =ᵐ[muQ] θ) →
            (∀ a : Core 2, ∃ b : Core 0,
              b.val.val = (fun p => (S.weight p)⁻¹ • scalarNativeDeltaCore E J g Aref Dref
                (fun q => S.weight q • a.val.val q) p) ∧
              ∀ x : X, x.val = coreJet 2 a → (N0 x).val = coreJet 0 b) →
            readY.comp N0 = Eval.comp readX

run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"

private abbrev M4 := Model 4
private abbrev Ad := ASDAdjoint.AdjointModel
private abbrev EndAd := Ad →L[ℝ] Ad
private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ
private abbrev Cf0 := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => M4) Ad
private abbrev L2 (μ : Measure M4) := Lp Cf0 2 μ
private abbrev Slots (X : Type*) [NormedAddCommGroup X] (μ : Measure M4) :=
  Lp X 2 μ × ((Fin 4 → Lp X 2 μ) × (Fin 4 → Fin 4 → Lp X 2 μ))

private def rankZeroIso : Cf0 ≃ₗᵢ[ℝ] Ad := continuousMultilinearCurryFin0 ℝ M4 Ad

private def evalRankZero : Cf0 →L[ℝ] Ad := rankZeroIso.toLinearIsometry.toContinuousLinearMap

private def returnRankZero : Ad →L[ℝ] Cf0 := rankZeroIso.symm.toLinearIsometry.toContinuousLinearMap

private theorem rank_zero_return_value (v : Ad) : evalRankZero (returnRankZero v) = v :=
  rankZeroIso.apply_symm_apply v

private def liftToLp {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (μ : Measure M4) (f : F →L[ℝ] H) : Lp F 2 μ →L[ℝ] Lp H 2 μ :=
  f.compLpL 2 μ

private theorem liftToLp_value {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {μ : Measure M4} (f : F →L[ℝ] H) (v : Lp F 2 μ) :
    (fun x => liftToLp μ f v x) =ᵐ[μ] fun x => f (v x) :=
  f.coeFn_compLpL v

private theorem det_smooth {U : Set M4} {G : M4 → Mat4}
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U) :
    ContDiffOn ℝ ∞ (fun x => Matrix.det (G x)) U := by
  simp only [Matrix.det_apply']
  apply ContDiffOn.sum
  intro p _
  exact contDiffOn_const.mul (contDiffOn_prod (fun i _ => h (p i) i))

private theorem inverse_entry_smooth {U : Set M4} {G : M4 → Mat4}
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hG : ∀ x ∈ U, Matrix.det (G x) ≠ 0) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => (G x)⁻¹ i j) U := by
  have hAdj : ContDiffOn ℝ ∞ (fun x => (Matrix.adjugate (G x)) i j) U := by
    simp only [Matrix.adjugate_apply]
    apply det_smooth
    intro a c
    by_cases ha : a = j
    · subst a
      simp only [Matrix.updateRow_self]
      exact contDiffOn_const
    · simp only [Matrix.updateRow_ne ha]
      exact h a c
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact ((det_smooth h).inv hG).mul hAdj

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

run_cmd recordBoundary "EXACT_CONTINUOUS_L2_SLOT_MULTIPLIERS"

private theorem eval_first {U : Set M4} (hU : IsOpen U)
    {f : M4 → Cf0} (hf : ContDiffOn ℝ ∞ f U) (x : M4) (hx : x ∈ U) (v : M4) :
    evalRankZero (fderiv ℝ f x v) = fderiv ℝ (fun y => evalRankZero (f y)) x v := by
  have hDf := ((hf.differentiableOn (by simp)) x hx).differentiableAt (hU.mem_nhds hx)
  have hD := evalRankZero.hasFDerivAt.comp x hDf.hasFDerivAt
  exact congrArg (fun A : M4 →L[ℝ] Ad => A v) hD.fderiv.symm

private theorem eval_second {U : Set M4} (hU : IsOpen U)
    {f : M4 → Cf0} (hf : ContDiffOn ℝ ∞ f U) (x : M4) (hx : x ∈ U) (v w : M4) :
    evalRankZero (fderiv ℝ (fun y => fderiv ℝ f y w) x v) =
      fderiv ℝ (fun y => fderiv ℝ (fun z => evalRankZero (f z)) y w) x v := by
  have hfirst : ContDiffOn ℝ ∞ (fun y => fderiv ℝ f y w) U :=
    (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  have he : (fun y => evalRankZero (fderiv ℝ f y w)) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ (fun z => evalRankZero (f z)) y w) :=
    (show EqOn _ _ U from fun y hy => eval_first hU hf y hy w).eventuallyEq_of_mem (hU.mem_nhds hx)
  exact (eval_first hU hfirst x hx v).trans
    (congrArg (fun L : M4 →L[ℝ] Ad => L v) (he.fderiv_eq (𝕜 := ℝ)))


set_option maxHeartbeats 1800000 in
set_option linter.unusedTactic false in
private theorem bounded_evaluation {X A : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    {Q : Set M4} (hQ : IsCompact Q)
    (read : X →L[ℝ] A) (write : A →L[ℝ] X) (hRoundTrip : ∀ v, read (write v) = v)
    (a : Fin 4 → Fin 4 → M4 → ℝ) (b : Fin 4 → M4 → (A →L[ℝ] A)) (c : M4 → (A →L[ℝ] A))
    (ha : ∀ i j, ContinuousOn (a i j) Q)
    (hb : ∀ i, ContinuousOn (b i) Q) (hc : ContinuousOn c Q) :
    let μ := (volume : Measure M4).restrict Q
    ∃ Eval : Slots X μ →L[ℝ] Lp X 2 μ,
      ∀ v : Slots X μ, (fun x => read (Eval v x)) =ᵐ[μ]
        fun x => -(∑ i : Fin 4, ∑ j : Fin 4, a i j x • read (v.2.2 i j x)) +
          (∑ i : Fin 4, b i x (read (v.2.1 i x))) + c x (read (v.1 x)) := by
  classical
  intro μ
  have hA2 (i j : Fin 4) : ContinuousOn (fun x => a i j x • ContinuousLinearMap.id ℝ A) Q :=
    (ha i j).smul (continuousOn_const (c := ContinuousLinearMap.id ℝ A))
  choose M2 hM2 using (fun (i j : Fin 4) =>
    coefficient_multiplier (F := A) hQ _ (hA2 i j))
  choose M1 hM1 using (fun i : Fin 4 => coefficient_multiplier (F := A) hQ (b i) (hb i))
  obtain ⟨M0, hM0⟩ := coefficient_multiplier (F := A) hQ c hc
  run_tac liftM (recordBoundary "SAME_COMPACT_COEFFICIENT_MULTIPLIERS_TYPED")
  let toAd : Lp X 2 μ →L[ℝ] Lp A 2 μ := liftToLp μ read
  let toTensor : Lp A 2 μ →L[ℝ] Lp X 2 μ := liftToLp μ write
  let tail : Slots X μ →L[ℝ] ((Fin 4 → Lp X 2 μ) × (Fin 4 → Fin 4 → Lp X 2 μ)) :=
    ContinuousLinearMap.snd ℝ _ _
  let read1 (i : Fin 4) : Slots X μ →L[ℝ] Lp X 2 μ :=
    (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ _ _).comp tail)
  let read2 (i j : Fin 4) : Slots X μ →L[ℝ] Lp X 2 μ :=
    (ContinuousLinearMap.proj j).comp
      ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℝ _ _).comp tail))
  let F : Slots X μ →L[ℝ] Lp A 2 μ :=
    -(∑ i : Fin 4, ∑ j : Fin 4, (M2 i j).comp (toAd.comp (read2 i j))) +
      (∑ i : Fin 4, (M1 i).comp (toAd.comp (read1 i))) +
      M0.comp (toAd.comp (ContinuousLinearMap.fst ℝ _ _))
  run_tac liftM (recordBoundary "RANK_ZERO_LP_COMPOSITIONS_TYPED")
  refine ⟨toTensor.comp F, ?_⟩
  intro v
  change (fun x => read (toTensor (F v) x)) =ᵐ[μ] _
  have hEval : (fun x => read (toTensor (F v) x)) =ᵐ[μ] fun x => F v x :=
    (liftToLp_value write (F v)).mono fun x hx => by
      change read (toTensor (F v) x) = _
      change toTensor (F v) x = write (F v x) at hx
      rw [hx, hRoundTrip]
  apply hEval.trans
  let second := ∑ i : Fin 4, ∑ j : Fin 4, M2 i j (toAd (v.2.2 i j))
  let first := ∑ i : Fin 4, M1 i (toAd (v.2.1 i))
  let zeroth := M0 (toAd v.1)
  run_tac liftM (recordBoundary "RANK_ZERO_LP_RETURN_READ")
  have hE : F v = -second + first + zeroth := by
    simp only [F, second, first, zeroth, add_apply, neg_apply, sum_apply,
      ContinuousLinearMap.comp_apply]
    rfl
  have h2 : (fun x => second x) =ᵐ[μ] fun x =>
      ∑ i : Fin 4, ∑ j : Fin 4, a i j x • read (v.2.2 i j x) := by
    refine ae_lp_sum _ _ (fun i => ae_lp_sum _ _ (fun j => ?_))
    filter_upwards [hM2 i j (toAd (v.2.2 i j)), liftToLp_value read (v.2.2 i j)]
      with x hx hx'
    change (M2 i j (toAd (v.2.2 i j))) x = (a i j x) • read (v.2.2 i j x)
    change (M2 i j (toAd (v.2.2 i j))) x = (a i j x) • toAd (v.2.2 i j) x at hx
    rw [hx]
    exact congrArg (a i j x • ·) hx'
  have h1 : (fun x => first x) =ᵐ[μ] fun x =>
      ∑ i : Fin 4, b i x (read (v.2.1 i x)) := by
    refine ae_lp_sum _ _ (fun i => ?_)
    filter_upwards [hM1 i (toAd (v.2.1 i)), liftToLp_value read (v.2.1 i)]
      with x hx hx'
    exact hx.trans (congrArg (b i x) hx')
  have h0 : (fun x => zeroth x) =ᵐ[μ] fun x => c x (read (v.1 x)) := by
    filter_upwards [hM0 (toAd v.1), liftToLp_value read v.1] with x hx hx'
    exact hx.trans (congrArg (c x) hx')
  filter_upwards [Lp.coeFn_add (-second + first) zeroth, Lp.coeFn_add (-second) first,
    Lp.coeFn_neg second, h2, h1, h0] with x hx hsum hneg h2x h1x h0x
  change F v x = _
  rw [hE, show (-second + first + zeroth) x = (-second + first) x + zeroth x from hx,
    show (-second + first) x = (-second) x + first x from hsum,
    show (-second) x = -(second x) from hneg, h2x, h1x, h0x]

run_cmd recordBoundary "SAME_TWENTY_ONE_SLOTS_BOUNDED_EVALUATION"


set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_same_selected_singular_coefficients_have_the_actual_native_evaluation_and_deck_law : literalOriginalJudgment.{u} := by
  unfold literalOriginalJudgment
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
  intro E J g Aref Dref ad μ hGeom _hWeight s C U dir pc _EndA _V _Mat zi _mi
    gram lower zero hGram hPos hLower hZero Pcover hOp
  constructor
  · intro Gamma _ hMaps _IsActual hFromDeck hToDeck hFree _act f hf
    exact OriginalASDWeightedReferenceLaplacianCommutesWithItsActualFullAxisDeck.the_actual_weighted_scalar_local_operator_is_deck_equivariant_at_every_point_of_the_cover
      S hGeom s Gamma hMaps hFromDeck hToDeck hFree gram lower zero hGram hPos hLower hZero
      (fun T θ hT hθ hRead z => (hOp T θ hT hθ hRead z).symm) f hf
  · intro Q hQ hQU Core Native Jet coreJet Cf muQ L Z lifts eval0
    run_tac liftM (recordBoundary "ACTUAL_SELECTED_COEFFICIENTS_AND_SAME_B1170_DECK_BRANCH")
    let invGram (i j : Fin 4) (x : M4) := (@Inv.inv Mat4 Matrix.inv (gram x)) i j
    have hInv (i j : Fin 4) : ContDiffOn ℝ ∞ (invGram i j) U := by
      apply inverse_entry_smooth (fun i j => (contDiffOn_pi.mp (contDiffOn_pi.mp hGram i)) j)
      intro x hx
      exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hPos x hx).isUnit)
    obtain ⟨Eval, hEval⟩ := bounded_evaluation (X := Cf0) (A := Ad) hQ
      evalRankZero returnRankZero rank_zero_return_value invGram lower zero
      (fun i j => (hInv i j).continuousOn.mono hQU)
      (fun i => (hLower i).continuousOn.mono hQU) (hZero.continuousOn.mono hQU)
    refine ⟨Eval, hEval, ?_⟩
    run_tac liftM (recordBoundary "SELECTED_COMPACT_COEFFICIENTS_MEASURED_EVAL")
    intro X Y hX _hY readX readY N0 hXRead hYRead hN0
    let embed (a : Core 2) : X := ⟨coreJet 2 a, by
      change coreJet 2 a ∈ (X : Set (Jet 2))
      rw [hX]
      exact subset_closure (mem_range_self a)⟩
    have hd : DenseRange embed := by
      intro x
      rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
      change x.val ∈ closure (Subtype.val '' Set.range embed)
      rw [← Set.range_comp]
      change x.val ∈ Native 2
      rw [← hX]
      exact x.property
    have liftExists (k : ℕ) (a : Core k) : ∃ θ, lifts k a θ := by
      obtain ⟨θ, hθ, hRead, _⟩ := a.property s
      exact ⟨θ, hθ, hRead⟩
    have readScalar {k : ℕ} {a : Core k} {θ : M4 → Cf0} (hθ : lifts k a θ)
        (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) :
        evalRankZero (θ z.val) = C.fiberIsometry z (a.val.val (pc z) 0) := by
      have h := hθ.2 z (0 : Fin 0 → M4)
      change θ z.val (0 : Fin 0 → M4) = _
      convert h using 3 <;> exact Subsingleton.elim _ _
    have hU : IsOpen U := C.uniformizing_open
    let A : Set M4 := ASDAdjoint.OffAxisSource (G := G) ν C.chart
    have hOff : ∀ᵐ x ∂muQ, x ∈ A := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure M4)) hQ.measurableSet,
        ae_restrict_of_ae original_normal_axis_ae_nonzero] with x hx hnormal
      change x ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
      rw [original_off_axis_source_eq]
      exact ⟨hQU hx, hnormal⟩
    run_tac liftM (recordBoundary "ORIGINAL_DENSE_CORE_AND_EXACT_NULL_AXIS")
    have hOnCore : ((readY.comp N0 : X →L[ℝ] L) : X → L) ∘ embed =
        ((Eval.comp readX : X →L[ℝ] L) : X → L) ∘ embed := by
      funext a
      obtain ⟨b, hb, hGraph⟩ := hN0 a
      obtain ⟨θ, hθ⟩ := liftExists 2 a
      obtain ⟨ψ, hψ⟩ := liftExists 0 b
      let x := embed a
      have hx : x.val = coreJet 2 a := rfl
      have hNY := hYRead b (N0 x) (hGraph x hx) ψ hψ
      obtain ⟨hValue, hFirst, hSecond⟩ := hXRead a x hx θ hθ
      let θ₀ (y : M4) := evalRankZero (θ y)
      have hθ₀ : ContDiffOn ℝ ∞ θ₀ U := by
        change ContDiffOn ℝ ∞ ((evalRankZero : Cf0 → Ad) ∘ θ) U
        exact evalRankZero.contDiff.comp_contDiffOn hθ.1
      have hVal (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) :
          evalRankZero (ψ z.val) =
            -(∑ i : Fin 4, ∑ j : Fin 4, invGram i j z.val •
                fderiv ℝ (fun y => fderiv ℝ θ₀ y (dir j)) z.val (dir i)) +
            (∑ i : Fin 4, lower i z.val (fderiv ℝ θ₀ z.val (dir i))) + zero z.val (θ₀ z.val) := by
        rw [readScalar hψ z, hb]
        exact hOp a.val.val θ₀ a.val.property.1 hθ₀ (readScalar hθ) z
      have hF : ∀ᵐ y ∂muQ, ∀ i : Fin 4, (readX x).2.1 i y = fderiv ℝ θ y (dir i) :=
        ae_all_iff.mpr hFirst
      have hS : ∀ᵐ y ∂muQ, ∀ i j : Fin 4,
          (readX x).2.2 i j y = fderiv ℝ (fun t => fderiv ℝ θ t (dir j)) y (dir i) :=
        ae_all_iff.mpr (fun i => ae_all_iff.mpr (hSecond i))
      change readY (N0 x) = Eval (readX x)
      apply Lp.ext
      filter_upwards [hNY, hValue, hF, hS, hEval (readX x), hOff] with y hYy hVy hFy hSy hEy hy
      have hz : y ∈ U := hy.1
      let z : ASDAdjoint.OffAxisSource (G := G) ν C.chart := ⟨y, hy⟩
      apply rankZeroIso.injective
      change evalRankZero (readY (N0 x) y) = evalRankZero (Eval (readX x) y)
      change readY (N0 x) y = ψ y at hYy
      change (readX x).1 y = θ y at hVy
      rw [hYy]
      refine (hVal z).trans ?_
      rw [hEy]
      simp only [z, hVy, hFy, hSy, eval_first hU hθ.1 y hz, eval_second hU hθ.1 y hz] <;> rfl
    run_tac liftM (recordBoundary "ACTUAL_21_SLOT_CORE_READBACK")
    apply ContinuousLinearMap.ext
    exact congrFun (hd.equalizer (readY.comp N0).continuous (Eval.comp readX).continuous hOnCore)

run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_same_selected_singular_coefficients_have_the_actual_native_evaluation_and_deck_law

end KnotHolonomy.ProofExecution20261113.OriginalASDSelectedSingularCoefficientsHaveTheirExactReadAndDeckLaw
