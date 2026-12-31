import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisCutoffsDescendAcrossTheActualAtlas
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisMeasuredJetClosureReturnsToItsActualH2Domain
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyFourierInverseReturnsToItsActualPhysicalH2

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 450000
set_option maxHeartbeats 22000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeH2CutoffIsTheSameActualCoverProduct

universe u

open KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisCutoffsDescendAcrossTheActualAtlas
open KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisMeasuredJetClosureReturnsToItsActualH2Domain
open KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyFourierInverseReturnsToItsActualPhysicalH2
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1186:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_2eb0276a9ea0_B1186_BOUNDARIES.log" .append fun out => do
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
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  let μ := S.measure;
  ∀ hGeom : S.GeometryConditions,
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
    ∀ Q : Set (Model 4), IsCompact Q → Q ⊆ U →
    let Fc := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) ad;
    let muQ := (volume : Measure (Model 4)).restrict Q;
    let L := MeasureTheory.Lp Fc 2 muQ;
    let Local := L × (Fin 4 → L) × (Fin 4 → Fin 4 → L);
    let Jnative := ASDDomains.JetSpace μ 0 2;
    let Xnative := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 2;
    let crop := fun (χ : Model 4 → ℝ) (θ : Model 4 → Fc) (z : Model 4) =>
      @ite Fc (z ∈ U) (Classical.propDecidable _) (χ z • θ z) 0;
    ∀ (X : Submodule ℝ Jnative), (X : Set Jnative) = Xnative →
    ∀ (read : X →L[ℝ] Local),
      (∀ (a : Core) (x : X),
        x.val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2 a →
        ∀ θ : Model 4 → Fc, ContDiffOn ℝ ∞ θ U →
          (∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Fin 0 → Model 4),
            θ z.val v = C.fiberIsometry z (a.val.val (ASDAdjoint.coverPoint ν C.chart z)
              (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) →
          (fun z : Model 4 => (read x).1 z) =ᵐ[muQ] θ ∧
          (∀ i, (fun z : Model 4 => (read x).2.1 i z) =ᵐ[muQ]
            (fun z => fderiv ℝ θ z (dir i))) ∧
          ∀ i j, (fun z : Model 4 => (read x).2.2 i j z) =ᵐ[muQ]
            (fun z => fderiv ℝ (fun y => fderiv ℝ θ y (dir j)) z (dir i))) →
    ∀ (χ : Model 4 → ℝ), ContDiff ℝ ∞ χ → tsupport χ ⊆ Q →
      (∀ (k : ℤ) (z : Model 4), χ (ASDAdjoint.deckCoordinates ν k z) = χ z) →
      let dχ := fun i z => fderiv ℝ χ z (dir i);
      let ddχ := fun i j z => fderiv ℝ (dχ j) z (dir i);
      ∃ (Product : Local →L[ℝ] Local) (Cut : X →L[ℝ] X),
        (∀ f : Local,
          (fun z : Model 4 => (Product f).1 z) =ᵐ[muQ] (fun z => χ z • f.1 z) ∧
          (∀ i, (fun z : Model 4 => (Product f).2.1 i z) =ᵐ[muQ]
            (fun z => χ z • f.2.1 i z + dχ i z • f.1 z)) ∧
          ∀ i j, (fun z : Model 4 => (Product f).2.2 i j z) =ᵐ[muQ]
            (fun z => χ z • f.2.2 i j z + dχ i z • f.2.1 j z +
              (dχ j z • f.2.1 i z + ddχ i j z • f.1 z))) ∧
        read.comp Cut = Product.comp read ∧
        ∀ (a : Core) (x : X),
          x.val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2 a →
          ∀ θ : Model 4 → Fc, ContDiffOn ℝ ∞ θ U →
            (∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Fin 0 → Model 4),
              θ z.val v = C.fiberIsometry z (a.val.val (ASDAdjoint.coverPoint ν C.chart z)
                (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) →
            ∃ aχ : Core,
              aχ.val.val = actualOriginalCoverTensorDescend S hGeom s 0 (crop χ θ) ∧
              (Cut x).val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2 aχ

run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"

private abbrev V := Model 4
private abbrev BaseLp (Q : Set V) (F : Type*) [NormedAddCommGroup F] :=
  Lp F 2 ((volume : Measure V).restrict Q)
private abbrev Tensor := OriginalCoverTensorSpace 0
private abbrev JSlots (F : Type*) := F × (Fin 4 → F) × (Fin 4 → Fin 4 → F)
private abbrev direction (i : Fin 4) : V := EuclideanSpace.single i (1 : ℝ)

private abbrev along {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : V → F) (w : V) (x : V) : F := fderiv ℝ f x w

private theorem along_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V → F} (hf : ContDiff ℝ ∞ f) (w : V) : ContDiff ℝ ∞ (along f w) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const


private theorem ae_lp_add {F : Type*} [NormedAddCommGroup F] {μ : Measure V}
    {a b : Lp F 2 μ} {f g : V → F}
    (ha : (fun x => a x) =ᵐ[μ] f) (hb : (fun x => b x) =ᵐ[μ] g) :
    (fun x => (a + b) x) =ᵐ[μ] fun x => f x + g x :=
  (Lp.coeFn_add a b).trans (ha.add hb)


private def scalarMultiplier {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure V} (a : V → ℝ) (hm : AEStronglyMeasurable a μ)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ᵐ x ∂μ, ‖a x‖ ≤ M) :
    Lp F 2 μ →L[ℝ] Lp F 2 μ := by
  have hb' (f : Lp F 2 μ) : ∀ᵐ x ∂μ, ‖a x • f x‖ ≤ M * ‖f x‖ :=
    hb.mono fun x hx => (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  let h (f : Lp F 2 μ) : MemLp (fun x => a x • f x) 2 μ :=
    (Lp.memLp f).of_le_mul (hm.smul (Lp.aestronglyMeasurable f)) (hb' f)
  let lin : Lp F 2 μ →ₗ[ℝ] Lp F 2 μ :=
    { toFun := fun f => (h f).toLp (fun x => a x • f x)
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [(h (f + g)).coeFn_toLp, Lp.coeFn_add f g,
          (h f).coeFn_toLp, (h g).coeFn_toLp,
          Lp.coeFn_add ((h f).toLp (fun x => a x • f x)) ((h g).toLp (fun x => a x • g x))]
          with x hfg hx hf hg hadd
        change ((h (f + g)).toLp _) x = _
        rw [hfg, hadd]
        change a x • (f + g) x = ((h f).toLp _) x + ((h g).toLp _) x
        rw [hf, hg, show (f + g) x = f x + g x from hx, smul_add]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [(h (c • f)).coeFn_toLp, Lp.coeFn_smul c f, (h f).coeFn_toLp,
          Lp.coeFn_smul c ((h f).toLp (fun x => a x • f x))]
          with x hcf hx hf hc
        change ((h (c • f)).toLp _) x = (c • (h f).toLp _) x
        rw [hcf, hc]
        change a x • (c • f) x = c • ((h f).toLp _) x
        rw [show (c • f) x = c • f x from hx, hf, smul_smul, smul_smul, mul_comm] }
  refine lin.mkContinuous M fun f => ?_
  change ‖(h f).toLp _‖ ≤ M * ‖f‖
  rw [Lp.norm_def, eLpNorm_congr_ae (h f).coeFn_toLp, Lp.norm_def]
  have hnorm := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (h f).aestronglyMeasurable (hb' f) 2
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) hnorm).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM])

private theorem scalarMultiplier_read {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure V} (a : V → ℝ) (hm : AEStronglyMeasurable a μ)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ᵐ x ∂μ, ‖a x‖ ≤ M) (f : Lp F 2 μ) :
    (fun x => scalarMultiplier a hm hM hb f x) =ᵐ[μ] fun x => a x • f x := by
  let h : MemLp (fun x => a x • f x) 2 μ :=
    (Lp.memLp f).of_le_mul (hm.smul (Lp.aestronglyMeasurable f))
      (hb.mono fun x hx => (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _)))
  change (fun x => h.toLp _ x) =ᵐ[μ] _
  exact h.coeFn_toLp

private theorem has_scalar_bound {Q : Set V} (hQ : IsCompact Q) (a : V → ℝ) (ha : Continuous a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂((volume : Measure V).restrict Q), ‖a x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hQ.exists_bound_of_continuousOn ha.continuousOn
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  filter_upwards [ae_restrict_mem (μ := (volume : Measure V)) hQ.isClosed.measurableSet] with x hx
  exact (hM x hx).trans (le_max_left _ _)

private def multiplyOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Set V} (hQ : IsCompact Q) (a : V → ℝ) (ha : Continuous a) :
    BaseLp Q F →L[ℝ] BaseLp Q F :=
  scalarMultiplier a ha.aestronglyMeasurable (has_scalar_bound hQ a ha).choose_spec.1
    (has_scalar_bound hQ a ha).choose_spec.2

private theorem multiplyOn_read {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Set V} (hQ : IsCompact Q) (a : V → ℝ) (ha : Continuous a) {f : BaseLp Q F}
    {g : V → F} (hg : (fun x => f x) =ᵐ[(volume : Measure V).restrict Q] g) :
    (fun x => multiplyOn hQ a ha f x) =ᵐ[(volume : Measure V).restrict Q] fun x => a x • g x := by
  exact (scalarMultiplier_read a _ _ _ f).trans (hg.mono fun x hx => congrArg (a x • ·) hx)


private def pack {H F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (a : JSlots (H →L[ℝ] F)) :
    H →L[ℝ] JSlots F :=
  a.1.prod ((ContinuousLinearMap.pi a.2.1).prod
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi (a.2.2 i)))

private def projections (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    JSlots (JSlots F →L[ℝ] F) :=
  let fst := ContinuousLinearMap.fst ℝ F ((Fin 4 → F) × (Fin 4 → Fin 4 → F))
  let snd := ContinuousLinearMap.snd ℝ F ((Fin 4 → F) × (Fin 4 → Fin 4 → F))
  let first := (ContinuousLinearMap.fst ℝ (Fin 4 → F) (Fin 4 → Fin 4 → F)).comp snd
  let second := (ContinuousLinearMap.snd ℝ (Fin 4 → F) (Fin 4 → Fin 4 → F)).comp snd
  ⟨fst, fun i => (ContinuousLinearMap.proj i).comp first,
    fun i j => (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj i).comp second)⟩


private def measuredJets {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure V) (f : V → F) (y : JSlots (Lp F 2 μ)) : Prop :=
  (fun x => y.1 x) =ᵐ[μ] f ∧
  (∀ i, (fun x => y.2.1 i x) =ᵐ[μ] along f (direction i)) ∧
  (∀ i j, (fun x => y.2.2 i j x) =ᵐ[μ] along (along f (direction j)) (direction i))


private def cutoffSlots {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Q : Set V}
    (hQ : IsCompact Q) (chi : V → ℝ) (hChi : ContDiff ℝ ∞ chi) :
    JSlots (BaseLp Q F) →L[ℝ] JSlots (BaseLp Q F) :=
  let m0 : BaseLp Q F →L[ℝ] BaseLp Q F := multiplyOn hQ chi hChi.continuous
  let m1 (i : Fin 4) : BaseLp Q F →L[ℝ] BaseLp Q F := multiplyOn hQ
    (along chi (direction i)) (along_smooth hChi _).continuous
  let m2 (i j : Fin 4) : BaseLp Q F →L[ℝ] BaseLp Q F := multiplyOn hQ
    (along (along chi (direction j)) (direction i)) (along_smooth (along_smooth hChi _) _).continuous
  let p := projections (BaseLp Q F)
  pack ⟨m0.comp p.1, fun i => m0.comp (p.2.1 i) + (m1 i).comp p.1,
    fun i j => m0.comp (p.2.2 i j) + (m1 i).comp (p.2.1 j) +
      ((m1 j).comp (p.2.1 i) + (m2 i j).comp p.1)⟩


private theorem support_cutoff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Set V} (hQ : IsCompact Q) {chi : V → ℝ} (hs : tsupport chi ⊆ Q)
    (f : V → F) : tsupport (fun x => chi x • f x) ⊆ Q := by
  apply closure_minimal _ hQ.isClosed
  intro x hx
  apply hs
  apply subset_closure
  intro he
  exact hx (show chi x • f x = 0 by change chi x = 0 at he; rw [he, zero_smul])


run_cmd recordBoundary "BOUNDED_ACTUAL_PRODUCT_ON_THE_21_LP_SLOTS"


private theorem cutoffSlots_formula {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Set V} (hQ : IsCompact Q) {chi : V → ℝ} (hc : ContDiff ℝ ∞ chi)
    (y : JSlots (BaseLp Q F)) (f : V → F) (a : Fin 4 → V → F) (b : Fin 4 → Fin 4 → V → F)
    (h0 : (fun z => y.1 z) =ᵐ[(volume : Measure V).restrict Q] f)
    (h1 : ∀ i, (fun z => y.2.1 i z) =ᵐ[(volume : Measure V).restrict Q] a i)
    (h2 : ∀ i j, (fun z => y.2.2 i j z) =ᵐ[(volume : Measure V).restrict Q] b i j) :
    let μ := (volume : Measure V).restrict Q
    let v := cutoffSlots hQ chi hc y
    (fun z => v.1 z) =ᵐ[μ] (fun z => chi z • f z) ∧
      (∀ i, (fun z => v.2.1 i z) =ᵐ[μ]
        (fun z => chi z • a i z + along chi (direction i) z • f z)) ∧
      ∀ i j, (fun z => v.2.2 i j z) =ᵐ[μ]
        (fun z => chi z • b i j z + along chi (direction i) z • a j z +
          (along chi (direction j) z • a i z + along (along chi (direction j)) (direction i) z • f z)) := by
  let μ := (volume : Measure V).restrict Q
  have m0 {u : BaseLp Q F} {w : V → F} (hw : (fun x => u x) =ᵐ[μ] w) :=
    multiplyOn_read hQ chi hc.continuous hw
  have m1 (i : Fin 4) {u : BaseLp Q F} {w : V → F} (hw : (fun x => u x) =ᵐ[μ] w) :=
    multiplyOn_read hQ (along chi (direction i)) (along_smooth hc _).continuous hw
  have m2 (i j : Fin 4) {u : BaseLp Q F} {w : V → F} (hw : (fun x => u x) =ᵐ[μ] w) :=
    multiplyOn_read hQ (along (along chi (direction j)) (direction i))
      (along_smooth (along_smooth hc _) _).continuous hw
  refine ⟨m0 h0, fun i => ae_lp_add (m0 (h1 i)) (m1 i h0), ?_⟩
  intro i j
  exact ae_lp_add (ae_lp_add (m0 (h2 i j)) (m1 i (h1 j)))
    (ae_lp_add (m1 j (h1 i)) (m2 i j h0))

private theorem along_smoothOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set V} (hU : IsOpen U) {f : V → F} (hf : ContDiffOn ℝ ∞ f U) (w : V) :
    ContDiffOn ℝ ∞ (along f w) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

private theorem derivative_congr_on {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set V} (hU : IsOpen U) {f g : V → F} (hEq : EqOn f g U) (w : V) :
    EqOn (along f w) (along g w) U := by
  intro z hz
  have hu : ∀ᶠ x in 𝓝 z, x ∈ U := hU.mem_nhds hz
  have he : f =ᶠ[𝓝 z] g := hu.mono hEq
  exact congrArg (fun A : V →L[ℝ] F => A w) he.fderiv_eq

private theorem along_smul_at {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {chi : V → ℝ} {f : V → F} {z : V}
    (hc : DifferentiableAt ℝ chi z) (hf : DifferentiableAt ℝ f z) (w : V) :
    along (fun x => chi x • f x) w z = chi z • along f w z + along chi w z • f z := by
  change fderiv ℝ (chi • f) z w = _
  rw [fderiv_smul hc hf]
  simp [along]

private theorem along_add_at {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : V → F} {z : V} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (w : V) :
    along (fun x => f x + g x) w z = along f w z + along g w z := by
  change fderiv ℝ (f + g) z w = _
  rw [fderiv_add hf hg]
  rfl

private theorem cutoffSlots_on_measured_jet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q U : Set V} (hQ : IsCompact Q) (hQU : Q ⊆ U) (hU : IsOpen U)
    {chi : V → ℝ} (hChi : ContDiff ℝ ∞ chi) {f : V → F} (hf : ContDiffOn ℝ ∞ f U)
    {y : JSlots (BaseLp Q F)} (hy : measuredJets ((volume : Measure V).restrict Q) f y) :
    measuredJets ((volume : Measure V).restrict Q) (fun z => chi z • f z) (cutoffSlots hQ chi hChi y) := by
  let μ := (volume : Measure V).restrict Q
  have hLocal {z : V} (hz : z ∈ U) {g : V → F} (hg : ContDiffOn ℝ ∞ g U) :
      DifferentiableAt ℝ g z :=
    (hg.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have first (j : Fin 4) : EqOn (along (fun x => chi x • f x) (direction j))
      (fun z => chi z • along f (direction j) z + along chi (direction j) z • f z) U := by
    intro z hz
    exact along_smul_at (hChi.differentiable (by simp) z) (hLocal hz hf) (direction j)
  have second (i j : Fin 4) (z : V) (hz : z ∈ U) :
      along (along (fun x => chi x • f x) (direction j)) (direction i) z =
        chi z • along (along f (direction j)) (direction i) z +
        along chi (direction i) z • along f (direction j) z +
        (along chi (direction j) z • along f (direction i) z +
          along (along chi (direction j)) (direction i) z • f z) := by
    have hL : ContDiffOn ℝ ∞ (fun x => chi x • along f (direction j) x) U :=
      hChi.contDiffOn.smul (along_smoothOn hU hf _)
    have hR : ContDiffOn ℝ ∞ (fun x => along chi (direction j) x • f x) U :=
      (along_smooth hChi _).contDiffOn.smul hf
    exact (derivative_congr_on hU (first j) (direction i) hz).trans
      ((along_add_at (hLocal hz hL) (hLocal hz hR) (direction i)).trans
        (congrArg₂ (· + ·)
          (along_smul_at (hChi.differentiable (by simp) z)
            (hLocal hz (along_smoothOn hU hf (direction j))) (direction i))
          (along_smul_at ((along_smooth hChi (direction j)).differentiable (by simp) z)
            (hLocal hz hf) (direction i))))
  have hprod := cutoffSlots_formula hQ hChi y f _ _ hy.1 hy.2.1 hy.2.2
  have hμ : ∀ᵐ z ∂μ, z ∈ U :=
    (ae_restrict_mem (μ := (volume : Measure V)) hQ.measurableSet).mono hQU
  refine ⟨hprod.1, ?_, ?_⟩
  · intro i
    exact (hprod.2.1 i).trans (hμ.mono fun z hz => (first i hz).symm)
  · intro i j
    exact (hprod.2.2 i j).trans (hμ.mono fun z hz => (second i j z hz).symm)

private theorem measured_jet_unique {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure V} {f : V → F} {y y' : JSlots (Lp F 2 μ)}
    (hy : measuredJets μ f y) (hy' : measuredJets μ f y') : y = y' := by
  apply Prod.ext
  · exact Lp.ext (hy.1.trans hy'.1.symm)
  · apply Prod.ext
    · funext i
      exact Lp.ext ((hy.2.1 i).trans (hy'.2.1 i).symm)
    · funext i j
      exact Lp.ext ((hy.2.2 i j).trans (hy'.2.2 i j).symm)

run_cmd recordBoundary "SAME_EXACT_VALUE_FIRST_AND_SECOND_CUTOFF_PRODUCT_RULES"



private def cutBy {F : Type*} [Zero F] [SMul ℝ F]
    (U : Set V) (chi : V → ℝ) (f : V → F) (z : V) : F :=
  @ite F (z ∈ U) (Classical.propDecidable _) (chi z • f z) 0

private theorem chi_zero_outside {U : Set V} {chi : V → ℝ}
    (hSub : tsupport chi ⊆ U) {z : V} (hz : z ∉ U) : chi z = 0 := by
  by_contra hn
  exact hz (hSub (subset_closure hn))

private theorem cutBy_eq_product {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set V} {chi : V → ℝ} (hSub : tsupport chi ⊆ U) (f : V → F) :
    cutBy U chi f = fun z => chi z • f z := by
  funext z
  by_cases hz : z ∈ U
  · exact ite_eq_left hz
  · rw [cutBy, ite_eq_right hz, chi_zero_outside hSub hz, zero_smul]

private theorem cutBy_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set V} (hU : IsOpen U) {chi : V → ℝ} (hc : ContDiff ℝ ∞ chi)
    (hSub : tsupport chi ⊆ U) {f : V → F} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiff ℝ ∞ (cutBy U chi f) := by
  rw [cutBy_eq_product hSub f]
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ U
  · exact (hc.contDiffOn.smul hf).contDiffAt (hU.mem_nhds hx)
  · have hx' : x ∈ (tsupport chi)ᶜ := fun hn => hx (hSub hn)
    have hc' : IsClosed (tsupport chi) := isClosed_tsupport chi
    have hh : ∀ᶠ z in 𝓝 x, z ∈ (tsupport chi)ᶜ :=
      hc'.isOpen_compl.mem_nhds hx'
    have he : (fun z => chi z • f z) =ᶠ[𝓝 x] fun _ => (0 : F) :=
      hh.mono fun z hz => by
        change chi z • f z = 0
        rw [chi_zero_outside (Subset.rfl : tsupport chi ⊆ tsupport chi) hz, zero_smul]
    exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : V => (0 : F)) x).congr_of_eventuallyEq he

private theorem cutBy_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set V} {chi : V → ℝ} {f g : V → F} (hEq : EqOn f g U) :
    cutBy U chi f = cutBy U chi g := by
  funext z
  by_cases hz : z ∈ U
  · simp only [cutBy, ite_eq_left hz, hEq hz]
  · simp only [cutBy, ite_eq_right hz]

private theorem exact_core_dense {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {B : Type*} (X : Submodule ℝ A) (jet : B → A)
    (hX : (X : Set A) = closure (Set.range jet)) :
    ∃ entry : B → X, DenseRange entry ∧ ∀ a, (entry a).val = jet a := by
  let entry (a : B) : X := ⟨jet a, by
    change jet a ∈ (X : Set A)
    rw [hX]
    exact subset_closure (Set.mem_range_self a)⟩
  refine ⟨entry, ?_, fun _ => rfl⟩
  intro x
  rw [closure_subtype]
  have hx : x.val ∈ closure (Set.range jet) := by
    rw [← hX]
    exact x.property
  apply closure_mono _ hx
  rintro _ ⟨a,rfl⟩
  exact ⟨entry a, Set.mem_range_self a, rfl⟩

run_cmd recordBoundary "SMOOTH_ZERO_EXTENSION_AND_DENSE_EXACT_CORE"


set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem same_native_H2_cutoff_has_the_literal_product_in_each_of_its_actual_slots : literalOriginalJudgment.{u} := by
  unfold literalOriginalJudgment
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
  dsimp only

  intro hGeom hAdj hTan s Q hQ hQU X hX read hRead chi hChi hChiQ hInvariant
  run_tac liftM (recordBoundary "EXACT_NATIVE_H2_CARRIER_AND_GIVEN_READ")
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let μ := S.measure
  let Aref := S.reference.val.val
  let Dref := S.nativeAdjoint
  let C := S.atlas.charts s
  let U := ASDGeometry.uniformizingSource G ν C.chart
  let A : Set V := ASDAdjoint.OffAxisSource (G := G) ν C.chart
  let μQ := (volume : Measure V).restrict Q
  letI : NormedAddCommGroup Tensor := inferInstance
  letI : NormedSpace ℝ Tensor := inferInstance
  letI : NormedAddCommGroup (Lp Tensor 2 μQ) := inferInstance
  letI : NormedSpace ℝ (Lp Tensor 2 μQ) := inferInstance
  let Local := JSlots (Lp Tensor 2 μQ)
  let N := ASDDomains.JetSpace μ 0 2
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2
  let native := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 2
  let embed : Core → N := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2
  let descend : (V → Tensor) → ASDAdjoint.CovariantTensor E 0 :=
    actualOriginalCoverTensorDescend S hGeom s 0
  let carve := cutBy U chi (F := Tensor)
  let Good (theta : V → Tensor) :=
    ContDiff ℝ ∞ theta ∧ tsupport theta ⊆ Q ∧
      ∀ (j : ℤ) (z : V) (vs : Fin 0 → V),
        theta (ASDAdjoint.deckCoordinates ν j z)
          (fun k => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (vs k)) =
        C.isotropy j (theta z vs)
  let represented : Set Local := {y | ∃ θ, Good θ ∧ measuredJets μQ θ y}
  let Z := (Submodule.span ℝ represented).topologicalClosure
  have hNative :
      ∃ restore : Z →L[ℝ] N, (∀ y : Z, restore y ∈ native) ∧
        ∀ (y : Z) (theta : V → Tensor), Good theta → measuredJets μQ theta y.val →
          ∃ a : Core, a.val.val = descend theta ∧ restore y = embed a :=
    @the_same_measured_full_axis_jet_closure_has_a_bounded_original_H2_return.{u}
      K disk ν omega S hGeom hAdj hTan s Q hQ hQU
  obtain ⟨restore,hImage,hRestore⟩ := hNative
  run_tac liftM (recordBoundary "B1164_SAME_NATIVE_CLOSURE_RETURN_TYPED")
  have hClosure : (X : Set N) = closure (Set.range embed) := hX
  obtain ⟨ofCore,hd,hEmbed⟩ := exact_core_dense X embed hClosure
  let Product : Local →L[ℝ] Local := cutoffSlots (F := Tensor) hQ chi hChi
  let act : X →L[ℝ] Local := Product.comp read
  have hU : IsOpen U := C.uniformizing_open
  have hChiU : tsupport chi ⊆ U := hChiQ.trans hQU
  let lifted (a : Core) (theta : V → Tensor) : Prop :=
    ContDiffOn ℝ ∞ theta U ∧
    ∀ (z : A) (vs : Fin 0 → V), theta z.val vs = C.fiberIsometry z
      (a.val.val (ASDAdjoint.coverPoint ν C.chart z)
        (fun i => ASDAdjoint.coverTangent ν C.chart z (vs i)))
  let deckOn (theta : V → Tensor) : Prop :=
    ∀ (j : ℤ) (z : V), z ∈ U → ∀ vs : Fin 0 → V,
      theta (ASDAdjoint.deckCoordinates ν j z)
        (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (vs i)) =
        C.isotropy j (theta z vs)
  have liftExists (a : Core) : ∃ theta, lifted a theta ∧ deckOn theta := by
    obtain ⟨theta,hs,hr,he⟩ := a.property s
    exact ⟨theta,⟨hs,hr⟩,he⟩
  choose lift hLift hDeck using liftExists
  have agrees (a : Core) {theta : V → Tensor} (hθ : lifted a theta) : EqOn (lift a) theta U := by
    apply Set.EqOn.of_subset_closure (s := A)
    · intro z hz
      let w : A := ⟨z,hz⟩
      apply ContinuousMultilinearMap.ext
      intro vs
      exact ((hLift a).2 w vs).trans (hθ.2 w vs).symm
    · exact (hLift a).1.continuousOn
    · exact hθ.1.continuousOn
    · exact fun _ hz => hz.1
    · exact actual_full_source_subset_closure_off_axis ν C.chart
  run_tac liftM (recordBoundary "ACTUAL_OFF_AXIS_LIFT_UNIQUE_ON_WHOLE_SOURCE")
  have goodCrop (a : Core) : Good (carve (lift a)) := by
    have he : carve (lift a) = fun z => chi z • lift a z := cutBy_eq_product hChiU _
    refine ⟨cutBy_smooth hU hChi hChiU (hLift a).1, ?_, ?_⟩
    · rw [he]
      exact support_cutoff hQ hChiQ _
    · intro j z vs
      rw [he]
      change (chi (ASDAdjoint.deckCoordinates ν j z) • lift a (ASDAdjoint.deckCoordinates ν j z))
        (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (vs i)) =
        C.isotropy j ((chi z • lift a z) vs)
      rw [hInvariant j z]
      by_cases hz : z ∈ U
      · simp only [_root_.smul_apply, hDeck a j z hz vs, map_smul]
      · rw [chi_zero_outside hChiU hz]
        simp only [zero_smul, _root_.zero_apply, map_zero]
  have jetCrop (a : Core) : measuredJets μQ (carve (lift a)) (act (ofCore a)) := by
    have h0 : measuredJets μQ (lift a) (read (ofCore a)) :=
      hRead a (ofCore a) (hEmbed a) (lift a) (hLift a).1 (hLift a).2
    change measuredJets μQ (cutBy U chi (lift a)) (act (ofCore a))
    rw [cutBy_eq_product hChiU (lift a)]
    exact cutoffSlots_on_measured_jet hQ hQU hU hChi (hLift a).1 h0
  run_tac liftM (recordBoundary "LITERAL_CROP_HAS_ALL_21_PRODUCT_SLOTS")
  have hCoreZ (a : Core) : act (ofCore a) ∈ Z :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨carve (lift a),goodCrop a,jetCrop a⟩)
  have hAllZ (x : X) : act x ∈ Z :=
    hd.induction_on (p := fun y => act y ∈ Z) x
      (((Submodule.span ℝ represented).isClosed_topologicalClosure).preimage act.continuous) hCoreZ
  let forward : X →L[ℝ] Z := act.codRestrict Z hAllZ
  let liftNative : X →L[ℝ] N := restore.comp forward
  let Cut : X →L[ℝ] X := liftNative.codRestrict X fun x => by
    change liftNative x ∈ (X : Set N)
    rw [hX]
    exact hImage (forward x)
  have hCutCore (a : Core) :
      ∃ aχ : Core, aχ.val.val = descend (carve (lift a)) ∧ (Cut (ofCore a)).val = embed aχ :=
    hRestore (forward (ofCore a)) (carve (lift a)) (goodCrop a) (jetCrop a)
  run_tac liftM (recordBoundary "CODRESTRICTED_ACTUAL_CUT_ON_THE_SAME_NATIVE_H2")
  have hReadCutCore (a : Core) : read (Cut (ofCore a)) = act (ofCore a) := by
    obtain ⟨aχ,ht,hj⟩ := hCutCore a
    have hcpt : HasCompactSupport (carve (lift a)) :=
      hQ.of_isClosed_subset (isClosed_tsupport (carve (lift a))) (goodCrop a).2.1
    have hDesc := the_same_full_axis_equivariant_scalar_cutoff_descends_and_is_smooth_in_the_actual_atlas
      S hGeom s (carve (lift a)) (goodCrop a).1 hcpt ((goodCrop a).2.1.trans hQU) (goodCrop a).2.2
    have hOff (z : A) (vs : Fin 0 → V) : carve (lift a) z.val vs = C.fiberIsometry z
        (aχ.val.val (ASDAdjoint.coverPoint ν C.chart z)
          (fun i => ASDAdjoint.coverTangent ν C.chart z (vs i))) := by
      rw [ht]
      exact (hDesc.2.2.2.2 z vs).symm
    have hReadCut : measuredJets μQ (carve (lift a)) (read (Cut (ofCore a))) :=
      hRead aχ (Cut (ofCore a)) hj (carve (lift a)) (goodCrop a).1.contDiffOn hOff
    exact measured_jet_unique hReadCut (jetCrop a)
  run_tac liftM (recordBoundary "B1148_EXACT_DESCENT_READ_INTERTWINES_ON_SMOOTH_CORE")
  have hBoth (x : X) : read (Cut x) = act x :=
    hd.induction_on (p := fun y => read (Cut y) = act y) x
      (isClosed_eq (read.continuous.comp Cut.continuous) act.continuous) hReadCutCore
  refine ⟨Product,Cut,?_,ContinuousLinearMap.ext hBoth,?_⟩
  · intro f
    exact cutoffSlots_formula hQ hChi f (fun z => f.1 z)
      (fun i z => f.2.1 i z) (fun i j z => f.2.2 i j z)
      EventuallyEq.rfl (fun _ => EventuallyEq.rfl) (fun _ _ => EventuallyEq.rfl)
  · intro a x hx theta hs htheta
    have he : x = ofCore a := Subtype.ext (hx.trans (hEmbed a).symm)
    subst x
    obtain ⟨aχ,ht,hj⟩ := hCutCore a
    have hsame : carve (lift a) = carve theta := cutBy_congr (agrees a ⟨hs,htheta⟩)
    exact ⟨aχ,ht.trans (congrArg descend hsame),hj⟩
  run_tac liftM (recordBoundary "SAME_21_READS_AND_EVERY_ORIGINAL_CUTOFF_CORE")

run_cmd recordBoundary "SOURCE_EOF"
#print axioms same_native_H2_cutoff_has_the_literal_product_in_each_of_its_actual_slots

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeH2CutoffIsTheSameActualCoverProduct
