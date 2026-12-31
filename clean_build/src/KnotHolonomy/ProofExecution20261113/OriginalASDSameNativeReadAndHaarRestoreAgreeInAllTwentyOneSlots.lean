import KnotHolonomy.ProofExecution20261113.OriginalASDNativeH2HasItsActualBoundedFullCoverOrdinaryJetRead
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyFourierInverseReturnsToItsActualPhysicalH2
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarSameAffineHaarChartReadsAndReturnsItsPhysicalL2
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisDeckAveragingPreservesAllThreeMeasuredJets
import KnotHolonomy.ProofExecution20261113.OriginalASDSameFullAxisScalarDescentsEnterTheMeasuredH2Core
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisCutoffsDescendAcrossTheActualAtlas

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 520000
set_option maxHeartbeats 28000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameNativeReadAndHaarRestoreAgreeInAllTwentyOneSlots

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1181:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_8cc19207e71a_B1181_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev V := Model 4
private abbrev Color := EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension)
private abbrev Tensor := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => V) ASDAdjoint.AdjointModel
private abbrev Slots (F : Type*) := F × ((Fin 4 → F) × (Fin 4 → Fin 4 → F))
private abbrev d (i : Fin 4) : V := EuclideanSpace.single i (1 : ℝ)
private abbrev axis := EuclideanSpace.basisFun (Fin 4) ℝ

private theorem axis_eq (i : Fin 4) : axis i = d i := by
  exact EuclideanSpace.basisFun_apply (Fin 4) ℝ i

private abbrev along {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : V → F) (w x : V) := fderiv ℝ f x w

-- These are the actual kernel declarations from the published native return.
elab "slot1168% " key:str : term => do
  let mod := "KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyFourierInverseReturnsToItsActualPhysicalH2".toName
  Lean.Meta.mkConstWithFreshMVarLevels (Lean.mkPrivateNameCore mod (mod.str key.getString))

private def readD {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : V ≃L[ℝ] V) (a : Fin 4 → F) : V →L[ℝ] F :=
  ((slot1168% "reconstruct") a).comp L.symm.toContinuousLinearMap

private theorem readD_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : V ≃L[ℝ] V) (a : Fin 4 → F) (w : V) :
    readD L a w = ∑ i : Fin 4, (L.symm w).ofLp i • a i :=
  (slot1168% "reconstruct_apply") a (L.symm w)

private def readT {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : V ≃L[ℝ] V) (a : Fin 4 → Fin 4 → F) : V →L[ℝ] V →L[ℝ] F :=
  readD L (fun i => readD L (a i))

private theorem readT_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : V ≃L[ℝ] V) (a : Fin 4 → Fin 4 → F) (w z : V) :
    readT L a w z = ∑ i : Fin 4, ∑ j : Fin 4,
      ((L.symm w).ofLp i * (L.symm z).ofLp j) • a i j := by
  change (readD L (fun i => readD L (a i)) w) z = _
  rw [readD_apply]
  simp only [sum_apply, smul_apply,
    readD_apply, Finset.smul_sum, smul_smul]

private def cutFirst {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (out : F →L[ℝ] G) (χ : V → ℝ) (x : V)
    (a : F) (A : V →L[ℝ] F) : V →L[ℝ] G :=
  out.comp (χ x • A + (fderiv ℝ χ x).smulRight a)

private theorem cutFirst_apply {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (out : F →L[ℝ] G) (χ : V → ℝ) (x : V)
    (a : F) (A : V →L[ℝ] F) (w : V) :
    cutFirst out χ x a A w = out (χ x • A w + along χ w x • a) := rfl

private def cutSecond {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (out : F →L[ℝ] G) (χ : V → ℝ) (x : V)
    (a : F) (A : V →L[ℝ] F) (B : V →L[ℝ] V →L[ℝ] F) : V →L[ℝ] V →L[ℝ] G :=
  let dc := fderiv ℝ χ x
  let ddc := fderiv ℝ (fderiv ℝ χ) x
  (ContinuousLinearMap.compL ℝ V F G out).comp
    (χ x • B + dc.smulRight A + ((ContinuousLinearMap.smulRightL ℝ V F dc).comp A) +
      ((ContinuousLinearMap.smulRightL ℝ V F).flip a).comp ddc)

private theorem cutSecond_apply {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (out : F →L[ℝ] G) {χ : V → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (x : V) (a : F) (A : V →L[ℝ] F)
    (B : V →L[ℝ] V →L[ℝ] F) (w z : V) :
    cutSecond out χ x a A B w z =
      out (χ x • B w z + along χ w x • A z + along χ z x • A w +
        along (along χ z) w x • a) := by
  simp only [cutSecond, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.flip_apply]
  rw [(slot1168% "along_twice") hχ w z x]

run_cmd recordBoundary "LITERAL_DIRECTIONAL_AFFINE_AND_CUTOFF_FIELDS"

set_option maxHeartbeats 7000000 in
private theorem rough_cutoff_slots {H F G : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {Q : Set V} (hQ : IsCompact Q)
    {χ : V → ℝ} (hχ : ContDiff ℝ ∞ χ) (L : V ≃L[ℝ] V) (out : F →L[ℝ] G)
    (read : H →L[ℝ] Lp G 2 ((volume : Measure V).restrict Q)) (y : Slots H)
    (a : V → F) (A : Fin 4 → V → F) (B : Fin 4 → Fin 4 → V → F)
    (h0 : (fun x => read y.1 x) =ᵐ[(volume : Measure V).restrict Q] out ∘ a)
    (h1 : ∀ i, (fun x => read (y.2.1 i) x) =ᵐ[(volume : Measure V).restrict Q] out ∘ A i)
    (h2 : ∀ i j, (fun x => read (y.2.2 i j) x) =ᵐ[(volume : Measure V).restrict Q] out ∘ B i j) :
    let μ := (volume : Measure V).restrict Q;
    let s := (slot1168% "cutoffSlots") hQ χ hχ ((slot1168% "composeSlots") read L y);
    (fun x => s.1 x) =ᵐ[μ] (fun x => out (χ x • a x)) ∧
    (∀ i, (fun x => s.2.1 i x) =ᵐ[μ]
      (fun x => cutFirst out χ x (a x) (readD L (fun j => A j x)) (d i))) ∧
    ∀ i j, (fun x => s.2.2 i j x) =ᵐ[μ]
      (fun x => cutSecond out χ x (a x) (readD L (fun k => A k x))
        (readT L (fun k l => B k l x)) (d i) (d j)) := by
  intro μ s
  let p := (slot1168% "projections") H
  let z := (slot1168% "composeSlots") read L y
  have z0 : (fun x => z.1 x) =ᵐ[μ] out ∘ a := h0
  have z1 (i : Fin 4) : (fun x => z.2.1 i x) =ᵐ[μ]
      fun x => out (readD L (fun j => A j x) (d i)) := by
    change (fun x => (slot1168% "reconstruct") (fun k => read.comp (p.2.1 k))
      (L.symm (d i)) y x) =ᵐ[μ] _
    rw [(slot1168% "apply_reconstruct")]
    have hh := (slot1168% "ae_lp_reconstruct") (fun k => read (y.2.1 k))
      (fun k => out ∘ A k) h1 (L.symm (d i))
    exact hh.trans (Filter.Eventually.of_forall fun x =>
      (slot1168% "reconstruct_map") out (fun k => A k x) (L.symm (d i)))
  have z2 (i j : Fin 4) : (fun x => z.2.2 i j x) =ᵐ[μ]
      fun x => out (readT L (fun k l => B k l x) (d i) (d j)) := by
    change (fun x => (slot1168% "reconstruct")
      (fun k => (slot1168% "reconstruct") (fun l => read.comp (p.2.2 k l)) (L.symm (d j)))
      (L.symm (d i)) y x) =ᵐ[μ] _
    rw [(slot1168% "apply_reconstruct")]
    simp only [(slot1168% "apply_reconstruct")]
    have hh := (slot1168% "ae_lp_reconstruct")
      (fun k => (slot1168% "reconstruct") (fun l => read (y.2.2 k l)) (L.symm (d j)))
      (fun k x => (slot1168% "reconstruct") (fun l => out (B k l x)) (L.symm (d j)))
      (fun k => (slot1168% "ae_lp_reconstruct") _ _ (h2 k) _) (L.symm (d i))
    refine hh.trans (Filter.Eventually.of_forall fun x => ?_)
    change (slot1168% "reconstruct")
      (fun k => (slot1168% "reconstruct") (fun l => out (B k l x)) (L.symm (d j)))
      (L.symm (d i)) = out (readT L (fun k l => B k l x) (d i) (d j))
    simp only [readT_apply, (slot1168% "reconstruct_apply"), map_sum, map_smul,
      Finset.smul_sum, smul_smul]
  let m0 := fun {w : Lp G 2 μ} {f : V → G} (hf : (fun x => w x) =ᵐ[μ] f) =>
    (slot1168% "multiplyOn_read") hQ χ hχ.continuous hf
  let m1 := fun (i : Fin 4) {w : Lp G 2 μ} {f : V → G} (hf : (fun x => w x) =ᵐ[μ] f) =>
    (slot1168% "multiplyOn_read") hQ (along χ (d i)) ((slot1168% "along_smooth") hχ (d i)).continuous hf
  let m2 := fun (i j : Fin 4) {w : Lp G 2 μ} {f : V → G} (hf : (fun x => w x) =ᵐ[μ] f) =>
    (slot1168% "multiplyOn_read") hQ (along (along χ (d j)) (d i))
      ((slot1168% "along_smooth") ((slot1168% "along_smooth") hχ (d j)) (d i)).continuous hf
  refine ⟨(m0 z0).trans (Filter.Eventually.of_forall fun x => (map_smul out _ _).symm), ?_, ?_⟩
  · intro i
    have hh := (slot1168% "ae_lp_add") (m0 (z1 i)) (m1 i z0)
    refine hh.trans (Filter.Eventually.of_forall fun x => ?_)
    simp only [cutFirst_apply, map_add, map_smul, Function.comp_apply]
  · intro i j
    have hh := (slot1168% "ae_lp_add") ((slot1168% "ae_lp_add") (m0 (z2 i j)) (m1 i (z1 j)))
      ((slot1168% "ae_lp_add") (m1 j (z1 i)) (m2 i j z0))
    refine hh.trans (Filter.Eventually.of_forall fun x => ?_)
    simp only [cutSecond_apply out hχ, map_add, map_smul, add_assoc, Function.comp_apply]

run_cmd recordBoundary "ALL_ROUGH_AFFINE_CUTOFF_SLOTS_CHECKED"

private theorem mem_of_coe_ae {F : Type*} [NormedAddCommGroup F] {μ : Measure V}
    {a : Lp F 2 μ} {f : V → F} (hf : (fun x => a x) =ᵐ[μ] f) : MemLp f 2 μ :=
  (Lp.memLp a).ae_eq hf

private theorem norm_limit_of_slot_limit {F : Type*} [NormedAddCommGroup F] {μ : Measure V}
    {a : ℕ → Lp F 2 μ} {x : Lp F 2 μ} {f : ℕ → V → F} {g : V → F}
    (h : Tendsto a atTop (𝓝 x)) (hf : ∀ n, (fun t => a n t) =ᵐ[μ] f n)
    (hg : (fun t => x t) =ᵐ[μ] g) :
    Tendsto (fun n => eLpNorm (fun t => f n t - g t) 2 μ) atTop (𝓝 0) := by
  refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' a x).mp h).congr' ?_
  exact Filter.Eventually.of_forall fun n => eLpNorm_congr_ae ((hf n).sub hg)

private theorem unique_measured_limit {F : Type*} [NormedAddCommGroup F] {μ : Measure V}
    {a : ℕ → Lp F 2 μ} {x : Lp F 2 μ} {f : ℕ → V → F} {g : V → F}
    (h : Tendsto a atTop (𝓝 x)) (hf : ∀ n, (fun t => a n t) =ᵐ[μ] f n)
    (hg : MemLp g 2 μ)
    (hl : Tendsto (fun n => eLpNorm (fun t => f n t - g t) 2 μ) atTop (𝓝 0)) :
    (fun t => x t) =ᵐ[μ] g := by
  have h' : Tendsto a atTop (𝓝 (hg.toLp g)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm a g hg).mpr <| hl.congr'
      (Filter.Eventually.of_forall fun n =>
        (eLpNorm_congr_ae ((hf n).sub (Filter.EventuallyEq.rfl : g =ᵐ[μ] g))).symm)
  rw [tendsto_nhds_unique h h']
  exact MemLp.coeFn_toLp hg

run_cmd recordBoundary "NATIVE_LP_LIMIT_UNIQUENESS_CHECKED"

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
    ∀ (basePoint : P) (Q : Set (Model 4)), IsCompact Q → Q ⊆ U →
    let V := Model 4;
    let Ctor := EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension);
    letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
    let Tor := UnitAddTorus (Fin 4);
    let muT := (volume : Measure Tor);
    let H := Lp Ctor 2 muT;
    let HC := Lp ℂ 2 muT;
    let F : HilbertBasis (Fin 4 → ℤ) ℂ HC := UnitAddTorus.mFourierBasis;
    let coeff := fun k : Fin ASDDomains.coefficientDimension =>
      (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) k)).compLpL 2 muT;
    let q := fun k : Fin 4 → ℤ => 1 + ∑ i : Fin 4, (k i : ℝ)^2;
    let period := 2 * Real.pi;
    let lattice := fun n : Fin 4 → ℤ => (WithLp.toLp 2 (fun i => period * (n i : ℝ)) : V);
    let physRead := fun z : Tor => (WithLp.toLp 2
      (period • (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val) : V);
    let box : Set V := {x | ∀ i : Fin 4, x.ofLp i ∈ Ioc (-Real.pi) Real.pi};
    let Jnative := ASDDomains.JetSpace μ 0 2;
    let Xnative := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 2;
    let Cf := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => V) ad;
    let muQ := (volume : Measure V).restrict Q;
    let LQ := Lp Cf 2 muQ;
    let Z := LQ × ((Fin 4 → LQ) × (Fin 4 → Fin 4 → LQ));
    ∀ (X : Submodule ℝ Jnative), (X : Set Jnative) = Xnative →
      ∃ (read : X →L[ℝ] Z),
        (∀ (a : Core) (x : X),
          x.val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2 a →
          ∀ theta : V → Cf, ContDiffOn ℝ ∞ theta U →
            (∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Fin 0 → V),
              theta z.val v = C.fiberIsometry z
                (a.val.val (ASDAdjoint.coverPoint ν C.chart z)
                  (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) →
            (fun z : V => (read x).1 z) =ᵐ[muQ] theta ∧
            (∀ i : Fin 4, (fun z : V => (read x).2.1 i z) =ᵐ[muQ]
              (fun z => fderiv ℝ theta z (dir i))) ∧
            ∀ i j : Fin 4, (fun z : V => (read x).2.2 i j z) =ᵐ[muQ]
              (fun z => fderiv ℝ (fun y => fderiv ℝ theta y (dir j)) z (dir i))) ∧
        ∀ (ads : Ctor ≃ₗᵢ[ℝ] ad) (x0 : V) (L : V ≃L[ℝ] V),
      let coord := fun x : V => x0 + L x;
      let back := fun x : V => L.symm (x-x0);
      let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
      0 < jac → Measure.map coord (volume : Measure V) = ENNReal.ofReal (jac⁻¹) • volume →
      Q ⊆ coord '' box →
      ∀ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) × (ad ≃ₗᵢ[ℝ] ad))) [Fintype Gamma],
        (∀ h : Gamma, MapsTo (h.val.1 : V → V) Q Q ∧ MeasurePreserving (h.val.1.symm : V → V)
          ((volume : Measure V).restrict Q) ((volume : Measure V).restrict Q)) →
        (∀ j : ℤ, ∃ h : Gamma,
          (∀ x : V, h.val.1 x = ASDAdjoint.deckCoordinates ν j x) ∧
          (∀ a : ad, h.val.2 a = C.isotropy j a)) →
        ∀ chi : V → ℝ, ContDiff ℝ ∞ chi → tsupport chi ⊆ Q →
        ∀ (J0 : H →L[ℝ] H) (D : Fin 4 → H →L[ℝ] H) (T : Fin 4 → Fin 4 → H →L[ℝ] H),
          (∀ (f : H) k m, F.repr (coeff k (J0 f)) m = ((q m : ℂ)⁻¹) * F.repr (coeff k f) m) →
          (∀ (f : H) k i m, F.repr (coeff k (D i f)) m =
            (Complex.I * (m i : ℂ)) * F.repr (coeff k (J0 f)) m) →
          (∀ (f : H) k i j m, F.repr (coeff k (T i j f)) m =
            (Complex.I * (m i : ℂ)) * (Complex.I * (m j : ℂ)) * F.repr (coeff k (J0 f)) m) →
          let tor := fun (x : V) (i : Fin 4) => ((x.ofLp i / (2 * Real.pi) : ℝ) : UnitAddCircle);
          let tau := tor ∘ back;
          let enc := fun (c : Ctor) => ContinuousMultilinearMap.uncurry0 ℝ V (ads c);
          let fd := fun (f : H) (x u : V) =>
            ∑ j : Fin 4, (L.symm u).ofLp j • D j f (tau x);
          let fdd := fun (f : H) (x u v : V) =>
            ∑ i : Fin 4, ∑ j : Fin 4, ((L.symm u).ofLp i * (L.symm v).ofLp j) • T i j f (tau x);
          let val0 := fun (f : H) (x : V) => enc ((chi x) • J0 f (tau x));
          let val1 := fun (f : H) (x u : V) =>
            enc ((chi x) • fd f x u + (fderiv ℝ chi x u) • J0 f (tau x));
          let val2 := fun (f : H) (x u v : V) =>
            enc ((chi x) • fdd f x u v +
              (fderiv ℝ chi x u) • fd f x v + (fderiv ℝ chi x v) • fd f x u +
              (fderiv ℝ (fun y => fderiv ℝ chi y v) x u) • J0 f (tau x));
          let avg1 := fun (f : H) (i : Fin 4) (x : V) =>
            (Fintype.card Gamma : ℝ)⁻¹ • ∑ h : Gamma, fullCoverTensorDeckValue 0 h.val
              (val1 f (h.val.1.symm x) (h.val.1.symm (dir i)));
          let avg2 := fun (f : H) (i j : Fin 4) (x : V) =>
            (Fintype.card Gamma : ℝ)⁻¹ • ∑ h : Gamma, fullCoverTensorDeckValue 0 h.val
              (val2 f (h.val.1.symm x) (h.val.1.symm (dir i)) (h.val.1.symm (dir j)));
          ∃ R : H →L[ℝ] X,
            ∀ f : H,
              (fun x : V => (read (R f)).1 x) =ᵐ[muQ] fullCoverTensorDeckAverage 0 Gamma (val0 f) ∧
              (∀ i : Fin 4, (fun x : V => (read (R f)).2.1 i x) =ᵐ[muQ] avg1 f i) ∧
              (∀ i j : Fin 4, (fun x : V => (read (R f)).2.2 i j x) =ᵐ[muQ] avg2 f i j) ∧
            ∃ a : ℕ → Core,
              (∀ n (p : P), p.val ∉ ASDGeometry.uniformizingMap G ν C.chart '' Q → (a n).val.val p = 0) ∧
              Tendsto (fun n => ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2 (a n))
                atTop (𝓝 ((R f).val))

run_cmd recordBoundary "ORIGINAL_LITERAL_TYPE_ELABORATED"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
/-- The actual native return and actual full-cover forward read give the same
Haar coordinates, with all first and second slots and the original compact support. -/
theorem the_same_native_return_and_forward_read_agree_in_all_literal_chart_jet_slots :
    literalOriginalJudgment.{u} := by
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
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  dsimp only
  intro hGeom hAdj hTan s basePoint Q hQ hQU X hX
  let C := S.atlas.charts s
  let U := ASDGeometry.uniformizingSource G ν C.chart
  let μQ := (volume : Measure V).restrict Q
  let Tor := UnitAddTorus (Fin 4)
  let μT := (volume : Measure Tor)
  let H := Lp Color 2 μT
  let Local := Slots (Lp Tensor 2 μQ)
  let Native := ASDDomains.JetSpace S.measure 0 2
  let Core := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 0 2
  let embed : Core → Native := ASDDomains.jetMap S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 0 2
  obtain ⟨_, _, read, _, hCoreRead⟩ :=
    OriginalASDNativeH2HasItsActualBoundedFullCoverOrdinaryJetRead.same_completed_native_H2_has_its_literal_bounded_twenty_one_chart_jet_read
      S hGeom s basePoint Q hQ hQU X hX
  refine ⟨read, hCoreRead, ?_⟩
  intro ads x0 L hjac hvol hBox Gamma instGamma hDeck hDeckExact χ hχ hχQ J0 D T hJ hD hT
  let xPhys (z : Tor) : V := WithLp.toLp 2 ((2 * Real.pi) •
    (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val)
  let coord (x : V) : V := x0 + L x
  let back (x : V) : V := L.symm (x-x0)
  let chart := coord ∘ xPhys
  let tau (x : V) : Tor := fun i => ((back x).ofLp i / (2 * Real.pi) : ℝ)
  let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|
  let mass := ((2 * Real.pi)^4)⁻¹ * jac⁻¹
  obtain ⟨R0, hRimage, hRAp⟩ :=
    OriginalASDScalarBodyFourierInverseReturnsToItsActualPhysicalH2.the_same_physical_Haar_inverse_has_a_literal_bounded_original_full_axis_H2_return
      S hGeom hAdj hTan s Q hQ hQU ads x0 L hjac hvol hBox Gamma hDeck hDeckExact χ hχ hχQ J0 D T hJ hD hT
  have hRX (f : H) : R0 f ∈ X := by
    change R0 f ∈ (X : Set Native)
    rw [hX]
    exact hRimage f
  let R := R0.codRestrict X hRX
  refine ⟨R, ?_⟩
  intro f
  obtain ⟨vseq,V0,V1,V2,core,hv,h0,h1,h2,t0,t1,t2,hCoreValue,hCoreTendsto⟩ := hRAp f
  run_tac liftM (recordBoundary "ACTUAL_FORWARD_NATIVE_RETURN_AND_SMOOTH_CORES_SELECTED")
  obtain ⟨hEmb, hMP, hLeft, hRight, readColor0, _, hRead, _, _, _, _, _⟩ :=
    OriginalASDScalarSameAffineHaarChartReadsAndReturnsItsPhysicalL2.the_same_affine_physical_Haar_chart_has_its_exact_measured_read_and_return
      Color x0 L hjac hvol Q hQ hBox
  have hEmb' : MeasurableEmbedding chart := hEmb
  have hMP' : MeasurePreserving chart (μT.restrict (chart ⁻¹' Q))
      (ENNReal.ofReal mass • μQ) := hMP
  have hLeft' (z : Tor) : tau (chart z) = z := hLeft z
  have hm : 0 < mass :=
    mul_pos (inv_pos.mpr (pow_pos (mul_pos (by norm_num) Real.pi_pos) 4)) (inv_pos.mpr hjac)
  have hBack (x : V) (hx : x ∈ Q) : xPhys (tau x) = back x := by
    have he : x0 + L (xPhys (tau x)) = x := hRight x hx
    have hEq := congrArg (fun y : V => L.symm (y - x0)) he
    simpa only [add_sub_cancel_left, L.symm_apply_apply, back] using hEq
  let out : Color →L[ℝ] Tensor := (slot1168% "encodeTensor") ads
  let readColor : H →L[ℝ] Lp Color 2 μQ := readColor0
  letI : NormedAddCommGroup Color := inferInstance
  letI : NormedSpace ℝ Color := inferInstance
  letI : NormedAddCommGroup Tensor := inferInstance
  letI : NormedSpace ℝ Tensor := inferInstance
  letI : NormedAddCommGroup H := inferInstance
  letI : NormedSpace ℝ H := inferInstance
  let readTensor : H →L[ℝ] Lp Tensor 2 μQ := (slot1168% "mapMeasured") μQ out readColor
  have encEq (a : Color) : out a = ContinuousMultilinearMap.uncurry0 ℝ V (ads a) := rfl
  have hTensorRaw (a : H) : (fun x => readTensor a x) =ᵐ[μQ] fun x => out (a (tau x)) :=
    (slot1168% "mapMeasured_ae") μQ out readColor a (hRead a)
  have hTensor (a : H) (w : V → Color)
      (ha : (fun z : Tor => a z) =ᵐ[μT] fun z => w (xPhys z)) :
      (fun x => readTensor a x) =ᵐ[μQ] out ∘ w ∘ (slot1168% "affineBack") L x0 := by
    have hx := (slot1168% "exactAffineCoe") hm hEmb' hMP' hLeft' ha
    have hy : (fun x => readColor a x) =ᵐ[μQ] fun x => w (xPhys (tau x)) := (hRead a).trans hx
    have hz : (fun x => readColor a x) =ᵐ[μQ] w ∘ back := by
      refine hy.trans ?_
      filter_upwards [ae_restrict_mem (μ := (volume : Measure V)) hQ.isClosed.measurableSet] with x hQx
      exact congrArg w (hBack x hQx)
    exact (slot1168% "mapMeasured_ae") μQ out readColor a hz
  run_tac liftM (recordBoundary "ACTUAL_HAAR_READ_OF_SAME_VALUES_AND_EXACT_BACK_POINT")
  let prep : Slots H →L[ℝ] Local :=
    ((slot1168% "cutoffSlots") hQ χ hχ).comp ((slot1168% "composeSlots") readTensor L)
  let cut (w : V → Color) : V → Tensor := fun x => χ x • out (w (back x))
  let theta (n : ℕ) : V → Tensor := fullCoverTensorDeckAverage 0 Gamma (cut (vseq n))
  let y (n : ℕ) : Slots H := ⟨V0 n, fun i => V1 i n, fun i j => V2 i j n⟩
  let zf : Slots H := ⟨J0 f, fun i => D i f, fun i j => T i j f⟩
  have ht : Tendsto y atTop (𝓝 zf) := (slot1168% "measureSlotTendsto") t0 t1 t2
  have hPreTendsto : Tendsto (fun n => prep (y n)) atTop (𝓝 (prep zf)) :=
    (prep.continuous.tendsto zf).comp ht
  have hSmoothCut (n : ℕ) : ContDiff ℝ ∞ (cut (vseq n)) :=
    hχ.smul (out.contDiff.comp ((hv n).1.comp ((slot1168% "affineBack_smooth") L x0)))
  have hSuppCut (n : ℕ) : tsupport (cut (vseq n)) ⊆ Q :=
    (slot1168% "support_cutoff") hQ hχQ (out ∘ vseq n ∘ back)
  have hPre (n : ℕ) :
      (slot1168% "measuredJets") μQ (cut (vseq n)) (prep (y n)) := by
    have hSmooth : ContDiff ℝ ∞ (out ∘ vseq n ∘ (slot1168% "affineBack") L x0) :=
      out.contDiff.comp ((hv n).1.comp ((slot1168% "affineBack_smooth") L x0))
    have ha := (slot1168% "composeSlots_read") readTensor L x0 out (hv n).1 (y n)
      (hTensor _ _ (h0 n)) (fun i => hTensor _ _ (h1 i n))
      (fun i j => hTensor _ _ (h2 i j n))
    exact (slot1168% "cutoffSlots_read") hQ hχ hSmooth ha
  let a (x : V) : Color := J0 f (tau x)
  let A (i : Fin 4) (x : V) : Color := D i f (tau x)
  let B (i j : Fin 4) (x : V) : Color := T i j f (tau x)
  let fv (x : V) : Tensor := out (χ x • a x)
  let fA (x : V) : V →L[ℝ] Tensor := cutFirst out χ x (a x) (readD L (fun j => A j x))
  let fB (x : V) : V →L[ℝ] V →L[ℝ] Tensor :=
    cutSecond out χ x (a x) (readD L (fun j => A j x)) (readT L (fun i j => B i j x))
  have hz := rough_cutoff_slots hQ hχ L out readTensor zf a A B (hTensorRaw _)
    (fun _ => hTensorRaw _) (fun _ _ => hTensorRaw _)
  have hz0 : (fun x => (prep zf).1 x) =ᵐ[μQ] fv := hz.1
  have hz1 (i : Fin 4) : (fun x => (prep zf).2.1 i x) =ᵐ[μQ] (fun x => fA x (d i)) := hz.2.1 i
  have hz2 (i j : Fin 4) : (fun x => (prep zf).2.2 i j x) =ᵐ[μQ] (fun x => fB x (d i) (d j)) := hz.2.2 i j
  have p0 : Continuous (fun w : Local => w.1) := continuous_fst
  have p1 (i : Fin 4) : Continuous (fun w : Local => w.2.1 i) :=
    (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  have p2 (i j : Fin 4) : Continuous (fun w : Local => w.2.2 i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
  have hpre0 := norm_limit_of_slot_limit ((p0.tendsto _).comp hPreTendsto)
    (fun n => (hPre n).1) hz0
  have hpre1 (i : Fin 4) := norm_limit_of_slot_limit (((p1 i).tendsto _).comp hPreTendsto)
    (fun n => (hPre n).2.1 i) (hz1 i)
  have hpre2 (i j : Fin 4) := norm_limit_of_slot_limit (((p2 i j).tendsto _).comp hPreTendsto)
    (fun n => (hPre n).2.2 i j) (hz2 i j)
  have hCutMem (n : ℕ) : ContDiff ℝ ∞ (cut (vseq n)) ∧ tsupport (cut (vseq n)) ⊆ Q ∧
      MemLp (cut (vseq n)) 2 μQ ∧ (∀ i, MemLp (along (cut (vseq n)) (axis i)) 2 μQ) ∧
      ∀ i j, MemLp (along (along (cut (vseq n)) (axis j)) (axis i)) 2 μQ := by
    simp only [axis_eq]
    exact ⟨hSmoothCut n, hSuppCut n, mem_of_coe_ae (hPre n).1,
      fun i => mem_of_coe_ae ((hPre n).2.1 i),
      fun i j => mem_of_coe_ae ((hPre n).2.2 i j)⟩
  run_tac liftM (recordBoundary "SAME_PRE_AVERAGE_21_MEASURED_JETS_CONVERGE")
  have hAvg :=
    OriginalASDScalarFullAxisDeckAveragingPreservesAllThreeMeasuredJets.the_same_finite_full_axis_average_preserves_value_and_both_derivative_limits
      Gamma μQ (fun g => (hDeck g).2) Q hQ (fun g => (hDeck g).1)
      (fun n => cut (vseq n)) fv fA fB hCutMem (mem_of_coe_ae hz0)
      (fun i => by simpa only [axis_eq] using mem_of_coe_ae (hz1 i))
      (fun i j => by simpa only [axis_eq] using mem_of_coe_ae (hz2 i j))
      hpre0 (fun i => by simpa only [axis_eq] using hpre1 i)
      (fun i j => by simpa only [axis_eq] using hpre2 i j)
  have hGood (n : ℕ) : ContDiff ℝ ∞ (theta n) ∧ tsupport (theta n) ⊆ Q := by
    have hn := (slot1168% "averageSlots_smooth_read") hQ Gamma (fun g => (hDeck g).1)
      (fun g => (hDeck g).2) (hSmoothCut n) (hSuppCut n) (hPre n)
    exact ⟨hn.1, hn.2.1⟩
  have hEquiv (n : ℕ) (j : ℤ) (x : V) (v : Fin 0 → V) :
      theta n (ASDAdjoint.deckCoordinates ν j x)
        (fun k => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) x (v k)) =
      C.isotropy j (theta n x v) := by
    obtain ⟨γ, hBase, hFiber⟩ := hDeckExact j
    have he := full_cover_tensor_deck_average_covariance 0 Gamma (cut (vseq n)) γ x v
    change theta n (γ.val.1 x) (fun i => γ.val.1 (v i)) = γ.val.2 (theta n x v) at he
    rw [hBase x, hFiber] at he
    exact (congrArg (fun w => theta n (ASDAdjoint.deckCoordinates ν j x) w)
      (Subsingleton.elim _ _)).trans he
  have hSameCore (n : ℕ) : (core n).val.val = actualOriginalCoverTensorDescend S hGeom s 0 (theta n) := by
    have hcut : cut (vseq n) = fun x =>
        ContinuousMultilinearMap.uncurry0 ℝ V (ads (χ x • vseq n (back x))) := by
      funext x
      rw [← encEq, map_smul]
    exact (hCoreValue n).trans (congrArg
      (fun w => actualOriginalCoverTensorDescend S hGeom s 0 (fullCoverTensorDeckAverage 0 Gamma w)) hcut.symm)
  have hDesc (n : ℕ) :=
    OriginalASDScalarFullAxisCutoffsDescendAcrossTheActualAtlas.the_same_full_axis_equivariant_scalar_cutoff_descends_and_is_smooth_in_the_actual_atlas
      S hGeom s (theta n) (hGood n).1
      (hQ.of_isClosed_subset (isClosed_tsupport _) (hGood n).2)
      ((hGood n).2.trans hQU) (hEquiv n)
  have hSupport (n : ℕ) (p : P) (hp : p.val ∉ ASDGeometry.uniformizingMap G ν C.chart '' Q) :
      (core n).val.val p = 0 := by
    rw [hSameCore n]
    exact (hDesc n).2.1 p (fun hh => hp (Set.image_mono (hGood n).2 hh))
  let coreX (n : ℕ) : X := ⟨embed (core n), by
    change embed (core n) ∈ (X : Set Native)
    rw [hX]
    exact subset_closure ⟨core n, rfl⟩⟩
  have hCoreX : Tendsto coreX atTop (𝓝 (R f)) := tendsto_subtype_rng.mpr hCoreTendsto
  have hReadTendsto : Tendsto (fun n => read (coreX n)) atTop (𝓝 (read (R f))) :=
    (read.continuous.tendsto (R f)).comp hCoreX
  have hMeasured (n : ℕ) : (slot1168% "measuredJets") μQ (theta n) (read (coreX n)) := by
    apply hCoreRead (core n) (coreX n) rfl (theta n) (hGood n).1.contDiffOn
    intro z v
    rw [hSameCore n]
    exact ((hDesc n).2.2.2.2 z v).symm
  run_tac liftM (recordBoundary "SAME_NATIVE_CORES_DESCEND_WITH_ACTUAL_SUPPORT_AND_READ")
  have hEq0 := unique_measured_limit ((p0.tendsto _).comp hReadTendsto)
    (fun n => (hMeasured n).1) hAvg.2.1 hAvg.2.2.2.2.1
  have hEq1 (i : Fin 4) := unique_measured_limit (((p1 i).tendsto _).comp hReadTendsto)
    (fun n => (hMeasured n).2.1 i)
    (by simpa only [axis_eq] using hAvg.2.2.1 i)
    (by simpa only [axis_eq] using hAvg.2.2.2.2.2.1 i)
  have hEq2 (i j : Fin 4) := unique_measured_limit (((p2 i j).tendsto _).comp hReadTendsto)
    (fun n => (hMeasured n).2.2 i j)
    (by simpa only [axis_eq] using hAvg.2.2.2.1 i j)
    (by simpa only [axis_eq] using hAvg.2.2.2.2.2.2 i j)
  refine ⟨?_, ?_, ?_, core, hSupport, hCoreTendsto⟩
  · exact hEq0
  · intro i
    simpa only [axis_eq, fA, cutFirst_apply, readD_apply, encEq, a, A, d, along, tau, back, Function.comp_apply] using hEq1 i
  · intro i j
    simpa only [axis_eq, fB, cutSecond_apply out hχ, readD_apply, readT_apply, encEq, a, A, B, d, along, tau, back, Function.comp_apply] using hEq2 i j
  run_tac liftM (recordBoundary "ORIGINAL_ALL_21_SLOT_LIMIT_EQUALITIES_TYPED")
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDSameNativeReadAndHaarRestoreAgreeInAllTwentyOneSlots
