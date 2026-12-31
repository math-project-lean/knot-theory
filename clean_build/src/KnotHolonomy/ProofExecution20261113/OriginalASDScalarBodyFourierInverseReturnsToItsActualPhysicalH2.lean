import KnotHolonomy.ProofExecution20261113.OriginalASDSamePeriodicRealScalarJetsHaveSmoothPhysicalFourierCores
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisDeckAveragingPreservesAllThreeMeasuredJets
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisMeasuredJetClosureReturnsToItsActualH2Domain
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarSameAffineHaarChartReadsAndReturnsItsPhysicalL2

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 520000
set_option maxHeartbeats 28000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyFourierInverseReturnsToItsActualPhysicalH2

universe u

open KnotHolonomy.ProofExecution20261113.OriginalASDSamePeriodicRealScalarJetsHaveSmoothPhysicalFourierCores
open KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisDeckAveragingPreservesAllThreeMeasuredJets
open KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisMeasuredJetClosureReturnsToItsActualH2Domain
open KnotHolonomy.ProofExecution20261113.OriginalASDScalarSameAffineHaarChartReadsAndReturnsItsPhysicalL2
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1168:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_87449b8dfa78_B1168_BOUNDARIES.log" .append fun out => do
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
          ∃ R : H →L[ℝ] Jnative,
            (∀ f : H, R f ∈ Xnative) ∧
            ∀ f : H,
              ∃ (v : ℕ → V → Ctor) (V0 : ℕ → H) (V1 : Fin 4 → ℕ → H)
                (V2 : Fin 4 → Fin 4 → ℕ → H) (core : ℕ → Core),
                (∀ n, ContDiff ℝ ∞ (v n) ∧ ∀ k x, v n (x+lattice k)=v n x) ∧
                (∀ n, (fun z : Tor => V0 n z) =ᵐ[muT] fun z => v n (physRead z)) ∧
                (∀ i n, (fun z : Tor => V1 i n z) =ᵐ[muT]
                  fun z => fderiv ℝ (v n) (physRead z) (dir i)) ∧
                (∀ i j n, (fun z : Tor => V2 i j n z) =ᵐ[muT]
                  fun z => fderiv ℝ (fun x => fderiv ℝ (v n) x (dir j)) (physRead z) (dir i)) ∧
                Tendsto V0 atTop (𝓝 (J0 f)) ∧ (∀ i, Tendsto (V1 i) atTop (𝓝 (D i f))) ∧
                (∀ i j, Tendsto (V2 i j) atTop (𝓝 (T i j f))) ∧
                (∀ n, (core n).val.val = actualOriginalCoverTensorDescend S hGeom s 0
                  (fullCoverTensorDeckAverage 0 Gamma
                    (fun x : V => ContinuousMultilinearMap.uncurry0 ℝ V (ads (chi x • v n (back x)))))) ∧
                Tendsto (fun n => ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2 (core n))
                  atTop (𝓝 (R f))

run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"


private abbrev V := Model 4
private abbrev Color := EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension)
private abbrev BaseLp (Q : Set V) (F : Type*) [NormedAddCommGroup F] :=
  Lp F 2 ((volume : Measure V).restrict Q)
private abbrev Tensor := OriginalCoverTensorSpace 0
private abbrev JSlots (F : Type*) := F × (Fin 4 → F) × (Fin 4 → Fin 4 → F)
private abbrev direction (i : Fin 4) : V := EuclideanSpace.single i (1 : ℝ)
private abbrev axis := EuclideanSpace.basisFun (Fin 4) ℝ

private theorem axis_direction (i : Fin 4) : axis i = direction i := by
  ext j
  simp [axis, direction, EuclideanSpace.basisFun_apply]

private abbrev along {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : V → F) (w : V) (x : V) : F := fderiv ℝ f x w

private theorem along_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V → F} (hf : ContDiff ℝ ∞ f) (w : V) : ContDiff ℝ ∞ (along f w) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private def reconstruct {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : Fin 4 → F) : V →L[ℝ] F :=
  ∑ i : Fin 4, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (a i)

private theorem reconstruct_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : Fin 4 → F) (w : V) : reconstruct a w = ∑ i : Fin 4, w i • a i := by
  simp [reconstruct, ContinuousLinearMap.smulRight_apply]

private theorem reconstruct_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : V →L[ℝ] F) (w : V) : reconstruct (fun i => A (direction i)) w = A w := by
  rw [reconstruct_apply, full_cover_linear_map_basis_expansion A w]
  simp only [axis_direction]

private theorem first_reconstruct {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : V → F) (w x : V) :
    reconstruct (fun i => along f (direction i) x) w = along f w x :=
  reconstruct_eq (fderiv ℝ f x) w

private theorem second_reconstruct {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V → F} (hf : ContDiff ℝ ∞ f) (w z x : V) :
    reconstruct (fun i => reconstruct
      (fun j => along (along f (direction j)) (direction i) x) z) w =
      along (along f z) w x := by
  have hv (a b : V) :
      along (along f b) a x = (fderiv ℝ (fderiv ℝ f) x a) b := by
    let ev := ContinuousLinearMap.apply ℝ F b
    have hs : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
    exact congrArg (fun L : V →L[ℝ] F => L a)
      (ev.hasFDerivAt.comp x ((hs.differentiable (by simp) x).hasFDerivAt)).fderiv
  simp only [hv, reconstruct_eq]
  exact reconstruct_eq ((ContinuousLinearMap.apply ℝ F z).comp (fderiv ℝ (fderiv ℝ f) x)) w

private theorem ae_lp_add {F : Type*} [NormedAddCommGroup F] {μ : Measure V}
    {a b : Lp F 2 μ} {f g : V → F}
    (ha : (fun x => a x) =ᵐ[μ] f) (hb : (fun x => b x) =ᵐ[μ] g) :
    (fun x => (a + b) x) =ᵐ[μ] fun x => f x + g x :=
  (Lp.coeFn_add a b).trans (ha.add hb)

private theorem ae_lp_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure V} {a : Lp F 2 μ} {f : V → F}
    (c : ℝ) (ha : (fun x => a x) =ᵐ[μ] f) :
    (fun x => (c • a) x) =ᵐ[μ] fun x => c • f x :=
  (Lp.coeFn_smul c a).trans (ha.fun_comp (fun z : F => c • z))

private theorem ae_lp_sum {I F : Type*} [Fintype I] [NormedAddCommGroup F]
    {μ : Measure V} (a : I → Lp F 2 μ) (f : I → V → F)
    (ha : ∀ i, (fun x => a i x) =ᵐ[μ] f i) :
    (fun x => (∑ i, a i) x) =ᵐ[μ] fun x => ∑ i, f i x :=
  (Lp.coeFn_finsetSum _ a).trans <| by
    have hh : ∀ᵐ x ∂μ, ∀ i, a i x = f i x := ae_all_iff.mpr ha
    filter_upwards [hh] with x hx
    simp only [Finset.sum_apply, hx]

private theorem ae_lp_reconstruct {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure V} (a : Fin 4 → Lp F 2 μ) (f : Fin 4 → V → F)
    (ha : ∀ i, (fun x => a i x) =ᵐ[μ] f i) (w : V) :
    (fun x => (reconstruct a w) x) =ᵐ[μ] fun x => reconstruct (fun i => f i x) w := by
  simp only [reconstruct_apply]
  exact ae_lp_sum _ _ (fun i => ae_lp_smul (w i) (ha i))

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

run_cmd recordBoundary "MEASURED_FINITE_SLOT_OPERATIONS_CHECKED"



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

private theorem apply_reconstruct {H F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : Fin 4 → H →L[ℝ] F) (w : V) (y : H) :
    reconstruct a w y = reconstruct (fun i => a i y) w := by
  simp [reconstruct_apply]

private theorem reconstruct_map {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (k : F →L[ℝ] G)
    (a : Fin 4 → F) (w : V) : reconstruct (fun i => k (a i)) w = k (reconstruct a w) := by
  simp only [reconstruct_apply, map_sum, map_smul]

private def measuredJets {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure V) (f : V → F) (y : JSlots (Lp F 2 μ)) : Prop :=
  (fun x => y.1 x) =ᵐ[μ] f ∧
  (∀ i, (fun x => y.2.1 i x) =ᵐ[μ] along f (direction i)) ∧
  (∀ i j, (fun x => y.2.2 i j x) =ᵐ[μ] along (along f (direction j)) (direction i))

private theorem along_linear {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : V → F} (hf : ContDiff ℝ ∞ f)
    (k : F →L[ℝ] G) (w x : V) : along (k ∘ f) w x = k (along f w x) := by
  have hh := (k.hasFDerivAt.comp x ((hf.differentiable (by simp) x).hasFDerivAt)).fderiv
  exact congrArg (fun a : V →L[ℝ] G => a w) hh

private def affineBack (L : V ≃L[ℝ] V) (x0 x : V) : V := L.symm (x - x0)

private theorem affineBack_smooth (L : V ≃L[ℝ] V) (x0 : V) :
    ContDiff ℝ ∞ (affineBack L x0) :=
  L.symm.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)

private theorem along_back {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V → F} (hf : ContDiff ℝ ∞ f) (L : V ≃L[ℝ] V) (x0 w x : V) :
    along (f ∘ affineBack L x0) w x = along f (L.symm w) (affineBack L x0 x) := by
  have hback : HasFDerivAt (affineBack L x0) L.symm.toContinuousLinearMap x :=
    L.symm.toContinuousLinearMap.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x0)
  have hh := (((hf.differentiable (by simp) (affineBack L x0 x)).hasFDerivAt).comp x hback).fderiv
  exact congrArg (fun a : V →L[ℝ] F => a w) hh

private theorem along_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : V → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (w x : V) :
    along (fun y => f y + g y) w x = along f w x + along g w x := by
  change fderiv ℝ (f + g) x w = _
  rw [fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

private theorem along_mul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V → F} {a : V → ℝ} (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f)
    (w x : V) :
    along (fun y => a y • f y) w x = a x • along f w x + along a w x • f x := by
  change fderiv ℝ (a • f) x w = _
  rw [fderiv_smul (ha.differentiable (by simp) x) (hf.differentiable (by simp) x)]
  simp [along]

private def composeSlots {H F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (read : H →L[ℝ] F) (L : V ≃L[ℝ] V) :
    JSlots H →L[ℝ] JSlots F :=
  let p := projections H
  let a := fun i => read.comp (p.2.1 i)
  let b := fun i j => read.comp (p.2.2 i j)
  pack ⟨read.comp p.1, fun i => reconstruct a (L.symm (direction i)),
    fun i j => reconstruct (fun k => reconstruct (b k) (L.symm (direction j)))
      (L.symm (direction i))⟩

private theorem composeSlots_read {H F G : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μ : Measure V} (read : H →L[ℝ] Lp G 2 μ) (L : V ≃L[ℝ] V) (x0 : V)
    (out : F →L[ℝ] G) {v : V → F} (hv : ContDiff ℝ ∞ v) (y : JSlots H)
    (h0 : (fun x => read y.1 x) =ᵐ[μ] (out ∘ v ∘ affineBack L x0))
    (h1 : ∀ i, (fun x => read (y.2.1 i) x) =ᵐ[μ]
      (out ∘ along v (direction i) ∘ affineBack L x0))
    (h2 : ∀ i j, (fun x => read (y.2.2 i j) x) =ᵐ[μ]
      (out ∘ along (along v (direction j)) (direction i) ∘ affineBack L x0)) :
    measuredJets μ (out ∘ v ∘ affineBack L x0) (composeSlots read L y) := by
  have chain1 (w x : V) : along (out ∘ v ∘ affineBack L x0) w x =
      out (along v (L.symm w) (affineBack L x0 x)) := by
    rw [along_linear (hv.comp (affineBack_smooth L x0)), along_back hv]
  have chain2 (w z x : V) : along (along (out ∘ v ∘ affineBack L x0) z) w x =
      out (along (along v (L.symm z)) (L.symm w) (affineBack L x0 x)) := by
    rw [show along (out ∘ v ∘ affineBack L x0) z =
      out ∘ along v (L.symm z) ∘ affineBack L x0 from funext (chain1 z)]
    rw [along_linear ((along_smooth hv _).comp (affineBack_smooth L x0)),
      along_back (along_smooth hv _)]
  refine ⟨h0, ?_, ?_⟩
  · intro i
    change (fun x => reconstruct (fun k => read.comp ((projections H).2.1 k))
      (L.symm (direction i)) y x) =ᵐ[μ] _
    rw [apply_reconstruct]
    have hh := ae_lp_reconstruct (fun k => read (y.2.1 k))
      (fun k => out ∘ along v (direction k) ∘ affineBack L x0) h1 (L.symm (direction i))
    refine hh.trans (Filter.Eventually.of_forall fun x => ?_)
    change reconstruct (fun k => out (along v (direction k) (affineBack L x0 x)))
      (L.symm (direction i)) = _
    rw [chain1, reconstruct_map, first_reconstruct]
  · intro i j
    change (fun x => reconstruct (fun k => reconstruct
      (fun l => read.comp ((projections H).2.2 k l)) (L.symm (direction j)))
        (L.symm (direction i)) y x) =ᵐ[μ] _
    rw [apply_reconstruct]
    simp only [apply_reconstruct]
    have hh := ae_lp_reconstruct
      (fun k => reconstruct (fun l => read (y.2.2 k l)) (L.symm (direction j)))
      (fun k x => reconstruct (fun l => out (along (along v (direction l)) (direction k)
        (affineBack L x0 x))) (L.symm (direction j)))
      (fun k => ae_lp_reconstruct _ _ (h2 k) _) (L.symm (direction i))
    refine hh.trans (Filter.Eventually.of_forall fun x => ?_)
    rw [chain2]
    simp only [reconstruct_map, second_reconstruct hv]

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

private theorem cutoffSlots_read {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Set V} (hQ : IsCompact Q) {chi : V → ℝ} (hChi : ContDiff ℝ ∞ chi)
    {f : V → F} (hf : ContDiff ℝ ∞ f) {y : JSlots (BaseLp Q F)}
    (hy : measuredJets ((volume : Measure V).restrict Q) f y) :
    measuredJets ((volume : Measure V).restrict Q) (fun x => chi x • f x)
      (cutoffSlots hQ chi hChi y) := by
  have hFirst (i : Fin 4) : along (fun x => chi x • f x) (direction i) =
      fun x => chi x • along f (direction i) x + along chi (direction i) x • f x :=
    funext (along_mul hChi hf _)
  have a0 {u : BaseLp Q F} {w : V → F}
      (hw : (fun x => u x) =ᵐ[(volume : Measure V).restrict Q] w) :=
    multiplyOn_read hQ chi hChi.continuous hw
  have a1 (i : Fin 4) {u : BaseLp Q F} {w : V → F}
      (hw : (fun x => u x) =ᵐ[(volume : Measure V).restrict Q] w) :=
    multiplyOn_read hQ (along chi (direction i)) (along_smooth hChi _).continuous hw
  have a2 (i j : Fin 4) {u : BaseLp Q F} {w : V → F}
      (hw : (fun x => u x) =ᵐ[(volume : Measure V).restrict Q] w) :=
    multiplyOn_read hQ (along (along chi (direction j)) (direction i))
      (along_smooth (along_smooth hChi _) _).continuous hw
  refine ⟨a0 hy.1, ?_, ?_⟩
  · intro i
    rw [hFirst]
    exact ae_lp_add (a0 (hy.2.1 i)) (a1 i hy.1)
  · intro i j
    rw [hFirst j]
    have hCalc (x : V) : along (fun x => chi x • along f (direction j) x +
        along chi (direction j) x • f x) (direction i) x =
      (chi x • along (along f (direction j)) (direction i) x +
        along chi (direction i) x • along f (direction j) x) +
      (along chi (direction j) x • along f (direction i) x +
        along (along chi (direction j)) (direction i) x • f x) := by
      have hL : ContDiff ℝ ∞ (fun x => chi x • along f (direction j) x) :=
        hChi.smul (along_smooth hf _)
      have hR : ContDiff ℝ ∞ (fun x => along chi (direction j) x • f x) :=
        (along_smooth hChi _).smul hf
      exact (along_add hL hR (direction i) x).trans
        (congrArg₂ (· + ·) (along_mul hChi (along_smooth hf (direction j)) (direction i) x)
          (along_mul (along_smooth hChi (direction j)) hf (direction i) x))
    refine (ae_lp_add (ae_lp_add (a0 (hy.2.2 i j)) (a1 i (hy.2.1 j)))
      (ae_lp_add (a1 j (hy.2.1 i)) (a2 i j hy.1))).trans ?_
    exact Filter.Eventually.of_forall fun x => (hCalc x).symm

private theorem support_cutoff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Set V} (hQ : IsCompact Q) {chi : V → ℝ} (hs : tsupport chi ⊆ Q)
    (f : V → F) : tsupport (fun x => chi x • f x) ⊆ Q := by
  apply closure_minimal _ hQ.isClosed
  intro x hx
  apply hs
  apply subset_closure
  intro he
  exact hx (show chi x • f x = 0 by change chi x = 0 at he; rw [he, zero_smul])

run_cmd recordBoundary "AFFINE_AND_CUTOFF_JET_FORMULAS_CHECKED"



private abbrev Ad := ASDAdjoint.AdjointModel
private abbrev Deck := (V ≃ₗᵢ[ℝ] V) × (Ad ≃ₗᵢ[ℝ] Ad)

private abbrev TensorZero (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] :=
  ContinuousMultilinearMap ℝ (fun _ : Fin 0 => V) W

private abbrev DeckGroup (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] :=
  (V ≃ₗᵢ[ℝ] V) × (W ≃ₗᵢ[ℝ] W)

private def encodeTensor {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (ads : U ≃ₗᵢ[ℝ] W) :
    U →L[ℝ] TensorZero W :=
  let asTensor : W →L[ℝ] TensorZero W := (continuousMultilinearCurryFin0 ℝ V W).symm.toLinearIsometry.toContinuousLinearMap
  asTensor.comp ads.toLinearIsometry.toContinuousLinearMap
section DeckOperators

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
private def deckRead (μ : Measure V) (g : (DeckGroup W))
    (hg : MeasurePreserving (g.1.symm : V → V) μ μ) :
    Lp (TensorZero W) 2 μ →L[ℝ] Lp (TensorZero W) 2 μ := by
  let pullback : Lp (TensorZero W) 2 μ →L[ℝ] Lp (TensorZero W) 2 μ :=
    (Lp.compMeasurePreservingₗᵢ (E := TensorZero W) (p := 2) ℝ
      (g.1.symm : V → V) hg).toContinuousLinearMap
  let value : TensorZero W →L[ℝ] TensorZero W := fullCoverTensorDeckValue 0 g
  let fiber : Lp (TensorZero W) 2 μ →L[ℝ] Lp (TensorZero W) 2 μ := value.compLpL 2 μ
  exact fiber.comp pullback

run_cmd recordBoundary "DECK_PULLBACK_CLM_TYPED"

set_option maxHeartbeats 1000000 in
private theorem deckRead_ae (μ : Measure V) (g : (DeckGroup W))
    (hg : MeasurePreserving (g.1.symm : V → V) μ μ) {a : Lp (TensorZero W) 2 μ} {f : V → (TensorZero W)}
    (ha : (fun x => a x) =ᵐ[μ] f) :
    (fun x => deckRead μ g hg a x) =ᵐ[μ]
      fun x => fullCoverTensorDeckValue 0 g (f (g.1.symm x)) := by
  let b := Lp.compMeasurePreserving (g.1.symm : V → V) hg a
  have hb : (fun x => b x) =ᵐ[μ] fun x => f (g.1.symm x) :=
    (Lp.coeFn_compMeasurePreserving a hg).trans (hg.quasiMeasurePreserving.ae_eq_comp ha)
  exact ((fullCoverTensorDeckValue 0 g).coeFn_compLpL b).trans
    (hb.fun_comp (fullCoverTensorDeckValue 0 g))

run_cmd recordBoundary "DECK_PULLBACK_POINTWISE_AE_TYPED"

private def deckSum {I H F : Type*} [Fintype I]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (a : I → H →L[ℝ] F) : H →L[ℝ] F :=
  (Fintype.card I : ℝ)⁻¹ • ∑ i, a i

private theorem deckSum_read {I H : Type*} [Fintype I]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {μ : Measure V}
    (a : I → H →L[ℝ] Lp (TensorZero W) 2 μ) (y : H) (f : I → V → (TensorZero W))
    (hf : ∀ i, (fun x => a i y x) =ᵐ[μ] f i) :
    (fun x => deckSum a y x) =ᵐ[μ] fun x => (Fintype.card I : ℝ)⁻¹ • ∑ i, f i x := by
  have he : deckSum a y = (Fintype.card I : ℝ)⁻¹ • ∑ i, a i y := by simp [deckSum]
  rw [he]
  exact ae_lp_smul _ (ae_lp_sum _ _ hf)

run_cmd recordBoundary "DECK_SUM_REPRESENTATIVE_TYPED"

private def averageSlots (μ : Measure V) (Gamma : Subgroup (DeckGroup W)) [Fintype Gamma]
    (hmp : ∀ g : Gamma, MeasurePreserving (g.val.1.symm : V → V) μ μ) :
    JSlots (Lp (TensorZero W) 2 μ) →L[ℝ] JSlots (Lp (TensorZero W) 2 μ) :=
  let p := projections (Lp (TensorZero W) 2 μ)
  let dg (g : Gamma) := deckRead μ g.val (hmp g)
  let rotate (g : Gamma) (i : Fin 4) := g.val.1.symm (direction i)
  pack ⟨deckSum (fun g => (dg g).comp p.1),
    fun i => deckSum fun g => (dg g).comp (reconstruct p.2.1 (rotate g i)),
    fun i j => deckSum fun g => (dg g).comp
      (reconstruct (fun k => reconstruct (p.2.2 k) (rotate g j)) (rotate g i))⟩

run_cmd recordBoundary "AVERAGE_IS_A_BOUNDED_MEASURED_SLOT_MAP"

set_option maxHeartbeats 1200000 in
private theorem along_twice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V → F} (hf : ContDiff ℝ ∞ f) (w z x : V) :
    (fderiv ℝ (fderiv ℝ f) x w) z = along (along f z) w x := by
  let ev := ContinuousLinearMap.apply ℝ F z
  have hs : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact (congrArg (fun a : V →L[ℝ] F => a w)
    (ev.hasFDerivAt.comp x ((hs.differentiable (by simp) x).hasFDerivAt)).fderiv).symm

run_cmd recordBoundary "FIXED_DIRECTION_HESSIAN_READ_TYPED"

set_option maxHeartbeats 1000000 in
private theorem from_constant_limit {F : Type*} [NormedAddCommGroup F]
    {μ : Measure V} {f g : V → F}
    (h : Tendsto (fun _ : ℕ => eLpNorm (fun x => f x - g x) 2 μ) atTop (𝓝 0)) :
    f =ᵐ[μ] g := by
  let size := eLpNorm (fun x => f x - g x) 2 μ
  have hc : Tendsto (fun _ : ℕ => size) atTop (𝓝 size) := tendsto_const_nhds
  have hz : size = 0 := tendsto_nhds_unique hc h
  have h0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hAE : (fun x => f x - g x) =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff h0).1 hz
  exact hAE.mono fun x hx => sub_eq_zero.mp hx
run_cmd recordBoundary "CONSTANT_L2_EQUALITY_TYPED"

private theorem measured_mem {μ : Measure V} {f : V → (TensorZero W)} {a : Lp (TensorZero W) 2 μ}
    (h : (fun x => a x) =ᵐ[μ] f) : MemLp f 2 μ :=
  (Lp.memLp a).ae_eq h

private theorem self_difference_norm {F : Type*} [NormedAddCommGroup F]
    (μ : Measure V) (f : V → F) : eLpNorm (fun x => f x - f x) 2 μ = 0 := by
  have he : (fun x => f x - f x) = 0 := funext fun x => sub_self (f x)
  rw [he, eLpNorm_zero]
set_option linter.unusedTactic false in
set_option maxHeartbeats 4600000 in
private theorem averageSlots_smooth_read {Q : Set V} (hQ : IsCompact Q)
    (Gamma : Subgroup (DeckGroup W)) [Fintype Gamma]
    (hQdeck : ∀ g : Gamma, MapsTo (g.val.1 : V → V) Q Q)
    (hmp : ∀ g : Gamma, MeasurePreserving (g.val.1.symm : V → V)
      ((volume : Measure V).restrict Q) ((volume : Measure V).restrict Q))
    {f : V → (TensorZero W)} (hf : ContDiff ℝ ∞ f) (hSupp : tsupport f ⊆ Q)
    {y : JSlots (BaseLp Q (TensorZero W))} (hy : measuredJets ((volume : Measure V).restrict Q) f y) :
    let theta := fullCoverTensorDeckAverage 0 Gamma f
    ContDiff ℝ ∞ theta ∧ tsupport theta ⊆ Q ∧
      measuredJets ((volume : Measure V).restrict Q) theta (averageSlots ((volume : Measure V).restrict Q) Gamma hmp y) := by
  run_tac liftM (recordBoundary "START_ACTUAL_AVERAGE_PROOF")
  let μ := (volume : Measure V).restrict Q
  let A := fderiv ℝ f
  let B := fderiv ℝ (fderiv ℝ f)
  let theta := fullCoverTensorDeckAverage 0 Gamma f
  have hm0 : MemLp f 2 μ := measured_mem hy.1
  have hm1 (i : Fin 4) : MemLp (along f (direction i)) 2 μ := measured_mem (hy.2.1 i)
  have hm2 (i j : Fin 4) : MemLp (along (along f (direction j)) (direction i)) 2 μ :=
    measured_mem (hy.2.2 i j)
  run_tac liftM (recordBoundary "ACTUAL_INPUT_LP_SLOTS_TYPED")
  have hh : ∀ _ : ℕ, ContDiff ℝ ∞ f ∧ tsupport f ⊆ Q ∧ MemLp f 2 μ ∧
      (∀ i, MemLp (along f (axis i)) 2 μ) ∧
      ∀ i j, MemLp (along (along f (axis j)) (axis i)) 2 μ := by
    intro n
    refine ⟨hf, hSupp, hm0, ?_, ?_⟩
    · intro i
      simpa only [axis_direction] using hm1 i
    · intro i j
      simpa only [axis_direction] using hm2 i j
  have hA (i : Fin 4) : MemLp (fun x => A x (axis i)) 2 μ := by
    rw [axis_direction]
    exact hm1 i
  have hB (i j : Fin 4) : MemLp (fun x => B x (axis i) (axis j)) 2 μ := by
    simpa only [B, along_twice hf, axis_direction] using hm2 i j
  run_tac liftM (recordBoundary "ACTUAL_AVERAGE_DERIVATIVE_READS_TYPED")
  have hz0 : Tendsto (fun _ : ℕ => eLpNorm (fun x => f x - f x) 2 μ) atTop (𝓝 0) := by simp only [self_difference_norm, tendsto_const_nhds]
  have hz1 (i : Fin 4) : Tendsto (fun _ : ℕ =>
      eLpNorm (fun x => along f (axis i) x - A x (axis i)) 2 μ) atTop (𝓝 0) := by
    change Tendsto (fun _ : ℕ => eLpNorm (fun x => A x (axis i) - A x (axis i)) 2 μ) atTop (𝓝 0)
    simp only [self_difference_norm, tendsto_const_nhds]
  have hz2 (i j : Fin 4) : Tendsto (fun _ : ℕ =>
      eLpNorm (fun x => along (along f (axis j)) (axis i) x - B x (axis i) (axis j)) 2 μ)
      atTop (𝓝 0) := by simp only [B, along_twice hf, self_difference_norm, tendsto_const_nhds]
  run_tac liftM (recordBoundary "ACTUAL_AVERAGE_INPUTS_PREPARED")
  have hAvg := the_same_finite_full_axis_average_preserves_value_and_both_derivative_limits
    (F := W) Gamma μ hmp Q hQ hQdeck (fun _ : ℕ => f) f A B hh hm0 hA hB hz0 hz1 hz2
  run_tac liftM (recordBoundary "ACTUAL_B1157_CONSTANT_SEQUENCE_APPLIED")
  have h0 := (hAvg.1 0).1
  have hSupport := (hAvg.1 0).2.1
  have d1 (i : Fin 4) : along theta (direction i) =ᵐ[μ]
      fun x => (Fintype.card Gamma : ℝ)⁻¹ • ∑ g : Gamma, fullCoverTensorDeckValue 0 g.val
        (along f (g.val.1.symm (direction i)) (g.val.1.symm x)) := by
    have hd := from_constant_limit (hAvg.2.2.2.2.2.1 i)
    simpa only [theta, A, axis_direction] using hd
  have d2 (i j : Fin 4) : along (along theta (direction j)) (direction i) =ᵐ[μ]
      fun x => (Fintype.card Gamma : ℝ)⁻¹ • ∑ g : Gamma, fullCoverTensorDeckValue 0 g.val
        (along (along f (g.val.1.symm (direction j))) (g.val.1.symm (direction i)) (g.val.1.symm x)) := by
    have hd := from_constant_limit (hAvg.2.2.2.2.2.2 i j)
    simpa only [theta, B, along_twice hf, axis_direction] using hd
  run_tac liftM (recordBoundary "ACTUAL_B1157_MEASURED_AVERAGE_FORMULAS")
  refine ⟨h0, hSupport, ?_, ?_, ?_⟩
  · change (fun x => deckSum (fun g : Gamma =>
      (deckRead μ g.val (hmp g)).comp (projections (Lp (TensorZero W) 2 μ)).1) y x) =ᵐ[μ] theta
    exact deckSum_read _ y _ (fun g => deckRead_ae μ g.val (hmp g) hy.1)
  · intro i
    change (fun x => deckSum (fun g : Gamma =>
      (deckRead μ g.val (hmp g)).comp (reconstruct (projections (Lp (TensorZero W) 2 μ)).2.1
        (g.val.1.symm (direction i)))) y x) =ᵐ[μ] along theta (direction i)
    refine (deckSum_read _ y _ (fun g => ?_)).trans (d1 i).symm
    simp only [ContinuousLinearMap.comp_apply, apply_reconstruct]
    have h := ae_lp_reconstruct y.2.1 (fun j => along f (direction j)) hy.2.1
      (g.val.1.symm (direction i))
    exact deckRead_ae μ g.val (hmp g) (h.trans
      (Filter.Eventually.of_forall fun x => first_reconstruct f (g.val.1.symm (direction i)) x))
  · intro i j
    change (fun x => deckSum (fun g : Gamma =>
      (deckRead μ g.val (hmp g)).comp (reconstruct (fun k => reconstruct
        ((projections (Lp (TensorZero W) 2 μ)).2.2 k) (g.val.1.symm (direction j))) (g.val.1.symm (direction i)))) y x) =ᵐ[μ]
        along (along theta (direction j)) (direction i)
    refine (deckSum_read _ y _ (fun g => ?_)).trans (d2 i j).symm
    simp only [ContinuousLinearMap.comp_apply, apply_reconstruct]
    have h := ae_lp_reconstruct (fun k => reconstruct (y.2.2 k) (g.val.1.symm (direction j)))
      (fun k x => reconstruct (fun l => along (along f (direction l)) (direction k) x)
        (g.val.1.symm (direction j)))
      (fun k => ae_lp_reconstruct _ _ (hy.2.2 k) _) (g.val.1.symm (direction i))
    exact deckRead_ae μ g.val (hmp g) (h.trans
      (Filter.Eventually.of_forall fun x => second_reconstruct hf _ _ x))

run_cmd recordBoundary "ACTUAL_FINITE_DECK_AVERAGE_AND_MEASURED_SLOTS_CHECKED"


end DeckOperators

private def mapMeasured {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (μ : Measure V) (out : F →L[ℝ] G)
    (read : H →L[ℝ] Lp F 2 μ) : H →L[ℝ] Lp G 2 μ :=
  (out.compLpL 2 μ).comp read

private theorem mapMeasured_ae {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (μ : Measure V) (out : F →L[ℝ] G)
    (read : H →L[ℝ] Lp F 2 μ) (h : H) {f : V → F} (hf : (fun x => read h x) =ᵐ[μ] f) :
    (fun x => mapMeasured μ out read h x) =ᵐ[μ] out ∘ f :=
  (out.coeFn_compLpL (read h)).trans (hf.fun_comp out)

private theorem exactAffineCoe {A F : Type*} [MeasurableSpace A] [NormedAddCommGroup F]
    {μ : Measure A} {Q : Set V} {chart : A → V} {inv : V → A} {mass : ℝ}
    (hm : 0 < mass) (hEmb : MeasurableEmbedding chart)
    (hMP : MeasurePreserving chart (μ.restrict (chart ⁻¹' Q))
      (ENNReal.ofReal mass • (volume : Measure V).restrict Q))
    (hLeft : ∀ z, inv (chart z) = z)
    {a : A → F} {f : A → F} (ha : a =ᵐ[μ] f) :
    (fun x => a (inv x)) =ᵐ[(volume : Measure V).restrict Q] fun x => f (inv x) := by
  have hsource : ∀ᵐ z ∂μ.restrict (chart ⁻¹' Q),
      a (inv (chart z)) = f (inv (chart z)) :=
    (ae_restrict_of_ae ha).mono fun z hz => by simpa only [hLeft z] using hz
  have htarget := (hEmb.ae_map_iff (p := fun x => a (inv x) = f (inv x))).2 hsource
  rw [hMP.map_eq, Measure.ae_ennreal_smul_measure_iff (by positivity : ENNReal.ofReal mass ≠ 0)] at htarget
  exact htarget

private theorem measureSlotTendsto {H : Type*} [NormedAddCommGroup H]
    {U : ℕ → H} {U1 : Fin 4 → ℕ → H} {U2 : Fin 4 → Fin 4 → ℕ → H}
    {y : JSlots H} (h0 : Tendsto U atTop (𝓝 y.1))
    (h1 : ∀ i, Tendsto (U1 i) atTop (𝓝 (y.2.1 i)))
    (h2 : ∀ i j, Tendsto (U2 i j) atTop (𝓝 (y.2.2 i j))) :
    Tendsto (fun n => (U n, (fun i => U1 i n), fun i j => U2 i j n)) atTop (𝓝 y) :=
  h0.prodMk_nhds ((tendsto_pi_nhds.mpr h1).prodMk_nhds
    (tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (h2 i))))

run_cmd recordBoundary "SAME_HAAR_READ_AND_JOINT_SLOT_CONVERGENCE_CHECKED"


set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_same_physical_Haar_inverse_has_a_literal_bounded_original_full_axis_H2_return : literalOriginalJudgment.{u} := by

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
  intro hGeom hAdj hTan s Q hQ hQU ads x0 L hjac hvol hBox Gamma instGamma hDeck hDeckExact chi hChi hChiQ J0 D T hJ hD hT
  run_tac liftM (recordBoundary "ORIGINAL_CHART_AND_FOURIER_INVERSE_INTRODUCED")
  let C := S.atlas.charts s
  let μQ := (volume : Measure V).restrict Q
  let Tor := UnitAddTorus (Fin 4)
  let μT := (volume : Measure Tor)
  let H := Lp Color 2 μT
  let Local := JSlots (Lp Tensor 2 μQ)
  let Native := ASDDomains.JetSpace S.measure 0 2
  let Xnative := ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 0 2
  let Core := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 0 2
  let embed : Core → Native := ASDDomains.jetMap S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 0 2
  let descend : (V → Tensor) → ASDAdjoint.CovariantTensor S.bundle 0 :=
    actualOriginalCoverTensorDescend S hGeom s 0
  let good (theta : V → Tensor) :=
    ContDiff ℝ ∞ theta ∧ tsupport theta ⊆ Q ∧
      ∀ (j : ℤ) (z : V) (v : Fin 0 → V),
        theta (ASDAdjoint.deckCoordinates ν j z)
          (fun k => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (v k)) =
        C.isotropy j (theta z v)
  let Rep : Set Local := {y | ∃ theta, good theta ∧ measuredJets μQ theta y}
  let Z := (Submodule.span ℝ Rep).topologicalClosure
  have hNative :
      ∃ restore : Z →L[ℝ] Native, (∀ y : Z, restore y ∈ Xnative) ∧
        ∀ (y : Z) (theta : V → Tensor), good theta → measuredJets μQ theta y.val →
          ∃ c : Core, c.val.val = descend theta ∧ restore y = embed c :=
    @the_same_measured_full_axis_jet_closure_has_a_bounded_original_H2_return.{u}
      K disk ν omega S hGeom hAdj hTan s Q hQ hQU
  obtain ⟨restore, hImage, hCore⟩ := hNative
  run_tac liftM (recordBoundary "ACTUAL_B1164_SAME_NATIVE_H2_RESTORE_TYPED")
  let xPhys (z : Tor) : V := WithLp.toLp 2 ((2 * Real.pi) •
    (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val)
  let lattice (k : Fin 4 → ℤ) : V := WithLp.toLp 2 (fun i => (2 * Real.pi) * (k i : ℝ))
  let coord (x : V) : V := x0 + L x
  let chart := coord ∘ xPhys
  let chartInv (x : V) : Tor := fun i => ((affineBack L x0 x).ofLp i / (2 * Real.pi) : ℝ)
  let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|
  let mass := ((2 * Real.pi)^4)⁻¹ * jac⁻¹
  run_tac liftM (recordBoundary "LITERAL_B1167_AFFINE_COORDINATES_READY")
  obtain ⟨hEmb, hMP, hLeft, hRight, read, _, hRead, _, _, _, _, _⟩ :=
    the_same_affine_physical_Haar_chart_has_its_exact_measured_read_and_return
      Color x0 L hjac hvol Q hQ hBox
  run_tac liftM (recordBoundary "ACTUAL_B1167_PRODUCER_AND_HAAR_MAP_TYPED")
  have hEmb' : MeasurableEmbedding chart := hEmb
  have hMP' : MeasurePreserving chart (μT.restrict (chart ⁻¹' Q))
      (ENNReal.ofReal mass • μQ) := hMP
  have hLeft' (z : Tor) : chartInv (chart z) = z := hLeft z
  have hm : 0 < mass :=
    mul_pos (inv_pos.mpr (pow_pos (mul_pos (by norm_num) Real.pi_pos) 4)) (inv_pos.mpr hjac)
  have hBack (x : V) (hx : x ∈ Q) : xPhys (chartInv x) = affineBack L x0 x := by
    have he : x0 + L (xPhys (chartInv x)) = x := hRight x hx
    have hEq := congrArg (fun a : V => L.symm (a - x0)) he
    simpa only [add_sub_cancel_left, L.symm_apply_apply, affineBack] using hEq
  run_tac liftM (recordBoundary "SAME_BACK_POINTWISE_ON_THE_RESTRICTED_CHART")
  let out : Color →L[ℝ] Tensor := encodeTensor ads
  run_tac liftM (recordBoundary "SAME_NATIVE_ZERO_TENSOR_ENCODING_TYPED")
  let readColor : H →L[ℝ] Lp Color 2 μQ := read
  run_tac liftM (recordBoundary "EXACT_COLOR_HAAR_MAP_TYPE_TYPED")
  letI : NormedAddCommGroup Color := inferInstance
  letI : NormedSpace ℝ Color := inferInstance
  letI : NormedAddCommGroup Tensor := inferInstance
  letI : NormedSpace ℝ Tensor := inferInstance
  letI : NormedAddCommGroup H := inferInstance
  letI : NormedSpace ℝ H := inferInstance
  let readTensor : H →L[ℝ] Lp Tensor 2 μQ :=
    mapMeasured (H := H) (F := Color) (G := Tensor) μQ out readColor
  run_tac liftM (recordBoundary "ACTUAL_TENSOR_LP_READ_TYPED")
  have hTensor (f : H) (w : V → Color)
      (hf : (fun z : Tor => f z) =ᵐ[μT] fun z => w (xPhys z)) :
      (fun x => readTensor f x) =ᵐ[μQ] out ∘ w ∘ affineBack L x0 := by
    have hx := exactAffineCoe hm hEmb' hMP' hLeft' hf
    have hy : (fun x => readColor f x) =ᵐ[μQ] fun x => w (xPhys (chartInv x)) := (hRead f).trans hx
    have hz : (fun x => readColor f x) =ᵐ[μQ] w ∘ affineBack L x0 := by
      refine hy.trans ?_
      filter_upwards [ae_restrict_mem (μ := (volume : Measure V)) hQ.isClosed.measurableSet] with x hx
      exact congrArg w (hBack x hx)
    exact mapMeasured_ae (H := H) (F := Color) (G := Tensor) μQ out readColor f hz
  run_tac liftM (recordBoundary "ACTUAL_B1167_HAAR_READ_ACTS_ON_SAME_FIELDS")
  let hMPdeck (g : Gamma) := (hDeck g).2
  let transform : JSlots H →L[ℝ] Local :=
    (averageSlots μQ Gamma hMPdeck).comp ((cutoffSlots hQ chi hChi).comp (composeSlots readTensor L))
  let target : H →L[ℝ] Local := transform.comp (pack (⟨J0,D,T⟩ : JSlots (H →L[ℝ] H)))
  let cut (v : V → Color) : V → Tensor := fun x => chi x • out (v (affineBack L x0 x))
  let theta (v : V → Color) : V → Tensor := fullCoverTensorDeckAverage 0 Gamma (cut v)
  have hCutLiteral (v : V → Color) :
      cut v = fun x => ContinuousMultilinearMap.uncurry0 ℝ V (ads (chi x • v (affineBack L x0 x))) := by
    funext x
    exact (map_smul out (chi x) (v (affineBack L x0 x))).symm
  have precise (v : V → Color) (hv : ContDiff ℝ ∞ v) (y : JSlots H)
      (h0 : (fun z : Tor => y.1 z) =ᵐ[μT] fun z => v (xPhys z))
      (h1 : ∀ i, (fun z : Tor => y.2.1 i z) =ᵐ[μT] fun z => along v (direction i) (xPhys z))
      (h2 : ∀ i j, (fun z : Tor => y.2.2 i j z) =ᵐ[μT]
        fun z => along (along v (direction j)) (direction i) (xPhys z)) :
      good (theta v) ∧ measuredJets μQ (theta v) (transform y) := by
    have hSmooth : ContDiff ℝ ∞ (out ∘ v ∘ affineBack L x0) :=
      out.contDiff.comp (hv.comp (affineBack_smooth L x0))
    have ha := composeSlots_read readTensor L x0 out hv y (hTensor _ _ h0)
      (fun i => hTensor _ _ (h1 i)) (fun i j => hTensor _ _ (h2 i j))
    have hb := cutoffSlots_read hQ hChi hSmooth ha
    have hcut : ContDiff ℝ ∞ (cut v) := hChi.smul hSmooth
    obtain ⟨hs, hp, hslots⟩ := averageSlots_smooth_read hQ Gamma (fun g => (hDeck g).1)
      hMPdeck hcut (support_cutoff hQ hChiQ (out ∘ v ∘ affineBack L x0)) hb
    refine ⟨⟨hs, hp, ?_⟩, hslots⟩
    intro j z vs
    obtain ⟨γ, hbase, hfiber⟩ := hDeckExact j
    have he := full_cover_tensor_deck_average_covariance 0 Gamma (cut v) γ z vs
    change theta v (γ.val.1 z) (fun i => γ.val.1 (vs i)) = γ.val.2 (theta v z vs) at he
    rw [hbase z, hfiber] at he
    refine Eq.trans (congrArg (fun w => theta v (ASDAdjoint.deckCoordinates ν j z) w) ?_) he
    exact Subsingleton.elim _ _
  run_tac liftM (recordBoundary "PRECISE_NATIVE_DECK_EQUIVARIANCE_AND_SAME_THETA")
  let Values := fun (v : ℕ → V → Color) (V0 : ℕ → H) =>
    ∀ n, (fun z : Tor => V0 n z) =ᵐ[μT] fun z => v n (xPhys z)
  let Firsts := fun (v : ℕ → V → Color) (V1 : Fin 4 → ℕ → H) =>
    ∀ i n, (fun z : Tor => V1 i n z) =ᵐ[μT] fun z => along (v n) (direction i) (xPhys z)
  let Seconds := fun (v : ℕ → V → Color) (V2 : Fin 4 → Fin 4 → ℕ → H) =>
    ∀ i j n, (fun z : Tor => V2 i j n z) =ᵐ[μT]
      fun z => along (along (v n) (direction j)) (direction i) (xPhys z)
  let Seq := fun (V0 : ℕ → H) (V1 : Fin 4 → ℕ → H) (V2 : Fin 4 → Fin 4 → ℕ → H) (n : ℕ) =>
    transform ⟨V0 n,fun i => V1 i n,fun i j => V2 i j n⟩
  have approximants (f : H) :
      ∃ (v : ℕ → V → Color) (V0 : ℕ → H) (V1 : Fin 4 → ℕ → H) (V2 : Fin 4 → Fin 4 → ℕ → H),
      (∀ n, ContDiff ℝ ∞ (v n) ∧ ∀ k x, v n (x + lattice k) = v n x) ∧
      Values v V0 ∧ Firsts v V1 ∧ Seconds v V2 ∧
      Tendsto V0 atTop (𝓝 (J0 f)) ∧ (∀ i, Tendsto (V1 i) atTop (𝓝 (D i f))) ∧
      (∀ i j, Tendsto (V2 i j) atTop (𝓝 (T i j f))) ∧
      (∀ n, good (theta (v n)) ∧ measuredJets μQ (theta (v n)) (Seq V0 V1 V2 n)) ∧
      Tendsto (Seq V0 V1 V2) atTop (𝓝 (target f)) := by
    obtain ⟨v,V0,V1,V2,hv,h0,h1,h2,_,t0,t1,t2⟩ :=
      the_same_real_periodic_H2_resolvent_has_an_actual_smooth_physical_core
        ASDDomains.coefficientDimension J0 D T hJ hD hT f
    have tl := measureSlotTendsto (y := (⟨J0 f,fun i => D i f,fun i j => T i j f⟩ : JSlots H))
      t0 t1 t2
    refine ⟨v,V0,V1,V2,hv,h0,h1,h2,t0,t1,t2,?_,?_⟩
    · intro n
      exact precise (v n) (hv n).1 ⟨V0 n,fun i => V1 i n,fun i j => V2 i j n⟩
        (h0 n) (fun i => h1 i n) (fun i j => h2 i j n)
    · exact (transform.continuous.tendsto (⟨J0 f,fun i => D i f,fun i j => T i j f⟩ : JSlots H)).comp tl
  run_tac liftM (recordBoundary "ACTUAL_B1149_APPROXIMANTS_CONVERGE_IN_ALL_21_SLOTS")
  have belongs {y : Local} (hy : y ∈ Rep) : y ∈ Z :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span hy)
  have hTarget (f : H) : target f ∈ Z := by
    obtain ⟨v,V0,V1,V2,_,_,_,_,_,_,_,hs,ht⟩ := approximants f
    exact (Submodule.span ℝ Rep).isClosed_topologicalClosure.mem_of_tendsto ht
      (Filter.Eventually.of_forall fun n => belongs ⟨theta (v n), hs n⟩)
  let bounded := target.codRestrict Z hTarget
  let result : H →L[ℝ] Native := restore.comp bounded
  refine ⟨result, fun f => hImage (bounded f), ?_⟩
  intro f
  obtain ⟨v,V0,V1,V2,hv,h0,h1,h2,t0,t1,t2,hs,ht⟩ := approximants f
  let z (n : ℕ) : Z := ⟨Seq V0 V1 V2 n, belongs ⟨theta (v n), hs n⟩⟩
  have hex (n : ℕ) : ∃ c : Core, c.val.val = descend (theta (v n)) ∧ restore (z n) = embed c :=
    hCore (z n) (theta (v n)) (hs n).1 (hs n).2
  choose core he hc using hex
  refine ⟨v,V0,V1,V2,core,hv,h0,h1,h2,t0,t1,t2,?_,?_⟩
  · intro n
    calc
      (core n).val.val = descend (theta (v n)) := he n
      _ = _ := congrArg (fun g => descend (fullCoverTensorDeckAverage 0 Gamma g)) (hCutLiteral (v n))
  · have hz : Tendsto z atTop (𝓝 (bounded f)) := tendsto_subtype_rng.mpr ht
    have hj := (restore.continuous.tendsto (bounded f)).comp hz
    exact hj.congr' (Filter.Eventually.of_forall hc)
  run_tac liftM (recordBoundary "SAME_ACTUAL_PHYSICAL_H2_VALUE_AND_MEASURED_CORE_LIMIT")


run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_same_physical_Haar_inverse_has_a_literal_bounded_original_full_axis_H2_return

end KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyFourierInverseReturnsToItsActualPhysicalH2
