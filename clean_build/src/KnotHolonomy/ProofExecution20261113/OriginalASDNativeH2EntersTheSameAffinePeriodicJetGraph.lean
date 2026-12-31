import KnotHolonomy.ProofExecution20261113.OriginalASDNativeH2HasItsActualBoundedFullCoverOrdinaryJetRead
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCellTestsMatchTheActualPeriodicWeakTests
import KnotHolonomy.ProofExecution20261113.OriginalASDAffineHaarReturnPreservesTheActualRestrictedWeakPairing
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyPeriodicInversePreservesActualRealCoefficientJets
import KnotHolonomy.ProofExecution20261113.OriginalASDSameLocalizedWeakSourceEntersThePeriodicStrongGraph

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 340000
set_option maxHeartbeats 17000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeH2EntersTheSameAffinePeriodicJetGraph

universe u

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDNativeH2HasItsActualBoundedFullCoverOrdinaryJetRead
open KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCellTestsMatchTheActualPeriodicWeakTests
open KnotHolonomy.ProofExecution20261113.OriginalASDAffineHaarReturnPreservesTheActualRestrictedWeakPairing
open KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyPeriodicInversePreservesActualRealCoefficientJets
open KnotHolonomy.ProofExecution20261113.OriginalASDSameLocalizedWeakSourceEntersThePeriodicStrongGraph
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1189:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_2c2d4ee0687e_B1189_BOUNDARIES.log" .append fun out => do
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
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    ∀ (Q : Set (Model 4)), IsCompact Q → Q ⊆ U →
    let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
    let Jnative := ASDDomains.JetSpace μ 0 2;
    let Xnative := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 2;
    let Cf := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) ad;
    let muQ := (volume : Measure (Model 4)).restrict Q;
    let L := Lp Cf 2 muQ;
    let Z := L × ((Fin 4 → L) × (Fin 4 → Fin 4 → L));
    ∀ X : Submodule ℝ Jnative, (X : Set Jnative) = Xnative →
      ∀ read : X →L[ℝ] Z,
        (∀ (a : Core) (x : X),
          x.val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2 a →
          ∀ θ : Model 4 → Cf, ContDiffOn ℝ ∞ θ U →
            (∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Fin 0 → Model 4),
              θ z.val v = C.fiberIsometry z (a.val.val (ASDAdjoint.coverPoint ν C.chart z)
                (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) →
            (fun z : Model 4 => (read x).1 z) =ᵐ[muQ] θ ∧
            (∀ i, (fun z : Model 4 => (read x).2.1 i z) =ᵐ[muQ]
              (fun z => fderiv ℝ θ z (dir i))) ∧
            ∀ i j, (fun z : Model 4 => (read x).2.2 i j z) =ᵐ[muQ]
              (fun z => fderiv ℝ (fun y => fderiv ℝ θ y (dir j)) z (dir i))) →
      ∀ r : ℕ,
      let A := EuclideanSpace ℝ (Fin r);
      letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
      let Tor := UnitAddTorus (Fin 4);
      let muT := (volume : Measure Tor);
      let H := Lp A 2 muT;
      let LC := Lp ℂ 2 muT;
      let F : HilbertBasis (Fin 4 → ℤ) ℂ LC := UnitAddTorus.mFourierBasis;
      let coeff := fun k : Fin r =>
        (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) k)).compLpL 2 muT;
      let q := fun m : Fin 4 → ℤ => 1 + ∑ i : Fin 4, (m i : ℝ)^2;
      let physRead := fun z : Tor => (WithLp.toLp 2 ((2 * Real.pi) •
        (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val) : Model 4);
      let box : Set (Model 4) := {x | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi};
      ∀ (ads : A ≃ₗᵢ[ℝ] ad) (x0 : Model 4) (Laff : Model 4 ≃L[ℝ] Model 4),
        let coord := fun x : Model 4 => x0 + Laff x;
        let jac := |LinearMap.det Laff.toLinearEquiv.toLinearMap|;
        0 < jac → Measure.map coord (volume : Measure (Model 4)) = ENNReal.ofReal jac⁻¹ • volume →
        Q ⊆ coord '' box →
        let chart := coord ∘ physRead;
        let V := chart ⁻¹' Q;
        ∀ (χ : Model 4 → ℝ), ContDiff ℝ ∞ χ → tsupport χ ⊆ Q →
        ∀ (J0 : H →L[ℝ] H) (D : Fin 4 → H →L[ℝ] H) (T : Fin 4 → Fin 4 → H →L[ℝ] H),
          (∀ (f : H) k m, F.repr (coeff k (J0 f)) m = ((q m : ℂ)⁻¹) * F.repr (coeff k f) m) →
          (∀ (f : H) k i m, F.repr (coeff k (D i f)) m =
            (Complex.I * (m i : ℂ)) * F.repr (coeff k (J0 f)) m) →
          (∀ (f : H) k i j m, F.repr (coeff k (T i j f)) m =
            (Complex.I * (m i : ℂ)) * (Complex.I * (m j : ℂ)) * F.repr (coeff k (J0 f)) m) →
          let v0 := fun (x : X) (y : Model 4) => (read x).1 y (0 : Fin 0 → Model 4);
          let v1 := fun (x : X) (y u : Model 4) =>
            ∑ i : Fin 4, u.ofLp i • (read x).2.1 i y (0 : Fin 0 → Model 4);
          let v2 := fun (x : X) (y u v : Model 4) =>
            ∑ i : Fin 4, ∑ j : Fin 4, (u.ofLp i * v.ofLp j) • (read x).2.2 i j y (0 : Fin 0 → Model 4);
          let dχ := fun y u : Model 4 => fderiv ℝ χ y u;
          let ddχ := fun y u v : Model 4 => fderiv ℝ (fun t => dχ t v) y u;
          let u0 := fun x y => ads.symm (χ y • v0 x y);
          let u1 := fun x y u => ads.symm (χ y • v1 x y u + dχ y u • v0 x y);
          let u2 := fun x y u v => ads.symm
            (χ y • v2 x y u v + dχ y u • v1 x y v + (dχ y v • v1 x y u + ddχ y u v • v0 x y));
          ∃ In : X →L[ℝ] H,
            ∀ x : X,
              (fun z : Tor => J0 (In x) z) =ᵐ[muT] V.indicator (fun z => u0 x (chart z)) ∧
              (∀ i, (fun z : Tor => D i (In x) z) =ᵐ[muT]
                V.indicator (fun z => u1 x (chart z) (Laff (dir i)))) ∧
              ∀ i j, (fun z : Tor => T i j (In x) z) =ᵐ[muT]
                V.indicator (fun z => u2 x (chart z) (Laff (dir i)) (Laff (dir j)))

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


private abbrev axis := EuclideanSpace.basisFun (Fin 4) ℝ
private theorem axis_direction (i : Fin 4) : axis i = direction i := by
  ext j
  simp [axis, direction, EuclideanSpace.basisFun_apply]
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

private theorem apply_reconstruct {H F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : Fin 4 → H →L[ℝ] F) (w : V) (y : H) :
    reconstruct a w y = reconstruct (fun i => a i y) w := by
  simp [reconstruct_apply]

private theorem reconstruct_map {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (k : F →L[ℝ] G)
    (a : Fin 4 → F) (w : V) : reconstruct (fun i => k (a i)) w = k (reconstruct a w) := by
  simp only [reconstruct_apply, map_sum, map_smul]


private def measuredDirections {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (dirs : Fin 4 → V) (μ : Measure V) (f : V → F) (y : JSlots (Lp F 2 μ)) : Prop :=
  (fun x => y.1 x) =ᵐ[μ] f ∧
  (∀ i, (fun x => y.2.1 i x) =ᵐ[μ] along f (dirs i)) ∧
  (∀ i j, (fun x => y.2.2 i j x) =ᵐ[μ] along (along f (dirs j)) (dirs i))



private def cutoffSlots {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Q : Set V}
    (dirs : Fin 4 → V) (hQ : IsCompact Q) (chi : V → ℝ) (hChi : ContDiff ℝ ∞ chi) :
    JSlots (BaseLp Q F) →L[ℝ] JSlots (BaseLp Q F) :=
  let m0 : BaseLp Q F →L[ℝ] BaseLp Q F := multiplyOn hQ chi hChi.continuous
  let m1 (i : Fin 4) : BaseLp Q F →L[ℝ] BaseLp Q F := multiplyOn hQ
    (along chi (dirs i)) (along_smooth hChi _).continuous
  let m2 (i j : Fin 4) : BaseLp Q F →L[ℝ] BaseLp Q F := multiplyOn hQ
    (along (along chi (dirs j)) (dirs i)) (along_smooth (along_smooth hChi _) _).continuous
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



private theorem cutoffSlots_formula {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Set V} (dirs : Fin 4 → V) (hQ : IsCompact Q) {chi : V → ℝ} (hc : ContDiff ℝ ∞ chi)
    (y : JSlots (BaseLp Q F)) (f : V → F) (a : Fin 4 → V → F) (b : Fin 4 → Fin 4 → V → F)
    (h0 : (fun z => y.1 z) =ᵐ[(volume : Measure V).restrict Q] f)
    (h1 : ∀ i, (fun z => y.2.1 i z) =ᵐ[(volume : Measure V).restrict Q] a i)
    (h2 : ∀ i j, (fun z => y.2.2 i j z) =ᵐ[(volume : Measure V).restrict Q] b i j) :
    let μ := (volume : Measure V).restrict Q
    let v := cutoffSlots dirs hQ chi hc y
    (fun z => v.1 z) =ᵐ[μ] (fun z => chi z • f z) ∧
      (∀ i, (fun z => v.2.1 i z) =ᵐ[μ]
        (fun z => chi z • a i z + along chi (dirs i) z • f z)) ∧
      ∀ i j, (fun z => v.2.2 i j z) =ᵐ[μ]
        (fun z => chi z • b i j z + along chi (dirs i) z • a j z +
          (along chi (dirs j) z • a i z + along (along chi (dirs j)) (dirs i) z • f z)) := by
  let μ := (volume : Measure V).restrict Q
  have m0 {u : BaseLp Q F} {w : V → F} (hw : (fun x => u x) =ᵐ[μ] w) :=
    multiplyOn_read hQ chi hc.continuous hw
  have m1 (i : Fin 4) {u : BaseLp Q F} {w : V → F} (hw : (fun x => u x) =ᵐ[μ] w) :=
    multiplyOn_read hQ (along chi (dirs i)) (along_smooth hc _).continuous hw
  have m2 (i j : Fin 4) {u : BaseLp Q F} {w : V → F} (hw : (fun x => u x) =ᵐ[μ] w) :=
    multiplyOn_read hQ (along (along chi (dirs j)) (dirs i))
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
    {Q U : Set V} (dirs : Fin 4 → V) (hQ : IsCompact Q) (hQU : Q ⊆ U) (hU : IsOpen U)
    {chi : V → ℝ} (hChi : ContDiff ℝ ∞ chi) {f : V → F} (hf : ContDiffOn ℝ ∞ f U)
    {y : JSlots (BaseLp Q F)} (hy : measuredDirections dirs ((volume : Measure V).restrict Q) f y) :
    measuredDirections dirs ((volume : Measure V).restrict Q) (fun z => chi z • f z) (cutoffSlots dirs hQ chi hChi y) := by
  let μ := (volume : Measure V).restrict Q
  have hLocal {z : V} (hz : z ∈ U) {g : V → F} (hg : ContDiffOn ℝ ∞ g U) :
      DifferentiableAt ℝ g z :=
    (hg.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have first (j : Fin 4) : EqOn (along (fun x => chi x • f x) (dirs j))
      (fun z => chi z • along f (dirs j) z + along chi (dirs j) z • f z) U := by
    intro z hz
    exact along_smul_at (hChi.differentiable (by simp) z) (hLocal hz hf) (dirs j)
  have second (i j : Fin 4) (z : V) (hz : z ∈ U) :
      along (along (fun x => chi x • f x) (dirs j)) (dirs i) z =
        chi z • along (along f (dirs j)) (dirs i) z +
        along chi (dirs i) z • along f (dirs j) z +
        (along chi (dirs j) z • along f (dirs i) z +
          along (along chi (dirs j)) (dirs i) z • f z) := by
    have hL : ContDiffOn ℝ ∞ (fun x => chi x • along f (dirs j) x) U :=
      hChi.contDiffOn.smul (along_smoothOn hU hf _)
    have hR : ContDiffOn ℝ ∞ (fun x => along chi (dirs j) x • f x) U :=
      (along_smooth hChi _).contDiffOn.smul hf
    exact (derivative_congr_on hU (first j) (dirs i) hz).trans
      ((along_add_at (hLocal hz hL) (hLocal hz hR) (dirs i)).trans
        (congrArg₂ (· + ·)
          (along_smul_at (hChi.differentiable (by simp) z)
            (hLocal hz (along_smoothOn hU hf (dirs j))) (dirs i))
          (along_smul_at ((along_smooth hChi (dirs j)).differentiable (by simp) z)
            (hLocal hz hf) (dirs i))))
  have hprod := cutoffSlots_formula dirs hQ hChi y f _ _ hy.1 hy.2.1 hy.2.2
  have hμ : ∀ᵐ z ∂μ, z ∈ U :=
    (ae_restrict_mem (μ := (volume : Measure V)) hQ.measurableSet).mono hQU
  refine ⟨hprod.1, ?_, ?_⟩
  · intro i
    exact (hprod.2.1 i).trans (hμ.mono fun z hz => (first i hz).symm)
  · intro i j
    exact (hprod.2.2 i j).trans (hμ.mono fun z hz => (second i j z hz).symm)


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


run_cmd recordBoundary "BOUNDED_CUTOFF_AND_LOCAL_LEIBNIZ_JETS"


private def reframe {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : Fin 4 → V) : JSlots F →L[ℝ] JSlots F :=
  let p := projections F
  pack ⟨p.1, fun i => reconstruct p.2.1 (w i),
    fun i j => reconstruct (fun k => reconstruct (p.2.2 k) (w j)) (w i)⟩

private def mapSlots {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (post : F →L[ℝ] G) :
    JSlots F →L[ℝ] JSlots G :=
  let p := projections F
  pack ⟨post.comp p.1, fun i => post.comp (p.2.1 i), fun i j => post.comp (p.2.2 i j)⟩

private theorem reframe_first_ae {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure V} (y : JSlots (Lp F 2 μ)) (w : Fin 4 → V) (i : Fin 4)
    (a : Fin 4 → V → F) (ha : ∀ j, (fun z => y.2.1 j z) =ᵐ[μ] a j) :
    (fun z => (reframe w y).2.1 i z) =ᵐ[μ] fun z => reconstruct (fun j => a j z) (w i) := by
  change (fun z => reconstruct (projections (Lp F 2 μ)).2.1 (w i) y z) =ᵐ[μ] _
  rw [apply_reconstruct]
  exact ae_lp_reconstruct y.2.1 a ha (w i)

private theorem reframe_second_ae {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure V} (y : JSlots (Lp F 2 μ)) (w : Fin 4 → V) (i j : Fin 4)
    (a : Fin 4 → Fin 4 → V → F) (ha : ∀ i' j', (fun z => y.2.2 i' j' z) =ᵐ[μ] a i' j') :
    (fun z => (reframe w y).2.2 i j z) =ᵐ[μ]
      fun z => reconstruct (fun k => reconstruct (fun l => a k l z) (w j)) (w i) := by
  change (fun z => reconstruct (fun k => reconstruct ((projections (Lp F 2 μ)).2.2 k) (w j))
    (w i) y z) =ᵐ[μ] _
  simp only [apply_reconstruct]
  exact ae_lp_reconstruct _ _ (fun k => ae_lp_reconstruct _ _ (ha k) (w j)) (w i)

private theorem reframe_measured {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q U : Set V} (hQ : IsCompact Q) (hQU : Q ⊆ U) (hU : IsOpen U)
    {f : V → F} (hf : ContDiffOn ℝ ∞ f U)
    {y : JSlots (BaseLp Q F)} (hy : measuredDirections direction ((volume : Measure V).restrict Q) f y)
    (w : Fin 4 → V) :
    measuredDirections w ((volume : Measure V).restrict Q) f (reframe w y) := by
  refine ⟨hy.1, ?_, ?_⟩
  · intro i
    exact (reframe_first_ae y w i (fun j => along f (direction j)) hy.2.1).trans
      (Filter.Eventually.of_forall fun z => first_reconstruct f (w i) z)
  · intro i j
    have hQmem := ae_restrict_mem (μ := (volume : Measure V)) hQ.measurableSet
    refine (reframe_second_ae y w i j (fun k l => along (along f (direction l)) (direction k))
      hy.2.2).trans ?_
    refine hQmem.mono fun x hx => ?_
    have hfi (a b : V) :
        along (along f b) a x = (fderiv ℝ (fderiv ℝ f) x a) b := by
      let ev := ContinuousLinearMap.apply ℝ F b
      have hsf : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
      have hd := (hsf.contDiffAt (hU.mem_nhds (hQU hx))).differentiableAt (by simp)
      exact congrArg (fun L : V →L[ℝ] F => L a) (ev.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
    simp only [hfi, reconstruct_eq]
    exact reconstruct_eq ((ContinuousLinearMap.apply ℝ F (w j)).comp (fderiv ℝ (fderiv ℝ f) x)) (w i)

private theorem transfer_haar_ae {A F : Type*} [MeasurableSpace A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure A}
    {Q : Set V} {chart : A → V} {m : ℝ≥0∞} (hm : m ≠ 0)
    (hMp : MeasurePreserving chart (μ.restrict (chart ⁻¹' Q))
      (m • (volume : Measure V).restrict Q))
    (ret : BaseLp Q F →L[ℝ] Lp F 2 μ)
    (hre : ∀ a, (fun z => ret a z) =ᵐ[μ] (chart ⁻¹' Q).indicator (fun z => a (chart z)))
    {f : V → F} {a : BaseLp Q F} (he : (fun z => a z) =ᵐ[(volume : Measure V).restrict Q] f) :
    (fun z => ret a z) =ᵐ[μ] (chart ⁻¹' Q).indicator (f ∘ chart) := by
  let U := chart ⁻¹' Q
  have hy : (fun z => a z) =ᵐ[m • (volume : Measure V).restrict Q] f :=
    (Measure.ae_ennreal_smul_measure_iff hm).mpr he
  have hz : ∀ᵐ z ∂μ.restrict U, a (chart z) = f (chart z) :=
    hMp.quasiMeasurePreserving.ae_eq_comp hy
  have hz' := ae_imp_of_ae_restrict hz
  refine (hre a).trans ?_
  filter_upwards [hz'] with z hz'
  by_cases hzU : z ∈ U
  · simp only [U] at hzU
    rw [Set.indicator_of_mem hzU, Set.indicator_of_mem hzU]
    exact hz' hzU
  · exact (Set.indicator_of_notMem hzU _).trans (Set.indicator_of_notMem hzU _).symm

private def rankZeroColor {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    (ads : C ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel) : Tensor →L[ℝ] C :=
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => V) ASDAdjoint.AdjointModel
    (0 : Fin 0 → V)
  ads.symm.toLinearIsometry.toContinuousLinearMap.comp ev

private theorem rankZeroColor_value {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    (ads : C ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel) (f : Tensor) :
    rankZeroColor ads f = ads.symm (f 0) := rfl

private def affineCoord (x0 : V) (L : V ≃L[ℝ] V) (x : V) : V := x0 + L x

private theorem affine_smooth (x0 : V) (L : V ≃L[ℝ] V) :
    ContDiff ℝ ∞ (affineCoord x0 L) := contDiff_const.add L.toContinuousLinearMap.contDiff

private theorem along_affine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V → F} (hf : ContDiff ℝ ∞ f) (x0 : V) (L : V ≃L[ℝ] V) (x w : V) :
    along (f ∘ affineCoord x0 L) w x = along f (L w) (affineCoord x0 L x) := by
  have hmap : HasFDerivAt (affineCoord x0 L) L.toContinuousLinearMap x :=
    (L.toContinuousLinearMap.hasFDerivAt (x := x)).const_add x0
  have hD := ((hf.differentiable (by simp) (affineCoord x0 L x)).hasFDerivAt.comp x hmap).fderiv
  exact congrArg (fun a : V →L[ℝ] F => a w) hD

private theorem along_linear {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : V → F} (hf : ContDiff ℝ ∞ f)
    (k : F →L[ℝ] G) (w x : V) : along (k ∘ f) w x = k (along f w x) := by
  have hh := (k.hasFDerivAt.comp x ((hf.differentiable (by simp) x).hasFDerivAt)).fderiv
  exact congrArg (fun a : V →L[ℝ] G => a w) hh

private theorem smooth_affine_first {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : V → F} (hf : ContDiff ℝ ∞ f) (m : F →L[ℝ] G) (x0 : V) (L : V ≃L[ℝ] V) (w : V) :
    along (m ∘ f ∘ affineCoord x0 L) w = m ∘ along f (L w) ∘ affineCoord x0 L := by
  funext x
  rw [along_linear (hf.comp (affine_smooth x0 L)), along_affine hf]
  rfl

private theorem smooth_affine_second {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : V → F} (hf : ContDiff ℝ ∞ f) (m : F →L[ℝ] G) (x0 : V) (L : V ≃L[ℝ] V) (w z : V) :
    along (along (m ∘ f ∘ affineCoord x0 L) z) w =
      m ∘ along (along f (L z)) (L w) ∘ affineCoord x0 L := by
  rw [smooth_affine_first hf m x0 L z, smooth_affine_first (along_smooth hf (L z)) m x0 L w]

private theorem derivatives_zero_off_support {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V → F} {K : Set V} (hk : IsClosed K) (hs : tsupport f ⊆ K) :
    EqOn f 0 Kᶜ ∧ (∀ w, EqOn (along f w) 0 Kᶜ) ∧
      ∀ w z, EqOn (along (along f z) w) 0 Kᶜ := by
  have h0 : EqOn f 0 Kᶜ := by
    intro x hx
    by_contra hn
    exact hx (hs (subset_closure hn))
  have hz (w : V) : along (0 : V → F) w = 0 := by
    funext x
    change fderiv ℝ (fun _ : V => (0 : F)) x w = 0
    rw [fderiv_const_apply]
    rfl
  have h1 (w : V) : EqOn (along f w) 0 Kᶜ := by
    simpa only [hz w] using derivative_congr_on hk.isOpen_compl h0 w
  refine ⟨h0,h1,?_⟩
  intro w z
  simpa only [hz w] using derivative_congr_on hk.isOpen_compl (h1 z) w

run_cmd recordBoundary "ACTUAL_AFFINE_DIRECTIONS_AND_RESTRICTED_HAAR_READ"



local instance fixedUnitCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
private abbrev Torus := UnitAddTorus (Fin 4)
private abbrev torusVolume := (volume : Measure Torus)
private abbrev Color (r : ℕ) := EuclideanSpace ℝ (Fin r)
private abbrev LH (r : ℕ) := Lp (Color r) 2 torusVolume
private abbrev LC := Lp ℂ 2 torusVolume
private abbrev Mode := Fin 4 → ℤ
private abbrev physicalRead (z : Torus) : V :=
  WithLp.toLp 2 ((2 * Real.pi) •
    (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val)
private abbrev lattice (k : Mode) : V := WithLp.toLp 2 (fun i => (2 * Real.pi) * (k i : ℝ))
private abbrev fourierWeight (m : Mode) := 1 + ∑ i : Fin 4, (m i : ℝ)^2
private abbrev frequency (j : Fin 4) (m : Mode) : ℂ := Complex.I * (m j : ℂ)

private abbrev colorCoordinate {r : ℕ} (k : Fin r) : Color r →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) k)

private abbrev coeff {r : ℕ} (k : Fin r) : LH r →L[ℝ] LC :=
  (colorCoordinate k).compLpL 2 torusVolume

private abbrev fourierSlot {r : ℕ} (k : Fin r) (m : Mode) (f : LH r) : ℂ :=
  UnitAddTorus.mFourierBasis.repr (coeff k f) m

private theorem color_coeff_value {r : ℕ} (k : Fin r) (f : LH r) :
    (fun z => coeff k f z) =ᵐ[torusVolume] fun z => ((f z k : ℝ) : ℂ) :=
  (colorCoordinate k).coeFn_compLpL f

private theorem fourierSlots_separate {r : ℕ} {u v : LH r}
    (h : ∀ k m, fourierSlot k m u = fourierSlot k m v) : u = v := by
  have hCoeff (k : Fin r) : coeff k u = coeff k v := by
    apply UnitAddTorus.mFourierBasis.repr.injective
    exact lp.ext (funext (h k))
  have hAE (k : Fin r) : ∀ᵐ z ∂torusVolume, u z k = v z k := by
    filter_upwards [color_coeff_value k u,color_coeff_value k v] with z hu hv
    rw [hCoeff k] at hu
    exact Complex.ofReal_injective (hu.symm.trans hv)
  apply Lp.ext
  filter_upwards [ae_all_iff.2 hAE] with z hz
  exact PiLp.ext hz

private theorem fourierSlot_of_periodic_read {r : ℕ} {u : LH r} {f : V → Color r}
    (h : (fun z => u z) =ᵐ[torusVolume] f ∘ physicalRead) (k : Fin r) (m : Mode) :
    fourierSlot k m u = UnitAddTorus.mFourierCoeff ((colorCoordinate k ∘ f) ∘ physicalRead) m := by
  change UnitAddTorus.mFourierBasis.repr (coeff k u) m = _
  rw [UnitAddTorus.mFourierBasis_repr]
  unfold UnitAddTorus.mFourierCoeff
  apply integral_congr_ae
  filter_upwards [(colorCoordinate k).coeFn_compLpL u,h] with z hu hz
  rw [hu,hz]
  rfl

private theorem along_periodic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V → F} (hf : ContDiff ℝ ∞ f) (hp : ∀ k x, f (x + lattice k) = f x) (w : V) :
    ∀ k x, along f w (x+lattice k) = along f w x := by
  intro n x
  have he : (f ∘ fun y => y+lattice n) = f := funext (hp n)
  have hd := (hf.differentiable (by simp) (x+lattice n)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).add_const (lattice n))
  have h := hd.fderiv
  simp only [id_eq,ContinuousLinearMap.comp_id] at h
  rw [he] at h
  exact (congrArg (fun L : V →L[ℝ] F => L w) h).symm

private theorem fourier_read_derivative {r : ℕ} {u u' : LH r} {f : V → Color r}
    (hf : ContDiff ℝ ∞ f) (hp : ∀ n x, f (x + lattice n) = f x) (i : Fin 4)
    (h : (fun z => u z) =ᵐ[torusVolume] f ∘ physicalRead)
    (h' : (fun z => u' z) =ᵐ[torusVolume] along f (direction i) ∘ physicalRead)
    (k : Fin r) (m : Mode) :
    fourierSlot k m u' = frequency i m * fourierSlot k m u := by
  rw [fourierSlot_of_periodic_read h',fourierSlot_of_periodic_read h]
  have hd := (periodicAGY17% "smooth_periodic_fourier_derivative")
    (colorCoordinate k ∘ f) ((colorCoordinate k).contDiff.comp hf)
    (fun n x => congrArg (colorCoordinate k) (hp n x)) i m
  have he : along (colorCoordinate k ∘ f) (direction i) =
      colorCoordinate k ∘ along f (direction i) :=
    funext (along_linear hf (colorCoordinate k) (direction i))
  change UnitAddTorus.mFourierCoeff (along (colorCoordinate k ∘ f) (direction i) ∘ physicalRead) m =
    frequency i m * UnitAddTorus.mFourierCoeff ((colorCoordinate k ∘ f) ∘ physicalRead) m at hd
  rw [he] at hd
  exact hd

private theorem periodic_cut_jet_in_same_graph {r : ℕ}
    (J : LH r →L[ℝ] LH r) (D : Fin 4 → LH r →L[ℝ] LH r)
    (T : Fin 4 → Fin 4 → LH r →L[ℝ] LH r)
    (hJ : ∀ f k m, fourierSlot k m (J f) = ((fourierWeight m : ℂ)⁻¹) * fourierSlot k m f)
    (hD : ∀ f k i m, fourierSlot k m (D i f) = frequency i m * fourierSlot k m (J f))
    (hT : ∀ f k i j m, fourierSlot k m (T i j f) =
       frequency i m * frequency j m * fourierSlot k m (J f))
    (φ : V → Color r) (hφ : ContDiff ℝ ∞ φ)
    (hp : ∀ m y, φ (y + lattice m) = φ y) (values : JSlots (LH r))
    (h0 : (fun z => values.1 z) =ᵐ[torusVolume] φ ∘ physicalRead)
    (h1 : ∀ i, (fun z => values.2.1 i z) =ᵐ[torusVolume] along φ (direction i) ∘ physicalRead)
    (h2 : ∀ i j, (fun z => values.2.2 i j z) =ᵐ[torusVolume]
      along (along φ (direction j)) (direction i) ∘ physicalRead) :
    let f := values.1 - ∑ i : Fin 4, values.2.2 i i
    J f = values.1 ∧ (∀ i, D i f = values.2.1 i) ∧ ∀ i j, T i j f = values.2.2 i j := by
  let f := values.1 - ∑ i : Fin 4, values.2.2 i i
  have jetFirst (k : Fin r) (i : Fin 4) (m : Mode) :
      fourierSlot k m (values.2.1 i) = frequency i m * fourierSlot k m values.1 :=
    fourier_read_derivative hφ hp i h0 (h1 i) k m
  have jetSecond (k : Fin r) (i j : Fin 4) (m : Mode) :
      fourierSlot k m (values.2.2 i j) =
        frequency i m * frequency j m * fourierSlot k m values.1 := by
    rw [fourier_read_derivative (along_smooth hφ _) (along_periodic hφ hp _) i (h1 j) (h2 i j) k m,
      jetFirst k j m]
    exact (mul_assoc (frequency i m) (frequency j m) (fourierSlot k m values.1)).symm
  have hw (m : Mode) : (fourierWeight m : ℂ) = 1 + ∑ i : Fin 4, (m i : ℂ)^2 := by
    simp [fourierWeight]
  have hf (k : Fin r) (m : Mode) : fourierSlot k m f = (fourierWeight m : ℂ) * fourierSlot k m values.1 := by
    have he (i : Fin 4) : frequency i m * frequency i m = -(m i : ℂ)^2 := by
      rw [show frequency i m * frequency i m =
        (Complex.I * Complex.I) * ((m i : ℂ) * (m i : ℂ)) by unfold frequency; ring,
        Complex.I_mul_I]
      ring
    calc
      _ = fourierSlot k m values.1 - ∑ i : Fin 4, fourierSlot k m (values.2.2 i i) := by
        simp only [f, fourierSlot, map_sub, map_sum, lp.coeFn_sub, lp.coeFn_sum, Pi.sub_apply, Finset.sum_apply]
      _ = _ := by
        simp_rw [jetSecond k, he, neg_mul]
        rw [Finset.sum_neg_distrib, ← Finset.sum_mul, hw]
        ring
  have hEq : J f = values.1 := by
    apply fourierSlots_separate
    intro k m
    have hpos : 0 < fourierWeight m := by
      exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hne : (fourierWeight m : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [hJ f k m,hf k m,← mul_assoc,inv_mul_cancel₀ hne,one_mul]
  refine ⟨hEq,?_,?_⟩
  · intro i
    apply fourierSlots_separate
    intro k m
    rw [hD f k i m,hEq,jetFirst]
  · intro i j
    apply fourierSlots_separate
    intro k m
    rw [hT f k i j m,hEq,jetSecond]

run_cmd recordBoundary "ACTUAL_PERIODIC_FOURIER_FIRST_AND_SECOND_JETS_IDENTIFY_THE_SAME_RESOLVENT"



private def postMeasure {A F C : Type*} [MeasurableSpace A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {μ : Measure A} {Q : Set V} (ret : BaseLp Q C →L[ℝ] Lp C 2 μ) (encode : F →L[ℝ] C) :
    BaseLp Q F →L[ℝ] Lp C 2 μ :=
  ret.comp (encode.compLpL 2 ((volume : Measure V).restrict Q))

private theorem postMeasure_read {A F C : Type*} [MeasurableSpace A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {μ : Measure A} {Q : Set V} {chart : A → V} {m : ℝ≥0∞} (hm : m ≠ 0)
    (hMp : MeasurePreserving chart (μ.restrict (chart ⁻¹' Q))
      (m • (volume : Measure V).restrict Q))
    (ret : BaseLp Q C →L[ℝ] Lp C 2 μ) (encode : F →L[ℝ] C)
    (hre : ∀ a, (fun z => ret a z) =ᵐ[μ] (chart ⁻¹' Q).indicator (fun z => a (chart z)))
    {f : V → F} {a : BaseLp Q F} (he : (fun z => a z) =ᵐ[(volume : Measure V).restrict Q] f) :
    (fun z => postMeasure ret encode a z) =ᵐ[μ] (chart ⁻¹' Q).indicator (encode ∘ f ∘ chart) := by
  have hea : (fun z => (encode.compLpL 2 ((volume : Measure V).restrict Q) a) z)
      =ᵐ[(volume : Measure V).restrict Q] encode ∘ f :=
    (encode.coeFn_compLpL a).trans (he.fun_comp encode)
  exact transfer_haar_ae hm hMp ret hre hea

private theorem indicator_eq_full {A F : Type*} [Zero F] {s : Set A}
    {u : A → F} (hoff : ∀ z, z ∉ s → u z = 0) :
    s.indicator u = u := by
  funext z
  by_cases hz : z ∈ s
  · exact Set.indicator_of_mem hz _
  · exact (Set.indicator_of_notMem hz _).trans (hoff z hz).symm

private theorem dense_continuous_eq {A B C : Type*} [TopologicalSpace B] [TopologicalSpace C] [T2Space C]
    (f g : B → C) (hf : Continuous f) (hg : Continuous g) (e : A → B) (hd : DenseRange e)
    (h : ∀ a, f (e a) = g (e a)) (x : B) : f x = g x :=
  hd.induction_on (p := fun y => f y = g y) x (isClosed_eq hf hg) h

run_cmd recordBoundary "CONTINUOUS_SLOT_TRANSPORT_AND_CLOSED_DENSE_EQUALITY"



private abbrev OpenCell : Set V :=
  {x | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi}
private abbrev ClosedCell : Set V :=
  {x | ∀ i : Fin 4, x.ofLp i ∈ Icc (-Real.pi) Real.pi}

private theorem isOpen_cell : IsOpen OpenCell := by
  have he : OpenCell = ⋂ i : Fin 4, (EuclideanSpace.proj (𝕜 := ℝ) i : V → ℝ) ⁻¹' Ioo (-Real.pi) Real.pi :=
    Set.ext fun x => by simp [OpenCell]
  rw [he]
  exact isOpen_iInter_of_finite (fun i => isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)

private theorem same_periodization_on_read_cells {C : Type*}
    [NormedAddCommGroup C] [NormedSpace ℝ C] [CompleteSpace C]
    (f : V → C) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ OpenCell) :
    ∃ φ : V → C, ContDiff ℝ ∞ φ ∧ (∀ n x, φ (x + lattice n) = φ x) ∧
      (∀ z : Torus, φ (physicalRead z) = f (physicalRead z)) ∧
      (∀ (i : Fin 4) (z : Torus), along φ (direction i) (physicalRead z) =
        along f (direction i) (physicalRead z)) ∧
      ∀ (i j : Fin 4) (z : Torus), along (along φ (direction j)) (direction i) (physicalRead z) =
        along (along f (direction j)) (direction i) (physicalRead z) := by
  obtain ⟨_,_,hClosed,hPer,_⟩ :=
    actual_compact_cell_and_periodic_tests_agree_near_the_same_physical_read
      C OpenCell isOpen_cell (Subset.rfl)
  obtain ⟨φ,hsφ,hPerφ,_,O,hO,hCell,hEq⟩ := hPer f hf hc hs
  exact ⟨φ,hsφ,hPerφ,(fun z => hEq (hCell (hClosed z))),
    (fun i z => derivative_congr_on hO hEq (direction i) (hCell (hClosed z))),
    fun i j z => derivative_congr_on hO (derivative_congr_on hO hEq (direction j))
      (direction i) (hCell (hClosed z))⟩

private theorem rank_zero_reconstruct_first (f : Fin 4 → Tensor) (w : V) :
    reconstruct f w (0 : Fin 0 → V) = ∑ i : Fin 4, w.ofLp i • f i (0 : Fin 0 → V) := by
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => V) ASDAdjoint.AdjointModel
    (0 : Fin 0 → V)
  change ev (reconstruct f w) = _
  simp only [reconstruct_apply, map_sum, map_smul]
  rfl

private theorem rank_zero_reconstruct_second (f : Fin 4 → Fin 4 → Tensor) (u v : V) :
    reconstruct (fun i => reconstruct (f i) v) u (0 : Fin 0 → V) =
      ∑ i : Fin 4, ∑ j : Fin 4, (u.ofLp i * v.ofLp j) • f i j (0 : Fin 0 → V) := by
  rw [rank_zero_reconstruct_first]
  simp only [rank_zero_reconstruct_first, Finset.smul_sum, smul_smul]

run_cmd recordBoundary "B1171_SAME_PERIODIZATION_WITH_ALL_READ_GERMS"


set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_actual_native_H2_enters_the_identical_affine_periodic_value_and_two_jet_graph : literalOriginalJudgment.{u} := by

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
  intro hGeom s Q hQ hQU X hX read hRead r ads x0 Laff hjac hvol hbox chi hChi hChiQ J0 D T hJ hD hT
  run_tac liftM (recordBoundary "SAME_PHYSICAL_CHART_AND_SUPPLIED_NATIVE_CORE_READ")
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let μ := S.measure
  let Aref := S.reference.val.val
  let Dref := S.nativeAdjoint
  let C := S.atlas.charts s
  let U := ASDGeometry.uniformizingSource G ν C.chart
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2
  let Native := ASDDomains.JetSpace μ 0 2
  let embed : Core → Native := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2
  let coord := affineCoord x0 Laff
  let chart := coord ∘ physicalRead
  let torPatch := chart ⁻¹' Q
  let μQ := (volume : Measure V).restrict Q
  let H := LH r
  let Local := JSlots (Lp Tensor 2 μQ)
  let w (i : Fin 4) := Laff (direction i)
  let mass := ((2 * Real.pi)^4)⁻¹ * |LinearMap.det Laff.toLinearEquiv.toLinearMap|⁻¹
  have hClosure : (X : Set Native) = closure (Set.range embed) := hX
  obtain ⟨entry, hd, hEntry⟩ := exact_core_dense X embed hClosure
  have hQbox : Q ⊆ coord '' {y : V | ∀ i : Fin 4, y.ofLp i ∈ Ioc (-Real.pi) Real.pi} := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := hbox hx
    exact ⟨v,(fun i => ⟨(hv i).1,(hv i).2.le⟩),rfl⟩
  obtain ⟨hEmb,hMp,_,_,_,ret,_,hRet,_,_,_,_,_,_,_⟩ :=
    actual_affine_return_and_read_preserve_the_same_restricted_weak_test_pairing
      (Color r) x0 Laff hjac hvol Q hQ hQbox
  have hm : 0 < mass :=
    mul_pos (inv_pos.mpr (pow_pos (mul_pos (by norm_num) Real.pi_pos) 4)) (inv_pos.mpr hjac)
  have hMap : MeasurePreserving chart (torusVolume.restrict torPatch)
      (ENNReal.ofReal mass • μQ) := hMp
  let retColor : BaseLp Q (Color r) →L[ℝ] H := ret
  let encode : Tensor →L[ℝ] Color r := rankZeroColor ads
  letI : NormedAddCommGroup Tensor := inferInstance
  letI : NormedSpace ℝ Tensor := inferInstance
  letI : NormedAddCommGroup (BaseLp Q Tensor) := inferInstance
  letI : NormedSpace ℝ (BaseLp Q Tensor) := inferInstance
  letI : NormedAddCommGroup H := inferInstance
  letI : NormedSpace ℝ H := inferInstance
  let post : BaseLp Q Tensor →L[ℝ] H :=
    postMeasure (A := Torus) (F := Tensor) (C := Color r) retColor encode
  have hPost {a : BaseLp Q Tensor} {f : V → Tensor}
      (hf : (fun y => a y) =ᵐ[μQ] f) :
      (fun z => post a z) =ᵐ[torusVolume] torPatch.indicator (encode ∘ f ∘ chart) :=
    postMeasure_read (A := Torus) (F := Tensor) (C := Color r)
      (ENNReal.ofReal_pos.mpr hm).ne' hMap retColor encode hRet hf
  let physical : X →L[ℝ] Local :=
    (cutoffSlots (F := Tensor) w hQ chi hChi).comp ((reframe w).comp read)
  let vals : X →L[ℝ] JSlots H := (mapSlots post).comp physical
  let v0 : X →L[ℝ] H := (projections H).1.comp vals
  let v1 (i : Fin 4) : X →L[ℝ] H := ((projections H).2.1 i).comp vals
  let v2 (i j : Fin 4) : X →L[ℝ] H := ((projections H).2.2 i j).comp vals
  let In : X →L[ℝ] H := v0 - ∑ i : Fin 4, v2 i i
  have inValue (x : X) : In x = (vals x).1 - ∑ i : Fin 4, (vals x).2.2 i i := by
    simp only [In, _root_.sub_apply, _root_.sum_apply]
    rfl
  run_tac liftM (recordBoundary "ACTUAL_B1174_HAAR_RETURN_AND_AFFINE_21_MAPS_TYPED")
  have hU : IsOpen U := C.uniformizing_open
  have hChiU : tsupport chi ⊆ U := hChiQ.trans hQU
  let coeHomeo : V ≃ₜ V := Laff.toHomeomorph.trans (Homeomorph.addLeft x0)
  let cellSupport := coord ⁻¹' Q
  have hCellCompact : IsCompact cellSupport := coeHomeo.isCompact_preimage.mpr hQ
  have hCellBox : cellSupport ⊆ OpenCell := by
    intro x hx
    obtain ⟨y,hy,he⟩ := hbox hx
    have e : y = x := coeHomeo.injective he
    exact e ▸ hy
  have smoothJets (a : Core) :
      ∃ φ : V → Color r, ContDiff ℝ ∞ φ ∧ (∀ n x, φ (x + lattice n) = φ x) ∧
        (fun z => (vals (entry a)).1 z) =ᵐ[torusVolume] φ ∘ physicalRead ∧
        (∀ i, (fun z => (vals (entry a)).2.1 i z) =ᵐ[torusVolume]
          along φ (direction i) ∘ physicalRead) ∧
        ∀ i j, (fun z => (vals (entry a)).2.2 i j z) =ᵐ[torusVolume]
          along (along φ (direction j)) (direction i) ∘ physicalRead := by
    obtain ⟨lift, hLift, hReadLift, _⟩ := a.property s
    let crop : V → Tensor := cutBy U chi lift
    have hCrop : ContDiff ℝ ∞ crop := cutBy_smooth hU hChi hChiU hLift
    have hCropSupp : tsupport crop ⊆ Q := by
      change tsupport (cutBy U chi lift) ⊆ Q
      rw [cutBy_eq_product hChiU lift]
      exact support_cutoff hQ hChiQ lift
    have hRead0 : measuredDirections direction μQ lift (read (entry a)) :=
      hRead a (entry a) (hEntry a) lift hLift hReadLift
    have hCut : measuredDirections w μQ crop (physical (entry a)) := by
      change measuredDirections w μQ (cutBy U chi lift) (physical (entry a))
      rw [cutBy_eq_product hChiU lift]
      exact cutoffSlots_on_measured_jet w hQ hQU hU hChi hLift
        (reframe_measured hQ hQU hU hLift hRead0 w)
    let ψ : V → Color r := encode ∘ crop ∘ coord
    have hψ : ContDiff ℝ ∞ ψ := encode.contDiff.comp (hCrop.comp (affine_smooth x0 Laff))
    have hSupp : tsupport ψ ⊆ cellSupport := by
      apply closure_minimal _ hCellCompact.isClosed
      intro x hx
      by_contra hOut
      have hOff : coord x ∉ tsupport crop := fun hy => hOut (hCropSupp hy)
      have hz : crop (coord x) = 0 := by
        by_contra hn
        exact hOff (subset_closure hn)
      exact hx (show ψ x = 0 by change encode (crop (coord x)) = 0; rw [hz,map_zero])
    have hCompact : HasCompactSupport ψ := hCellCompact.of_isClosed_subset (isClosed_tsupport ψ) hSupp
    obtain ⟨φ,hφ,hper,hρ0,hρ1,hρ2⟩ := same_periodization_on_read_cells ψ hψ hCompact (hSupp.trans hCellBox)
    have hz := derivatives_zero_off_support hCellCompact.isClosed hSupp
    have h1 (i : Fin 4) : along ψ (direction i) = encode ∘ along crop (w i) ∘ coord :=
      smooth_affine_first hCrop encode x0 Laff (direction i)
    have h2 (i j : Fin 4) : along (along ψ (direction j)) (direction i) =
        encode ∘ along (along crop (w j)) (w i) ∘ coord :=
      smooth_affine_second hCrop encode x0 Laff (direction i) (direction j)
    refine ⟨φ,hφ,hper,?_,?_,?_⟩
    · change (fun z => post (physical (entry a)).1 z) =ᵐ[torusVolume] _
      refine (hPost hCut.1).trans ?_
      change torPatch.indicator (ψ ∘ physicalRead) =ᵐ[torusVolume] φ ∘ physicalRead
      have full : torPatch.indicator (ψ ∘ physicalRead) = ψ ∘ physicalRead :=
        indicator_eq_full (s := torPatch) (u := ψ ∘ physicalRead) (fun z hzout =>
          hz.1 (show physicalRead z ∈ cellSupportᶜ from hzout))
      rw [full]
      exact Filter.Eventually.of_forall fun z => (hρ0 z).symm
    · intro i
      change (fun z => post ((physical (entry a)).2.1 i) z) =ᵐ[torusVolume] _
      refine (hPost (hCut.2.1 i)).trans ?_
      change torPatch.indicator ((encode ∘ along crop (w i) ∘ coord) ∘ physicalRead) =ᵐ[torusVolume] _
      have full : torPatch.indicator (along ψ (direction i) ∘ physicalRead) =
          along ψ (direction i) ∘ physicalRead :=
        indicator_eq_full (s := torPatch) (u := along ψ (direction i) ∘ physicalRead) (fun z hzout =>
          hz.2.1 (direction i) (show physicalRead z ∈ cellSupportᶜ from hzout))
      rw [← h1 i,full]
      exact Filter.Eventually.of_forall fun z => (hρ1 i z).symm
    · intro i j
      change (fun z => post ((physical (entry a)).2.2 i j) z) =ᵐ[torusVolume] _
      refine (hPost (hCut.2.2 i j)).trans ?_
      change torPatch.indicator ((encode ∘ along (along crop (w j)) (w i) ∘ coord) ∘ physicalRead)
        =ᵐ[torusVolume] _
      have full : torPatch.indicator (along (along ψ (direction j)) (direction i) ∘ physicalRead) =
          along (along ψ (direction j)) (direction i) ∘ physicalRead :=
        indicator_eq_full (s := torPatch) (u := along (along ψ (direction j)) (direction i) ∘ physicalRead)
          (fun z hzout => hz.2.2 (direction i) (direction j) (show physicalRead z ∈ cellSupportᶜ from hzout))
      rw [← h2 i j,full]
      exact Filter.Eventually.of_forall fun z => (hρ2 i j z).symm
  run_tac liftM (recordBoundary "SAME_SMOOTH_CORE_HAS_ITS_ONE_PERIODIC_VALUE_AND_TWO_DERIVATIVES")
  have graphCore (a : Core) :
      J0 (In (entry a)) = (vals (entry a)).1 ∧
      (∀ i, D i (In (entry a)) = (vals (entry a)).2.1 i) ∧
      ∀ i j, T i j (In (entry a)) = (vals (entry a)).2.2 i j := by
    obtain ⟨φ,hφ,hper,h0,h1,h2⟩ := smoothJets a
    rw [inValue]
    exact periodic_cut_jet_in_same_graph J0 D T hJ hD hT φ hφ hper (vals (entry a)) h0 h1 h2
  have graph0 (x : X) : J0 (In x) = v0 x :=
    dense_continuous_eq _ _ (J0.continuous.comp In.continuous) v0.continuous entry hd
      (fun a => (graphCore a).1) x
  have graph1 (i : Fin 4) (x : X) : D i (In x) = v1 i x :=
    dense_continuous_eq _ _ ((D i).continuous.comp In.continuous) (v1 i).continuous entry hd
      (fun a => (graphCore a).2.1 i) x
  have graph2 (i j : Fin 4) (x : X) : T i j (In x) = v2 i j x :=
    dense_continuous_eq _ _ ((T i j).continuous.comp In.continuous) (v2 i j).continuous entry hd
      (fun a => (graphCore a).2.2 i j) x
  run_tac liftM (recordBoundary "ACTUAL_PERIODIC_GRAPH_EQUALITIES_ON_THE_SAME_NATIVE_COMPLETION")
  refine ⟨In,?_⟩
  intro x
  let raw0 : V → Tensor := fun z => (read x).1 z
  let raw1 (i : Fin 4) : V → Tensor := fun z =>
    reconstruct (fun k => (read x).2.1 k z) (w i)
  let raw2 (i j : Fin 4) : V → Tensor := fun z =>
    reconstruct (fun k => reconstruct (fun l => (read x).2.2 k l z) (w j)) (w i)
  have rawRead1 (i : Fin 4) : (fun y => (reframe w (read x)).2.1 i y) =ᵐ[μQ] raw1 i :=
    reframe_first_ae (read x) w i _ (fun _ => EventuallyEq.rfl)
  have rawRead2 (i j : Fin 4) : (fun y => (reframe w (read x)).2.2 i j y) =ᵐ[μQ] raw2 i j :=
    reframe_second_ae (read x) w i j _ (fun _ _ => EventuallyEq.rfl)
  have hp := cutoffSlots_formula w hQ hChi (reframe w (read x)) raw0 raw1 raw2
    EventuallyEq.rfl rawRead1 rawRead2
  refine ⟨?_,?_,?_⟩
  · rw [graph0]
    change (fun z => post (physical x).1 z) =ᵐ[torusVolume] torPatch.indicator _
    refine (hPost hp.1).trans (EventuallyEq.of_eq ?_)
    apply congrArg (fun f : Torus → Color r => torPatch.indicator f)
    funext z
    rfl
  · intro i
    rw [graph1]
    change (fun z => post ((physical x).2.1 i) z) =ᵐ[torusVolume] torPatch.indicator _
    refine (hPost (hp.2.1 i)).trans (EventuallyEq.of_eq ?_)
    apply congrArg (fun f : Torus → Color r => torPatch.indicator f)
    funext z
    change rankZeroColor ads (chi (chart z) • raw1 i (chart z) +
      along chi (w i) (chart z) • raw0 (chart z)) = _
    simp only [rankZeroColor_value, raw0, raw1, _root_.add_apply, _root_.smul_apply,
      rank_zero_reconstruct_first]
    rfl
  · intro i j
    rw [graph2]
    change (fun z => post ((physical x).2.2 i j) z) =ᵐ[torusVolume] torPatch.indicator _
    refine (hPost (hp.2.2 i j)).trans (EventuallyEq.of_eq ?_)
    apply congrArg (fun f : Torus → Color r => torPatch.indicator f)
    funext z
    change rankZeroColor ads (chi (chart z) • raw2 i j (chart z) +
      along chi (w i) (chart z) • raw1 j (chart z) +
      (along chi (w j) (chart z) • raw1 i (chart z) +
        along (along chi (w j)) (w i) (chart z) • raw0 (chart z))) = _
    have valueSecond : raw2 i j (chart z) (0 : Fin 0 → V) =
        ∑ k : Fin 4, ∑ l : Fin 4, ((w i).ofLp k * (w j).ofLp l) •
          (read x).2.2 k l (chart z) (0 : Fin 0 → V) :=
      rank_zero_reconstruct_second (fun k l => (read x).2.2 k l (chart z)) (w i) (w j)
    simp only [rankZeroColor_value, _root_.add_apply, _root_.smul_apply]
    rw [valueSecond]
    simp only [raw0, raw1, rank_zero_reconstruct_first]
    rfl
  run_tac liftM (recordBoundary "LITERAL_AFFINE_PERIODIC_VALUE_GRADIENT_AND_HESSIAN")


run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_actual_native_H2_enters_the_identical_affine_periodic_value_and_two_jet_graph

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeH2EntersTheSameAffinePeriodicJetGraph
