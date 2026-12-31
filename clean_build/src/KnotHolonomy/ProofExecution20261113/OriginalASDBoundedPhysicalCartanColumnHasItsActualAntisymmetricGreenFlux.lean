import KnotHolonomy.ProofExecution20261113.OriginalASDActualCartanColumnHasItsAntisymmetricFullAxisGreenFlux
import KnotHolonomy.ProofExecution20261113.OriginalAmbientCutoffTestOfBoundedSmoothScalarHasActualCoreApproximants
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarGreenPassesBothActualJetsToItsCutoff

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDBoundedPhysicalCartanColumnHasItsActualAntisymmetricGreenFlux

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1376:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_3754d59cbf06_B1376_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

elab "green1376% " key:str : term => do
  let root := Lean.Name.num
    ("_private.KnotHolonomy.ProofExecution20261113.OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff".toName) 0
  let ns := ((root.str "KnotHolonomy").str "ProofExecution20261113").str
    "OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff"
  Lean.Meta.mkConstWithFreshMVarLevels (ns.str key.getString)

elab "cutoff1376% " key:str : term => do
  let root := Lean.Name.num
    ("_private.KnotHolonomy.ProofExecution20261113.OriginalASDAmbientScalarCutoffsGiveTheirFullAxisGreenTests".toName) 0
  let ns := ((root.str "KnotHolonomy").str "ProofExecution20261113").str
    "OriginalASDAmbientScalarCutoffsGiveTheirFullAxisGreenTests"
  Lean.Meta.mkConstWithFreshMVarLevels (ns.str key.getString)

elab "pairing1376% " key:str : term => do
  let root := Lean.Name.num
    ("_private.KnotHolonomy.ProofExecution20261113.OriginalASDScalarGreenPassesBothActualJetsToItsCutoff".toName) 0
  let ns := ((root.str "KnotHolonomy").str "ProofExecution20261113").str
    "OriginalASDScalarGreenPassesBothActualJetsToItsCutoff"
  Lean.Meta.mkConstWithFreshMVarLevels (ns.str key.getString)

private theorem compact_weighted_inner
    {P F : Type*} [MeasurableSpace P] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (μ : Measure P) (s : Set P) (hs : MeasurableSet s)
    (w : P → ℝ) (hw : AEStronglyMeasurable w (μ.restrict s))
    (hb : ∀ p, ‖w p‖ ≤ 1) (hz : ∀ p ∉ s, w p = 0) (f g : P → F)
    (hf : MemLp f 2 (μ.restrict s)) (hg : MemLp g 2 (μ.restrict s)) :
    Integrable (fun p => w p * inner ℝ (f p) (g p)) μ := by
  have hscaled := (cutoff1376% "memLp_bounded_real_smul") hw hb hf
  have hI := ((green1376% "l2_inner_integral") (μ.restrict s) (fun p => w p • f p) g hscaled hg).1
  have hLocal : Integrable (fun p => w p * inner ℝ (f p) (g p)) (μ.restrict s) := by
    simpa only [real_inner_smul_left] using hI
  exact ((green1376% "integrable_and_integral_of_zero_outside") μ s hs _
    (fun p hp => by rw [hz p hp,zero_mul]) hLocal).1

run_cmd recordBoundary "SAME_COMPACTLY_WEIGHTED_L2_PAIRING_HELPERS"

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_bounded_physical_cartan_column_has_the_actual_signed_full_axis_green_flux :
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
  let E := S.bundle;
  let J := S.adjoint;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  let fixedTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
  S.GeometryConditions →
  ∀ (A : ASDConfiguration.SmoothSU2Connection E)
    (DA : ASDAdjoint.NativeAdjointConnection E J A.val.val),
    let Core := ASDDomains.OrbifoldCore E J S.atlas g μ A.val.val DA 0 1;
    let ad := ASDAdjoint.AdjointModel;
    let β := ASDDomains.coefficientBasis;
    let r := ASDDomains.coefficientDimension;
    let iso := originalScalarGradientCoefficientIsometry r;
    let ambient := fun p : P => (p.val : Completion.Ambient disk);
    let zero := fun (T : ASDAdjoint.CovariantTensor E 0) =>
      CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) T (0 : ℕ);
    let grad := fun (T : ASDAdjoint.CovariantTensor E 0) (p : P) =>
      iso (CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) T (1 : ℕ) p);
    ∀ (χA : Completion.Ambient disk → ℝ),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χA → HasCompactSupport χA →
      (∀ s : Completion.Surface disk,
        ContDiffOn ℝ ∞
          (χA ∘ ASDGeometry.uniformizingMap G ν (S.atlas.charts s).chart)
          (ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart)) →
      let χ : P → ℝ := fun q => χA (ambient q);
      let K := tsupport χA;
      let μK := μ.restrict (ambient ⁻¹' K);
      let dχ := fun (i : Fin 4) (q : P) =>
        mvfderiv (𝓡 4) χ q (CovariantSobolev.metricFrame g q i);
      (∀ q, 0 ≤ χ q ∧ χ q ≤ 1) →
      (∀ i, AEStronglyMeasurable (dχ i) μK) →
      (∃ B : ℝ, 0 ≤ B ∧ ∀ i q, |dχ i q| ≤ B) →
      let Tensor := ASDAdjoint.CovariantTensor E 0;
      let Δ := scalarNativeDeltaCore E J g A.val.val DA;
      let cut := fun (T : Tensor) (p : P) => iso (WithLp.toLp 2
        (fun i : CovariantSobolev.JetIndex (n := 4) (r := r) 0 1 =>
          dχ (i.1 ⟨0, by decide⟩) p * zero T p ((fun j => Fin.elim0 j), i.2)));
      ∀ (v cR : Tensor),
        CovariantSobolev.SmoothTensor ad v → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 v →
        CovariantSobolev.SmoothTensor ad cR →
        (∃ B : ℝ, 0 ≤ B ∧ ∀ q : P, ambient q ∈ K → ‖cR q 0‖ ≤ B) →
        (∀ᵐ q : P ∂μ, Δ v q 0 = 0) →
        (∀ T ∈ ({v,cR} : Set Tensor),
          MemLp (zero T) 2 μK ∧ MemLp (grad T) 2 μK ∧ MemLp (zero (Δ T)) 2 μK) →
        let pair := fun q : P => (χ q)^2 * inner ℝ (v q 0) (Δ cR q 0);
        let fp := fun q : P => χ q * inner ℝ (grad cR q) (cut v q);
        let fd := fun q : P => χ q * inner ℝ (grad v q) (cut cR q);
        Integrable pair μ ∧ Integrable fp μ ∧ Integrable fd μ ∧
        (∫ q : P, pair q ∂μ) = 2 * ((∫ q : P, fp q ∂μ) - ∫ q : P, fd q ∂μ)
:= by
  classical
  intro Kk disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g μ Tan TanMap fixedTan hTan hGeom A DA Core ad β r iso ambient zero grad
    χA hχA hComp hPull χ K μK dχ hBound hdMeas hB Tensor Δ cut
    v cR hv hvOrb hcR hcRBound hHarm hLocal pair fp fd
  have hvK := hLocal v (by simp)
  have hcK := hLocal cR (by simp)
  obtain ⟨Wv,hWv,hWvComp⟩ :=
    OriginalASDAmbientScalarCutoffsGiveTheirFullAxisGreenTests.the_actual_ambient_scalar_cutoff_squared_is_an_original_compact_full_axis_test
      S A DA χA hχA hComp hPull hBound hdMeas hB v hv hvOrb hvK.1 hvK.2.1
  let s : Set P := ambient ⁻¹' K
  have hsClosed : IsClosed s := isClosed_closure.preimage continuous_subtype_val
  have hs : MeasurableSet s := hsClosed.measurableSet
  have hχZero (p : P) (hp : p ∉ s) : χ p = 0 := by
    change χA (ambient p) = 0
    change ambient p ∉ tsupport χA at hp
    exact image_eq_zero_of_notMem_tsupport hp
  have hClosure (T : Tensor) (W : Core) (hW : W.val.val = fun p => (χ p)^2 • T p) :
      closure (ambient '' {p : P | W.val.val p 0 ≠ 0}) ⊆ K := by
    apply closure_minimal _ isClosed_closure
    rintro _ ⟨p,hp,rfl⟩
    by_contra h
    apply hp
    rw [hW]
    change (χ p)^2 • T p 0 = 0
    simp only [hχZero p h,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_smul]
  have hMeasSub (T : Tensor) (W : Core) (hW : W.val.val = fun p => (χ p)^2 • T p) :
      μ.restrict (ambient ⁻¹' closure (ambient '' {p : P | W.val.val p 0 ≠ 0})) ≤ μK :=
    Measure.restrict_mono (Set.preimage_mono (hClosure T W hW)) le_rfl
  have hWvMeas := hMeasSub v Wv hWv
  obtain ⟨hPairC,_hEnergyC,hGreenC,_hSelfC⟩ :=
    OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff.the_same_original_compact_orbifold_test_has_green_pairing_and_the_exact_cutoff_flux
      S hTan hGeom A DA cR Wv hcR hWvComp
      (hcK.2.2.mono_measure hWvMeas) (hcK.2.1.mono_measure hWvMeas)
  run_tac liftM (recordBoundary "SAME_COMPACT_FULL_AXIS_HARMONIC_TEST_AND_CARTAN_GREEN_PAIR")
  have hInclusion : ContMDiff (𝓡 4) (𝓡 4) ∞ ambient :=
    contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen)
  have hχ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ := hχA.comp hInclusion
  let χ₂ : P → ℝ := fun p => (χ p)^2
  have hχ₂ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ₂ := hχ.pow 2
  let first (T : Tensor) := CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) T 1
  have hGradProduct (T : Tensor) (hT : CovariantSobolev.SmoothTensor ad T) (p : P) :
      grad (fun q => χ₂ q • T q) p = χ₂ p • grad T p + (2*χ p) • cut T p := by
    let U : Tensor := fun q => χ₂ q • T q
    have hSect := original_smooth_scalar_tensor_has_smooth_native_section E J T hT
    have hNative (q : P) (w : TangentSpace (𝓡 4) q) :
        DA.val (fun z => U z 0) q w =
          χ₂ q • DA.val (fun z => T z 0) q w +
            (2*χ q*mvfderiv (𝓡 4) χ q w) • T q 0 := by
      have hD := DA.val.isCovariantDerivativeOnUniv.leibniz
        ((hSect q).mdifferentiableAt (by simp)) (hχ₂.mdifferentiableAt (x := q) (by simp))
      have hL := DFunLike.congr_fun hD w
      have hU0 : (fun z => U z 0) = χ₂ • (fun z => T z 0) := rfl
      rw [hU0]
      exact hL.trans (congrArg (fun a : ℝ => χ₂ q • DA.val (fun z => T z 0) q w + a • T q 0)
        ((green1376% "same_smooth_scalar_square_differential") χ hχ q w))
    let k := WithLp.toLp 2
      (fun i : CovariantSobolev.JetIndex (n := 4) (r := r) 0 1 =>
        dχ (i.1 ⟨0,by decide⟩) p * zero T p ((fun j => Fin.elim0 j),i.2))
    have hProduct : first U p = χ₂ p • first T p + (2*χ p) • k := by
      apply PiLp.ext
      intro i
      let w := CovariantSobolev.metricFrame g p (i.1 ⟨0,by decide⟩)
      let F := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad p β
      have hC := ((green1376% "actual_scalar_zero_and_first_jet_coordinates") E J g DA.val T p).1
      have hZ : zero T p ((fun j => Fin.elim0 j),i.2) = F (T p 0) i.2 :=
        congrArg (fun (a : CovariantSobolev.JetValue (n := 4) (r := r) 0 0) =>
          a ((fun j => Fin.elim0 j),i.2)) hC
      have hT' := ((green1376% "actual_scalar_zero_and_first_jet_coordinates") E J g DA.val T p).2 i
      have hU' := ((green1376% "actual_scalar_zero_and_first_jet_coordinates") E J g DA.val U p).2 i
      have hP := congrArg (fun x => F x i.2) (hNative p w)
      change first T p i = F (DA.val (fun q => T q 0) p w) i.2 at hT'
      change first U p i = F (DA.val (fun q => U q 0) p w) i.2 at hU'
      rw [PiLp.add_apply,PiLp.smul_apply,PiLp.smul_apply,hT',hU']
      have hk : k i = mvfderiv (𝓡 4) χ p w * F (T p 0) i.2 :=
        congrArg (fun a => mvfderiv (𝓡 4) χ p w * a) hZ
      rw [hk]
      simp only [map_smul,map_add,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at hP ⊢
      exact hP.trans (by ring)
    exact (congrArg iso hProduct).trans (by rw [map_add,map_smul,map_smul])
  run_tac liftM (recordBoundary "LITERAL_CUTOFF_PRODUCT_FOR_BOTH_ACTUAL_CFC_GRADIENTS")
  obtain ⟨B,_hBpos,hB⟩ := hB
  have hCutK (T : Tensor) (hZ : MemLp (zero T) 2 μK) : MemLp (cut T) 2 μK := by
    let I := CovariantSobolev.JetIndex (n := 4) (r := r) 0 1
    let I₀ := CovariantSobolev.JetIndex (n := 4) (r := r) 0 0
    let normalProduct (i : I) (p : P) := dχ (i.1 ⟨0,by decide⟩) p *
      zero T p ((fun j => Fin.elim0 j),i.2)
    have hC : MemLp (fun p => (WithLp.toLp 2 (fun i : I => normalProduct i p) :
        EuclideanSpace ℝ I)) 2 μK := by
      apply (cutoff1376% "memLp_euclidean_coordinates")
      intro i
      let read : EuclideanSpace ℝ I₀ →L[ℝ] ℝ :=
        PiLp.proj (𝕜 := ℝ) 2 (fun _ : I₀ => ℝ) ((fun j => Fin.elim0 j),i.2)
      exact (cutoff1376% "memLp_bounded_real_smul") (hdMeas (i.1 ⟨0,by decide⟩))
        (fun p => hB (i.1 ⟨0,by decide⟩) p) (read.comp_memLp' hZ)
    exact iso.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' hC
  have hχMeas : AEStronglyMeasurable χ μK := hχ.continuous.aestronglyMeasurable
  have hχ₂Meas : AEStronglyMeasurable χ₂ μK := hχ₂.continuous.aestronglyMeasurable
  have hχNorm (p : P) : ‖χ p‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hBound p).1]
    exact (hBound p).2
  have hχ₂Norm (p : P) : ‖χ₂ p‖ ≤ 1 := by
    change |(χ p)^2| ≤ 1
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [(hBound p).1,(hBound p).2]
  let ec (p : P) := χ₂ p * inner ℝ (grad cR p) (grad v p)
  have hEC : Integrable ec μ :=
    compact_weighted_inner μ s hs χ₂ hχ₂Meas hχ₂Norm
      (fun p hp => by simp [χ₂,hχZero p hp]) (grad cR) (grad v) hcK.2.1 hvK.2.1
  have hFP : Integrable fp μ :=
    compact_weighted_inner μ s hs χ hχMeas hχNorm hχZero
      (grad cR) (cut v) hcK.2.1 (hCutK v hvK.1)
  have hFD : Integrable fd μ :=
    compact_weighted_inner μ s hs χ hχMeas hχNorm hχZero
      (grad v) (cut cR) hvK.2.1 (hCutK cR hcK.1)
  have hPair : (fun p : P => inner ℝ (Δ cR p 0) (Wv.val.val p 0)) = pair := by
    funext p
    change inner ℝ (Δ cR p 0) (Wv.val.val p 0) = (χ p)^2 * inner ℝ (v p 0) (Δ cR p 0)
    rw [hWv]
    change inner ℝ (Δ cR p 0) ((χ p)^2 • v p 0) = _
    rw [real_inner_smul_right,real_inner_comm (v p 0) (Δ cR p 0)]
  have hIntPair : Integrable pair μ := hPair ▸ hPairC
  have hEnergyCP : (fun p : P => inner ℝ (grad cR p) (grad Wv.val.val p)) =
      fun p => ec p + 2 * fp p := by
    funext p
    rw [hWv,hGradProduct v hv p,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    dsimp only [ec,fp]
    ring
  let U : Tensor := fun p => χ₂ p • cR p
  obtain ⟨hUs,_,hGradU,W,hK_W,_,_,hConv⟩ :=
    OriginalAmbientCutoffTestOfBoundedSmoothScalarHasActualCoreApproximants.the_same_locally_bounded_native_scalar_cutoff_has_both_actual_deleted_axis_core_jet_limits
      S hTan hGeom A DA χA hχA hComp hBound ⟨B,_hBpos,hB⟩ cR hcR hcRBound hcK.1 hcK.2.1
  have hTest (n : ℕ) : (∫ p : P, inner ℝ (grad v p) (grad (W n).val.val p) ∂μ) = 0 := by
    have hRestrict :
        μ.restrict (ambient ⁻¹' closure (ambient '' {p : P | (W n).val.val p 0 ≠ 0})) ≤ μK :=
      Measure.restrict_mono (Set.preimage_mono (hK_W n).2.1) le_rfl
    have hGreen :=
      (OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff.the_same_original_compact_orbifold_test_has_green_pairing_and_the_exact_cutoff_flux
        S hTan hGeom A DA v (W n) hv (hK_W n).1
        (hvK.2.2.mono_measure hRestrict) (hvK.2.1.mono_measure hRestrict)).2.2.1
    refine hGreen.symm.trans ?_
    calc
      _ = ∫ _ : P, (0 : ℝ) ∂μ := integral_congr_ae (by
        filter_upwards [hHarm] with p hp
        change inner ℝ (Δ v p 0) ((W n).val.val p 0) = 0
        rw [hp,inner_zero_left])
      _ = 0 := integral_zero P ℝ
  run_tac liftM (recordBoundary "ACTUAL_DELETED_AXIS_CORE_TESTS_HAVE_ZERO_PAIRING_WITH_HARMONIC_V")
  let localGrad := s.indicator (grad v)
  have hLocalGrad : MemLp localGrad 2 μ :=
    (memLp_indicator_iff_restrict hs).mpr hvK.2.1
  have hGradW (n : ℕ) : MemLp (grad (W n).val.val) 2 μ :=
    ((W n).val.property.2 (1 : Fin 2)).continuousLinearMap_comp
      iso.toContinuousLinearEquiv.toContinuousLinearMap
  have hGradZero (T : Tensor) (hT : CovariantSobolev.SmoothTensor ad T)
      (hOff : ∀ p : P, p ∉ s → T p 0 = 0) (p : P) (hp : p ∉ s) :
      grad T p = 0 := by
    have hgerm : ∀ᶠ q in 𝓝 p, T q 0 = 0 := by
      filter_upwards [hsClosed.isOpen_compl.mem_nhds hp] with q hq
      exact hOff q hq
    have hJet := (green1376% "actual_first_jet_zero_on_zero_germ")
      E J g A.val.val DA T hT p hgerm
    exact (congrArg iso hJet).trans (map_zero iso)
  have hSuppU (p : P) (hp : p ∉ s) : grad U p = 0 := by
    apply hGradZero U hUs _ p hp
    intro q hq
    change (χ q)^2 • cR q 0 = 0
    simp only [hχZero q hq,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_smul]
  have hSuppW (n : ℕ) (p : P) (hp : p ∉ s) : grad (W n).val.val p = 0 := by
    apply hGradZero (W n).val.val (W n).val.property.1 _ p hp
    intro q hq
    by_contra h
    exact hq ((hK_W n).2.1 (subset_closure ⟨q,h,rfl⟩))
  have hPairSame (T : Tensor) (hOff : ∀ p : P, p ∉ s → grad T p = 0) :
      (fun p : P => inner ℝ (localGrad p) (grad T p)) =
        fun p : P => inner ℝ (grad v p) (grad T p) := by
    funext p
    by_cases hp : p ∈ s
    · simp only [localGrad,Set.indicator_of_mem hp]
    · simp only [hOff p hp,inner_zero_right]
  have hLimit := ((pairing1376% "actual_L2_pairing_tends_to_limit") μ localGrad (grad U)
    (fun n => grad (W n).val.val) hLocalGrad hGradU hGradW hConv).2
  have hConst : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop
      (𝓝 (∫ p : P, inner ℝ (localGrad p) (grad U p) ∂μ)) :=
    hLimit.congr' (Eventually.of_forall fun n => by
      change (∫ p : P, inner ℝ (localGrad p) (grad (W n).val.val p) ∂μ) = 0
      rw [hPairSame (W n).val.val (hSuppW n),hTest n])
  have hGreenV : (∫ p : P, inner ℝ (grad v p) (grad U p) ∂μ) = 0 := by
    rw [← hPairSame U hSuppU]
    exact tendsto_nhds_unique hConst tendsto_const_nhds
  run_tac liftM (recordBoundary "SAME_LOCAL_HARMONIC_GRADIENT_PAIRS_WITH_THE_ACTUAL_CUTOFF_LIMIT")
  have hEnergyVP : (fun p : P => inner ℝ (grad v p) (grad U p)) =
      fun p => ec p + 2 * fd p := by
    funext p
    change inner ℝ (grad v p) (grad (fun q => χ₂ q • cR q) p) = _
    rw [hGradProduct cR hcR p,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    dsimp only [ec,fd]
    rw [real_inner_comm (grad cR p) (grad v p)]
    ring
  have hFinalC : (∫ p : P, pair p ∂μ) = (∫ p : P, ec p ∂μ) + 2 * (∫ p : P, fp p ∂μ) := by
    change (∫ p : P, inner ℝ (Δ cR p 0) (Wv.val.val p 0) ∂μ) =
      ∫ p : P, inner ℝ (grad cR p) (grad Wv.val.val p) ∂μ at hGreenC
    rw [hPair,hEnergyCP,integral_add hEC (hFP.const_mul 2),integral_const_mul] at hGreenC
    exact hGreenC
  have hFinalV : 0 = (∫ p : P, ec p ∂μ) + 2 * (∫ p : P, fd p ∂μ) := by
    rw [hEnergyVP,integral_add hEC (hFD.const_mul 2),integral_const_mul] at hGreenV
    exact hGreenV.symm
  refine ⟨hIntPair,hFP,hFD,?_⟩
  linarith [hFinalC,hFinalV]

run_cmd recordBoundary "ACTUAL_BOUNDED_CARTAN_SIGNED_GREEN_FLUX_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDBoundedPhysicalCartanColumnHasItsActualAntisymmetricGreenFlux
