import KnotHolonomy.ProofExecution20261113.OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff
import KnotHolonomy.ProofExecution20261113.OriginalASDAmbientScalarCutoffsGiveTheirFullAxisGreenTests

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualCartanColumnHasItsAntisymmetricFullAxisGreenFlux

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1359:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_447f73a89751_B1359_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

elab "green1359% " key:str : term => do
  let root := Lean.Name.num
    ("_private.KnotHolonomy.ProofExecution20261113.OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff".toName) 0
  let ns := ((root.str "KnotHolonomy").str "ProofExecution20261113").str
    "OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff"
  Lean.Meta.mkConstWithFreshMVarLevels (ns.str key.getString)

elab "cutoff1359% " key:str : term => do
  let root := Lean.Name.num
    ("_private.KnotHolonomy.ProofExecution20261113.OriginalASDAmbientScalarCutoffsGiveTheirFullAxisGreenTests".toName) 0
  let ns := ((root.str "KnotHolonomy").str "ProofExecution20261113").str
    "OriginalASDAmbientScalarCutoffsGiveTheirFullAxisGreenTests"
  Lean.Meta.mkConstWithFreshMVarLevels (ns.str key.getString)

private theorem compact_weighted_inner
    {P F : Type*} [MeasurableSpace P] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (μ : Measure P) (s : Set P) (hs : MeasurableSet s)
    (w : P → ℝ) (hw : AEStronglyMeasurable w (μ.restrict s))
    (hb : ∀ p, ‖w p‖ ≤ 1) (hz : ∀ p ∉ s, w p = 0) (f g : P → F)
    (hf : MemLp f 2 (μ.restrict s)) (hg : MemLp g 2 (μ.restrict s)) :
    Integrable (fun p => w p * inner ℝ (f p) (g p)) μ := by
  have hscaled := (cutoff1359% "memLp_bounded_real_smul") hw hb hf
  have hI := ((green1359% "l2_inner_integral") (μ.restrict s) (fun p => w p • f p) g hscaled hg).1
  have hLocal : Integrable (fun p => w p * inner ℝ (f p) (g p)) (μ.restrict s) := by
    simpa only [real_inner_smul_left] using hI
  exact ((green1359% "integrable_and_integral_of_zero_outside") μ s hs _
    (fun p hp => by rw [hz p hp,zero_mul]) hLocal).1

run_cmd recordBoundary "SAME_COMPACTLY_WEIGHTED_L2_PAIRING_HELPERS"

set_option linter.style.haveILetI false in
theorem the_same_cutoff_actual_cartan_pairing_is_the_signed_full_axis_green_flux :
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
        CovariantSobolev.SmoothTensor ad cR → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 cR →
        (∀ᵐ q : P ∂μ, Δ v q 0 = 0) →
        (∀ T ∈ ({v,cR} : Set Tensor),
          MemLp (zero T) 2 μK ∧ MemLp (grad T) 2 μK ∧ MemLp (zero (Δ T)) 2 μK) →
        let pair := fun q : P => (χ q)^2 * inner ℝ (v q 0) (Δ cR q 0);
        let fp := fun q : P => χ q * inner ℝ (grad cR q) (cut v q);
        let fd := fun q : P => χ q * inner ℝ (grad v q) (cut cR q);
        Integrable pair μ ∧ Integrable fp μ ∧ Integrable fd μ ∧
        (∫ q : P, pair q ∂μ) = 2 * ((∫ q : P, fp q ∂μ) - ∫ q : P, fd q ∂μ) := by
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
    v cR hv hvOrb hcR hcROrb hHarm hLocal pair fp fd
  have hvK := hLocal v (by simp)
  have hcK := hLocal cR (by simp)
  obtain ⟨Wv,hWv,hWvComp⟩ :=
    OriginalASDAmbientScalarCutoffsGiveTheirFullAxisGreenTests.the_actual_ambient_scalar_cutoff_squared_is_an_original_compact_full_axis_test
      S A DA χA hχA hComp hPull hBound hdMeas hB v hv hvOrb hvK.1 hvK.2.1
  obtain ⟨Wc,hWc,hWcComp⟩ :=
    OriginalASDAmbientScalarCutoffsGiveTheirFullAxisGreenTests.the_actual_ambient_scalar_cutoff_squared_is_an_original_compact_full_axis_test
      S A DA χA hχA hComp hPull hBound hdMeas hB cR hcR hcROrb hcK.1 hcK.2.1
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
  have hWcMeas := hMeasSub cR Wc hWc
  obtain ⟨hPairC,_hEnergyC,hGreenC,_hSelfC⟩ :=
    OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff.the_same_original_compact_orbifold_test_has_green_pairing_and_the_exact_cutoff_flux
      S hTan hGeom A DA cR Wv hcR hWvComp
      (hcK.2.2.mono_measure hWvMeas) (hcK.2.1.mono_measure hWvMeas)
  obtain ⟨_hPairV,_hEnergyV,hGreenV,_hSelfV⟩ :=
    OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff.the_same_original_compact_orbifold_test_has_green_pairing_and_the_exact_cutoff_flux
      S hTan hGeom A DA v Wc hv hWcComp
      (hvK.2.2.mono_measure hWcMeas) (hvK.2.1.mono_measure hWcMeas)
  run_tac liftM (recordBoundary "SAME_TWO_ACTUAL_COMPACT_CUTOFF_TESTS_AND_FULL_AXIS_GREEN_IDENTITIES")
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
        ((green1359% "same_smooth_scalar_square_differential") χ hχ q w))
    let k := WithLp.toLp 2
      (fun i : CovariantSobolev.JetIndex (n := 4) (r := r) 0 1 =>
        dχ (i.1 ⟨0,by decide⟩) p * zero T p ((fun j => Fin.elim0 j),i.2))
    have hProduct : first U p = χ₂ p • first T p + (2*χ p) • k := by
      apply PiLp.ext
      intro i
      let w := CovariantSobolev.metricFrame g p (i.1 ⟨0,by decide⟩)
      let F := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad p β
      have hC := ((green1359% "actual_scalar_zero_and_first_jet_coordinates") E J g DA.val T p).1
      have hZ : zero T p ((fun j => Fin.elim0 j),i.2) = F (T p 0) i.2 :=
        congrArg (fun (a : CovariantSobolev.JetValue (n := 4) (r := r) 0 0) =>
          a ((fun j => Fin.elim0 j),i.2)) hC
      have hT' := ((green1359% "actual_scalar_zero_and_first_jet_coordinates") E J g DA.val T p).2 i
      have hU' := ((green1359% "actual_scalar_zero_and_first_jet_coordinates") E J g DA.val U p).2 i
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
      apply (cutoff1359% "memLp_euclidean_coordinates")
      intro i
      let read : EuclideanSpace ℝ I₀ →L[ℝ] ℝ :=
        PiLp.proj (𝕜 := ℝ) 2 (fun _ : I₀ => ℝ) ((fun j => Fin.elim0 j),i.2)
      exact (cutoff1359% "memLp_bounded_real_smul") (hdMeas (i.1 ⟨0,by decide⟩))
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
  have hEnergyVP : (fun p : P => inner ℝ (grad v p) (grad Wc.val.val p)) =
      fun p => ec p + 2 * fd p := by
    funext p
    rw [hWc,hGradProduct cR hcR p,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    dsimp only [ec,fd]
    rw [real_inner_comm (grad cR p) (grad v p)]
    ring
  have hZeroPair : (∫ p : P, inner ℝ (Δ v p 0) (Wc.val.val p 0) ∂μ) = 0 := by
    calc
      _ = ∫ _ : P, (0 : ℝ) ∂μ := integral_congr_ae (by
        filter_upwards [hHarm] with p hp
        rw [hp,inner_zero_left])
      _ = 0 := integral_zero P ℝ
  have hFinalC : (∫ p : P, pair p ∂μ) = (∫ p : P, ec p ∂μ) + 2 * (∫ p : P, fp p ∂μ) := by
    change (∫ p : P, inner ℝ (Δ cR p 0) (Wv.val.val p 0) ∂μ) =
      ∫ p : P, inner ℝ (grad cR p) (grad Wv.val.val p) ∂μ at hGreenC
    rw [hPair,hEnergyCP,integral_add hEC (hFP.const_mul 2),integral_const_mul] at hGreenC
    exact hGreenC
  have hFinalV : 0 = (∫ p : P, ec p ∂μ) + 2 * (∫ p : P, fd p ∂μ) := by
    change (∫ p : P, inner ℝ (Δ v p 0) (Wc.val.val p 0) ∂μ) =
      ∫ p : P, inner ℝ (grad v p) (grad Wc.val.val p) ∂μ at hGreenV
    rw [hZeroPair,hEnergyVP,integral_add hEC (hFD.const_mul 2),integral_const_mul] at hGreenV
    exact hGreenV
  refine ⟨hIntPair,hFP,hFD,?_⟩
  linarith [hFinalC,hFinalV]

run_cmd recordBoundary "SAME_PAIRING_AND_ANTISYMMETRIC_SIGNED_FLUX"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDActualCartanColumnHasItsAntisymmetricFullAxisGreenFlux
