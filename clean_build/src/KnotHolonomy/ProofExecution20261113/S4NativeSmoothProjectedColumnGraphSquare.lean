import KnotHolonomy.ProofExecution20261113.S4OutwardRoundVolumeMeasure
import KnotHolonomy.ProofExecution20261113.S4TwistedDiracSmooth
import KnotHolonomy.ProofExecution20261113.S4SameMeasuredChiralPairCoordinateReadout
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Geometry.Manifold.VectorBundle.Hom

noncomputable section
open Set Function Filter Bundle Manifold Module Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory
open scoped Interval Pointwise BigOperators Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate MeasureTheory _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option debug.skipKernelTC false

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4NativeSmoothProjectedColumnGraphSquare

universe u


private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B676:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_6ae4b792450d_B676_BOUNDARIES.log" .append (fun out => out.putStrLn message)
  else if (cwd.parent.bind fun path => path.fileName) == some "B676" then
    IO.FS.withFile "B676_RESIDENT_BOUNDARIES.log" .append (fun out => out.putStrLn message)

run_cmd recordBoundary "BEGIN"

private theorem ambient_postcompose
    {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : S4StereographicMetric.S4 → U} (L : U →L[ℝ] W)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, U) ∞ f) :
    ContMDiff (𝓡 4) 𝓘(ℝ, W) ∞ (fun q => L (f q)) :=
  L.contDiff.contMDiff.comp hf

private theorem packed_recovered_value
    {C F V W : Type*} [NormedAddCommGroup C] [NormedSpace ℂ C]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Xi : WithLp 2 (C × C) ≃ₗᵢ[ℂ] F)
    (IP : V → C) (IM : W → C) (JP : C → V) (JM : C → W) (P : F → F)
    (hP : ∀ y z : C, P (Xi (WithLp.toLp 2 (y,z))) =
      Xi (WithLp.toLp 2 (IP (JP y), IM (JM z)))) (v : F) :
    Xi (WithLp.toLp 2
      (IP (JP (WithLp.ofLp (Xi.symm v)).1), IM (JM (WithLp.ofLp (Xi.symm v)).2))) = P v := by
  let c := WithLp.ofLp (Xi.symm v)
  have h := hP c.1 c.2
  have hRecover : Xi (WithLp.toLp 2 (c.1,c.2)) = v := by
    change Xi (WithLp.toLp 2 (WithLp.ofLp (Xi.symm v))) = v
    rw [WithLp.toLp_ofLp]
    exact Xi.apply_symm_apply v
  rw [hRecover] at h
  exact h.symm

private theorem same_continuous_L2_readout
    {X F : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (μ : Measure X) [IsFiniteMeasure μ] (g : ContinuousMap X F) (j : Lp F 2 μ)
    (h : (fun p => j p) =ᵐ[μ] g) : ContinuousMap.toLp 2 μ ℂ g = j :=
  Lp.ext ((ContinuousMap.coeFn_toLp μ g).trans h.symm)

private theorem compose_graph_readouts
    {H L : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup L] [NormedSpace ℂ L]
    (J : H →ₗᵢ[ℂ] L) (D D₂ : H →ₗ.[ℂ] H)
    (hSquare : ∀ x z : H, (x,z) ∈ D₂.graph ↔ ∃ y : H, (x,y) ∈ D.graph ∧ (y,z) ∈ D.graph)
    {a b c : L}
    (hStep₁ : ∃ x y : H, (x,y) ∈ D.graph ∧ a = J x ∧ b = J y)
    (hStep₂ : ∃ y z : H, (y,z) ∈ D.graph ∧ b = J y ∧ c = J z) :
    ∃ x y z : H, a = J x ∧ b = J y ∧ c = J z ∧
      (x,y) ∈ D.graph ∧ (y,z) ∈ D.graph ∧ (x,z) ∈ D₂.graph := by
  obtain ⟨x,y,hxy,ha,hb⟩ := hStep₁
  obtain ⟨y',z,hy'z,hb',hc⟩ := hStep₂
  have hMid : y = y' := J.injective (hb.symm.trans hb')
  have hyz : (y,z) ∈ D.graph := by simpa only [hMid] using hy'z
  exact ⟨x,y,z,ha,hb,hc,hxy,hyz,(hSquare x z).2 ⟨y,hxy,hyz⟩⟩

run_cmd recordBoundary "EXACT_XI_PACKING_AND_SAME_J_GRAPH_COMPOSITION"


private def originalColumnSquareClaim : Prop :=
    let S4 := S4StereographicMetric.S4
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
      (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
    (∀ (f : S4 → ℂ) (s : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        A (fun x => f x • s x) q v =
          f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q) →
    (∀ (s t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        mvfderiv (𝓡 4) (fun x : S4 => inner ℂ (s x) (t x)) q v =
          inner ℂ (A s q v) (t q) + inner ℂ (s q) (A t q v)) →
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
  letI : BorelSpace S4 := S4RoundVolume.borelSpace;
  let μ := S4RoundVolume.roundVolume;
  letI : IsFiniteMeasure μ := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1;
  let VP := TwistedPlus E;
  let VM := TwistedMinus E;
  let RP := S4NativeRoundL2Quotient.RoundL2Raw VP;
  let RM := S4NativeRoundL2Quotient.RoundL2Raw VM;
  let SP := Quotient (S4NativeRoundL2Quotient.roundL2SectionSetoid VP);
  let SM := Quotient (S4NativeRoundL2Quotient.roundL2SectionSetoid VM);
  let qP := Quotient.mk (S4NativeRoundL2Quotient.roundL2SectionSetoid VP);
  let qM := Quotient.mk (S4NativeRoundL2Quotient.roundL2SectionSetoid VM);
  ∀ (gSP : NormedAddCommGroup SP) (gSM : NormedAddCommGroup SM),
    letI : NormedAddCommGroup SP := gSP;
    letI : NormedAddCommGroup SM := gSM;
    letI : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace;
    letI : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace;
    ∀ (iSP : InnerProductSpace ℂ SP) (iSM : InnerProductSpace ℂ SM),
      letI : InnerProductSpace ℂ SP := iSP;
      letI : InnerProductSpace ℂ SM := iSM;
      ∀ (n : ℕ),
      let C := EuclideanSpace ℂ (Fin n);
      let Famb := EuclideanSpace ℂ (Fin (n+n));
      let H := WithLp 2 (SP × SM);
      ∀ (IP : (p : S4) → VP p →ₗᵢ[ℂ] C) (IM : (p : S4) → VM p →ₗᵢ[ℂ] C)
        (JP : (p : S4) → C →ₗ[ℂ] VP p) (JM : (p : S4) → C →ₗ[ℂ] VM p)
        (Xi : WithLp 2 (C × C) ≃ₗᵢ[ℂ] Famb) (J : H →ₗᵢ[ℂ] Lp Famb 2 μ)
        (P : S4 → Famb →L[ℂ] Famb),
        (∀ p (z : VP p), JP p (IP p z) = z) →
        (∀ p (z : VM p), JM p (IM p z) = z) →
        (∀ p (y z : C), P p (Xi (WithLp.toLp 2 (y,z))) =
          Xi (WithLp.toLp 2 (IP p (JP p y), IM p (JM p z)))) →
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, C) ∞
          (fun q : Bundle.TotalSpace TensorModel VP => IP q.proj q.snd) →
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, C) ∞
          (fun q : Bundle.TotalSpace TensorModel VM => IM q.proj q.snd) →
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, C)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun q : S4 × C => Bundle.TotalSpace.mk' TensorModel q.1 (JP q.1 q.2)) →
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, C)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun q : S4 × C => Bundle.TotalSpace.mk' TensorModel q.1 (JM q.1 q.2)) →
        (∀ (s : RP) (t : RM), (fun p : S4 => J (WithLp.toLp 2 (qP s,qM t) : H) p) =ᵐ[μ]
          fun p : S4 => Xi (WithLp.toLp 2 (IP p (s.1 p),IM p (t.1 p)))) →
        ∀ (TP : SP →ₗ.[ℂ] SM) (TM : SM →ₗ.[ℂ] SP) (D D₂ : H →ₗ.[ℂ] H),
          (∀ x y : H, (x,y) ∈ D.graph ↔
            ((WithLp.ofLp x).1,(WithLp.ofLp y).2) ∈ TP.graph ∧
            ((WithLp.ofLp x).2,(WithLp.ofLp y).1) ∈ TM.graph) →
          (∀ x y : H, (x,y) ∈ D₂.graph ↔ ∃ z : H, (x,z) ∈ D.graph ∧ (z,y) ∈ D.graph) →
          (∀ σ : (p : S4) → VP p,
            ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
              (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) →
            ∃ (r : RP) (t : RM), (∀ p : S4, r.1 p = σ p) ∧
              (qP r,qM t) ∈ TP.graph ∧ (∀ᵐ p ∂μ, t.1 p = S4TwistedDirac.diracPlus E A σ p)) →
          (∀ σ : (p : S4) → VM p,
            ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
              (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) →
            ∃ (r : RM) (t : RP), (∀ p : S4, r.1 p = σ p) ∧
              (qM r,qP t) ∈ TM.graph ∧ (∀ᵐ p ∂μ, t.1 p = S4TwistedDirac.diracMinus E A σ p)) →
        let readP := fun (f : S4 → Famb) (p : S4) => JP p (WithLp.ofLp (Xi.symm (f p))).1;
        let readM := fun (f : S4 → Famb) (p : S4) => JM p (WithLp.ofLp (Xi.symm (f p))).2;
        let Dnat := fun (f : S4 → Famb) (p : S4) =>
          Xi (WithLp.toLp 2
            (IP p (S4TwistedDirac.diracMinus E A (readM f) p),
             IM p (S4TwistedDirac.diracPlus E A (readP f) p)));
        ∀ f : S4 → Famb, ContMDiff (𝓡 4) 𝓘(ℝ, Famb) ∞ f →
          (∀ p : S4, P p (f p) = f p) →
          ContMDiff (𝓡 4) 𝓘(ℝ, Famb) ∞ (Dnat f) ∧
          ContMDiff (𝓡 4) 𝓘(ℝ, Famb) ∞ (Dnat (Dnat f)) ∧
          (∀ p : S4, P p (Dnat f p) = Dnat f p ∧ P p (Dnat (Dnat f) p) = Dnat (Dnat f) p) ∧
          ∃ (x y z : H) (f₀ f₁ f₂ : ContinuousMap S4 Famb),
            (∀ p : S4, f₀ p = f p ∧ f₁ p = Dnat f p ∧ f₂ p = Dnat (Dnat f) p) ∧
            ContinuousMap.toLp 2 μ ℂ f₀ = J x ∧
            ContinuousMap.toLp 2 μ ℂ f₁ = J y ∧
            ContinuousMap.toLp 2 μ ℂ f₂ = J z ∧ (x,y) ∈ D.graph ∧ (y,z) ∈ D.graph ∧
            (x,z) ∈ D₂.graph

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem original_smooth_projected_columns_are_in_the_same_native_dirac_square_with_exact_reads :
    originalColumnSquareClaim.{u} := by
  unfold originalColumnSquareClaim
  intro S4 E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC hMetric μ VP VM RP RM SP SM qP qM gSP gSM
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  letI : BorelSpace S4 := S4RoundVolume.borelSpace
  letI : IsFiniteMeasure μ := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1
  letI : NormedAddCommGroup SP := gSP
  letI : NormedAddCommGroup SM := gSM
  letI : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro iSP iSM
  letI : InnerProductSpace ℂ SP := iSP
  letI : InnerProductSpace ℂ SM := iSM
  intro n C Famb H IP IM JP JM Xi J P hJP hJM hP hIPSm hIMSm hJPSm hJMSm hJ
    TP TM D D₂ hD hD₂ hPlusGraph hMinusGraph readP readM Dnat
  run_tac do liftM (recordBoundary "ACTUAL_NATIVE_BUNDLE_HILBERT_AND_GRAPH_BINDERS")
  have real_action_continuous (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] :
      ContinuousSMul ℝ V := inferInstance
  letI : ∀ q : S4, ContinuousSMul ℝ (VP q) :=
    fun q => real_action_continuous (TwistedPlus E q)
  letI : ∀ q : S4, ContinuousSMul ℝ (VM q) :=
    fun q => real_action_continuous (TwistedMinus E q)
  let DirP := S4TwistedDirac.diracPlus E A
  let DirM := S4TwistedDirac.diracMinus E A
  let Xinv := Xi.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  let inputP : Famb →L[ℝ] C := (WithLp.fstL 2 ℝ C C).comp Xinv
  let inputM : Famb →L[ℝ] C := (WithLp.sndL 2 ℝ C C).comp Xinv
  let pack : (C × C) →L[ℝ] Famb :=
    (Xi.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ C C).symm.toContinuousLinearMap
  have hReadPSm (f : S4 → Famb) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, Famb) ∞ f) :
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (readP f q)) := by
    have hInput := ambient_postcompose inputP hf
    exact hJPSm.comp (contMDiff_id.prodMk hInput)
  have hReadMSm (f : S4 → Famb) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, Famb) ∞ f) :
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (readM f q)) := by
    have hInput := ambient_postcompose inputM hf
    exact hJMSm.comp (contMDiff_id.prodMk hInput)
  have hNativeSm (f : S4 → Famb) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, Famb) ∞ f) :
      ContMDiff (𝓡 4) 𝓘(ℝ, Famb) ∞ (Dnat f) := by
    have hOutP : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (DirM (readM f) q)) :=
      S4TwistedDiracSmooth.dirac_smooth_sections.2 E A hA hC (readM f) (hReadMSm f hf)
    have hOutM : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (DirP (readP f) q)) :=
      S4TwistedDiracSmooth.dirac_smooth_sections.1 E A hA hC (readP f) (hReadPSm f hf)
    exact ambient_postcompose pack ((hIPSm.comp hOutP).prodMk_space (hIMSm.comp hOutM))
  have hNativeProj (f : S4 → Famb) (p : S4) : P p (Dnat f p) = Dnat f p := by
    let y := DirM (readM f) p
    let z := DirP (readP f) p
    change P p (Xi (WithLp.toLp 2 (IP p y, IM p z))) =
      Xi (WithLp.toLp 2 (IP p y, IM p z))
    rw [hP p (IP p y) (IM p z), hJP p y, hJM p z]
  run_tac do liftM (recordBoundary "ACTUAL_TWISTED_DIRAC_SMOOTH_AND_PROJECTED_READS")
  let column (f : S4 → Famb) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, Famb) ∞ f) :
      ContinuousMap S4 Famb := ⟨f,hf.continuous⟩
  let intoL2 : ContinuousMap S4 Famb →L[ℂ] Lp Famb 2 μ := ContinuousMap.toLp 2 μ ℂ
  have hStep (f : S4 → Famb) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, Famb) ∞ f)
      (hProj : ∀ p : S4, P p (f p) = f p) :
      ∃ x y : H, (x,y) ∈ D.graph ∧
        intoL2 (column f hf) = J x ∧ intoL2 (column (Dnat f) (hNativeSm f hf)) = J y := by
    obtain ⟨rP,tM,hRP,hTP,hTMValue⟩ := hPlusGraph (readP f) (hReadPSm f hf)
    obtain ⟨rM,tP,hRM,hTM,hTPValue⟩ := hMinusGraph (readM f) (hReadMSm f hf)
    let x : H := WithLp.toLp 2 (qP rP, qM rM)
    let y : H := WithLp.toLp 2 (qP tP, qM tM)
    have hxy : (x,y) ∈ D.graph := (hD x y).2 ⟨hTP,hTM⟩
    have hReadX : (fun p : S4 => J x p) =ᵐ[μ] f := by
      filter_upwards [hJ rP rM] with p hp
      change J x p = f p
      have hValue : J x p = Xi (WithLp.toLp 2 (IP p (rP.1 p), IM p (rM.1 p))) := hp
      calc
        _ = Xi (WithLp.toLp 2 (IP p (rP.1 p), IM p (rM.1 p))) := hValue
        _ = Xi (WithLp.toLp 2 (IP p (readP f p), IM p (readM f p))) := by
          rw [hRP p,hRM p]
        _ = P p (f p) := packed_recovered_value Xi (IP p) (IM p) (JP p) (JM p) (P p) (hP p) (f p)
        _ = _ := hProj p
    have hReadY : (fun p : S4 => J y p) =ᵐ[μ] Dnat f := by
      filter_upwards [hJ tP tM, hTPValue, hTMValue] with p hp htp htm
      change J y p = Dnat f p
      have hValue : J y p = Xi (WithLp.toLp 2 (IP p (tP.1 p), IM p (tM.1 p))) := hp
      change tP.1 p = DirM (readM f) p at htp
      change tM.1 p = DirP (readP f) p at htm
      rw [hValue,htp,htm]
    have hx : intoL2 (column f hf) = J x :=
      same_continuous_L2_readout μ (column f hf) (J x) hReadX
    have hy : intoL2 (column (Dnat f) (hNativeSm f hf)) = J y :=
      same_continuous_L2_readout μ (column (Dnat f) (hNativeSm f hf)) (J y) hReadY
    exact ⟨x,y,hxy,hx,hy⟩
  run_tac do liftM (recordBoundary "SAME_B561_CHIRAL_GRAPHS_WITH_B580_POINTWISE_J")
  intro f hf hfP
  have h₁ := hNativeSm f hf
  have h₂ := hNativeSm (Dnat f) h₁
  have hproj₁ := hNativeProj f
  have hproj₂ := hNativeProj (Dnat f)
  refine ⟨h₁,h₂,fun p => ⟨hproj₁ p,hproj₂ p⟩,?_⟩
  obtain ⟨x,y,z,hX,hY,hZ,hXY,hYZ,hXZ⟩ :=
    compose_graph_readouts J D D₂ hD₂ (hStep f hf hfP) (hStep (Dnat f) h₁ hproj₁)
  exact ⟨x,y,z,column f hf,column (Dnat f) h₁,column (Dnat (Dnat f)) h₂,
    (fun _ => ⟨rfl,rfl,rfl⟩),hX,hY,hZ,hXY,hYZ,hXZ⟩

run_cmd recordBoundary "SAME_NATIVE_DIRAC_TWICE_AND_L2_SQUARE_READS"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeSmoothProjectedColumnGraphSquare
