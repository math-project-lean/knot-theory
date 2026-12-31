import KnotHolonomy.ProofExecution20261113.S4ActualAssembledParametrixGraphResidualAndSchurData
import KnotHolonomy.ProofExecution20261113.S4AssembledLiteralNativeRadialHeatFamily

noncomputable section
open Set Function Filter Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory
open scoped Interval Pointwise BigOperators Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate MeasureTheory _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option debug.skipKernelTC false

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4LiteralNativeHeatFamilyGraphAndSchurReadout

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B689:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_a04b408169f0_B689_BOUNDARIES.log" .append (fun out => out.putStrLn message)
  else if (cwd.parent.bind fun path => path.fileName) == some "B689" then
    IO.FS.withFile "B689_RESIDENT_BOUNDARIES.log" .append (fun out => out.putStrLn message)

run_cmd recordBoundary "BEGIN"

private def exactLiteralNativeHeatGraphClaim : Prop :=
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
        let band := Ioc (0 : ℝ) 1;
        let M := Famb →L[ℂ] Famb;
        let Ker := ℝ → S4 × S4 → M;
        let joint := fun (K : Ker) =>
          ContinuousOn (fun q : ℝ × (S4 × S4) => K q.1 q.2) {q | q.1 ∈ band};
        let projected := fun (K : Ker) =>
          ∀ t ∈ band, ∀ x y : S4, (P x).comp (K t (x,y)) = K t (x,y) ∧
            (K t (x,y)).comp (P y) = K t (x,y);
        let angle := fun (w : S4 × S4) => InnerProductGeometry.angle (w.2 : E5) (w.1 : E5);
        let gauss := fun (t : ℝ) (w : S4 × S4) =>
          ((4 * Real.pi * t) ^ 2)⁻¹ * Real.exp (-(angle w ^ 2) / (4 * t));
      ∀ (m : ℕ), 0 < m →
        ∃ (k : ℕ) (a : ℝ) (ρ : Fin k → S4 → ℝ)
          (Uloc : Fin k → ℕ → S4 × S4 → M) (R : Fin k → Ker) (C₀ C₁ : ℝ),
          0 < a ∧ a < Real.pi / 2 ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
          (∀ i, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (ρ i)) ∧
          (∀ i y, 0 ≤ ρ i y ∧ ρ i y ≤ 1) ∧ (∀ y : S4, ∑ i : Fin k, ρ i y = 1) ∧
          (∀ i j v, ContMDiff ((𝓡 4).prod (𝓡 4)) 𝓘(ℝ, Famb) ∞ (fun w : S4 × S4 => Uloc i j w v)) ∧
          (∀ (i : Fin k) (y : S4), ρ i y ≠ 0 → Uloc i 0 (y,y) = P y) ∧
          let poly := fun (i : Fin k) (t : ℝ) (w : S4 × S4) =>
            ∑ j ∈ Finset.range (m + 2 + 1), t ^ j • Uloc i j w
          let L := fun (i : Fin k) (t : ℝ) (w : S4 × S4) => gauss t w • poly i t w
          let LD := fun (i : Fin k) (t : ℝ) (w : S4 × S4) =>
            gauss t w • (((-2) / t + angle w ^ 2 / (4 * t^2)) • poly i t w +
              ∑ j ∈ Finset.range (m + 2 + 1), ((j : ℝ) * t ^ (j-1)) • Uloc i j w)
          let K : Ker := fun t w => ∑ i : Fin k, ρ i w.2 • L i t w
          let KD : Ker := fun t w => ∑ i : Fin k, ρ i w.2 • LD i t w
          let Err : Ker := fun t w => ∑ i : Fin k, ρ i w.2 • R i t w
          let U : S4 × S4 → M := fun w => ∑ i : Fin k, ρ i w.2 • Uloc i 0 w
          (∀ i, Continuous (ρ i) ∧ joint (L i) ∧ joint (LD i) ∧ joint (R i)) ∧
          (∀ (i : Fin k) (t : ℝ) (w : S4 × S4), 0 < t → a < angle w →
            L i t w = 0 ∧ LD i t w = 0 ∧ R i t w = 0) ∧
          (∀ (t : ℝ) (w : S4 × S4), 0 < t → a < angle w →
            K t w = 0 ∧ Err t w = 0) ∧
        joint K ∧ joint KD ∧ joint Err ∧ projected K ∧ projected KD ∧ projected Err ∧
        (∀ v : Famb, Continuous (fun w : S4 × S4 => U w v)) ∧ (∀ y : S4, U (y,y) = P y) ∧
        (∀ t ∈ band, ∀ (w : S4 × S4) (v : Famb),
          HasDerivAt (fun s : ℝ => K s w v) (KD t w v) t ∧
          ‖K t w v‖ ≤ C₀ * gauss t w * ‖v‖ ∧
          ‖K t w v - gauss t w • U w v‖ ≤ C₀ * t * gauss t w * ‖v‖) ∧
        (∀ (t : ℝ), 0 < t → t < 1 → ∀ (y : S4) (v : Famb),
          ∃ (x z : H) (b d : ContinuousMap S4 Famb),
            (x,z) ∈ D₂.graph ∧
            ContinuousMap.toLp 2 μ ℂ b = J x ∧ ContinuousMap.toLp 2 μ ℂ d = J z ∧
            (∀ p : S4, b p = K t (p,y) v ∧ d p = Err t (p,y) v - KD t (p,y) v)) ∧
        (∀ t ∈ band, ∀ w : S4 × S4,
          ‖Err t w‖ ≤ (C₁ * ((4 * Real.pi) ^ 2)⁻¹) * t ^ m) ∧
        ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ band, ∀ x : S4,
          Integrable (fun y : S4 => ‖K t (x,y)‖) μ ∧
          Integrable (fun y : S4 => ‖K t (y,x)‖) μ ∧
          (∫ y : S4, ‖K t (x,y)‖ ∂μ) ≤ B ∧ (∫ y : S4, ‖K t (y,x)‖ ∂μ) ≤ B

theorem the_same_literal_native_heat_family_has_the_exact_squared_graph_and_schur_readout :
    exactLiteralNativeHeatGraphClaim.{u} := by
  unfold exactLiteralNativeHeatGraphClaim
  intro S4 E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hLeibniz hMetric μ VP VM RP RM SP SM qP qM gSP gSM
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
  intro n C Famb H IP IM JP JM Xi J P hJP hJM hProjection hIP hIM hJPSm hJMSm hJ
    TP TM D D₂ hD hD₂ hPlusGraph hMinusGraph readP readM Dnat
    band M Ker joint projected angle gauss m hm
  have hFamily :=
    S4AssembledLiteralNativeRadialHeatFamily.literal_radial_coefficients_give_the_finite_global_native_heat_parametrix.{u}
      E A hA hLeibniz hMetric n IP IM JP JM Xi P hJP hJM hProjection hIP hIM hJPSm hJMSm m hm
  obtain ⟨k, a, ρ, Uloc, R, C₀, C₁, ha, haHalf, hC₀, hC₁, hρSmooth, hρBounds, hWeights,
    hUlocSmooth, hUlocDiagonal, hLocalJoint, hPatchSupport, hUSmooth, hUDiagonal,
    hGlobalSmooth, hEvolution, hEstimates⟩ := hFamily
  run_tac do liftM (recordBoundary "B688_SINGLE_LITERAL_NATIVE_HEAT_FAMILY")

  let poly := fun (i : Fin k) (t : ℝ) (w : S4 × S4) =>
    ∑ j ∈ Finset.range (m + 2 + 1), t ^ j • Uloc i j w
  let L : Fin k → Ker := fun i t w => gauss t w • poly i t w
  let LD : Fin k → Ker := fun i t w =>
    gauss t w • (((-2) / t + angle w ^ 2 / (4 * t^2)) • poly i t w +
      ∑ j ∈ Finset.range (m + 2 + 1), ((j : ℝ) * t ^ (j-1)) • Uloc i j w)
  let K : Ker := fun t w => ∑ i : Fin k, ρ i w.2 • L i t w
  let KD : Ker := fun t w => ∑ i : Fin k, ρ i w.2 • LD i t w
  let Err : Ker := fun t w => ∑ i : Fin k, ρ i w.2 • R i t w
  let U : S4 × S4 → M := fun w => ∑ i : Fin k, ρ i w.2 • Uloc i 0 w
  have hBandSubset :
      {q : ℝ × (S4 × S4) | q.1 ∈ band} ⊆ {q : ℝ × (S4 × S4) | 0 < q.1} :=
    fun _ hq => hq.1
  have hPatches : ∀ i, Continuous (ρ i) ∧ joint (L i) ∧ joint (LD i) ∧ joint (R i) := by
    intro i
    obtain ⟨hL, hLD, hR⟩ := hLocalJoint i
    exact ⟨(hρSmooth i).continuous, hL.mono hBandSubset, hLD.mono hBandSubset, hR.mono hBandSubset⟩
  have hSumSupport (t : ℝ) (w : S4 × S4) (ht : 0 < t) (hw : a < angle w) :
      K t w = 0 ∧ Err t w = 0 :=
    (hEvolution t ht w 0).2.2.1 hw
  have hGraphEvolution (t : ℝ) (ht : 0 < t) (w : S4 × S4) (v : Famb) :
      P w.1 (K t w v) = K t w v ∧ K t w (P w.2 v) = K t w v ∧
      HasDerivAt (fun s : ℝ => K s w v) (KD t w v) t ∧
      KD t w v + Dnat (Dnat (fun x : S4 => K t (x,w.2) v)) w.1 = Err t w v := by
    obtain ⟨hLeft, hRight, _, hTime, hSpatial⟩ := hEvolution t ht w v
    exact ⟨hLeft, hRight, hTime, hSpatial⟩
  have hGraphOfAssembly :=
    S4ActualAssembledParametrixGraphResidualAndSchurData.the_actual_finite_round_parametrix_supplies_the_exact_graph_residual_and_schur_inputs.{u}
      E A hA hLeibniz hMetric gSP gSM iSP iSM n IP IM JP JM Xi J P hJP hJM hProjection
      hIP hIM hJPSm hJMSm hJ TP TM D D₂ hD hD₂ hPlusGraph hMinusGraph
  have hOutput := hGraphOfAssembly k m hm ρ L LD R (fun i w => Uloc i 0 w) hPatches
    hUSmooth hUDiagonal (fun t ht y v => (hGlobalSmooth t ht v).2 y) hGraphEvolution C₀ C₁ hC₀ hC₁
    (fun t ht w v => ⟨(hEstimates t ht.1 ht.2 w v).1, (hEstimates t ht.1 ht.2 w v).2.1⟩)
    (fun t ht w v => (hEstimates t ht.1 ht.2 w v).2.2)
  run_tac do liftM (recordBoundary "B682_SAME_COEFFICIENTS_EXACT_DIRAC_SQUARE_AND_SCHUR")
  exact ⟨k, a, ρ, Uloc, R, C₀, C₁, ha, haHalf, hC₀, hC₁, hρSmooth, hρBounds, hWeights,
    hUlocSmooth, hUlocDiagonal, hPatches, hPatchSupport, hSumSupport, hOutput⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4LiteralNativeHeatFamilyGraphAndSchurReadout
