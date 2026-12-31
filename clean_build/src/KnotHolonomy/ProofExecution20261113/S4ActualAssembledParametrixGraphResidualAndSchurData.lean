import KnotHolonomy.ProofExecution20261113.S4NativeSmoothProjectedColumnGraphSquare
import KnotHolonomy.ProofExecution20261113.S4FinitePhysicalHeatPatchAssembly
import KnotHolonomy.ProofExecution20261113.S4NativeRoundGaussianConvolution
import Mathlib.Analysis.Calculus.Deriv.Comp

noncomputable section
open Set Function Filter Bundle Manifold Module Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory
open scoped Interval Pointwise BigOperators Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate MeasureTheory _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option maxRecDepth 8192
set_option maxHeartbeats 1450000

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4ActualAssembledParametrixGraphResidualAndSchurData

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B682:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_3737da579230_B682_BOUNDARIES.log" .append (fun out => out.putStrLn message)
  else if (cwd.parent.bind fun path => path.fileName) == some "B682" then
    IO.FS.withFile "B682_RESIDENT_BOUNDARIES.log" .append (fun out => out.putStrLn message)

run_cmd recordBoundary "BEGIN"

private theorem projectedDerivative {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Q : V →L[ℝ] V) {f : ℝ → V} {t : ℝ} {v : V} (ht : 0 < t)
    (hf : HasDerivAt f v t) (hQ : ∀ s : ℝ, 0 < s → Q (f s) = f s) : Q v = v := by
  have hcomp := Q.hasFDerivAt.comp_hasDerivAt t hf
  have hEq : f =ᶠ[𝓝 t] Q ∘ f :=
    (eventually_gt_nhds ht).mono fun s hs => (hQ s hs).symm
  exact (hcomp.congr_of_eventuallyEq hEq).unique hf

private theorem equalDerivativesOnPositive {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : ℝ → V} {t : ℝ} {u v : V} (ht : 0 < t) (hf : HasDerivAt f u t)
    (hg : HasDerivAt g v t) (hEq : ∀ s : ℝ, 0 < s → f s = g s) : u = v :=
  (hf.congr_of_eventuallyEq ((eventually_gt_nhds ht).mono fun s hs => (hEq s hs).symm)).unique hg

private theorem cancelHeatPower {a t : ℝ} (ha : a ≠ 0) (ht : t ≠ 0) (m : ℕ) :
    ((a * t) ^ 2)⁻¹ * t ^ (m+2) = (a ^ 2)⁻¹ * t ^ m := by
  rw [mul_pow, pow_add]
  field_simp

private theorem continuousFixedTimeSlice {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (K : ℝ → Y → Z) (band : Set ℝ)
    (hK : ContinuousOn (fun q : ℝ × Y => K q.1 q.2) {q | q.1 ∈ band})
    {t : ℝ} (ht : t ∈ band) (f : X → Y) (hf : Continuous f) :
    Continuous (fun x => K t (f x)) := by
  let g : X → ℝ × Y := fun x => (t, f x)
  have hg : Continuous g := (continuous_const : Continuous (fun _ : X => t)).prodMk hf
  have hm : MapsTo g univ {q : ℝ × Y | q.1 ∈ band} := fun _ _ => ht
  exact continuousOn_univ.mp (hK.comp hg.continuousOn hm)

private theorem gaussianMassGivesUniformIntegral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f g : X → ℝ} (t C₀ Cg : ℝ) (ht : 0 < t) (hC₀ : 0 ≤ C₀)
    (hf : Integrable f μ) (hg : Integrable g μ) (hmass : (∫ y, g y ∂μ) ≤ Cg * (4*t)^2)
    (hdom : ∀ y, f y ≤ (C₀ * ((4 * Real.pi * t) ^ 2)⁻¹) * g y) :
    (∫ y, f y ∂μ) ≤ C₀ * ((4 * Real.pi) ^ 2)⁻¹ * (16 * Cg) := by
  let factor := C₀ * ((4 * Real.pi * t) ^ 2)⁻¹
  have hfactor : 0 ≤ factor := by dsimp [factor]; positivity
  calc
    (∫ y, f y ∂μ) ≤ ∫ y, factor * g y ∂μ :=
      integral_mono hf (hg.const_mul factor) hdom
    _ = factor * ∫ y, g y ∂μ := integral_const_mul factor g
    _ ≤ factor * (Cg * (4*t)^2) := mul_le_mul_of_nonneg_left hmass hfactor
    _ = C₀ * ((4 * Real.pi) ^ 2)⁻¹ * (16 * Cg) := by
      dsimp [factor]
      have hpi : (4 * Real.pi) ≠ 0 := by positivity
      have hc := cancelHeatPower hpi ht.ne' 0
      simp only [Nat.zero_add, pow_zero, mul_one] at hc
      calc
        C₀ * ((4 * Real.pi * t) ^ 2)⁻¹ * (Cg * (4 * t) ^ 2) =
            C₀ * (((4 * Real.pi * t) ^ 2)⁻¹ * t ^ 2) * (16 * Cg) := by ring
        _ = _ := by rw [hc]

run_cmd recordBoundary "TIME_DIFFERENTIATION_AND_UNIFORM_GAUSSIAN_MASS_HELPERS"

private def exactAssembledGraphResidualAndSchurClaim : Prop :=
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
        ∀ (k m : ℕ), 0 < m →
        ∀ (ρ : Fin k → S4 → ℝ) (L LD R : Fin k → Ker) (U₀ : Fin k → S4 × S4 → M),
          (∀ i, Continuous (ρ i) ∧ joint (L i) ∧ joint (LD i) ∧ joint (R i)) →
        let K : Ker := fun t w => ∑ i : Fin k, ρ i w.2 • L i t w;
        let KD : Ker := fun t w => ∑ i : Fin k, ρ i w.2 • LD i t w;
        let Err : Ker := fun t w => ∑ i : Fin k, ρ i w.2 • R i t w;
        let U : S4 × S4 → M := fun w => ∑ i : Fin k, ρ i w.2 • U₀ i w;
          (∀ v : Famb, ContMDiff ((𝓡 4).prod (𝓡 4)) 𝓘(ℝ, Famb) ∞
            (fun w : S4 × S4 => U w v)) →
          (∀ y : S4, U (y,y) = P y) →
          (∀ (t : ℝ), 0 < t → ∀ (y : S4) (v : Famb),
            ContMDiff (𝓡 4) 𝓘(ℝ, Famb) ∞ (fun x : S4 => K t (x,y) v)) →
          (∀ (t : ℝ), 0 < t → ∀ (w : S4 × S4) (v : Famb),
            P w.1 (K t w v) = K t w v ∧ K t w (P w.2 v) = K t w v ∧
            HasDerivAt (fun s : ℝ => K s w v) (KD t w v) t ∧
            KD t w v + Dnat (Dnat (fun x : S4 => K t (x,w.2) v)) w.1 = Err t w v) →
        ∀ C₀ C₁ : ℝ, 0 ≤ C₀ → 0 ≤ C₁ →
          (∀ t ∈ band, ∀ (w : S4 × S4) (v : Famb),
            ‖K t w v‖ ≤ C₀ * gauss t w * ‖v‖ ∧
            ‖K t w v - gauss t w • U w v‖ ≤ C₀ * t * gauss t w * ‖v‖) →
          (∀ t ∈ band, ∀ (w : S4 × S4) (v : Famb),
            ‖Err t w v‖ ≤ C₁ * (((4 * Real.pi * t) ^ 2)⁻¹ * t ^ (m+2)) *
              Real.exp (-(angle w ^ 2) / (32 * t)) * ‖v‖) →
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

theorem the_actual_finite_round_parametrix_supplies_the_exact_graph_residual_and_schur_inputs : exactAssembledGraphResidualAndSchurClaim.{u} := by
  unfold exactAssembledGraphResidualAndSchurClaim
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
  have columnGraph :=
    S4NativeSmoothProjectedColumnGraphSquare.original_smooth_projected_columns_are_in_the_same_native_dirac_square_with_exact_reads
      E A hA hC hMetric gSP gSM iSP iSM n IP IM JP JM Xi J P hJP hJM hP
      hIPSm hIMSm hJPSm hJMSm hJ TP TM D D₂ hD hD₂ hPlusGraph hMinusGraph
  run_tac do liftM (recordBoundary "B676_SAME_NATIVE_DIRAC_SQUARE_AND_EXACT_COLUMN_READS")
  intro band M Ker joint projected angle gauss k m hm ρ L LD R U₀ hPatches K KD Err U
    hUSmooth hUDiagonal hKSmooth hEvolution C₀ C₁ hC₀ hC₁ hInitial hErr
  have hJointSum (pieces : Fin k → Ker) (hPieces : ∀ i, joint (pieces i)) :
      joint (fun t w => ∑ i : Fin k, ρ i w.2 • pieces i t w) := by
    change ContinuousOn
      (fun q : ℝ × (S4 × S4) => ∑ i : Fin k, ρ i q.2.2 • pieces i q.1 q.2)
      {q | q.1 ∈ band}
    apply continuousOn_finsetSum
    intro i hi
    have hWeight : Continuous (fun q : ℝ × (S4 × S4) => ρ i q.2.2) :=
      (hPatches i).1.comp (continuous_snd.comp continuous_snd)
    exact hWeight.continuousOn.smul (hPieces i)
  have hKJoint : joint K := hJointSum L (fun i => (hPatches i).2.1)
  have hKDJoint : joint KD := hJointSum LD (fun i => (hPatches i).2.2.1)
  have hErrJoint : joint Err := hJointSum R (fun i => (hPatches i).2.2.2)
  have hProjK : projected K := by
    intro t ht x y
    constructor
    · apply ContinuousLinearMap.ext
      intro v
      exact (hEvolution t ht.1 (x,y) v).1
    · apply ContinuousLinearMap.ext
      intro v
      exact (hEvolution t ht.1 (x,y) v).2.1
  have hKDLeft (t : ℝ) (ht : 0 < t) (w : S4 × S4) (v : Famb) :
      P w.1 (KD t w v) = KD t w v := by
    exact projectedDerivative ((P w.1).restrictScalars ℝ) ht
      (hEvolution t ht w v).2.2.1 (fun s hs => (hEvolution s hs w v).1)
  have hKDRight (t : ℝ) (ht : 0 < t) (w : S4 × S4) (v : Famb) :
      KD t w (P w.2 v) = KD t w v :=
    equalDerivativesOnPositive ht (hEvolution t ht w (P w.2 v)).2.2.1
      (hEvolution t ht w v).2.2.1 (fun s hs => (hEvolution s hs w v).2.1)
  have hProjKD : projected KD := by
    intro t ht x y
    constructor
    · apply ContinuousLinearMap.ext
      intro v
      exact hKDLeft t ht.1 (x,y) v
    · apply ContinuousLinearMap.ext
      intro v
      exact hKDRight t ht.1 (x,y) v
  run_tac do liftM (recordBoundary "FINITE_JOINT_CONTINUITY_AND_BOTH_TIME_DERIVATIVE_PROJECTIONS")
  have hColumn (t : ℝ) (ht : 0 < t) (y : S4) (v : Famb) :=
    columnGraph (fun p : S4 => K t (p,y) v) (hKSmooth t ht y v)
      (fun p => (hEvolution t ht (p,y) v).1)
  have hProjErr : projected Err := by
    intro t ht x y
    constructor
    · apply ContinuousLinearMap.ext
      intro v
      change P x (Err t (x,y) v) = Err t (x,y) v
      have heq : KD t (x,y) v + Dnat (Dnat (fun p : S4 => K t (p,y) v)) x =
          Err t (x,y) v := (hEvolution t ht.1 (x,y) v).2.2.2
      have hRange : P x (Dnat (Dnat (fun p : S4 => K t (p,y) v)) x) =
          Dnat (Dnat (fun p : S4 => K t (p,y) v)) x := ((hColumn t ht.1 y v).2.2.1 x).2
      rw [← heq, map_add, hKDLeft t ht.1 (x,y) v, hRange]
    · apply ContinuousLinearMap.ext
      intro v
      change Err t (x,y) (P y v) = Err t (x,y) v
      have hInput : (fun p : S4 => K t (p,y) (P y v)) = (fun p : S4 => K t (p,y) v) :=
        funext fun p => (hEvolution t ht.1 (p,y) v).2.1
      calc
        Err t (x,y) (P y v) =
          KD t (x,y) (P y v) + Dnat (Dnat (fun p : S4 => K t (p,y) (P y v))) x :=
            (hEvolution t ht.1 (x,y) (P y v)).2.2.2.symm
        _ = KD t (x,y) v + Dnat (Dnat (fun p : S4 => K t (p,y) v)) x := by
          rw [hKDRight t ht.1 (x,y) v, hInput]
        _ = Err t (x,y) v := (hEvolution t ht.1 (x,y) v).2.2.2
  refine ⟨hKJoint, hKDJoint, hErrJoint, hProjK, hProjKD, hProjErr, ?_, hUDiagonal, ?_, ?_, ?_, ?_⟩
  · exact fun v => (hUSmooth v).continuous
  · intro t ht w v
    exact ⟨(hEvolution t ht.1 w v).2.2.1, hInitial t ht w v⟩
  · intro t ht ht₁ y v
    obtain ⟨x, _, z, b, _, d, hValues, hb, _, hd, _, _, hGraph⟩ :=
      (hColumn t ht y v).2.2.2
    refine ⟨x, z, b, d, hGraph, hb, hd, fun p => ⟨(hValues p).1, ?_⟩⟩
    calc
      d p = Dnat (Dnat (fun x : S4 => K t (x,y) v)) p := (hValues p).2.2
      _ = Err t (p,y) v - KD t (p,y) v := by
        apply eq_sub_of_add_eq
        exact (add_comm _ _).trans (hEvolution t ht (p,y) v).2.2.2
  · intro t ht w
    have htpos : 0 < t := ht.1
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    have hpi : (4 * Real.pi) ≠ 0 := by positivity
    have hc := cancelHeatPower hpi htpos.ne' m
    have he : Real.exp (-(angle w ^ 2) / (32 * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    calc
      ‖Err t w v‖ ≤ C₁ * (((4 * Real.pi * t) ^ 2)⁻¹ * t ^ (m+2)) *
          Real.exp (-(angle w ^ 2) / (32 * t)) * ‖v‖ := hErr t ht w v
      _ ≤ (C₁ * ((4 * Real.pi) ^ 2)⁻¹) * t ^ m * ‖v‖ := by
        rw [hc]
        calc
          _ ≤ C₁ * (((4 * Real.pi) ^ 2)⁻¹ * t ^ m) * 1 * ‖v‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) (norm_nonneg _)
          _ = _ := by ring
  · run_tac do liftM (recordBoundary "B666_SAME_FINITE_RESIDUAL_AND_NATIVE_COLUMN_GRAPH")
    obtain ⟨hAngle, _, _, Cg, hCg, hMass, _⟩ :=
      S4NativeRoundGaussianConvolution.original_round_volume_has_uniform_gaussian_mass_and_convolution
    let B := C₀ * ((4 * Real.pi) ^ 2)⁻¹ * (16 * Cg)
    refine ⟨B, by dsimp [B]; positivity, ?_⟩
    intro t ht x
    have htpos : 0 < t := ht.1
    have hOp (w : S4 × S4) : ‖K t w‖ ≤ C₀ * gauss t w :=
      ContinuousLinearMap.opNorm_le_bound _ (by dsimp [gauss]; positivity)
        (fun v => (hInitial t ht w v).1)
    have hRowContinuous : Continuous (fun y : S4 => K t (x,y)) :=
      continuousFixedTimeSlice K band hKJoint ht (fun y : S4 => (x,y))
        ((continuous_const : Continuous (fun _ : S4 => x)).prodMk continuous_id)
    have hColumnContinuous : Continuous (fun y : S4 => K t (y,x)) :=
      continuousFixedTimeSlice K band hKJoint ht (fun y : S4 => (y,x))
        (continuous_id.prodMk (continuous_const : Continuous (fun _ : S4 => x)))
    have hRowInt : Integrable (fun y : S4 => ‖K t (x,y)‖) μ :=
      hRowContinuous.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hColumnInt : Integrable (fun y : S4 => ‖K t (y,x)‖) μ :=
      hColumnContinuous.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    let G (y : S4) := Real.exp (-(InnerProductGeometry.angle (x : E5) (y : E5) ^ 2) / (4*t))
    obtain ⟨hG, hGInt⟩ : Integrable G μ ∧ (∫ y, G y ∂μ) ≤ Cg * (4*t)^2 :=
      hMass (4*t) x (by positivity)
    refine ⟨hRowInt, hColumnInt, ?_, ?_⟩
    · exact gaussianMassGivesUniformIntegral μ t C₀ Cg htpos hC₀ hRowInt hG hGInt (fun y => by
        have h := hOp (x,y)
        change ‖K t (x,y)‖ ≤ C₀ * (((4 * Real.pi * t) ^ 2)⁻¹ *
          Real.exp (-(InnerProductGeometry.angle (y : E5) (x : E5) ^ 2) / (4*t))) at h
        have hSymm : InnerProductGeometry.angle (y : E5) (x : E5) =
            InnerProductGeometry.angle (x : E5) (y : E5) := (hAngle y x).2.2
        rw [hSymm] at h
        simpa only [G, mul_assoc] using h)
    · exact gaussianMassGivesUniformIntegral μ t C₀ Cg htpos hC₀ hColumnInt hG hGInt (fun y => by
        have h := hOp (y,x)
        change ‖K t (y,x)‖ ≤ C₀ * (((4 * Real.pi * t) ^ 2)⁻¹ *
          Real.exp (-(InnerProductGeometry.angle (x : E5) (y : E5) ^ 2) / (4*t))) at h
        simpa only [G, mul_assoc] using h)

run_cmd recordBoundary "B634_BOTH_EXACT_ORIGINAL_ROUND_SCHUR_ORIENTATIONS"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ActualAssembledParametrixGraphResidualAndSchurData
