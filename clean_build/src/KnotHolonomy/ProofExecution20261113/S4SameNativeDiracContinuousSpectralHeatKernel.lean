import KnotHolonomy.ProofExecution20261113.S4SameNativeHilbertBasisPointwiseSpectralReadout
import KnotHolonomy.ProofExecution20261113.S4SameCoordinateSpectralHeatKernel
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

noncomputable section
open Set Function Filter Bundle Manifold Module Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient KnotHolonomy.ProofExecution20261113.S4RoundL2Projection
open scoped BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate MeasureTheory KnotHolonomy.ProofExecution20261113.S4RoundVolume _root_.Topology

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 70000
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4SameNativeDiracContinuousSpectralHeatKernel
universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B606:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_2cf1f8eb263f_B606_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B606" then
    IO.FS.withFile "B606_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

set_option linter.unusedTactic false in
theorem same_native_dirac_heat_has_continuous_pointwise_range_kernel :
let S4 := S4StereographicMetric.S4;
letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
(∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
  ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
    (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
  ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
    A (fun q => f q • t q) q v = f q • A t q v + (mvfderiv (𝓡 4) f q v) • t q) →
(∀ (s t : (q : S4) → E.Fiber q),
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
    (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
    (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
  ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
    mvfderiv (𝓡 4) (fun x : S4 => inner ℂ (s x) (t x)) q v =
      inner ℂ (A s q v) (t q) + inner ℂ (s q) (A t q v)) →
let ν := S4RoundVolume.roundVolume;
let VP := TwistedPlus E;
let VM := TwistedMinus E;
let RP := RoundL2Raw VP;
let RM := RoundL2Raw VM;
let sP := roundL2SectionSetoid VP;
let sM := roundL2SectionSetoid VM;
let SP := Quotient sP;
let SM := Quotient sM;
let qp := Quotient.mk sP;
let qm := Quotient.mk sM;
let WeakP := fun (s : RP) (t : RM) =>
  ∀ η : (y : S4) → VM y,
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun y : S4 => Bundle.TotalSpace.mk' TensorModel y (η y)) →
    Integrable (fun y : S4 => inner ℂ (η y) (t.1 y)) ν ∧
    Integrable (fun y : S4 => inner ℂ (S4TwistedDirac.diracMinus E A η y) (s.1 y)) ν ∧
    (∫ y : S4, inner ℂ (η y) (t.1 y) ∂ν) =
      ∫ y : S4, inner ℂ (S4TwistedDirac.diracMinus E A η y) (s.1 y) ∂ν;
let WeakM := fun (s : RM) (t : RP) =>
  ∀ η : (y : S4) → VP y,
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun y : S4 => Bundle.TotalSpace.mk' TensorModel y (η y)) →
    Integrable (fun y : S4 => inner ℂ (η y) (t.1 y)) ν ∧
    Integrable (fun y : S4 => inner ℂ (S4TwistedDirac.diracPlus E A η y) (s.1 y)) ν ∧
    (∫ y : S4, inner ℂ (η y) (t.1 y) ∂ν) =
      ∫ y : S4, inner ℂ (S4TwistedDirac.diracPlus E A η y) (s.1 y) ∂ν;
let MaxP : Set (SP × SM) := {x | ∃ (s : RP) (t : RM), x = (qp s,qm t) ∧ WeakP s t};
let MaxM : Set (SM × SP) := {x | ∃ (s : RM) (t : RP), x = (qm s,qp t) ∧ WeakM s t};
∀ (gSP : NormedAddCommGroup SP) (gSM : NormedAddCommGroup SM),
  letI : NormedAddCommGroup SP := gSP;
  letI : NormedAddCommGroup SM := gSM;
  letI : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace;
  letI : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace;
  ∀ (iSP : InnerProductSpace ℂ SP) (iSM : InnerProductSpace ℂ SM),
    letI : InnerProductSpace ℂ SP := iSP;
    letI : InnerProductSpace ℂ SM := iSM;
    let H := WithLp 2 (SP × SM);
    ∀ (TP : SP →ₗ.[ℂ] SM) (TM : SM →ₗ.[ℂ] SP) (D : H →ₗ.[ℂ] H),
      MaxP = (TP.graph : Set (SP × SM)) →
      MaxM = (TM.graph : Set (SM × SP)) →
      (∀ x y : H, (x,y) ∈ D.graph ↔
        ((WithLp.ofLp x).1,(WithLp.ofLp y).2) ∈ TP.graph ∧
        ((WithLp.ofLp x).2,(WithLp.ofLp y).1) ∈ TM.graph) →
      (∀ s : RP, ‖qp s‖ ^ 2 = ∫ y : S4, ‖s.1 y‖ ^ 2 ∂ν) →
      (∀ t : RM, ‖qm t‖ ^ 2 = ∫ y : S4, ‖t.1 y‖ ^ 2 ∂ν) →
      (∀ s t : RP, inner ℂ (qp s) (qp t) = ∫ y : S4, inner ℂ (s.1 y) (t.1 y) ∂ν) →
      (∀ s t : RM, inner ℂ (qm s) (qm t) = ∫ y : S4, inner ℂ (s.1 y) (t.1 y) ∂ν) →
      ∀ (hComplete : CompleteSpace H),
        letI : CompleteSpace H := hComplete;
        ∀ (ι : Type v) [Countable ι] (b : HilbertBasis ι ℂ H) (ev : ι → ℝ)
          (Ccount : ℝ) (HT : NNReal → H →L[ℂ] H),
          (∀ j, (b j,(ev j : ℂ) • b j) ∈ D.graph) →
          0 ≤ Ccount →
          (∀ Λ : ℝ, 0 ≤ Λ →
            let band : Set ι := {j | |ev j| ≤ Λ};
            band.Finite ∧ (band.ncard : ℝ) ≤ Ccount * (1 + Λ) ^ 4) →
          (∀ (t : NNReal) (f : H) (j : ι),
            b.repr (HT t f) j = (Real.exp (-(t : ℝ) * (ev j) ^ 2) : ℂ) * b.repr f j) →
          ∃ n : ℕ,
            let C := EuclideanSpace ℂ (Fin n);
            let F := EuclideanSpace ℂ (Fin (n+n));
            ∃ (IP : (p : S4) → VP p →ₗᵢ[ℂ] C) (IM : (p : S4) → VM p →ₗᵢ[ℂ] C)
              (JP : (p : S4) → C →ₗ[ℂ] VP p) (JM : (p : S4) → C →ₗ[ℂ] VM p)
              (PP PM : S4 → C →L[ℂ] C) (cP : Continuous PP)
              (bP : ∀ p y, ‖PP p y‖ ≤ ‖y‖) (cM : Continuous PM)
              (bM : ∀ p y, ‖PM p y‖ ≤ ‖y‖),
              let QP := roundL2FieldOperator n PP cP bP;
              let QM := roundL2FieldOperator n PM cM bM;
              let UP := LinearMap.range QP.toLinearMap;
              let UM := LinearMap.range QM.toLinearMap;
              ∃ (eP : SP ≃ UP) (eM : SM ≃ UM),
                let encP : SP → Lp C 2 ν := fun s => (eP s).1;
                let encM : SM → Lp C 2 ν := fun s => (eM s).1;
                ∃ (LP : SP →ₗᵢ[ℂ] Lp C 2 ν) (LM : SM →ₗᵢ[ℂ] Lp C 2 ν)
                  (Xi : WithLp 2 (C × C) ≃ₗᵢ[ℂ] F) (J : H →ₗᵢ[ℂ] Lp F 2 ν)
                  (P : S4 → F →L[ℂ] F),
                  (∀ p (z : VP p), JP p (IP p z) = z) ∧
                  (∀ p (z : VM p), JM p (IM p z) = z) ∧
                  (∀ p y, PP p y = IP p (JP p y)) ∧
                  (∀ p y, PM p y = IM p (JM p y)) ∧
                  ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, C) ∞
                    (fun q : Bundle.TotalSpace TensorModel VP => IP q.proj q.snd) ∧
                  ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, C) ∞
                    (fun q : Bundle.TotalSpace TensorModel VM => IM q.proj q.snd) ∧
                  ContMDiff ((𝓡 4).prod 𝓘(ℝ, C)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
                    (fun y : S4 × C => Bundle.TotalSpace.mk' TensorModel y.1 (JP y.1 y.2)) ∧
                  ContMDiff ((𝓡 4).prod 𝓘(ℝ, C)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
                    (fun y : S4 × C => Bundle.TotalSpace.mk' TensorModel y.1 (JM y.1 y.2)) ∧
                  (∀ s : RP, (fun p : S4 => encP (qp s) p) =ᵐ[ν] fun p : S4 => IP p (s.1 p)) ∧
                  (∀ s : RM, (fun p : S4 => encM (qm s) p) =ᵐ[ν] fun p : S4 => IM p (s.1 p)) ∧
                  (∀ p (y z : C), P p (Xi (WithLp.toLp 2 (y,z))) = Xi (WithLp.toLp 2 (PP p y,PM p z))) ∧
                  (∀ p (y z : F), inner ℂ (P p y) z = inner ℂ y (P p z)) ∧
                  (∀ p (y : F), P p (P p y) = P p y) ∧
                  (∀ p (s : VP p) (t : VM p),
                    P p (Xi (WithLp.toLp 2 (IP p s,IM p t))) = Xi (WithLp.toLp 2 (IP p s,IM p t))) ∧
                  (∀ x, LP x = encP x) ∧ (∀ x, LM x = encM x) ∧
                  (∀ (x y : C) (i : Fin n), Xi (WithLp.toLp 2 (x,y)) (Fin.castAdd n i) = x i) ∧
                  (∀ (x y : C) (i : Fin n), Xi (WithLp.toLp 2 (x,y)) (Fin.natAdd n i) = y i) ∧
                  (∀ x : H, (fun p : S4 => J x p) =ᵐ[ν]
                    fun p : S4 => Xi (WithLp.toLp 2 (LP (WithLp.ofLp x).1 p, LM (WithLp.ofLp x).2 p))) ∧
                  (∀ (s : RP) (t : RM), (fun p : S4 => J (WithLp.toLp 2 (qp s, qm t) : H) p) =ᵐ[ν]
                    fun p : S4 => Xi (WithLp.toLp 2 (IP p (s.1 p), IM p (t.1 p)))) ∧
                  (∀ s t : RP, ∃ r : RP, qp r = qp s + qp t ∧ ∀ᵐ p ∂ν, r.1 p = s.1 p + t.1 p) ∧
                  (∀ (a : ℂ) (s : RP), ∃ r : RP, qp r = a • qp s ∧ ∀ᵐ p ∂ν, r.1 p = a • s.1 p) ∧
                  (∀ s t : RM, ∃ r : RM, qm r = qm s + qm t ∧ ∀ᵐ p ∂ν, r.1 p = s.1 p + t.1 p) ∧
                  (∀ (a : ℂ) (s : RM), ∃ r : RM, qm r = a • qm s ∧ ∀ᵐ p ∂ν, r.1 p = a • s.1 p) ∧
                  ∃ (σP : ι → (y : S4) → VP y) (σM : ι → (y : S4) → VM y)
                    (C₀ : ℝ) (m : ℕ),
                    let e : ι → S4 → F := fun j y =>
                      Xi (WithLp.toLp 2 (IP y (σP j y),IM y (σM j y)));
                    let w := fun (t : ℝ) (j : ι) => Real.exp (-t * (ev j) ^ 2);
                    let k := fun (t : ℝ) (x y : S4) (j : ι) =>
                      ((w t j : ℂ)) • (innerSL ℂ (e j y)).smulRight (e j x);
                    let K := fun (t : ℝ) (x y : S4) => ∑' j, k t x y j;
                    letI : BorelSpace S4 := S4RoundVolume.borelSpace;
                    letI : IsFiniteMeasure ν := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1;
                    0 ≤ C₀ ∧
                    (∀ j, ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
                      (fun y : S4 => Bundle.TotalSpace.mk' TensorModel (E := VP) y (σP j y))) ∧
                    (∀ j, ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
                      (fun y : S4 => Bundle.TotalSpace.mk' TensorModel (E := VM) y (σM j y))) ∧
                    (∀ j, ContMDiff (𝓡 4) 𝓘(ℝ, F) ∞ (e j)) ∧
                    (∀ j, Continuous (e j)) ∧
                    (∀ j, (fun y : S4 => J (b j) y) =ᵐ[ν] e j) ∧
                    (∀ j y, ‖e j y‖ ≤ C₀ * (1 + |ev j|) ^ m) ∧
                    (∀ j y, P y (e j y) = e j y) ∧
                    (∀ τ : ℝ, 0 < τ →
                      Summable (fun j : ι => C₀ ^ 2 * (1 + |ev j|) ^ (2 * m) * w τ j) ∧
                      ∀ (t : ℝ) (x y : S4), τ ≤ t →
                        (∀ j, ‖k t x y j‖ ≤ C₀ ^ 2 * (1 + |ev j|) ^ (2 * m) * w τ j) ∧
                        Summable (k t x y) ∧
                        ‖K t x y‖ ≤ ∑' j, C₀ ^ 2 * (1 + |ev j|) ^ (2 * m) * w τ j) ∧
                    ContinuousOn (fun z : ℝ × (S4 × S4) => K z.1 z.2.1 z.2.2)
                      {z : ℝ × (S4 × S4) | 0 < z.1} ∧
                    (∀ (t : ℝ), 0 < t → ∀ (x y : S4),
                      (P x).comp ((K t x y).comp (P y)) = K t x y) ∧
                    (∀ (t : ℝ), 0 < t → ∀ f : H,
                      ∃ U : ContinuousMap S4 F,
                        (∀ x : S4,
                          Integrable (fun y : S4 => K t x y (J f y)) ν ∧
                          U x = (∫ y : S4, K t x y (J f y) ∂ν) ∧
                          U x = ∑' j, (((w t j : ℂ)) * inner ℂ (b j) f) • e j x) ∧
                        ContinuousMap.toLp 2 ν ℂ U = J (HT t.toNNReal f))
 := by
  intro S4 E A
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC hHermitian ν VP VM RP RM sP sM SP SM qp qm WeakP WeakM MaxP MaxM gSP gSM
  letI : NormedAddCommGroup SP := gSP
  letI : NormedAddCommGroup SM := gSM
  letI : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro iSP iSM
  letI : InnerProductSpace ℂ SP := iSP
  letI : InnerProductSpace ℂ SM := iSM
  intro H TP TM D hMaxP hMaxM hSplit hNormP hNormM hInnerP hInnerM hComplete
  letI : CompleteSpace H := hComplete
  intro ι iCountable b ev Ccount HT hGraph hCcount hCount hHeatCoeff
  letI : Countable ι := iCountable
  letI : BorelSpace S4 := S4RoundVolume.borelSpace
  letI : IsFiniteMeasure ν := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1
  classical
  obtain ⟨n, IP, IM, JP, JM, PP, PM, cP, bP, cM, bM, eP, eM, LP, LM, Xi, J, P,
    hJP, hJM, hPP, hPM, hIP, hIM, hSmoothJP, hSmoothJM,
    hEncP, hEncM, hBlock, hSelf, hIdem, hFixed, hLP, hLM, hXiP, hXiM,
    hJ, hJRaw, hAddP, hScalarP, hAddM, hScalarM, hBasis⟩ :=
    S4SameNativeHilbertBasisPointwiseSpectralReadout.same_native_dirac_hilbert_basis_has_orthogonal_pointwise_spectral_readout
      E A hA hC hHermitian gSP gSM iSP iSM TP TM D hMaxP hMaxM hSplit
      hNormP hNormM hInnerP hInnerM hComplete ι b ev hGraph
  obtain ⟨σP, σM, C₀, m, hC₀, hσP, hσM, hSmooth, hContinuous, hAE, hSize, hBasisFixed⟩ :=
    hBasis
  run_tac do
    liftM (recordBoundary "ACTUAL_B604_SINGLE_NATIVE_BASIS_READOUT_READY")
  let F := EuclideanSpace ℂ (Fin (n+n))
  let e : ι → S4 → F := fun j y =>
    Xi (WithLp.toLp 2 (IP y (σP j y), IM y (σM j y)))
  have hBands (N : ℕ) : Set.Finite {j : ι | |ev j| ≤ (N : ℝ)} ∧
      ((Set.ncard {j : ι | |ev j| ≤ (N : ℝ)} : ℕ) : ℝ) ≤
        Ccount * ((N : ℝ) + 1) ^ 4 := by
    simpa only [add_comm (1 : ℝ) (N : ℝ)] using hCount (N : ℝ) (Nat.cast_nonneg N)
  let w (t : ℝ) (j : ι) : ℝ := Real.exp (-t * (ev j) ^ 2)
  let HTreal (t : ℝ) : H →L[ℂ] H := HT t.toNNReal
  have hHTreal (t : ℝ) (ht : 0 < t) (f : H) :
      HTreal t f = ∑' j, ((w t j : ℂ) * inner ℂ (b j) f) • b j := by
    have hSum := b.hasSum_repr (HT t.toNNReal f)
    have hCoordinate (j : ι) :
        b.repr (HT t.toNNReal f) j = (w t j : ℂ) * inner ℂ (b j) f := by
      change _ = (Real.exp (-t * (ev j) ^ 2) : ℂ) * inner ℂ (b j) f
      rw [hHeatCoeff t.toNNReal f j, Real.coe_toNNReal t ht.le, b.repr_apply_apply f j]
    change HT t.toNNReal f = _
    exact hSum.tsum_eq.symm.trans (tsum_congr fun j => congrArg (fun c : ℂ => c • b j) (hCoordinate j))
  have hUnit (j : ι) : ‖b j‖ = 1 := b.orthonormal.norm_eq_one j
  run_tac do
    liftM (recordBoundary "SAME_HEAT_BASIS_COEFFICIENT_SUM_READY")
  have hMajorant :=
    S4SameCoordinateSpectralHeatKernel.original_coordinate_spectral_kernel_has_locally_uniform_majorant
      (n+n) ι ev Ccount hCcount hBands e C₀ m hC₀ hContinuous hSize
  have hRange :=
    S4SameCoordinateSpectralHeatKernel.original_spectral_kernel_respects_same_pointwise_range
      (n+n) ι ev Ccount hCcount hBands e C₀ m hC₀ hContinuous hSize P hSelf hBasisFixed
  have hIntegral :=
    S4SameCoordinateSpectralHeatKernel.original_spectral_kernel_integrates_same_heat_operator
      (n+n) ι ev Ccount hCcount hBands e C₀ m hC₀ hContinuous hSize H J b hUnit hAE HTreal hHTreal
  exact ⟨n, IP, IM, JP, JM, PP, PM, cP, bP, cM, bM, eP, eM, LP, LM, Xi, J, P,
    hJP, hJM, hPP, hPM, hIP, hIM, hSmoothJP, hSmoothJM, hEncP, hEncM, hBlock, hSelf,
    hIdem, hFixed, hLP, hLM, hXiP, hXiM, hJ, hJRaw, hAddP, hScalarP, hAddM, hScalarM,
    σP, σM, C₀, m, hC₀, hσP, hσM, hSmooth, hContinuous, hAE, hSize, hBasisFixed,
    hMajorant.1, hMajorant.2, hRange, hIntegral⟩

run_cmd recordBoundary "SAME_NATIVE_HEAT_KERNEL_WHOLE_READY"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameNativeDiracContinuousSpectralHeatKernel
