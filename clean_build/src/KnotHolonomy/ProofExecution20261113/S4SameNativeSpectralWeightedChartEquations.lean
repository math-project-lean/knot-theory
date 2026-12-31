import KnotHolonomy.ProofExecution20261113.S4NativeWeakDiracWeightedCoordinateTest
import KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
import KnotHolonomy.ProofExecution20261113.S4OutwardRoundVolumeMeasure
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Measure.WithDensity

noncomputable section
open Set Function Filter Bundle Manifold Module Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
open scoped BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate MeasureTheory KnotHolonomy.ProofExecution20261113.S4RoundVolume

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2900000

attribute [local instance] KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusSMulCommClassComplexReal
set_option debug.skipKernelTC false
set_option linter.ambiguousOpen false
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.S4SameNativeSpectralWeightedChartEquations



private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B590:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_e805953f9665_B590_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B590" then
    IO.FS.withFile "B590_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Sphere := S4StereographicMetric.S4
private abbrev Fiber := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev volume4 : Measure E4 := volume
private abbrev weight (x : E4) : ℝ := conformalFactor x ^ 4

private theorem weight_positive (x : E4) : 0 < weight x :=
  pow_pos (conformalFactor_positive x) 4

private theorem weight_smooth : ContDiff ℝ ∞ weight := by
  have hDenom : ContDiff ℝ ∞ denominator := contDiff_const.add (contDiff_norm_sq ℝ)
  have hCF : ContDiff ℝ ∞ conformalFactor :=
    contDiff_const.div hDenom (fun x => (denominator_positive x).ne')
  exact hCF.pow 4

private theorem original_round_ae_pullback (c : Bool) {R : Sphere → Prop}
    (h : ∀ᵐ y ∂S4RoundVolume.roundVolume, R y) :
    ∀ᵐ x ∂volume4, R (sphereMap c x) := by
  let density := fun x : E4 => ENNReal.ofReal (weight x)
  let weighted := volume4.withDensity density
  have hMap : S4RoundVolume.roundVolume = Measure.map (sphereMap c) weighted :=
    (S4OutwardRoundVolumeMeasure.roundVolume_stereographic_integral c).1
  have hMapped : ∀ᵐ y ∂(Measure.map (sphereMap c) weighted), R y := hMap ▸ h
  have hc : Measurable (sphereMap c) := (sphereMap_smooth c 0).continuous.measurable
  have hWeighted : ∀ᵐ x ∂weighted, R (sphereMap c x) := ae_of_ae_map hc.aemeasurable hMapped
  have hMeas : Measurable density := weight_smooth.continuous.measurable.ennreal_ofReal
  have hVolume := (ae_withDensity_iff hMeas).1 hWeighted
  exact hVolume.mono (fun x hx => hx (ENNReal.ofReal_pos.mpr (weight_positive x)).ne')

private theorem raw_ae_of_quotient_eq {V : Sphere → Type*} [∀ p, Norm (V p)]
    [TopologicalSpace (Bundle.TotalSpace TensorModel V)]
    (s t : RoundL2Raw V)
    (h : Quotient.mk (roundL2SectionSetoid V) s = Quotient.mk (roundL2SectionSetoid V) t) :
    ∀ᵐ y ∂S4RoundVolume.roundVolume, s.1 y = t.1 y :=
  (roundL2SectionSetoid_value V s t).1 (Quotient.exact h)

private theorem transport_integrable_pair {X : Type*} [MeasurableSpace X] (m : Measure X)
    {f f' g g' : X → ℂ} (hf : f =ᵐ[m] f') (hg : g =ᵐ[m] g')
    (h : Integrable f m ∧ Integrable g m ∧ (∫ x, f x ∂m) = ∫ x, g x ∂m) :
    Integrable f' m ∧ Integrable g' m ∧ (∫ x, f' x ∂m) = ∫ x, g' x ∂m :=
  ⟨h.1.congr hf, h.2.1.congr hg,
    (integral_congr_ae hf).symm.trans (h.2.2.trans (integral_congr_ae hg))⟩

private theorem coordinate_smul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (b : (Fin 2 × Fin 2) → V) (a : ℂ) (z : V) :
    (WithLp.toLp 2 (fun j => inner ℂ (b j) (a • z)) : Fiber) =
      a • WithLp.toLp 2 (fun j => inner ℂ (b j) z) := by
  rw [← WithLp.toLp_smul]
  congr 1
  funext j
  simp only [inner_smul_right, Pi.smul_apply, smul_eq_mul]

run_cmd recordBoundary "EXACT_ROUND_MEASURE_AND_QUOTIENT_TRANSPORT"

set_option linter.unusedTactic false in
theorem same_native_closed_dirac_eigen_graph_gives_both_weighted_chart_equations.{u} :
let S4 := S4StereographicMetric.S4;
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
∀ (a b : S4) (c : Bool),
  let Uplus := S4LocalTwistedCharts.plusBase E a b;
  let Uminus := S4LocalTwistedCharts.minusBase E a b;
  let O := sphereMap c ⁻¹' (Uplus ∩ Uminus);
  let B := Fin 2 × Fin 2;
  let C := EuclideanSpace ℂ B;
  let p := sphereMap c;
  let Y := fun (i : Fin 4) (x : E4) => nativeTangent c x (basis i);
  let q := fun x : E4 => (conformalFactor x ^ 2)⁻¹;
  let cp := fun (j : B) (y : S4) =>
    ((S4LocalTwistedCharts.plusChart a).symmL ℂ y (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
      (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 y);
  let cm := fun (j : B) (y : S4) =>
    ((S4LocalTwistedCharts.minusChart a).symmL ℂ y (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
      (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 y);
  let coordP := fun (y : S4) (z : TwistedPlus E y) =>
    (WithLp.toLp 2 (fun j : B => inner ℂ (cp j y) z) : C);
  let coordM := fun (y : S4) (z : TwistedMinus E y) =>
    (WithLp.toLp 2 (fun j : B => inner ℂ (cm j y) z) : C);
  let Dplus := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
  let Dminus := S4TwistedCovariantDerivative.tensorConnectionMinus E A;
  let γP := fun (i : Fin 4) (j : B) (x : E4) => coordP (p x) (Dplus (cp j) (p x) (Y i x));
  let γM := fun (i : Fin 4) (j : B) (x : E4) => coordM (p x) (Dminus (cm j) (p x) (Y i x));
  ∃ (P Q : Fin 4 → E4 → C →L[ℂ] C) (L N : E4 → C →L[ℂ] C),
    (∀ (i : Fin 4) (x : E4) (v : C),
      P i x v = ∑ j : B, v j • coordM (p x)
        (S4TwistedClifford.twistedCliffordPlus E (p x) (q x • Y i x) (cp j (p x)))) ∧
    (∀ (i : Fin 4) (x : E4) (v : C),
      Q i x v = ∑ j : B, v j • coordP (p x)
        (S4TwistedClifford.twistedCliffordMinus E (p x) (q x • Y i x) (cm j (p x)))) ∧
    (∀ (x : E4) (v : C), L x v = ∑ i : Fin 4, P i x (∑ j : B, v j • γP i j x)) ∧
    (∀ (x : E4) (v : C), N x v = ∑ i : Fin 4, Q i x (∑ j : B, v j • γM i j x)) ∧
    (∀ i : Fin 4, ContDiffOn ℝ ∞ (P i) O ∧ ContDiffOn ℝ ∞ (Q i) O) ∧
    (ContDiffOn ℝ ∞ L O ∧ ContDiffOn ℝ ∞ N O) ∧
    (∀ x : E4, x ∈ O → ∀ (ξ : E4) (v : C),
      ‖∑ i : Fin 4, ξ i • P i x v‖ ^ 2 = q x * (∑ i : Fin 4, (ξ i) ^ 2) * ‖v‖ ^ 2 ∧
      ‖∑ i : Fin 4, ξ i • Q i x v‖ ^ 2 = q x * (∑ i : Fin 4, (ξ i) ^ 2) * ‖v‖ ^ 2) ∧
    (∀ σ : (y : S4) → TwistedPlus E y,
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun y : S4 => Bundle.TotalSpace.mk' TensorModel y (σ y)) Uplus →
      let f := fun x : E4 => coordP (p x) (σ (p x));
      ContDiffOn ℝ ∞ f O ∧
      ∀ x : E4, x ∈ O →
        coordM (p x) (S4TwistedDirac.diracPlus E A σ (p x)) =
          (∑ i : Fin 4, P i x (fderiv ℝ f x (basis i))) + L x (f x)) ∧
    (∀ σ : (y : S4) → TwistedMinus E y,
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun y : S4 => Bundle.TotalSpace.mk' TensorModel y (σ y)) Uminus →
      let f := fun x : E4 => coordM (p x) (σ (p x));
      ContDiffOn ℝ ∞ f O ∧
      ∀ x : E4, x ∈ O →
        coordP (p x) (S4TwistedDirac.diracMinus E A σ (p x)) =
          (∑ i : Fin 4, Q i x (fderiv ℝ f x (basis i))) + N x (f x)) ∧
    (let μ : Measure E4 := volume;
     let w := fun x : E4 => conformalFactor x ^ 4;
     let F := fun (ψ : E4 → C) (x : E4) =>
       (∑ i : Fin 4, P i x (fderiv ℝ ψ x (basis i))) + L x (ψ x);
     let R := fun (η : E4 → C) (x : E4) =>
       (∑ i : Fin 4, Q i x (fderiv ℝ η x (basis i))) + N x (η x);
     ∀ ψ η : E4 → C,
       ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ O →
       ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ O →
       Integrable (fun x : E4 => w x • inner ℂ (η x) (F ψ x)) μ ∧
       Integrable (fun x : E4 => w x • inner ℂ (R η x) (ψ x)) μ ∧
       (∫ x : E4, w x • inner ℂ (η x) (F ψ x) ∂μ) =
         ∫ x : E4, w x • inner ℂ (R η x) (ψ x) ∂μ) ∧
    (let ν := S4RoundVolume.roundVolume;
     let μ : Measure E4 := volume;
     let w := fun x : E4 => conformalFactor x ^ 4;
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
     let actP := fun (φ : E4 → C) (x : E4) =>
       (∑ i : Fin 4, P i x (fderiv ℝ φ x (basis i))) + L x (φ x);
     let actM := fun (φ : E4 → C) (x : E4) =>
       (∑ i : Fin 4, Q i x (fderiv ℝ φ x (basis i))) + N x (φ x);
     let WEqn := fun (adj : (E4 → C) → E4 → C) (u f : E4 → C) =>
       ∀ φ : E4 → C, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
         Integrable (fun x : E4 => w x • inner ℂ (φ x) (f x)) μ ∧
         Integrable (fun x : E4 => w x • inner ℂ (adj φ x) (u x)) μ ∧
         (∫ x : E4, w x • inner ℂ (φ x) (f x) ∂μ) =
           ∫ x : E4, w x • inner ℂ (adj φ x) (u x) ∂μ;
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
           (∀ (a : ℂ) (s : RP), ∃ r : RP, qp r = a • qp s ∧ ∀ᵐ y ∂ν, r.1 y = a • s.1 y) →
           (∀ (a : ℂ) (s : RM), ∃ r : RM, qm r = a • qm s ∧ ∀ᵐ y ∂ν, r.1 y = a • s.1 y) →
           ∀ (lam : ℝ) (s : RP) (t : RM),
             let v : H := WithLp.toLp 2 (qp s,qm t);
             (v,(lam : ℂ) • v) ∈ D.graph →
             let up := fun x : E4 => coordP (p x) (s.1 (p x));
             let um := fun x : E4 => coordM (p x) (t.1 (p x));
             (∀ K : Set E4, IsCompact K → K ⊆ O →
               MemLp up 2 (μ.restrict K) ∧ MemLp um 2 (μ.restrict K)) ∧
             WEqn actM up (fun x : E4 => (lam : ℂ) • um x) ∧
             WEqn actP um (fun x : E4 => (lam : ℂ) • up x)) := by

  intro S4 E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC hHermitian a b c Uplus Uminus O B C p Y q cp cm coordP coordM Dplus Dminus γP γM
  obtain ⟨P, Q, L, N, hP, hQ, hL, hN, hPQ, hLN, hSymbol, hOperatorP, hOperatorM, hGreen, hRaw⟩ :=
    S4NativeWeakDiracWeightedCoordinateTest.native_original_weak_dirac_weighted_coordinate_test
      E A hA hC hHermitian a b c
  refine ⟨P, Q, L, N, hP, hQ, hL, hN, hPQ, hLN, hSymbol, hOperatorP, hOperatorM, hGreen, ?_⟩
  run_tac do
    liftM (recordBoundary "ACTUAL_B350_WEIGHTED_CHART_DATA")
  intro ν μ w VP VM RP RM sP sM SP SM qp qm WeakP WeakM MaxP MaxM actP actM WEqn gSP gSM
  letI : NormedAddCommGroup SP := gSP
  letI : NormedAddCommGroup SM := gSM
  letI : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro iSP iSM
  letI : InnerProductSpace ℂ SP := iSP
  letI : InnerProductSpace ℂ SM := iSM
  intro H TP TM D hMaxP hMaxM hSplit hScalarP hScalarM lam s t v hv up um
  have hPairs := (hSplit v ((lam : ℂ) • v)).1 hv
  change (qp s,(lam : ℂ) • qm t) ∈ TP.graph ∧ (qm t,(lam : ℂ) • qp s) ∈ TM.graph at hPairs
  have hGP : (qp s,(lam : ℂ) • qm t) ∈ MaxP := by
    rw [hMaxP]
    exact hPairs.1
  have hGM : (qm t,(lam : ℂ) • qp s) ∈ MaxM := by
    rw [hMaxM]
    exact hPairs.2
  change ∃ (s₀ : RP) (dt₀ : RM), (qp s,(lam : ℂ) • qm t) = (qp s₀,qm dt₀) ∧ WeakP s₀ dt₀ at hGP
  change ∃ (t₀ : RM) (ds₀ : RP), (qm t,(lam : ℂ) • qp s) = (qm t₀,qp ds₀) ∧ WeakM t₀ ds₀ at hGM
  obtain ⟨s₀, dt₀, hPairP, hWeakP⟩ := hGP
  obtain ⟨t₀, ds₀, hPairM, hWeakM⟩ := hGM
  obtain ⟨ds, hqds, hds⟩ := hScalarP (lam : ℂ) s
  obtain ⟨dt, hqdt, hdt⟩ := hScalarM (lam : ℂ) t
  have hSP : qp s₀ = qp s := (congrArg Prod.fst hPairP).symm
  have hTM : qm t₀ = qm t := (congrArg Prod.fst hPairM).symm
  have hDT : qm dt₀ = qm dt := (congrArg Prod.snd hPairP).symm.trans hqdt.symm
  have hDS : qp ds₀ = qp ds := (congrArg Prod.snd hPairM).symm.trans hqds.symm
  have hsAE : ∀ᵐ y ∂ν, s₀.1 y = s.1 y := raw_ae_of_quotient_eq s₀ s hSP
  have htAE : ∀ᵐ y ∂ν, t₀.1 y = t.1 y := raw_ae_of_quotient_eq t₀ t hTM
  have hdtAE : ∀ᵐ y ∂ν, dt₀.1 y = dt.1 y := raw_ae_of_quotient_eq dt₀ dt hDT
  have hdsAE : ∀ᵐ y ∂ν, ds₀.1 y = ds.1 y := raw_ae_of_quotient_eq ds₀ ds hDS
  have hWp : WeakP s dt := by
    intro η hη
    exact transport_integrable_pair ν
      (hdtAE.mono fun y hy => congrArg (fun z : VM y => inner ℂ (η y) z) hy)
      (hsAE.mono fun y hy => congrArg
        (fun z : VP y => inner ℂ (S4TwistedDirac.diracMinus E A η y) z) hy)
      (hWeakP η hη)
  have hWm : WeakM t ds := by
    intro η hη
    exact transport_integrable_pair ν
      (hdsAE.mono fun y hy => congrArg (fun z : VP y => inner ℂ (η y) z) hy)
      (htAE.mono fun y hy => congrArg
        (fun z : VM y => inner ℂ (S4TwistedDirac.diracPlus E A η y) z) hy)
      (hWeakM η hη)
  run_tac do
    liftM (recordBoundary "SAME_EIGENVECTOR_AND_SCALAR_RAW_SECTIONS")
  have hChartP := hRaw.1 s dt hWp
  have hChartM := hRaw.2 t ds hWm
  let outP : E4 → C := fun x => coordP (p x) (ds.1 (p x))
  let outM : E4 → C := fun x => coordM (p x) (dt.1 (p x))
  have hOutP : outP =ᵐ[μ] fun x => (lam : ℂ) • up x := by
    have hSome : ∀ᵐ x ∂μ, ds.1 (p x) = (lam : ℂ) • s.1 (p x) :=
      original_round_ae_pullback c hds
    filter_upwards [hSome] with x hx
    change coordP (p x) (ds.1 (p x)) = (lam : ℂ) • coordP (p x) (s.1 (p x))
    rw [hx]
    exact coordinate_smul (fun j : B => cp j (p x)) (lam : ℂ) (s.1 (p x))
  have hOutM : outM =ᵐ[μ] fun x => (lam : ℂ) • um x := by
    have hSome : ∀ᵐ x ∂μ, dt.1 (p x) = (lam : ℂ) • t.1 (p x) :=
      original_round_ae_pullback c hdt
    filter_upwards [hSome] with x hx
    change coordM (p x) (dt.1 (p x)) = (lam : ℂ) • coordM (p x) (t.1 (p x))
    rw [hx]
    exact coordinate_smul (fun j : B => cm j (p x)) (lam : ℂ) (t.1 (p x))
  refine ⟨fun K hK hKO => ⟨(hChartP.1 K hK hKO).1, (hChartM.1 K hK hKO).1⟩, ?_, ?_⟩
  · intro φ hφ hCompact hSupport
    have hEqn : WEqn actM up outM := hChartP.2
    exact transport_integrable_pair μ
      (hOutM.mono fun x hx => congrArg (fun z : C => w x • inner ℂ (φ x) z) hx)
      (Filter.EventuallyEq.rfl) (hEqn φ hφ hCompact hSupport)
  · intro φ hφ hCompact hSupport
    have hEqn : WEqn actP um outP := hChartM.2
    exact transport_integrable_pair μ
      (hOutP.mono fun x hx => congrArg (fun z : C => w x • inner ℂ (φ x) z) hx)
      (Filter.EventuallyEq.rfl) (hEqn φ hφ hCompact hSupport)

run_cmd recordBoundary "BOTH_ORIGINAL_WEIGHTED_CHART_EQUATIONS"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameNativeSpectralWeightedChartEquations
