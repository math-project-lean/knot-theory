import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4TwistedUnitaryColumns
import KnotHolonomy.ProofExecution20261113.S4NativeSmoothMeasuredCovariantJet
import KnotHolonomy.ProofExecution20261113.S4NativeLocalSobolevCoordinatesL2
import KnotHolonomy.ProofExecution20261113.S4NativeCompactStereographicJetExtension
import KnotHolonomy.ProofExecution20261113.S4ComplexStereographicBochnerIntegral
import KnotHolonomy.ProofExecution20261113.S4NativeStereographicDiracWeightedGreen
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section

open Set Function Filter Bundle Manifold Module Topology
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113
open S4NativeSpinBundles S4LocalTwistedCharts S4TwistedTensorPrebundleFactory
open S4TwistedComplexVectorBundle S4TwistedClifford S4StereographicMetric
open MeasureTheory S4NativeRoundL2Quotient
open scoped BigOperators _root_.Topology Manifold ContDiff TensorProduct InnerProductSpace MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.h4Inner
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusReal
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusReal
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusTower
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusTower
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusComm
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusComm
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusComm'
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusComm'
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusBounded
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusBounded
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusContinuous
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusContinuous
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusConstContinuous
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusConstContinuous

namespace KnotHolonomy.ProofExecution20261113.S4NativeWeakDiracWeightedCoordinateTest

universe u

private abbrev S4 := S4StereographicMetric.S4

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B350:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_31293079224d_B350_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B350" then
    IO.FS.withFile "B350_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Column := Fin 2 × Fin 2
private abbrev Coordinates := EuclideanSpace ℂ Column
private abbrev roundMeasure : Measure S4 := S4RoundVolume.roundVolume
private abbrev coordinatesVolume : Measure E4 := volume

private theorem inner_in_unitary_coordinates {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (column : Column → V)
    (hReconstruct : ∀ z : V, (∑ j : Column, inner ℂ (column j) z • column j) = z)
    (z z' : V) :
    inner ℂ (WithLp.toLp 2 (fun j : Column => inner ℂ (column j) z) : Coordinates)
      (WithLp.toLp 2 (fun j : Column => inner ℂ (column j) z') : Coordinates) =
      inner ℂ z z' := by
  calc
    _ = ∑ j : Column, star (inner ℂ (column j) z) * inner ℂ (column j) z' := by
      rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro j _
      change inner ℂ (inner ℂ (column j) z) (inner ℂ (column j) z') = _
      exact RCLike.inner_apply' _ _
    _ = inner ℂ (∑ j : Column, inner ℂ (column j) z • column j) z' := by
      rw [sum_inner]
      apply Finset.sum_congr rfl
      intro j _
      exact (inner_smul_left (𝕜 := ℂ) (column j) z' (inner ℂ (column j) z)).symm
    _ = _ := by rw [hReconstruct z]

private theorem supported_round_pairing_in_coordinates (c : Bool) (U : Set S4)
    (hU : MeasurableSet U) (f : S4 → ℂ) (g : E4 → ℂ)
    (hf : Integrable f roundMeasure)
    (hfZero : ∀ y ∉ U, f y = 0) (hgZero : ∀ x ∉ sphereMap c ⁻¹' U, g x = 0)
    (hPair : EqOn (f ∘ sphereMap c) g (sphereMap c ⁻¹' U)) :
    Integrable (fun x : E4 => conformalFactor x ^ 4 • g x) coordinatesVolume ∧
      (∫ x : E4, conformalFactor x ^ 4 • g x ∂coordinatesVolume) =
        ∫ y : S4, f y ∂roundMeasure := by
  let O := sphereMap c ⁻¹' U
  let weighted (x : E4) := conformalFactor x ^ 4 • g x
  let chartWeighted (x : E4) := conformalFactor x ^ 4 • f (sphereMap c x)
  have hO : MeasurableSet O := (sphereMap_smooth c 0).continuous.measurable hU
  have hfOn : Integrable f (roundMeasure.restrict U) := hf.integrableOn
  obtain ⟨hTransport, hVolume⟩ :=
    S4ComplexStereographicBochnerIntegral.original_round_complex_stereographic_bocher_transport
      c U hU f hfOn.aestronglyMeasurable
  have hAgree : chartWeighted =ᵐ[coordinatesVolume.restrict O] weighted := by
    filter_upwards [ae_restrict_mem (μ := coordinatesVolume) hO] with x hx
    exact congrArg (fun z : ℂ => conformalFactor x ^ 4 • z) (hPair hx)
  have hChartInt : IntegrableOn chartWeighted O coordinatesVolume := hTransport.mp hfOn
  have hIntOn : IntegrableOn weighted O coordinatesVolume := hChartInt.congr_fun_ae hAgree
  have hWeightedZero (x : E4) (hx : x ∉ O) : weighted x = 0 := by
    simp only [weighted, hgZero x hx, smul_zero]
  refine ⟨hIntOn.integrable_of_forall_notMem_eq_zero hWeightedZero, ?_⟩
  calc
    (∫ x : E4, weighted x ∂coordinatesVolume) = ∫ x in O, weighted x ∂coordinatesVolume :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hWeightedZero).symm
    _ = ∫ x in O, chartWeighted x ∂coordinatesVolume := (integral_congr_ae hAgree).symm
    _ = ∫ y in U, f y ∂roundMeasure := hVolume.symm
    _ = ∫ y : S4, f y ∂roundMeasure := setIntegral_eq_integral_of_forall_compl_eq_zero hfZero


private theorem coordinate_operator_zero_off_support
    (P : Fin 4 → E4 → Coordinates →L[ℂ] Coordinates)
    (L : E4 → Coordinates →L[ℂ] Coordinates) (φ : E4 → Coordinates)
    (x : E4) (hx : x ∉ tsupport φ) :
    (∑ i : Fin 4, P i x (fderiv ℝ φ x (basis i))) + L x (φ x) = 0 := by
  simp only [fderiv_of_notMem_tsupport ℝ hx, ContinuousLinearMap.zero_apply,
    image_eq_zero_of_notMem_tsupport hx, map_zero, Finset.sum_const_zero, add_zero]

run_cmd recordBoundary "HERMITIAN_AND_BOCHNER_TRANSFER_HELPERS_END"

theorem native_original_weak_dirac_weighted_coordinate_test :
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
       (∀ (s : RoundL2Raw (TwistedPlus E)) (t : RoundL2Raw (TwistedMinus E)),
         (∀ η : (p : S4) → TwistedMinus E p,
           ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
             (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (η p)) →
           Integrable (fun p : S4 => inner ℂ (η p) (t.1 p)) ν ∧
           Integrable (fun p : S4 => inner ℂ (S4TwistedDirac.diracMinus E A η p) (s.1 p)) ν ∧
           (∫ p : S4, inner ℂ (η p) (t.1 p) ∂ν) =
             ∫ p : S4, inner ℂ (S4TwistedDirac.diracMinus E A η p) (s.1 p) ∂ν) →
         let u := fun x : E4 => coordP (p x) (s.1 (p x));
         let f := fun x : E4 => coordM (p x) (t.1 (p x));
         let adj := fun (φ : E4 → C) (x : E4) =>
           (∑ i : Fin 4, Q i x (fderiv ℝ φ x (basis i))) + N x (φ x);
         (∀ K : Set E4, IsCompact K → K ⊆ O →
           MemLp u 2 (μ.restrict K) ∧ MemLp f 2 (μ.restrict K)) ∧
         (∀ φ : E4 → C, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
           Integrable (fun x : E4 => w x • inner ℂ (φ x) (f x)) μ ∧
           Integrable (fun x : E4 => w x • inner ℂ (adj φ x) (u x)) μ ∧
           (∫ x : E4, w x • inner ℂ (φ x) (f x) ∂μ) =
             ∫ x : E4, w x • inner ℂ (adj φ x) (u x) ∂μ)) ∧
       (∀ (s : RoundL2Raw (TwistedMinus E)) (t : RoundL2Raw (TwistedPlus E)),
         (∀ η : (p : S4) → TwistedPlus E p,
           ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
             (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (η p)) →
           Integrable (fun p : S4 => inner ℂ (η p) (t.1 p)) ν ∧
           Integrable (fun p : S4 => inner ℂ (S4TwistedDirac.diracPlus E A η p) (s.1 p)) ν ∧
           (∫ p : S4, inner ℂ (η p) (t.1 p) ∂ν) =
             ∫ p : S4, inner ℂ (S4TwistedDirac.diracPlus E A η p) (s.1 p) ∂ν) →
         let u := fun x : E4 => coordM (p x) (s.1 (p x));
         let f := fun x : E4 => coordP (p x) (t.1 (p x));
         let adj := fun (φ : E4 → C) (x : E4) =>
           (∑ i : Fin 4, P i x (fderiv ℝ φ x (basis i))) + L x (φ x);
         (∀ K : Set E4, IsCompact K → K ⊆ O →
           MemLp u 2 (μ.restrict K) ∧ MemLp f 2 (μ.restrict K)) ∧
         (∀ φ : E4 → C, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
           Integrable (fun x : E4 => w x • inner ℂ (φ x) (f x)) μ ∧
           Integrable (fun x : E4 => w x • inner ℂ (adj φ x) (u x)) μ ∧
           (∫ x : E4, w x • inner ℂ (φ x) (f x) ∂μ) =
             ∫ x : E4, w x • inner ℂ (adj φ x) (u x) ∂μ))) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC hHermitian a b c Uplus Uminus O B C p Y q cp cm coordP coordM Dplus Dminus γP γM
  obtain ⟨P, Q, L, N, hP, hQ, hL, hN, hPQ, hLN, hSymbol, hOperatorP, hOperatorM, hGreen⟩ :=
    S4NativeStereographicDiracWeightedGreen.native_original_twisted_dirac_stereographic_weighted_green
      E A hA hC hHermitian a b c
  refine ⟨P, Q, L, N, hP, hQ, hL, hN, hPQ, hLN, hSymbol, hOperatorP, hOperatorM, hGreen, ?_⟩
  intro ν μ w
  have hRaw := S4NativeSmoothMeasuredCovariantJet.smooth_native_sections_and_covariant_jets_are_round_L2 E A hA hC
  have hSmoothZeroP : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun y : S4 => Bundle.TotalSpace.mk' TensorModel y ((0 : (z : S4) → TwistedPlus E z) y)) :=
    Bundle.contMDiff_zeroSection ℝ (TwistedPlus E)
  have hSmoothZeroM : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun y : S4 => Bundle.TotalSpace.mk' TensorModel y ((0 : (z : S4) → TwistedMinus E z) y)) :=
    Bundle.contMDiff_zeroSection ℝ (TwistedMinus E)
  obtain ⟨zP, jP, hzP, hjP⟩ := hRaw.1 0 hSmoothZeroP
  obtain ⟨zM, jM, hzM, hjM⟩ := hRaw.2 0 hSmoothZeroM
  let X (y : S4) (i : Fin 5) :=
    S4NativeProjectedConnection.tangentProjection y (EuclideanSpace.single i (1 : ℝ))
  have hEvalP (i : Fin 5) : ∃ r : RoundL2Raw (TwistedPlus E),
      ∀ᵐ y ∂ν, r.1 y = jP.1 y (X y i) := by
    refine ⟨zP, Filter.Eventually.of_forall (fun y => ?_)⟩
    have hJet : jP.1 y = 0 := (hjP y).trans (congrFun Dplus.zero y)
    exact (hzP y).trans (show 0 = jP.1 y (X y i) by rw [hJet, ContinuousLinearMap.zero_apply])
  have hEvalM (i : Fin 5) : ∃ r : RoundL2Raw (TwistedMinus E),
      ∀ᵐ y ∂ν, r.1 y = jM.1 y (X y i) := by
    refine ⟨zM, Filter.Eventually.of_forall (fun y => ?_)⟩
    have hJet : jM.1 y = 0 := (hjM y).trans (congrFun Dminus.zero y)
    exact (hzM y).trans (show 0 = jM.1 y (X y i) by rw [hJet, ContinuousLinearMap.zero_apply])
  have hLocalP (s : RoundL2Raw (TwistedPlus E)) (K : Set E4) (hK : IsCompact K) (hKO : K ⊆ O) :
      MemLp (fun x : E4 => coordP (p x) (s.1 (p x))) 2 (μ.restrict K) :=
    (S4NativeLocalSobolevCoordinatesL2.nativePlus_chart_section_and_jet_memLp_on_compact
      E s jP hEvalP a b c K hK (fun _ hx => (hKO hx).1)).1
  have hLocalM (s : RoundL2Raw (TwistedMinus E)) (K : Set E4) (hK : IsCompact K) (hKO : K ⊆ O) :
      MemLp (fun x : E4 => coordM (p x) (s.1 (p x))) 2 (μ.restrict K) :=
    (S4NativeLocalSobolevCoordinatesL2.nativeMinus_chart_section_and_jet_memLp_on_compact
      E s jM hEvalM a b c K hK (fun _ hx => (hKO hx).2)).1
  let U := Uplus ∩ Uminus
  have hU : MeasurableSet U :=
    ((S4LocalTwistedCharts.plus_base_open E a b).inter
      (S4LocalTwistedCharts.minus_base_open E a b)).measurableSet
  have hPlusFrame := (S4TwistedUnitaryColumns.twistedPlus_unitary_columns E a b).2
  have hMinusFrame := (S4TwistedUnitaryColumns.twistedMinus_unitary_columns E a b).2
  constructor
  · intro s t hWeak input output adj
    refine ⟨fun K hK hKO => ⟨hLocalP s K hK hKO, hLocalM t K hK hKO⟩, ?_⟩
    intro φ hφ hCompact hSupport
    obtain ⟨τ, hτ, _, hRead, _, hOutside⟩ :=
      S4NativeCompactStereographicJetExtension.twistedMinus_global_compact_stereographic_jet_extension
        E A hA hC hHermitian a b c φ hφ hCompact (fun _ hx => (hSupport hx).2)
    let read (x : E4) := coordM (p x) (τ (p x))
    have hReadEq : read = φ := funext hRead
    have hAdj (x : E4) (hx : x ∈ O) :
        coordP (p x) (S4TwistedDirac.diracMinus E A τ (p x)) = adj φ x := by
      have hValue : coordP (p x) (S4TwistedDirac.diracMinus E A τ (p x)) =
          (∑ i : Fin 4, Q i x (fderiv ℝ read x (basis i))) + N x (read x) :=
        (hOperatorM τ hτ.contMDiffOn).2 x hx
      rw [hReadEq] at hValue
      exact hValue
    let l (y : S4) := inner ℂ (τ y) (t.1 y)
    let r (y : S4) := inner ℂ (S4TwistedDirac.diracMinus E A τ y) (s.1 y)
    let lCoord (x : E4) := inner ℂ (φ x) (output x)
    let rCoord (x : E4) := inner ℂ (adj φ x) (input x)
    have hNative : Integrable l ν ∧ Integrable r ν ∧
        (∫ y : S4, l y ∂ν) = ∫ y : S4, r y ∂ν := hWeak τ hτ
    have hPairL : EqOn (l ∘ p) lCoord O := by
      intro x hx
      have h := inner_in_unitary_coordinates (fun j : Column => cm j (p x))
        (fun z => ((hMinusFrame (p x) hx.2).2 z).1) (τ (p x)) (t.1 (p x))
      change inner ℂ (read x) (output x) = l (p x) at h
      rw [hReadEq] at h
      exact h.symm
    have hPairR : EqOn (r ∘ p) rCoord O := by
      intro x hx
      have h := inner_in_unitary_coordinates (fun j : Column => cp j (p x))
        (fun z => ((hPlusFrame (p x) hx.1).2 z).1)
        (S4TwistedDirac.diracMinus E A τ (p x)) (s.1 (p x))
      change inner ℂ (coordP (p x) (S4TwistedDirac.diracMinus E A τ (p x))) (input x) = r (p x) at h
      rw [hAdj x hx] at h
      exact h.symm
    have hOutsideChart (y : S4) (hy : y ∉ U) : y ∉ p '' tsupport φ := by
      rintro ⟨x, hx, rfl⟩
      exact hy (hSupport hx)
    have hLeftZero (y : S4) (hy : y ∉ U) : l y = 0 := by
      change inner ℂ (τ y) (t.1 y) = 0
      rw [(hOutside y (hOutsideChart y hy)).1]
      exact inner_zero_left (𝕜 := ℂ) (t.1 y)
    have hRightZero (y : S4) (hy : y ∉ U) : r y = 0 := by
      have hDiracZero : S4TwistedDirac.diracMinus E A τ y = 0 := calc
        _ = S4TwistedDiracContraction.cliffordContractMinus E y (Dminus τ y) := rfl
        _ = 0 := ((congrArg (S4TwistedDiracContraction.cliffordContractMinus E y)
          (hOutside y (hOutsideChart y hy)).2)).trans (ContinuousLinearMap.map_zero 
            (S4TwistedDiracContraction.cliffordContractMinus E y))
      change inner ℂ (S4TwistedDirac.diracMinus E A τ y) (s.1 y) = 0
      rw [hDiracZero]
      exact inner_zero_left (𝕜 := ℂ) (s.1 y)
    have hLeftCoordZero (x : E4) (hx : x ∉ O) : lCoord x = 0 := by
      change inner ℂ (φ x) (output x) = 0
      rw [image_eq_zero_of_notMem_tsupport (fun hm => hx (hSupport hm)), inner_zero_left]
    have hRightCoordZero (x : E4) (hx : x ∉ O) : rCoord x = 0 := by
      have hZero : adj φ x = 0 :=
        coordinate_operator_zero_off_support Q N φ x (fun hm => hx (hSupport hm))
      change inner ℂ (adj φ x) (input x) = 0
      rw [hZero, inner_zero_left]
    obtain ⟨hLeftInt, hLeftValue⟩ := supported_round_pairing_in_coordinates c U hU
      l lCoord hNative.1 hLeftZero hLeftCoordZero hPairL
    obtain ⟨hRightInt, hRightValue⟩ := supported_round_pairing_in_coordinates c U hU
      r rCoord hNative.2.1 hRightZero hRightCoordZero hPairR
    exact ⟨hLeftInt, hRightInt, hLeftValue.trans (hNative.2.2.trans hRightValue.symm)⟩
  · intro s t hWeak input output adj
    refine ⟨fun K hK hKO => ⟨hLocalM s K hK hKO, hLocalP t K hK hKO⟩, ?_⟩
    intro φ hφ hCompact hSupport
    obtain ⟨τ, hτ, _, hRead, _, hOutside⟩ :=
      S4NativeCompactStereographicJetExtension.twistedPlus_global_compact_stereographic_jet_extension
        E A hA hC hHermitian a b c φ hφ hCompact (fun _ hx => (hSupport hx).1)
    let read (x : E4) := coordP (p x) (τ (p x))
    have hReadEq : read = φ := funext hRead
    have hAdj (x : E4) (hx : x ∈ O) :
        coordM (p x) (S4TwistedDirac.diracPlus E A τ (p x)) = adj φ x := by
      have hValue : coordM (p x) (S4TwistedDirac.diracPlus E A τ (p x)) =
          (∑ i : Fin 4, P i x (fderiv ℝ read x (basis i))) + L x (read x) :=
        (hOperatorP τ hτ.contMDiffOn).2 x hx
      rw [hReadEq] at hValue
      exact hValue
    let l (y : S4) := inner ℂ (τ y) (t.1 y)
    let r (y : S4) := inner ℂ (S4TwistedDirac.diracPlus E A τ y) (s.1 y)
    let lCoord (x : E4) := inner ℂ (φ x) (output x)
    let rCoord (x : E4) := inner ℂ (adj φ x) (input x)
    have hNative : Integrable l ν ∧ Integrable r ν ∧
        (∫ y : S4, l y ∂ν) = ∫ y : S4, r y ∂ν := hWeak τ hτ
    have hPairL : EqOn (l ∘ p) lCoord O := by
      intro x hx
      have h := inner_in_unitary_coordinates (fun j : Column => cp j (p x))
        (fun z => ((hPlusFrame (p x) hx.1).2 z).1) (τ (p x)) (t.1 (p x))
      change inner ℂ (read x) (output x) = l (p x) at h
      rw [hReadEq] at h
      exact h.symm
    have hPairR : EqOn (r ∘ p) rCoord O := by
      intro x hx
      have h := inner_in_unitary_coordinates (fun j : Column => cm j (p x))
        (fun z => ((hMinusFrame (p x) hx.2).2 z).1)
        (S4TwistedDirac.diracPlus E A τ (p x)) (s.1 (p x))
      change inner ℂ (coordM (p x) (S4TwistedDirac.diracPlus E A τ (p x))) (input x) = r (p x) at h
      rw [hAdj x hx] at h
      exact h.symm
    have hOutsideChart (y : S4) (hy : y ∉ U) : y ∉ p '' tsupport φ := by
      rintro ⟨x, hx, rfl⟩
      exact hy (hSupport hx)
    have hLeftZero (y : S4) (hy : y ∉ U) : l y = 0 := by
      change inner ℂ (τ y) (t.1 y) = 0
      rw [(hOutside y (hOutsideChart y hy)).1]
      exact inner_zero_left (𝕜 := ℂ) (t.1 y)
    have hRightZero (y : S4) (hy : y ∉ U) : r y = 0 := by
      have hDiracZero : S4TwistedDirac.diracPlus E A τ y = 0 := calc
        _ = S4TwistedDiracContraction.cliffordContractPlus E y (Dplus τ y) := rfl
        _ = 0 := ((congrArg (S4TwistedDiracContraction.cliffordContractPlus E y)
          (hOutside y (hOutsideChart y hy)).2)).trans (ContinuousLinearMap.map_zero 
            (S4TwistedDiracContraction.cliffordContractPlus E y))
      change inner ℂ (S4TwistedDirac.diracPlus E A τ y) (s.1 y) = 0
      rw [hDiracZero]
      exact inner_zero_left (𝕜 := ℂ) (s.1 y)
    have hLeftCoordZero (x : E4) (hx : x ∉ O) : lCoord x = 0 := by
      change inner ℂ (φ x) (output x) = 0
      rw [image_eq_zero_of_notMem_tsupport (fun hm => hx (hSupport hm)), inner_zero_left]
    have hRightCoordZero (x : E4) (hx : x ∉ O) : rCoord x = 0 := by
      have hZero : adj φ x = 0 :=
        coordinate_operator_zero_off_support P L φ x (fun hm => hx (hSupport hm))
      change inner ℂ (adj φ x) (input x) = 0
      rw [hZero, inner_zero_left]
    obtain ⟨hLeftInt, hLeftValue⟩ := supported_round_pairing_in_coordinates c U hU
      l lCoord hNative.1 hLeftZero hLeftCoordZero hPairL
    obtain ⟨hRightInt, hRightValue⟩ := supported_round_pairing_in_coordinates c U hU
      r rCoord hNative.2.1 hRightZero hRightCoordZero hPairR
    exact ⟨hLeftInt, hRightInt, hLeftValue.trans (hNative.2.2.trans hRightValue.symm)⟩

run_cmd recordBoundary "ACTUAL_BOTH_WEAK_COORDINATE_TESTS_AND_LOCAL_L2_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeWeakDiracWeightedCoordinateTest

set_option linter.ambiguousOpen false
