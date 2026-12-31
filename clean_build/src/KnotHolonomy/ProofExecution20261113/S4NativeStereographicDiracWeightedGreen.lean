import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4TwistedUnitaryColumns
import KnotHolonomy.ProofExecution20261113.S4NativeCompactStereographicJetExtension
import KnotHolonomy.ProofExecution20261113.S4TwistedStereographicDiracOperator
import KnotHolonomy.ProofExecution20261113.S4TwistedComplexDiracGreen
import KnotHolonomy.ProofExecution20261113.S4ComplexStereographicBochnerIntegral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section

open Set Function Filter Bundle Manifold Module Topology
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113
open S4NativeSpinBundles S4LocalTwistedCharts S4TwistedTensorPrebundleFactory
open S4TwistedComplexVectorBundle S4TwistedClifford S4StereographicMetric
open MeasureTheory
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

namespace KnotHolonomy.ProofExecution20261113.S4NativeStereographicDiracWeightedGreen

universe u

private abbrev S4 := S4StereographicMetric.S4

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B347:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_6a406be97d63_B347_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B347" then
    IO.FS.withFile "B347_RESIDENT_BOUNDARIES.log" .append fun out => do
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

private theorem conjugate_round_green {l r : S4 → ℂ}
    (hl : Integrable l roundMeasure) (hr : Integrable r roundMeasure)
    (hGreen : (∫ y : S4, l y ∂roundMeasure) = ∫ y : S4, r y ∂roundMeasure) :
    Integrable (fun y : S4 => Complex.conjCLE (l y)) roundMeasure ∧
      Integrable (fun y : S4 => Complex.conjCLE (r y)) roundMeasure ∧
      (∫ y : S4, Complex.conjCLE (l y) ∂roundMeasure) =
        ∫ y : S4, Complex.conjCLE (r y) ∂roundMeasure := by
  refine ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp hl,
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hr, ?_⟩
  rw [Complex.conjCLE.integral_comp_comm, Complex.conjCLE.integral_comp_comm, hGreen]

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

run_cmd recordBoundary "ACTUAL_HERMITIAN_COORDINATES_AND_WEIGHTED_BOCHNER_TRANSFER_END"

theorem native_original_twisted_dirac_stereographic_weighted_green :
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
           ∫ x : E4, w x • inner ℂ (R η x) (ψ x) ∂μ) := by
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
  obtain ⟨P, Q, L, N, hP, hQ, hL, hN, hPQ, hLN, hSymbol, hOperatorP, hOperatorM⟩ :=
    S4TwistedStereographicDiracOperator.exists_actual_smooth_chiral_stereographic_dirac_operators
      E A hA hC hHermitian a b c
  refine ⟨P, Q, L, N, hP, hQ, hL, hN, hPQ, hLN, hSymbol, hOperatorP, hOperatorM, ?_⟩
  intro μ w F R ψ η hψ hψCompact hψSupport hη hηCompact hηSupport
  have hψPlus : tsupport ψ ⊆ p ⁻¹' Uplus := fun _ hx => (hψSupport hx).1
  have hηMinus : tsupport η ⊆ p ⁻¹' Uminus := fun _ hx => (hηSupport hx).2
  obtain ⟨σ, hσ, _, hσRead, _, hσOutside⟩ :=
    S4NativeCompactStereographicJetExtension.twistedPlus_global_compact_stereographic_jet_extension
      E A hA hC hHermitian a b c ψ hψ hψCompact hψPlus
  obtain ⟨τ, hτ, _, hτRead, _, hτOutside⟩ :=
    S4NativeCompactStereographicJetExtension.twistedMinus_global_compact_stereographic_jet_extension
      E A hA hC hHermitian a b c η hη hηCompact hηMinus
  let readP (x : E4) := coordP (p x) (σ (p x))
  let readM (x : E4) := coordM (p x) (τ (p x))
  have hReadP : readP = ψ := funext hσRead
  have hReadM : readM = η := funext hτRead
  have hDiracPlus (x : E4) (hx : x ∈ O) :
      coordM (p x) (S4TwistedDirac.diracPlus E A σ (p x)) = F ψ x := by
    have hValue : coordM (p x) (S4TwistedDirac.diracPlus E A σ (p x)) =
        (∑ i : Fin 4, P i x (fderiv ℝ readP x (basis i))) + L x (readP x) :=
      (hOperatorP σ hσ.contMDiffOn).2 x hx
    rw [hReadP] at hValue
    exact hValue
  have hDiracMinus (x : E4) (hx : x ∈ O) :
      coordP (p x) (S4TwistedDirac.diracMinus E A τ (p x)) = R η x := by
    have hValue : coordP (p x) (S4TwistedDirac.diracMinus E A τ (p x)) =
        (∑ i : Fin 4, Q i x (fderiv ℝ readM x (basis i))) + N x (readM x) :=
      (hOperatorM τ hτ.contMDiffOn).2 x hx
    rw [hReadM] at hValue
    exact hValue
  let l (y : S4) := inner ℂ (S4TwistedDirac.diracPlus E A σ y) (τ y)
  let r (y : S4) := inner ℂ (σ y) (S4TwistedDirac.diracMinus E A τ y)
  let lSwap (y : S4) := inner ℂ (τ y) (S4TwistedDirac.diracPlus E A σ y)
  let rSwap (y : S4) := inner ℂ (S4TwistedDirac.diracMinus E A τ y) (σ y)
  have hNative : Integrable l roundMeasure ∧ Integrable r roundMeasure ∧
      (∫ y : S4, l y ∂roundMeasure) = ∫ y : S4, r y ∂roundMeasure :=
    S4TwistedComplexDiracGreen.original_round_complex_chiral_dirac_green
      E A hA hC hHermitian σ τ hσ hτ
  have hSwapL : lSwap = fun y : S4 => Complex.conjCLE (l y) :=
    funext (fun y => (inner_conj_symm (𝕜 := ℂ) (τ y) (S4TwistedDirac.diracPlus E A σ y)).symm)
  have hSwapR : rSwap = fun y : S4 => Complex.conjCLE (r y) :=
    funext (fun y => (inner_conj_symm (𝕜 := ℂ) (S4TwistedDirac.diracMinus E A τ y) (σ y)).symm)
  have hGreen : Integrable lSwap roundMeasure ∧ Integrable rSwap roundMeasure ∧
      (∫ y : S4, lSwap y ∂roundMeasure) = ∫ y : S4, rSwap y ∂roundMeasure := by
    rw [hSwapL, hSwapR]
    exact conjugate_round_green hNative.1 hNative.2.1 hNative.2.2
  let U := Uplus ∩ Uminus
  have hU : MeasurableSet U :=
    ((S4LocalTwistedCharts.plus_base_open E a b).inter
      (S4LocalTwistedCharts.minus_base_open E a b)).measurableSet
  let lCoord (x : E4) := inner ℂ (η x) (F ψ x)
  let rCoord (x : E4) := inner ℂ (R η x) (ψ x)
  have hPlusFrame := (S4TwistedUnitaryColumns.twistedPlus_unitary_columns E a b).2
  have hMinusFrame := (S4TwistedUnitaryColumns.twistedMinus_unitary_columns E a b).2
  have hPairL : EqOn (lSwap ∘ p) lCoord O := by
    intro x hx
    have h := inner_in_unitary_coordinates (fun j : Column => cm j (p x))
      (fun z => ((hMinusFrame (p x) hx.2).2 z).1)
      (τ (p x)) (S4TwistedDirac.diracPlus E A σ (p x))
    change inner ℂ (readM x) (coordM (p x) (S4TwistedDirac.diracPlus E A σ (p x))) = lSwap (p x) at h
    rw [hReadM, hDiracPlus x hx] at h
    exact h.symm
  have hPairR : EqOn (rSwap ∘ p) rCoord O := by
    intro x hx
    have h := inner_in_unitary_coordinates (fun j : Column => cp j (p x))
      (fun z => ((hPlusFrame (p x) hx.1).2 z).1)
      (S4TwistedDirac.diracMinus E A τ (p x)) (σ (p x))
    change inner ℂ (coordP (p x) (S4TwistedDirac.diracMinus E A τ (p x))) (readP x) = rSwap (p x) at h
    rw [hReadP, hDiracMinus x hx] at h
    exact h.symm
  have hLeftZero (y : S4) (hy : y ∉ U) : lSwap y = 0 := by
    have hNo : y ∉ p '' tsupport η := by
      rintro ⟨x, hx, rfl⟩
      exact hy (hηSupport hx)
    change inner ℂ (τ y) (S4TwistedDirac.diracPlus E A σ y) = 0
    rw [(hτOutside y hNo).1]
    exact inner_zero_left (𝕜 := ℂ) (S4TwistedDirac.diracPlus E A σ y)
  have hRightZero (y : S4) (hy : y ∉ U) : rSwap y = 0 := by
    have hNo : y ∉ p '' tsupport ψ := by
      rintro ⟨x, hx, rfl⟩
      exact hy (hψSupport hx)
    change inner ℂ (S4TwistedDirac.diracMinus E A τ y) (σ y) = 0
    rw [(hσOutside y hNo).1]
    exact inner_zero_right (𝕜 := ℂ) (S4TwistedDirac.diracMinus E A τ y)
  have hLeftCoordZero (x : E4) (hx : x ∉ O) : lCoord x = 0 := by
    change inner ℂ (η x) (F ψ x) = 0
    rw [image_eq_zero_of_notMem_tsupport (fun hm => hx (hηSupport hm)), inner_zero_left]
  have hRightCoordZero (x : E4) (hx : x ∉ O) : rCoord x = 0 := by
    change inner ℂ (R η x) (ψ x) = 0
    rw [image_eq_zero_of_notMem_tsupport (fun hm => hx (hψSupport hm)), inner_zero_right]
  obtain ⟨hLeftInt, hLeftValue⟩ :=
    supported_round_pairing_in_coordinates c U hU lSwap lCoord hGreen.1
      hLeftZero hLeftCoordZero hPairL
  obtain ⟨hRightInt, hRightValue⟩ :=
    supported_round_pairing_in_coordinates c U hU rSwap rCoord hGreen.2.1
      hRightZero hRightCoordZero hPairR
  exact ⟨hLeftInt, hRightInt, hLeftValue.trans (hGreen.2.2.trans hRightValue.symm)⟩

run_cmd recordBoundary "TRUE_WEIGHTED_ROUND_GREEN_WITH_ORIGINAL_CHIRAL_COEFFICIENTS_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeStereographicDiracWeightedGreen

set_option linter.ambiguousOpen false
