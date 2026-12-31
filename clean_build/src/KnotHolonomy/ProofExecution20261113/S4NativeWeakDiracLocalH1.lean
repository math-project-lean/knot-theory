import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateDiracFreezingNeighborhood
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakDiracLocalH1
import KnotHolonomy.ProofExecution20261113.S4NativeWeakDiracWeightedCoordinateTest
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeightedWeakDiracCutoff
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

noncomputable section

open scoped Filter
set_option linter.ambiguousOpen false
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

namespace KnotHolonomy.ProofExecution20261113.S4NativeWeakDiracLocalH1

open Set
open Function
open Filter
open Bundle
open Manifold
open Module
open Topology
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles
open KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
open KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory
open KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle
open KnotHolonomy.ProofExecution20261113.S4TwistedClifford
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory
open KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
open scoped BigOperators
open scoped Topology
open scoped Manifold
open scoped ContDiff
open scoped TensorProduct
open scoped InnerProductSpace
open scoped Matrix
open scoped Matrix.Norms.Elementwise
open scoped ComplexConjugate
open scoped MeasureTheory

universe u

private abbrev S4 := S4StereographicMetric.S4

private abbrev Fiber := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev Coeff := Fiber →L[ℂ] Fiber
private abbrev volume4 : Measure E4 := volume

private def recordBoundary (label : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B353:{label}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "BEGIN"

private abbrev act (P : Fin 4 → E4 → Coeff) (L : E4 → Coeff)
    (ψ : E4 → Fiber) (x : E4) : Fiber :=
  (∑ i : Fin 4, P i x (fderiv ℝ ψ x (basis i))) + L x (ψ x)

private abbrev WeightedGreen (O : Set E4) (w : E4 → ℝ)
    (P Q : Fin 4 → E4 → Coeff) (L N : E4 → Coeff) : Prop :=
  ∀ ψ η : E4 → Fiber, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ O →
    ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ O →
    (∫ x : E4, w x • inner ℂ (η x) (act P L ψ x) ∂volume4) =
      ∫ x : E4, w x • inner ℂ (act Q N η x) (ψ x) ∂volume4

private theorem reverse_weighted_green
    {O : Set E4} {w : E4 → ℝ} {P Q : Fin 4 → E4 → Coeff} {L N : E4 → Coeff}
    (hGreen : WeightedGreen O w P Q L N) : WeightedGreen O w Q P N L := by
  intro ψ η hψ hψC hψO hη hηC hηO
  have h := congrArg (starRingEnd ℂ : ℂ → ℂ)
    (hGreen η ψ hη hηC hηO hψ hψC hψO)
  rw [← integral_conj, ← integral_conj] at h
  have hSwap (r : ℝ) (v z : Fiber) :
      starRingEnd ℂ (r • inner ℂ v z) = r • inner ℂ z v := by
    rw [RCLike.conj_smul, inner_conj_symm]
  simpa only [hSwap] using h.symm

private abbrev SymbolLowerBound (P : Fin 4 → E4 → Coeff) (x₀ : E4) (ell : ℝ) : Prop :=
  ∀ (ξ : E4) (v : Fiber), ell * (∑ i : Fin 4, (ξ i) ^ 2) * ‖v‖ ^ 2 ≤
    ‖∑ i : Fin 4, ξ i • P i x₀ v‖ ^ 2

private abbrev LocalWeakResult (P : Fin 4 → E4 → Coeff) (L : E4 → Coeff)
    (S : Set E4) (u f : E4 → Fiber) : Prop :=
  ∃ vder : Fin 4 → Lp Fiber 2 volume4,
    (∀ᵐ x ∂volume4.restrict S,
      (∑ i : Fin 4, P i x (vder i x)) + L x (u x) = f x) ∧
    ∀ (i : Fin 4) (φ : E4 → Fiber), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ S →
      Integrable (fun x : E4 => inner ℂ (vder i x) (φ x)) volume4 ∧
      Integrable (fun x : E4 => inner ℂ (u x) (fderiv ℝ φ x (basis i))) volume4 ∧
      (∫ x : E4, inner ℂ (vder i x) (φ x) ∂volume4) =
        -(∫ x : E4, inner ℂ (u x) (fderiv ℝ φ x (basis i)) ∂volume4)

private theorem local_h1_of_weighted
    {O : Set E4} (hO : IsOpen O) {x₀ : E4} {r₀ ell M : ℝ}
    (hr₀ : 0 < r₀) (hBall : Metric.closedBall x₀ r₀ ⊆ O)
    (hEll : 0 < ell) (hM : 0 ≤ M)
    {P Q : Fin 4 → E4 → Coeff} {L N : E4 → Coeff}
    (hPQ : ∀ i : Fin 4, ContDiffOn ℝ ∞ (P i) O ∧ ContDiffOn ℝ ∞ (Q i) O)
    (hL : ContDiffOn ℝ ∞ L O) (hN : ContDiffOn ℝ ∞ N O)
    (hSymbol : SymbolLowerBound P x₀ ell)
    (hBounds : ∀ x : E4, x ∈ Metric.closedBall x₀ r₀ →
      (∑ i : Fin 4, ‖P i x - P i x₀‖ ^ 2) ≤ ell / 4 ∧ ‖L x‖ ≤ M)
    {w : E4 → ℝ} (hW : ContDiff ℝ ∞ w) (hWPos : ∀ x : E4, 0 < w x)
    (hGreen : WeightedGreen O w P Q L N) :
    ∀ u f : E4 → Fiber,
      (∀ K : Set E4, IsCompact K → K ⊆ O →
        MemLp u 2 (volume4.restrict K) ∧ MemLp f 2 (volume4.restrict K)) →
      (∀ φ : E4 → Fiber, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
        Integrable (fun x : E4 => w x • inner ℂ (φ x) (f x)) volume4 ∧
        Integrable (fun x : E4 => w x • inner ℂ (act Q N φ x) (u x)) volume4 ∧
        (∫ x : E4, w x • inner ℂ (φ x) (f x) ∂volume4) =
          ∫ x : E4, w x • inner ℂ (act Q N φ x) (u x) ∂volume4) →
      LocalWeakResult P L (Metric.ball x₀ (r₀ / 4)) u f := by
  let K := Metric.closedBall x₀ (r₀ / 2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKO : K ⊆ O :=
    (Metric.closedBall_subset_closedBall (show r₀ / 2 ≤ r₀ by linarith)).trans hBall
  obtain ⟨V, P', L', hV, hKV, _, hP', hL'S, hL'C, _, hL'Eq, _, hCutoff⟩ :=
    FourCoordinateWeightedWeakDiracCutoff.original_weighted_weak_dirac_compact_cutoff
      O K hO hK hKO P Q L N hPQ hL hN w hW hWPos hGreen
  have hP'Eq (i : Fin 4) : EqOn (P' i) (P i) V := (hP' i).2.2.2.1
  let W := V ∩ Metric.ball x₀ r₀
  have hWOpen : IsOpen W := hV.inter Metric.isOpen_ball
  have hKW : K ⊆ W := fun x hx =>
    ⟨hKV hx, Metric.closedBall_subset_ball (show r₀ / 2 < r₀ by linarith) hx⟩
  have hPerturb (x : E4) (hx : x ∈ W) :
      (∑ i : Fin 4, ‖P' i x - P i x₀‖ ^ 2) ≤ ell / 4 := by
    have hSum : (∑ i : Fin 4, ‖P' i x - P i x₀‖ ^ 2) =
        ∑ i : Fin 4, ‖P i x - P i x₀‖ ^ 2 :=
      Finset.sum_congr rfl (fun i _ => by rw [hP'Eq i hx.1])
    exact hSum.le.trans (hBounds x (Metric.ball_subset_closedBall hx.2)).1
  have hLNorm (x : E4) (hx : x ∈ W) : ‖L' x‖ ≤ M := by
    rw [hL'Eq hx.1]
    exact (hBounds x (Metric.ball_subset_closedBall hx.2)).2
  let χ : ContDiffBump x₀ :=
    { rIn := r₀ / 4, rOut := r₀ / 2, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  have hχK : tsupport (χ : E4 → ℝ) ⊆ K := χ.tsupport_eq.le
  have hSmallK : Metric.ball x₀ (r₀ / 4) ⊆ K :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
  intro u f hLocal hWeak
  let v (x : E4) := χ x • u x
  let g (x : E4) := χ x • f x + ∑ i : Fin 4, (fderiv ℝ χ x (basis i)) • P i x (u x)
  obtain ⟨hv, hg, hvSupp, hgSupp, hGlobal⟩ :=
    hCutoff u f hLocal hWeak χ χ.contDiff χ.hasCompactSupport (hχK.trans hKV)
  obtain ⟨vder, hDeriv, hDirac, _⟩ :=
    FourCoordinateWeakDiracLocalH1.original_weak_dirac_compact_local_h1
      P' L' (fun i => ⟨(hP' i).1, (hP' i).2.1⟩) hL'S hL'C
      W hWOpen (fun i => P i x₀) ell M hEll hM hSymbol hPerturb hLNorm
      K v g hK hKW (hvSupp.trans hχK) (hgSupp.trans hχK) hv hg hGlobal
  have hOne (x : E4) (hx : x ∈ Metric.ball x₀ (r₀ / 4)) : χ x = 1 :=
    χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  have hVeq (x : E4) (hx : x ∈ Metric.ball x₀ (r₀ / 4)) : v x = u x := by
    simp only [v, hOne x hx, one_smul]
  have hGeq (x : E4) (hx : x ∈ Metric.ball x₀ (r₀ / 4)) : g x = f x := by
    have hGerm : (χ : E4 → ℝ) =ᶠ[nhds x] (1 : E4 → ℝ) := χ.eventuallyEq_one_of_mem_ball hx
    have hZero : fderiv ℝ χ x = 0 := 
      (hGerm.fderiv_eq (𝕜 := ℝ)).trans (fderiv_const_apply (𝕜 := ℝ) (x := x) (1 : ℝ))
    simp only [g, hOne x hx, hZero, zero_apply, zero_smul, one_smul,
      Finset.sum_const_zero, add_zero]
  refine ⟨vder, ?_, ?_⟩
  · filter_upwards [ae_restrict_of_ae hDirac, ae_restrict_mem Metric.isOpen_ball.measurableSet]
        with x he hx
    have hxV : x ∈ V := hKV (hSmallK hx)
    have hs : (∑ i : Fin 4, P' i x (vder i x)) = ∑ i : Fin 4, P i x (vder i x) :=
      Finset.sum_congr rfl (fun i _ => congrArg (fun a : Coeff => a (vder i x)) (hP'Eq i hxV))
    rwa [hs, hL'Eq hxV, hVeq x hx, hGeq x hx] at he
  · intro i φ hφ hφC hSupp
    obtain ⟨hIntLeft, hIntRight, hEq⟩ := hDeriv i φ hφ hφC
    have hPair : (fun x : E4 => inner ℂ (v x) (fderiv ℝ φ x (basis i))) =
        fun x : E4 => inner ℂ (u x) (fderiv ℝ φ x (basis i)) := by
      funext x
      by_cases hx : x ∈ Metric.ball x₀ (r₀ / 4)
      · rw [hVeq x hx]
      · have hxD : x ∉ tsupport (fun y : E4 => fderiv ℝ φ y (basis i)) :=
          fun ht => hx (hSupp (tsupport_fderiv_apply_subset ℝ (basis i) ht))
        have hDirZero : fderiv ℝ φ x (basis i) = 0 :=
          image_eq_zero_of_notMem_tsupport (f := fun y : E4 => fderiv ℝ φ y (basis i)) hxD
        simp only [hDirZero, inner_zero_right]
    rw [hPair] at hIntRight hEq
    exact ⟨hIntLeft, hIntRight, hEq⟩

run_cmd recordBoundary "ACTUAL_WEIGHTED_CUTOFF_AND_EUCLIDEAN_H1_END"

set_option linter.style.haveILetI false in
theorem native_original_weak_dirac_local_h1_both_chiralities :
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
               ∫ x : E4, w x • inner ℂ (adj φ x) (u x) ∂μ))) ∧
        (let ν := S4RoundVolume.roundVolume;
         let μ : Measure E4 := volume;
         let H := Lp C 2 μ;
         ∀ x₀ : E4, x₀ ∈ O →
         ∃ r : ℝ, 0 < r ∧ Metric.closedBall x₀ r ⊆ O ∧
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
            ∃ vder : Fin 4 → H,
              (∀ᵐ x ∂μ.restrict (Metric.ball x₀ r),
                (∑ i : Fin 4, P i x (vder i x)) + L x (u x) = f x) ∧
              ∀ (i : Fin 4) (φ : E4 → C), ContDiff ℝ ∞ φ → HasCompactSupport φ →
                tsupport φ ⊆ Metric.ball x₀ r →
                Integrable (fun x : E4 => inner ℂ (vder i x) (φ x)) μ ∧
                Integrable (fun x : E4 => inner ℂ (u x) (fderiv ℝ φ x (basis i))) μ ∧
                (∫ x : E4, inner ℂ (vder i x) (φ x) ∂μ) =
                  -(∫ x : E4, inner ℂ (u x) (fderiv ℝ φ x (basis i)) ∂μ)) ∧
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
            ∃ vder : Fin 4 → H,
              (∀ᵐ x ∂μ.restrict (Metric.ball x₀ r),
                (∑ i : Fin 4, Q i x (vder i x)) + N x (u x) = f x) ∧
              ∀ (i : Fin 4) (φ : E4 → C), ContDiff ℝ ∞ φ → HasCompactSupport φ →
                tsupport φ ⊆ Metric.ball x₀ r →
                Integrable (fun x : E4 => inner ℂ (vder i x) (φ x)) μ ∧
                Integrable (fun x : E4 => inner ℂ (u x) (fderiv ℝ φ x (basis i))) μ ∧
                (∫ x : E4, inner ℂ (vder i x) (φ x) ∂μ) =
                  -(∫ x : E4, inner ℂ (u x) (fderiv ℝ φ x (basis i)) ∂μ))) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hComplex hMetric a b c Uplus Uminus O B C p Y q cp cm coordP coordM Dplus Dminus γP γM
  obtain ⟨P, Q, L, N, hP, hQ, hL, hN, hPQ, hLN, hSymbol, hOperatorP, hOperatorM, hGreen, hRaw⟩ :=
    S4NativeWeakDiracWeightedCoordinateTest.native_original_weak_dirac_weighted_coordinate_test
      E A hA hComplex hMetric a b c
  refine ⟨P, Q, L, N, hP, hQ, hL, hN, hPQ, hLN, hSymbol, hOperatorP, hOperatorM,
    hGreen, hRaw, ?_⟩
  intro ν μ H x₀ hx₀
  have hO : IsOpen O :=
    ((S4LocalTwistedCharts.plus_base_open E a b).inter
      (S4LocalTwistedCharts.minus_base_open E a b)).preimage (sphereMap_smooth c 0).continuous
  let ell := q x₀
  have hEll : 0 < ell := inv_pos.mpr (pow_pos (conformalFactor_positive x₀) 2)
  have hSymbolP : SymbolLowerBound P x₀ ell := fun ξ v => ((hSymbol x₀ hx₀ ξ v).1).ge
  have hSymbolQ : SymbolLowerBound Q x₀ ell := fun ξ v => ((hSymbol x₀ hx₀ ξ v).2).ge
  obtain ⟨rP, MP, hrP, hMP, hBallP, hBoundsP, _⟩ :=
    FourCoordinateDiracFreezingNeighborhood.exists_actual_small_coefficient_neighborhood_with_energy_estimate
      O hO x₀ hx₀ P L ell hEll (fun i => (hPQ i).1.continuousOn) hLN.1.continuousOn hSymbolP
  obtain ⟨rQ, MQ, hrQ, hMQ, hBallQ, hBoundsQ, _⟩ :=
    FourCoordinateDiracFreezingNeighborhood.exists_actual_small_coefficient_neighborhood_with_energy_estimate
      O hO x₀ hx₀ Q N ell hEll (fun i => (hPQ i).2.continuousOn) hLN.2.continuousOn hSymbolQ
  let r₀ := min rP rQ
  have hr₀ : 0 < r₀ := lt_min hrP hrQ
  have hSmallP : Metric.closedBall x₀ r₀ ⊆ Metric.closedBall x₀ rP :=
    Metric.closedBall_subset_closedBall (min_le_left _ _)
  have hSmallQ : Metric.closedBall x₀ r₀ ⊆ Metric.closedBall x₀ rQ :=
    Metric.closedBall_subset_closedBall (min_le_right _ _)
  have hCommon := hSmallP.trans hBallP
  let w (x : E4) := conformalFactor x ^ 4
  have hDenom : ContDiff ℝ ∞ denominator := contDiff_const.add (contDiff_norm_sq ℝ)
  have hCF : ContDiff ℝ ∞ conformalFactor :=
    contDiff_const.div hDenom (fun x => (denominator_positive x).ne')
  have hW : ContDiff ℝ ∞ w := hCF.pow 4
  have hWPos (x : E4) : 0 < w x := pow_pos (conformalFactor_positive x) 4
  have hGreenP : WeightedGreen O w P Q L N := by
    intro ψ η hψ hψC hψO hη hηC hηO
    exact (hGreen ψ η hψ hψC hψO hη hηC hηO).2.2
  have hGreenQ : WeightedGreen O w Q P N L := reverse_weighted_green hGreenP
  have hLocalP := local_h1_of_weighted hO hr₀ hCommon hEll hMP hPQ hLN.1 hLN.2 hSymbolP
    (fun x hx => hBoundsP x (hSmallP hx)) hW hWPos hGreenP
  have hLocalQ := local_h1_of_weighted hO hr₀ hCommon hEll hMQ (fun i => (hPQ i).symm)
    hLN.2 hLN.1 hSymbolQ (fun x hx => hBoundsQ x (hSmallQ hx)) hW hWPos hGreenQ
  refine ⟨r₀ / 4, by positivity, ?_, ?_, ?_⟩
  · exact (Metric.closedBall_subset_closedBall (show r₀ / 4 ≤ r₀ by linarith)).trans hCommon
  · intro s t hWeak u f
    have h := hRaw.1 s t hWeak
    exact hLocalP u f h.1 h.2
  · intro s t hWeak u f
    have h := hRaw.2 s t hWeak
    exact hLocalQ u f h.1 h.2

run_cmd recordBoundary "ACTUAL_SHARED_NATIVE_COEFFICIENTS_BOTH_CHIRALITIES_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeWeakDiracLocalH1
