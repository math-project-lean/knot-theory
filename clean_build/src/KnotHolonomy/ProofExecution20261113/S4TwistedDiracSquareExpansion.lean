import KnotHolonomy.ProofExecution20261113.S4TwistedDiracSmooth
import KnotHolonomy.ProofExecution20261113.S4TwistedCliffordCovariance
import KnotHolonomy.ProofExecution20261113.S4TwistedCovariantDerivativeRegularity

noncomputable section

open Set Function Filter Bundle Manifold Module Topology
open scoped BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace
  Matrix Matrix.Norms.Elementwise ComplexConjugate

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.S4TwistedDiracSquareExpansion

open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113
open S4NativeSpinBundles S4LocalTwistedCharts S4TwistedTensorPrebundleFactory
open S4TwistedComplexVectorBundle S4TwistedClifford S4StereographicMetric
open S4TwistedCliffordSmooth S4TwistedCovariantDerivative S4TwistedCovariantDerivativeRegularity
open S4TwistedDiracContraction S4TwistedDirac S4TwistedDiracSmooth S4TwistedCliffordCovariance
private abbrev S4 := S4StereographicMetric.S4

universe u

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

run_cmd do let out ← IO.getStderr; out.putStrLn "B174:PLUS_INPUT_BEGIN:NOT_PASS"; out.flush

theorem diracMinus_diracPlus_expand :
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
∀ (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (hC : ∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
    ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
      A (fun q => f q • t q) p v =
        f p • A t p v + (mvfderiv (𝓡 4) f p v) • t p),
∀ (σ : (q : S4) → TwistedPlus E q),
ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
  (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (σ q)) →
∀ (p : S4),
let X := fun (i : Fin 5) (q : S4) =>
  S4NativeProjectedConnection.tangentProjection q (EuclideanSpace.single i (1 : ℝ));
let η := fun (j : Fin 5) (q : S4) =>
  S4TwistedCovariantDerivative.tensorConnectionPlus E A σ q (X j q);
S4TwistedDirac.diracMinus E A (fun q => S4TwistedDirac.diracPlus E A σ q) p =
  ∑ i : Fin 5, ∑ j : Fin 5,
    S4TwistedClifford.twistedCliffordMinus E p (X i p)
      (S4TwistedClifford.twistedCliffordPlus E p
        (S4NativeProjectedConnection.projectedConnection (X j) p (X i p)) (η j p) +
       S4TwistedClifford.twistedCliffordPlus E p (X j p)
        (S4TwistedCovariantDerivative.tensorConnectionPlus E A (η j) p (X i p))) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  letI := (twisted_bundle_smooth E).1
  letI := (twisted_bundle_smooth E).2
  dsimp only
  intro hA hC σ hσ p
  let X (i : Fin 5) (q : S4) :=
    S4NativeProjectedConnection.tangentProjection q (EuclideanSpace.single i (1 : ℝ))
  let η (j : Fin 5) (q : S4) := tensorConnectionPlus E A σ q (X j q)
  let term (j : Fin 5) (q : S4) := twistedCliffordPlus E q (X j q) (η j q)
  let D := tensorConnectionMinus E A
  have hX (i : Fin 5) : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun q : S4 => Bundle.TotalSpace.mk' S4StereographicMetric.E4 q (X i q)) :=
    projected_constant_field_smooth _
  have hσOn : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) (∞ + 1)
      (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (σ q)) Set.univ := by
    simpa using hσ.contMDiffOn
  have hJet := contMDiffOn_univ.mp (tensor_connection_hom_smooth.1 E A hA hC σ hσOn)
  have hη (j : Fin 5) : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (η j q)) :=
    hJet.clm_bundle_apply (hX j)
  have hterm (j : Fin 5) : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (term j q)) :=
    twisted_clifford_smooth_section_apply.1 E (X j) (η j) (hX j) (hη j)
  have hsumSmooth (s : Finset (Fin 5)) : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (∑ j ∈ s, term j q)) :=
    ContMDiff.sum_section (s := s) (fun j _ => hterm j)
  have hadd := tensor_connection_local_laws.2.1 E A
  have hzero : D (fun _ => 0) p = 0 := by
    have hz : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
        (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (0 : TwistedMinus E q)) p := by
      simpa only [Finset.sum_empty] using (hsumSmooth ∅).mdifferentiableAt (x := p) (by simp)
    have hzadd := hadd (fun _ => 0) (fun _ => 0) p hz hz
    have hzsum :
        (fun q : S4 => (0 : TwistedMinus E q)) + (fun _ => 0) = (fun _ => 0) := by
      funext q
      exact zero_add (0 : TwistedMinus E q)
    rw [hzsum] at hzadd
    apply ContinuousLinearMap.ext
    intro v
    have hv := congrArg (fun L : TangentSpace (𝓡 4) p →L[ℝ] TwistedMinus E p => L v) hzadd
    change D (fun _ => 0) p v = D (fun _ => 0) p v + D (fun _ => 0) p v at hv
    change D (fun _ => 0) p v = 0
    exact add_left_cancel (hv.symm.trans (add_zero _).symm)
  have hDsum (s : Finset (Fin 5)) :
      D (fun q => ∑ j ∈ s, term j q) p = ∑ j ∈ s, D (term j) p := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty] using hzero
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      change D (term j + (fun q => ∑ k ∈ s, term k q)) p =
        D (term j) p + ∑ k ∈ s, D (term k) p
      have hs := hadd (term j) (fun q => ∑ k ∈ s, term k q) p
        ((hterm j).mdifferentiableAt (by simp)) ((hsumSmooth s).mdifferentiableAt (by simp))
      change D (term j + (fun q => ∑ k ∈ s, term k q)) p =
        D (term j) p + D (fun q => ∑ k ∈ s, term k q) p at hs
      rw [hs, ih]
  have hInner : (fun q => diracPlus E A σ q) = (fun q => ∑ j : Fin 5, term j q) := by
    funext q
    change cliffordContractPlus E q (tensorConnectionPlus E A σ q) = _
    exact congrFun (congrFun (congrFun contraction_data_values.2.1 E) q) _
  have hOuter :
      diracMinus E A (fun q => diracPlus E A σ q) p =
        ∑ i : Fin 5, twistedCliffordMinus E p (X i p) (D (fun q => diracPlus E A σ q) p (X i p)) := by
    change cliffordContractMinus E p (D (fun q => diracPlus E A σ q) p) = _
    exact congrFun (congrFun (congrFun contraction_data_values.2.2 E) p) _
  rw [hOuter, hInner, hDsum Finset.univ]
  apply Finset.sum_congr rfl
  intro i _
  let eval : (TangentSpace (𝓡 4) p →L[ℝ] TwistedMinus E p) →+ TwistedMinus E p :=
    { toFun := fun L => L (X i p)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hEval :
      (∑ j : Fin 5, D (term j) p) (X i p) = ∑ j : Fin 5, D (term j) p (X i p) :=
    map_sum eval (fun j : Fin 5 => D (term j) p) Finset.univ
  rw [hEval, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hCov :
      D (term j) p (X i p) =
        twistedCliffordPlus E p (S4NativeProjectedConnection.projectedConnection (X j) p (X i p)) (η j p) +
        twistedCliffordPlus E p (X j p) (tensorConnectionPlus E A (η j) p (X i p)) :=
    twisted_connection_clifford_covariance.1 E A hC Set.univ isOpen_univ
      (X j) (hX j).contMDiffOn p (mem_univ p) (η j) ((hη j).mdifferentiableAt (by simp))
      (X i p)
  exact congrArg (fun w : TwistedMinus E p => twistedCliffordMinus E p (X i p) w) hCov

run_cmd do let out ← IO.getStderr; out.putStrLn "B174:MINUS_INPUT_BEGIN:NOT_PASS"; out.flush

theorem diracPlus_diracMinus_expand :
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
∀ (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (hC : ∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
    ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
      A (fun q => f q • t q) p v =
        f p • A t p v + (mvfderiv (𝓡 4) f p v) • t p),
∀ (σ : (q : S4) → TwistedMinus E q),
ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
  (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (σ q)) →
∀ (p : S4),
let X := fun (i : Fin 5) (q : S4) =>
  S4NativeProjectedConnection.tangentProjection q (EuclideanSpace.single i (1 : ℝ));
let η := fun (j : Fin 5) (q : S4) =>
  S4TwistedCovariantDerivative.tensorConnectionMinus E A σ q (X j q);
S4TwistedDirac.diracPlus E A (fun q => S4TwistedDirac.diracMinus E A σ q) p =
  ∑ i : Fin 5, ∑ j : Fin 5,
    S4TwistedClifford.twistedCliffordPlus E p (X i p)
      (S4TwistedClifford.twistedCliffordMinus E p
        (S4NativeProjectedConnection.projectedConnection (X j) p (X i p)) (η j p) +
       S4TwistedClifford.twistedCliffordMinus E p (X j p)
        (S4TwistedCovariantDerivative.tensorConnectionMinus E A (η j) p (X i p))) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  letI := (twisted_bundle_smooth E).1
  letI := (twisted_bundle_smooth E).2
  dsimp only
  intro hA hC σ hσ p
  let X (i : Fin 5) (q : S4) :=
    S4NativeProjectedConnection.tangentProjection q (EuclideanSpace.single i (1 : ℝ))
  let η (j : Fin 5) (q : S4) := tensorConnectionMinus E A σ q (X j q)
  let term (j : Fin 5) (q : S4) := twistedCliffordMinus E q (X j q) (η j q)
  let D := tensorConnectionPlus E A
  have hX (i : Fin 5) : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun q : S4 => Bundle.TotalSpace.mk' S4StereographicMetric.E4 q (X i q)) :=
    projected_constant_field_smooth _
  have hσOn : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) (∞ + 1)
      (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (σ q)) Set.univ := by
    simpa using hσ.contMDiffOn
  have hJet := contMDiffOn_univ.mp (tensor_connection_hom_smooth.2 E A hA hC σ hσOn)
  have hη (j : Fin 5) : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (η j q)) :=
    hJet.clm_bundle_apply (hX j)
  have hterm (j : Fin 5) : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (term j q)) :=
    twisted_clifford_smooth_section_apply.2 E (X j) (η j) (hX j) (hη j)
  have hsumSmooth (s : Finset (Fin 5)) : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (∑ j ∈ s, term j q)) :=
    ContMDiff.sum_section (s := s) (fun j _ => hterm j)
  have hadd := tensor_connection_local_laws.1.1 E A
  have hzero : D (fun _ => 0) p = 0 := by
    have hz : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
        (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (0 : TwistedPlus E q)) p := by
      simpa only [Finset.sum_empty] using (hsumSmooth ∅).mdifferentiableAt (x := p) (by simp)
    have hzadd := hadd (fun _ => 0) (fun _ => 0) p hz hz
    have hzsum :
        (fun q : S4 => (0 : TwistedPlus E q)) + (fun _ => 0) = (fun _ => 0) := by
      funext q
      exact zero_add (0 : TwistedPlus E q)
    rw [hzsum] at hzadd
    apply ContinuousLinearMap.ext
    intro v
    have hv := congrArg (fun L : TangentSpace (𝓡 4) p →L[ℝ] TwistedPlus E p => L v) hzadd
    change D (fun _ => 0) p v = D (fun _ => 0) p v + D (fun _ => 0) p v at hv
    change D (fun _ => 0) p v = 0
    exact add_left_cancel (hv.symm.trans (add_zero _).symm)
  have hDsum (s : Finset (Fin 5)) :
      D (fun q => ∑ j ∈ s, term j q) p = ∑ j ∈ s, D (term j) p := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty] using hzero
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      change D (term j + (fun q => ∑ k ∈ s, term k q)) p =
        D (term j) p + ∑ k ∈ s, D (term k) p
      have hs := hadd (term j) (fun q => ∑ k ∈ s, term k q) p
        ((hterm j).mdifferentiableAt (by simp)) ((hsumSmooth s).mdifferentiableAt (by simp))
      change D (term j + (fun q => ∑ k ∈ s, term k q)) p =
        D (term j) p + D (fun q => ∑ k ∈ s, term k q) p at hs
      rw [hs, ih]
  have hInner : (fun q => diracMinus E A σ q) = (fun q => ∑ j : Fin 5, term j q) := by
    funext q
    change cliffordContractMinus E q (tensorConnectionMinus E A σ q) = _
    exact congrFun (congrFun (congrFun contraction_data_values.2.2 E) q) _
  have hOuter :
      diracPlus E A (fun q => diracMinus E A σ q) p =
        ∑ i : Fin 5, twistedCliffordPlus E p (X i p) (D (fun q => diracMinus E A σ q) p (X i p)) := by
    change cliffordContractPlus E p (D (fun q => diracMinus E A σ q) p) = _
    exact congrFun (congrFun (congrFun contraction_data_values.2.1 E) p) _
  rw [hOuter, hInner, hDsum Finset.univ]
  apply Finset.sum_congr rfl
  intro i _
  let eval : (TangentSpace (𝓡 4) p →L[ℝ] TwistedPlus E p) →+ TwistedPlus E p :=
    { toFun := fun L => L (X i p)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hEval :
      (∑ j : Fin 5, D (term j) p) (X i p) = ∑ j : Fin 5, D (term j) p (X i p) :=
    map_sum eval (fun j : Fin 5 => D (term j) p) Finset.univ
  rw [hEval, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hCov :
      D (term j) p (X i p) =
        twistedCliffordMinus E p (S4NativeProjectedConnection.projectedConnection (X j) p (X i p)) (η j p) +
        twistedCliffordMinus E p (X j p) (tensorConnectionMinus E A (η j) p (X i p)) :=
    twisted_connection_clifford_covariance.2 E A hC Set.univ isOpen_univ
      (X j) (hX j).contMDiffOn p (mem_univ p) (η j) ((hη j).mdifferentiableAt (by simp))
      (X i p)
  exact congrArg (fun w : TwistedPlus E p => twistedCliffordPlus E p (X i p) w) hCov

end KnotHolonomy.ProofExecution20261113.S4TwistedDiracSquareExpansion

run_cmd do let out ← IO.getStderr; out.putStrLn "B174:SOURCE_EOF:NOT_PASS"; out.flush

-- The strict runner appends exact type checks outside the proof namespace.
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

run_cmd do let out ← IO.getStderr; out.putStrLn "B174:EXPECTED_DICTIONARIES_READY:NOT_PASS"; out.flush
