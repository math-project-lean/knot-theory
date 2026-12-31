import KnotHolonomy.ProofExecution20261113.S4TwistedCovariantDerivative
import KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic

noncomputable section
open Set Function Filter Bundle Manifold Module
open scoped BigOperators Topology ContDiff Manifold TensorProduct InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ProofExecution20261113.S4TwistedDirac
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open S4NativeSpinBundles S4LocalTwistedCharts S4TwistedTensorPrebundleFactory S4TwistedComplexVectorBundle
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

run_cmd do let e ← IO.getStderr; e.putStrLn "NOT_PASS RAW_DIRAC SOURCE_BEGIN"; e.flush

def diracPlus :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
((q : S4) → TwistedPlus E q) → (p : S4) → TwistedMinus E p := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  exact fun σ p => S4TwistedDiracContraction.cliffordContractPlus E p (S4TwistedCovariantDerivative.tensorConnectionPlus E A σ p)

def diracMinus :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
((q : S4) → TwistedMinus E q) → (p : S4) → TwistedPlus E p := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  exact fun σ p => S4TwistedDiracContraction.cliffordContractMinus E p (S4TwistedCovariantDerivative.tensorConnectionMinus E A σ p)

run_cmd do let e ← IO.getStderr; e.putStrLn "NOT_PASS RAW_DIRAC ACTUAL_DATA_VALUES"; e.flush

theorem dirac_data_values :
(∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
diracPlus E A = (fun σ p => S4TwistedDiracContraction.cliffordContractPlus E p (S4TwistedCovariantDerivative.tensorConnectionPlus E A σ p))) ∧ (∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
diracMinus E A = (fun σ p => S4TwistedDiracContraction.cliffordContractMinus E p (S4TwistedCovariantDerivative.tensorConnectionMinus E A σ p))) := by
  constructor <;> intro E A <;> rfl

theorem dirac_local_add :
(∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (σ τ : (q : S4) → TwistedPlus E q) (p : S4), MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (σ q)) p → MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (τ q)) p → diracPlus E A (σ+τ) p = diracPlus E A σ p + diracPlus E A τ p) ∧
(∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (σ τ : (q : S4) → TwistedMinus E q) (p : S4), MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (σ q)) p → MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (τ q)) p → diracMinus E A (σ+τ) p = diracMinus E A σ p + diracMinus E A τ p) := by
  constructor
  · intro E A
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    intro σ τ p hσ hτ
    change S4TwistedDiracContraction.cliffordContractPlus E p
      (S4TwistedCovariantDerivative.tensorConnectionPlus E A (σ + τ) p) = _
    rw [S4TwistedCovariantDerivative.tensor_connection_local_laws.1.1 E A σ τ p hσ hτ]
    exact map_add _ _ _
  · intro E A
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    intro σ τ p hσ hτ
    change S4TwistedDiracContraction.cliffordContractMinus E p
      (S4TwistedCovariantDerivative.tensorConnectionMinus E A (σ + τ) p) = _
    rw [S4TwistedCovariantDerivative.tensor_connection_local_laws.2.1 E A σ τ p hσ hτ]
    exact map_add _ _ _

theorem roundSharp_injective :
∀ p : S4, Function.Injective (S4TwistedDiracContraction.roundSharp p) := by
  intro p α β h
  ext v
  rw [← S4TwistedDiracContraction.roundSharp_metric_dual p α v,
      ← S4TwistedDiracContraction.roundSharp_metric_dual p β v, h]

private theorem jet_splitPlus (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4)
    (β : TangentSpace (𝓡 4) p →L[ℝ] ℂ) (z : TwistedPlus E p) :
    β.smulRight z = (Complex.reCLM.comp β).smulRight z +
      Complex.I • (Complex.imCLM.comp β).smulRight z := by
  ext v
  simp only [ContinuousLinearMap.smulRight_apply, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply,
    Complex.reCLM_apply, Complex.imCLM_apply]
  have hreal (r : ℝ) : (r : ℂ) • z = r • z :=
    IsScalarTower.algebraMap_smul ℂ r z
  calc
    β v • z = ((β v).re + (β v).im * Complex.I : ℂ) • z := by rw [Complex.re_add_im]
    _ = _ := by rw [add_smul, mul_comm ((β v).im : ℂ) Complex.I, mul_smul, hreal, hreal]

private theorem jet_splitMinus (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4)
    (β : TangentSpace (𝓡 4) p →L[ℝ] ℂ) (z : TwistedMinus E p) :
    β.smulRight z = (Complex.reCLM.comp β).smulRight z +
      Complex.I • (Complex.imCLM.comp β).smulRight z := by
  ext v
  simp only [ContinuousLinearMap.smulRight_apply, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply,
    Complex.reCLM_apply, Complex.imCLM_apply]
  have hreal (r : ℝ) : (r : ℂ) • z = r • z :=
    IsScalarTower.algebraMap_smul ℂ r z
  calc
    β v • z = ((β v).re + (β v).im * Complex.I : ℂ) • z := by rw [Complex.re_add_im]
    _ = _ := by rw [add_smul, mul_comm ((β v).im : ℂ) Complex.I, mul_smul, hreal, hreal]

run_cmd do let e ← IO.getStderr; e.putStrLn "NOT_PASS RAW_DIRAC C1_COMPLEX_JET_LAWS"; e.flush

theorem dirac_local_complex_leibniz :
(∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (σ : (q : S4) → TwistedPlus E q) (f : S4 → ℂ) (p : S4), MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (σ q)) p → MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℂ) f p → diracPlus E A (f • σ) p = f p • diracPlus E A σ p + S4TwistedClifford.twistedCliffordPlus E p (S4TwistedDiracContraction.roundSharp p (Complex.reCLM.comp (mvfderiv (𝓡 4) f p))) (σ p) + Complex.I • S4TwistedClifford.twistedCliffordPlus E p (S4TwistedDiracContraction.roundSharp p (Complex.imCLM.comp (mvfderiv (𝓡 4) f p))) (σ p)) ∧
(∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (σ : (q : S4) → TwistedMinus E q) (f : S4 → ℂ) (p : S4), MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (σ q)) p → MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℂ) f p → diracMinus E A (f • σ) p = f p • diracMinus E A σ p + S4TwistedClifford.twistedCliffordMinus E p (S4TwistedDiracContraction.roundSharp p (Complex.reCLM.comp (mvfderiv (𝓡 4) f p))) (σ p) + Complex.I • S4TwistedClifford.twistedCliffordMinus E p (S4TwistedDiracContraction.roundSharp p (Complex.imCLM.comp (mvfderiv (𝓡 4) f p))) (σ p)) := by
  constructor
  · intro E A
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    intro σ f p hσ hf
    have h := S4TwistedCovariantDerivative.tensor_connection_local_laws.1.2 E A σ f p hσ hf
    have hj : S4TwistedCovariantDerivative.tensorConnectionPlus E A (f • σ) p =
        f p • S4TwistedCovariantDerivative.tensorConnectionPlus E A σ p +
          (mvfderiv (𝓡 4) f p).smulRight (σ p) := by ext v; exact h v
    change S4TwistedDiracContraction.cliffordContractPlus E p _ = _
    rw [hj, map_add, map_smul, jet_splitPlus, map_add, map_smul,
      S4TwistedDiracContraction.contraction_rank_one_symbol.1,
      S4TwistedDiracContraction.contraction_rank_one_symbol.1]
    exact (add_assoc _ _ _).symm
  · intro E A
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    intro σ f p hσ hf
    have h := S4TwistedCovariantDerivative.tensor_connection_local_laws.2.2 E A σ f p hσ hf
    have hj : S4TwistedCovariantDerivative.tensorConnectionMinus E A (f • σ) p =
        f p • S4TwistedCovariantDerivative.tensorConnectionMinus E A σ p +
          (mvfderiv (𝓡 4) f p).smulRight (σ p) := by ext v; exact h v
    change S4TwistedDiracContraction.cliffordContractMinus E p _ = _
    rw [hj, map_add, map_smul, jet_splitMinus, map_add, map_smul,
      S4TwistedDiracContraction.contraction_rank_one_symbol.2,
      S4TwistedDiracContraction.contraction_rank_one_symbol.2]
    exact (add_assoc _ _ _).symm

run_cmd do let e ← IO.getStderr; e.putStrLn "NOT_PASS RAW_DIRAC REAL_COTANGENT_SYMBOL"; e.flush

theorem dirac_real_principal_symbol :
(∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (σ : (q : S4) → TwistedPlus E q) (f : S4 → ℝ) (p : S4), MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (σ q)) p → MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) f p → diracPlus E A (f • σ) p - f p • diracPlus E A σ p = S4TwistedClifford.twistedCliffordPlus E p (S4TwistedDiracContraction.roundSharp p (mvfderiv (𝓡 4) f p)) (σ p)) ∧
(∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (σ : (q : S4) → TwistedMinus E q) (f : S4 → ℝ) (p : S4), MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (σ q)) p → MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) f p → diracMinus E A (f • σ) p - f p • diracMinus E A σ p = S4TwistedClifford.twistedCliffordMinus E p (S4TwistedDiracContraction.roundSharp p (mvfderiv (𝓡 4) f p)) (σ p)) := by
  constructor
  · intro E A
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    intro σ f p hσ hf
    have h := (S4TwistedCovariantDerivative.tensorConnectionPlus E A).isCovariantDerivativeOnUniv.leibniz hσ hf (Set.mem_univ p)
    change S4TwistedDiracContraction.cliffordContractPlus E p _ - _ = _
    rw [h, map_add, ContinuousLinearMap.map_smul_of_tower (S4TwistedDiracContraction.cliffordContractPlus E p) (f p),
      S4TwistedDiracContraction.contraction_rank_one_symbol.1]
    exact add_sub_cancel_left _ _
  · intro E A
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    intro σ f p hσ hf
    have h := (S4TwistedCovariantDerivative.tensorConnectionMinus E A).isCovariantDerivativeOnUniv.leibniz hσ hf (Set.mem_univ p)
    change S4TwistedDiracContraction.cliffordContractMinus E p _ - _ = _
    rw [h, map_add, ContinuousLinearMap.map_smul_of_tower (S4TwistedDiracContraction.cliffordContractMinus E p) (f p),
      S4TwistedDiracContraction.contraction_rank_one_symbol.2]
    exact add_sub_cancel_left _ _

run_cmd do let e ← IO.getStderr; e.putStrLn "NOT_PASS RAW_DIRAC ACTUAL_A_SPIN_PRODUCT"; e.flush

theorem dirac_actual_decomposable :
(∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
(∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
 ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f →
 ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞ (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
 ∀ (p:S4) (u:TangentSpace (𝓡 4) p),
 A (fun q=>f q • t q) p u = f p • A t p u + (mvfderiv (𝓡 4) f p u) • t p) → ∀ (U : Set S4), IsOpen U → ∀ (s : (q : S4) → NativePlus q) (t : (q : S4) → E.Fiber q), ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) ∞ (fun q => Bundle.TotalSpace.mk' H2 q (s q)) U → ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞ (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) U → ∀ (p : S4), p ∈ U → diracPlus E A (fun q => s q ⊗ₜ[ℂ] t q) p = ∑ a : Fin 5, S4TwistedClifford.twistedCliffordPlus E p (S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single a (1 : ℝ))) ((S4NativeSpinCovariantDerivative.spinConnectionPlus s p (S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single a (1 : ℝ)))) ⊗ₜ[ℂ] (t p) + (s p) ⊗ₜ[ℂ] (A t p (S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single a (1 : ℝ)))))) ∧
(∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
(∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
 ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f →
 ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞ (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
 ∀ (p:S4) (u:TangentSpace (𝓡 4) p),
 A (fun q=>f q • t q) p u = f p • A t p u + (mvfderiv (𝓡 4) f p u) • t p) → ∀ (U : Set S4), IsOpen U → ∀ (s : (q : S4) → NativeMinus q) (t : (q : S4) → E.Fiber q), ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) ∞ (fun q => Bundle.TotalSpace.mk' H2 q (s q)) U → ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞ (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) U → ∀ (p : S4), p ∈ U → diracMinus E A (fun q => s q ⊗ₜ[ℂ] t q) p = ∑ a : Fin 5, S4TwistedClifford.twistedCliffordMinus E p (S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single a (1 : ℝ))) ((S4NativeSpinCovariantDerivative.spinConnectionMinus s p (S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single a (1 : ℝ)))) ⊗ₜ[ℂ] (t p) + (s p) ⊗ₜ[ℂ] (A t p (S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single a (1 : ℝ)))))) := by
  constructor
  · intro E A
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    intro hC U hU s t hs ht p hp
    change S4TwistedDiracContraction.cliffordContractPlus E p _ = _
    rw [congrFun (congrFun (congrFun S4TwistedDiracContraction.contraction_data_values.2.1 E) p) _]
    apply Finset.sum_congr rfl
    intro a ha
    rw [S4TwistedCovariantDerivative.tensor_connection_actual_decomposable.1 E A hC U hU s t hs ht p hp]
  · intro E A
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    intro hC U hU s t hs ht p hp
    change S4TwistedDiracContraction.cliffordContractMinus E p _ = _
    rw [congrFun (congrFun (congrFun S4TwistedDiracContraction.contraction_data_values.2.2 E) p) _]
    apply Finset.sum_congr rfl
    intro a ha
    rw [S4TwistedCovariantDerivative.tensor_connection_actual_decomposable.2 E A hC U hU s t hs ht p hp]

private theorem sharp_positive (p : S4) (α : TangentSpace (𝓡 4) p →L[ℝ] ℝ)
    (hα : α ≠ 0) : 0 < S4StereographicMetric.roundInner p
      (S4TwistedDiracContraction.roundSharp p α) (S4TwistedDiracContraction.roundSharp p α) := by
  have hv : S4TwistedDiracContraction.roundSharp p α ≠ 0 := by
    intro h
    apply hα
    apply roundSharp_injective p
    simpa using h
  have hc : S4OutwardNativeOrientation.ambientColumn p
      (S4TwistedDiracContraction.roundSharp p α) ≠ 0 := by
    intro h
    apply hv
    have hp := S4NativeProjectedConnection.projection_values.2 p
      (S4TwistedDiracContraction.roundSharp p α)
    rw [h, map_zero] at hp
    exact hp.symm
  change 0 < inner ℝ (S4OutwardNativeOrientation.ambientColumn p
    (S4TwistedDiracContraction.roundSharp p α)) (S4OutwardNativeOrientation.ambientColumn p
    (S4TwistedDiracContraction.roundSharp p α))
  exact real_inner_self_pos.mpr hc

private theorem paired_bijective {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] (f : F →L[ℂ] G) (g : G →L[ℂ] F)
    (k : ℂ) (hk : k ≠ 0) (hf : ∀ x, g (f x) = k • x)
    (hg : ∀ y, f (g y) = k • y) : Function.Bijective f := by
  have hl : Function.LeftInverse (fun y => k⁻¹ • g y) f := by
    intro x
    change k⁻¹ • g (f x) = x
    rw [hf, smul_smul, inv_mul_cancel₀ hk, one_smul]
  have hr : Function.RightInverse (fun y => k⁻¹ • g y) f := by
    intro y
    rw [map_smul, hg, smul_smul, inv_mul_cancel₀ hk, one_smul]
  exact ⟨hl.injective, hr.surjective⟩

run_cmd do let e ← IO.getStderr; e.putStrLn "NOT_PASS RAW_DIRAC NONZERO_COTANGENT_ELLIPTICITY"; e.flush

theorem dirac_symbol_elliptic :
(∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (p : S4) (α : TangentSpace (𝓡 4) p →L[ℝ] ℝ), α ≠ 0 → Function.Bijective (S4TwistedClifford.twistedCliffordPlus E p (S4TwistedDiracContraction.roundSharp p α))) ∧
(∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (p : S4) (α : TangentSpace (𝓡 4) p →L[ℝ] ℝ), α ≠ 0 → Function.Bijective (S4TwistedClifford.twistedCliffordMinus E p (S4TwistedDiracContraction.roundSharp p α))) := by
  constructor <;> intro E A p α hα
  all_goals
    have hq := sharp_positive p α hα
    have hk : ((-S4StereographicMetric.roundInner p
        (S4TwistedDiracContraction.roundSharp p α)
        (S4TwistedDiracContraction.roundSharp p α) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (neg_ne_zero.mpr (ne_of_gt hq))
    have hs1 := S4TwistedDiracContraction.contraction_symbol_clifford_ellipticity.1 E p α
    have hs2 := S4TwistedDiracContraction.contraction_symbol_clifford_ellipticity.2 E p α
    simp_rw [S4TwistedDiracContraction.contraction_rank_one_symbol.1,
      S4TwistedDiracContraction.contraction_rank_one_symbol.2] at hs1 hs2
  · exact paired_bijective _ _ _ hk (fun z => (hs1 z).1) (fun z => (hs2 z).1)
  · exact paired_bijective _ _ _ hk (fun z => (hs2 z).1) (fun z => (hs1 z).1)

run_cmd do let e ← IO.getStderr; e.putStrLn "NOT_PASS RAW_DIRAC SOURCE_EOF"; e.flush
end KnotHolonomy.ProofExecution20261113.S4TwistedDirac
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
