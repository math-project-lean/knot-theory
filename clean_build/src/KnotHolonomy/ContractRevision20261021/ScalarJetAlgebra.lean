import KnotHolonomy.ContractRevision20261021.ScalarNativeJets
import KnotHolonomy.ContractRevision20261021.TensorReconstruction
import KnotHolonomy.ContractRevision20261020.NativeOriginalTensorJetLocality
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeJetLinearity

/-!
UNVERIFIED DRAFT. Algebra and locality of the SAME actual scalar native jets.
These statements use the literal trivial real connection and the original
Levi-Civita corrections. They do not differentiate Borel coefficient frames.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.ScalarJetAlgebra
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open ScalarNativeJets

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  (g : SmoothMetric (n := n) M)

theorem scalarJet_apply_eq_jetAt (f : M → ℝ)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ f) (j : ℕ) (q : M)
    (v : Fin (tensorRank 0 j) → TangentSpace (𝓡 n) q) :
    (scalarJet g f hf j).val q v =
      jetAt ℝ g scalarConnection (scalarTensor f) j q v :=
  nativeSmoothTensorJet_eq_jetAt ℝ scalarBasis g scalarConnection
    scalarConnection_contMDiff (scalarTensor f) (scalarTensor_smooth f hf) j q v

theorem scalarJet_congr_on_open (f h : M → ℝ)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ f)
    (hh : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ h)
    (U : Set M) (hU : IsOpen U) (heq : ∀ q ∈ U, f q = h q)
    (j : ℕ) (q : M) (hq : q ∈ U) :
    (scalarJet g f hf j).val q = (scalarJet g h hh j).val q := by
  ext v
  rw [scalarJet_apply_eq_jetAt,scalarJet_apply_eq_jetAt]
  apply jetAt_congr_on_open ℝ g scalarConnection scalarConnection_contMDiff
    (scalarTensor f) (scalarTensor h) (scalarTensor_smooth f hf)
    (scalarTensor_smooth h hh) U hU ?_ j q hq v
  intro x hx
  ext w
  rw [scalarTensor_apply,scalarTensor_apply,heq x hx]

theorem scalarTensor_const_mul (c : ℝ) (f : M → ℝ) :
    scalarTensor (n := n) (fun q => c * f q) = fun q => c • scalarTensor f q := by
  funext q
  ext v
  simp only [scalarTensor_apply,ContinuousMultilinearMap.smul_apply,smul_eq_mul]

theorem scalarJet_const_mul (c : ℝ) (f : M → ℝ)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ f) (j : ℕ) (q : M) :
    (scalarJet g (fun x => c*f x) (contMDiff_const.mul hf) j).val q =
      c • (scalarJet g f hf j).val q := by
  ext v
  rw [scalarJet_apply_eq_jetAt,ContinuousMultilinearMap.smul_apply,
    scalarJet_apply_eq_jetAt,scalarTensor_const_mul]
  exact jetAt_const_smul_of_smoothTensor ℝ g scalarConnection
    scalarConnection_contMDiff (scalarTensor f) (scalarTensor_smooth f hf) c j q v

/-- Positive-order scalar derivatives of a constant vanish for every
field family in the original formula; no derivative lift is assumed. -/
theorem iteratedScalarConst_succ (c : ℝ) (j : ℕ) :
    ∀ (X : Fin (tensorRank 0 (j+1)) → VectorField (n := n) (M := M)) (q : M),
    iteratedCovariantJet ℝ g scalarConnection (scalarTensor (fun _ => c))
      (j+1) X q = 0 := by
  induction j with
  | zero =>
      intro X q
      simp [iteratedCovariantJet,covariantStep,scalarTensor_apply,
        scalarConnection,trivialNativeCovariantDerivative,mvfderiv]
  | succ j ih =>
      intro X q
      dsimp only [tensorRank] at X
      let tail : Fin (tensorRank 0 (j+1)) → VectorField (n := n) (M := M) :=
        fun i => X i.succ
      have hz : iteratedCovariantJet ℝ g scalarConnection
          (scalarTensor (fun _ => c)) (j+1) tail = fun _ => 0 :=
        funext (fun x => ih tail x)
      change scalarConnection
          (iteratedCovariantJet ℝ g scalarConnection
            (scalarTensor (fun _ => c)) (j+1) tail) q (X 0 q) -
        ∑ i : Fin (tensorRank 0 (j+1)),
          iteratedCovariantJet ℝ g scalarConnection (scalarTensor (fun _ => c))
            (j+1) (Function.update tail i (leviCivitaFormula g (tail i) (X 0))) q = 0
      have hsum :
          (∑ i : Fin (tensorRank 0 (j+1)),
            iteratedCovariantJet ℝ g scalarConnection (scalarTensor (fun _ => c))
              (j+1) (Function.update tail i (leviCivitaFormula g (tail i) (X 0))) q) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        exact ih (Function.update tail i (leviCivitaFormula g (tail i) (X 0))) q
      rw [hz,hsum,sub_zero]
      change mvfderiv (𝓡 n) (fun _ : M => (0 : ℝ)) q (X 0 q) = 0
      simpa only [mvfderiv_const, ContinuousLinearMap.zero_apply]

theorem scalarJet_const_succ_zero (c : ℝ) (j : ℕ) (q : M) :
    (scalarJet g (fun _ => c) contMDiff_const (j+1)).val q = 0 := by
  ext v
  rw [scalarJet_apply_eq_jetAt]
  exact iteratedScalarConst_succ g c j
    (fun i => FiberBundle.extend (Model n) (v i)) q

variable [SecondCountableTopology M]

theorem scalarJetNorm_zero (f : M → ℝ)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ f) (q : M) :
    scalarJetNorm g f hf 0 q = |f q| := by
  apply (sq_eq_sq₀ (scalarJetNorm_nonneg g f hf 0 q) (abs_nonneg _)).mp
  unfold scalarJetNorm
  rw [KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor_norm_eq_original,
    actualWeightedTensor_norm_sq]
  simp only [scalarJet_zero]
  simp [scalarTensor,unitScalarTensor,tensorRank]

theorem scalarJetNorm_const_succ_zero (c : ℝ) (j : ℕ) (q : M) :
    scalarJetNorm g (fun _ => c) contMDiff_const (j+1) q = 0 := by
  have hz : (scalarJet g (fun _ => c) contMDiff_const (j+1)).val = 0 :=
    funext (scalarJet_const_succ_zero g c j)
  unfold scalarJetNorm
  rw [hz,TensorReconstruction.weightedTensor_zero]
  simp only [Pi.zero_apply,norm_zero]

#print axioms scalarJet_apply_eq_jetAt
#print axioms scalarJet_congr_on_open
#print axioms scalarTensor_const_mul
#print axioms scalarJet_const_mul
#print axioms iteratedScalarConst_succ
#print axioms scalarJet_const_succ_zero
#print axioms scalarJetNorm_zero
#print axioms scalarJetNorm_const_succ_zero

end KnotHolonomy.ContractRevision20261021.ScalarJetAlgebra
