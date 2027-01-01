import GeometryFlatJetEnergy
import GeometryTensorCoordinates
import Mathlib.Analysis.Calculus.ContDiff.Bounds
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Set Function
open scoped Topology BigOperators ContDiff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeEuclideanL2 NativeWeakJetFaithfulness
namespace P038.OperatorJetEnergy

private theorem basis_expansion {d r n : ℕ} (T : NativeOrdered d n (NativeE r)) (w : Fin n → NativeE d) :
    T w = ∑ a : Fin n → Fin d,
      (∏ j, (EuclideanSpace.basisFun (Fin d) ℝ).repr (w j) (a j)) •
        T (fun j => EuclideanSpace.basisFun (Fin d) ℝ (a j)) := by
  classical
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  calc
    _ = T (fun j => ∑ k : Fin d, b.repr (w j) k • b k) :=
      congrArg (fun v : Fin n → NativeE d => T v) (funext (fun j => (b.sum_repr (w j)).symm))
    _ = _ := by
      rw [T.map_sum]
      apply Finset.sum_congr rfl
      intro a ha
      exact T.map_smul_univ _ _

def coefficients (d r n : ℕ) : NativeOrdered d n (NativeE r) →L[ℝ] (Fin n → Fin d) → NativeE r :=
  ContinuousLinearMap.pi (fun a => orderedEvaluation (reverseBasisTuple d n a))

theorem coefficients_injective (d r n : ℕ) : Function.Injective (coefficients d r n) := by
  intro T U h
  have hb (a : Fin n → Fin d) : T (fun j => EuclideanSpace.basisFun (Fin d) ℝ (a j)) =
      U (fun j => EuclideanSpace.basisFun (Fin d) ℝ (a j)) := by
    have he := congrFun h (fun j => a j.rev)
    change T (reverseBasisTuple d n (fun j => a j.rev)) = U (reverseBasisTuple d n (fun j => a j.rev)) at he
    change T (fun j => EuclideanSpace.basisFun (Fin d) ℝ (a j.rev.rev)) =
      U (fun j => EuclideanSpace.basisFun (Fin d) ℝ (a j.rev.rev)) at he
    simpa only [Fin.rev_rev] using he
  ext w
  rw [basis_expansion T w,basis_expansion U w]
  simp only [hb]

/-- Operator norm is controlled by the same finite ordered coefficient energy. -/
theorem tensor_norm_bound (d r n : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ T : NativeOrdered d n (NativeE r), ‖T‖^2 ≤ C * ∑ a : Fin n → Fin d,
      ‖T (reverseBasisTuple d n a)‖^2 := by
  classical
  letI : FiniteDimensional ℝ (NativeOrdered d n (NativeE r)) :=
    FiniteDimensional.of_injective (coefficients d r n).toLinearMap (coefficients_injective d r n)
  obtain ⟨C,hC,hanti⟩ := (coefficients d r n).toLinearMap.injective_iff_antilipschitz.mp (coefficients_injective d r n)
  refine ⟨1+(C:ℝ)^2,by positivity,?_⟩
  intro T
  let E := ∑ a : Fin n → Fin d, ‖T (reverseBasisTuple d n a)‖^2
  have hE : 0 ≤ E := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hc : ‖coefficients d r n T‖ ≤ Real.sqrt E := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg E)).2
    intro a
    apply (Real.le_sqrt (norm_nonneg _) hE).2
    exact Finset.single_le_sum (fun b _ => sq_nonneg ‖T (reverseBasisTuple d n b)‖) (Finset.mem_univ a)
  have hn : ‖T‖ ≤ (C:ℝ)*‖coefficients d r n T‖ := by
    have h := hanti.le_mul_dist T 0
    change dist T 0 ≤ (C:ℝ)*dist (coefficients d r n T) (coefficients d r n 0) at h
    simpa only [map_zero,dist_zero_right] using h
  have h := pow_le_pow_left₀ (norm_nonneg T) (hn.trans (mul_le_mul_of_nonneg_left hc C.property)) 2
  rw [mul_pow,Real.sq_sqrt hE] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hE)

def tensorConstant (d r n : ℕ) : ℝ := (tensor_norm_bound d r n).choose

theorem tensorConstant_pos (d r n : ℕ) : 0 < tensorConstant d r n := (tensor_norm_bound d r n).choose_spec.1

def energy (d r m : ℕ) (f : NativeE d → NativeE r) (x : NativeE d) : ℝ :=
  ∑ n : Fin (m+1), ‖iteratedFDeriv ℝ n.val f x‖^2

theorem energy_nonneg (d r m : ℕ) (f : NativeE d → NativeE r) (x : NativeE d) :
    0 ≤ energy d r m f x := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

def energyConstant (d r m : ℕ) : ℝ := 1 + ∑ n : Fin (m+1), tensorConstant d r n.val

theorem energyConstant_pos (d r m : ℕ) : 0 < energyConstant d r m := by
  unfold energyConstant
  have h : 0 ≤ ∑ n : Fin (m+1), tensorConstant d r n.val :=
    Finset.sum_nonneg (fun n _ => (tensorConstant_pos d r n.val).le)
  linarith

theorem energy_le_flat (d r m : ℕ) (f : NativeE d → NativeE r) (x : NativeE d) :
    energy d r m f x ≤ energyConstant d r m * P038.FlatJetEnergy.energy d r m f x := by
  classical
  unfold energy P038.FlatJetEnergy.energy
  rw [Fintype.sum_sigma,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have hb := (tensor_norm_bound d r n.val).choose_spec.2 (iteratedFDeriv ℝ n.val f x)
  refine hb.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg (fun a _ => sq_nonneg _)))
  change tensorConstant d r n.val ≤ energyConstant d r m
  have hs : tensorConstant d r n.val ≤ ∑ j : Fin (m+1), tensorConstant d r j.val :=
    Finset.single_le_sum (fun j _ => (tensorConstant_pos d r j.val).le) (Finset.mem_univ n)
  unfold energyConstant
  linarith

theorem derivative_le_sqrt_energy (d r m : ℕ) (f : NativeE d → NativeE r) (x : NativeE d)
    (n : ℕ) (hn : n ≤ m) : ‖iteratedFDeriv ℝ n f x‖ ≤ Real.sqrt (energy d r m f x) := by
  apply (Real.le_sqrt (norm_nonneg _) (energy_nonneg d r m f x)).2
  exact Finset.single_le_sum (fun j _ => sq_nonneg ‖iteratedFDeriv ℝ j.val f x‖)
    (Finset.mem_univ (⟨n,Nat.lt_succ_of_le hn⟩ : Fin (m+1)))

theorem flat_le_energy (d r m : ℕ) (f : NativeE d → NativeE r) (x : NativeE d) :
    P038.FlatJetEnergy.energy d r m f x ≤ (Fintype.card (JetIndex d m):ℝ) * energy d r m f x := by
  classical
  unfold P038.FlatJetEnergy.energy
  calc
    _ ≤ ∑ a : JetIndex d m, energy d r m f x := by
      apply Finset.sum_le_sum
      intro a ha
      have he : ‖iteratedFDeriv ℝ a.1.val f x (reverseBasisTuple d a.1.val a.2)‖ ≤
          ‖iteratedFDeriv ℝ a.1.val f x‖ := by
        simpa only [reverseBasisTuple,OrthonormalBasis.norm_eq_one,Finset.prod_const_one,mul_one] using
          (iteratedFDeriv ℝ a.1.val f x).le_opNorm (reverseBasisTuple d a.1.val a.2)
      have hb := derivative_le_sqrt_energy d r m f x a.1.val (Nat.le_of_lt_succ a.1.isLt)
      have h := pow_le_pow_left₀ (norm_nonneg _) (he.trans hb) 2
      rwa [Real.sq_sqrt (energy_nonneg d r m f x)] at h
    _ = _ := by simp
end P038.OperatorJetEnergy
