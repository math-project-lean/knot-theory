import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E12JetLinear
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal ContDiff BigOperators
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeCompactMultipliers
open NativeEuclideanL2 NativeFiniteFourier NativeIntegerFourierJets

theorem sum_fin_val (N : ℕ) (F : ℕ → ℝ) :
    (∑ n : Fin N, F n.val) = ∑ n ∈ Finset.range N, F n := by
  apply Finset.sum_bij (fun (n : Fin N) _ => n.val)
  · intro n hn; exact Finset.mem_range.mpr n.isLt
  · intro a ha b hb hab; exact Fin.ext hab
  · intro b hb
    exact ⟨⟨b, Finset.mem_range.mp hb⟩, Finset.mem_univ _, rfl⟩
  · intro n hn; rfl

theorem coefficient_toLp_norm_sq (d : ℕ) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (f : NativeE d → V) (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖^2 = ∫x, ‖f x‖^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

theorem schwartzJet_sum_norm_sq (d r m : ℕ)
    (f : SchwartzMap (NativeE d) (NativeE r)) :
    (∑ n : Fin (m+1), ‖schwartzJetLinear d r m f n‖^2) = realCoreJetNormSq d r m f := by
  calc
    _ = ∑ n : Fin (m+1), ∫x, tensorJetEnergy d r n.val f x := by
      apply Finset.sum_congr rfl
      intro n hn
      change ‖(schwartzCoefficient_memLp d r n.val f).toLp _‖^2 = _
      rw [coefficient_toLp_norm_sq]
      simp only [jetCoefficient, tensorCoefficient_norm_sq, tensorJetEnergy]
    _ = _ := by
      rw [realCoreJetNormSq_tensorIntegral]
      exact sum_fin_val (m+1) (fun n => ∫x, tensorJetEnergy d r n f x)

theorem matrixCoreJet_sum_norm_sq (d r s m : ℕ) (K : Set (NativeE d))
    (hK : IsCompact K) (P : NativeE d → NativeE r →L[ℝ] NativeE s)
    (hPK : tsupport P ⊆ K) (hP : ContDiff ℝ m P)
    (f : SchwartzMap (NativeE d) (NativeE r)) :
    (∑ n : Fin (m+1), ‖matrixCoreJetLinear d r s m K hK P hPK hP f n‖^2) =
      finiteGraphEnergy d s m (fun x => P x (f x)) := by
  calc
    _ = ∑ n : Fin (m+1), ∫x, tensorJetEnergy d s n.val (fun x => P x (f x)) x := by
      apply Finset.sum_congr rfl
      intro n hn
      change ‖(matrixProductCoefficient_memLp d r s m K hK P hPK hP f
        (schwartz_order_smooth d r m f) n).toLp _‖^2 = _
      rw [coefficient_toLp_norm_sq]
      simp only [matrixProductCoefficient, tensorCoefficient_norm_sq, tensorJetEnergy]
    _ = _ := by
      unfold finiteGraphEnergy totalTensorJetEnergy
      rw [integral_finset_sum]
      · exact sum_fin_val (m+1) (fun n => ∫x, tensorJetEnergy d s n (fun y => P y (f y)) x)
      · intro n hn
        exact matrixProduct_tensorEnergy_integrable d r s m K hK P hPK hP f
          (schwartz_order_smooth d r m f) n (Nat.le_of_lt_succ (Finset.mem_range.mp hn))

theorem matrixJetTarget_norm_sq_le_sum (d r m : ℕ) (v : MatrixJetTarget d r m) :
    ‖v‖^2 ≤ ∑ n, ‖v n‖^2 := by
  have hsum : 0 ≤ ∑n : Fin (m+1), ‖v n‖^2 := Finset.sum_nonneg (fun n hn => sq_nonneg _)
  have hsqrt := Real.sq_sqrt hsum
  have hbound : ‖v‖ ≤ Real.sqrt (∑ n, ‖v n‖^2) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    intro n
    have hi : ‖v n‖^2 ≤ ∑ j, ‖v j‖^2 :=
      Finset.single_le_sum (fun j hj => sq_nonneg ‖v j‖) (Finset.mem_univ n)
    have hv := norm_nonneg (v n)
    have hr := Real.sqrt_nonneg (∑j, ‖v j‖^2)
    nlinarith
  have hv := norm_nonneg v
  have hr := Real.sqrt_nonneg (∑j, ‖v j‖^2)
  nlinarith

theorem matrixJetTarget_sum_le_norm_sq (d r m : ℕ) (v : MatrixJetTarget d r m) :
    (∑n, ‖v n‖^2) ≤ (m+1 : ℕ) * ‖v‖^2 := by
  calc
    _ ≤ ∑ _n : Fin (m+1), ‖v‖^2 := by
      apply Finset.sum_le_sum
      intro n hn
      have h := norm_le_pi_norm v n
      have h0 := norm_nonneg (v n)
      have h1 := norm_nonneg v
      nlinarith
    _ = _ := by simp

theorem matrixCoreJet_norm_bound (d r s m : ℕ) (K : Set (NativeE d))
    (hK : IsCompact K) (P : NativeE d → NativeE r →L[ℝ] NativeE s)
    (hPK : tsupport P ⊆ K) (hP : ContDiff ℝ m P) :
    ∃ C : ℝ, 0 < C ∧ ∀f : SchwartzMap (NativeE d) (NativeE r),
      ‖matrixCoreJetLinear d r s m K hK P hPK hP f‖ ≤ C * ‖schwartzJetLinear d r m f‖ := by
  obtain ⟨B,hB,hbound⟩ := compactMatrix_realCoreBound d r s m K hK P hPK hP
  refine ⟨Real.sqrt (B * (m+1 : ℕ)), Real.sqrt_pos.2 (mul_pos hB (by positivity)), ?_⟩
  intro f
  have h1 := matrixJetTarget_norm_sq_le_sum d s m (matrixCoreJetLinear d r s m K hK P hPK hP f)
  rw [matrixCoreJet_sum_norm_sq] at h1
  have h2 := hbound f
  rw [← schwartzJet_sum_norm_sq] at h2
  have h3 := mul_le_mul_of_nonneg_left (matrixJetTarget_sum_le_norm_sq d r m (schwartzJetLinear d r m f)) hB.le
  have hs : (Real.sqrt (B * (m+1 : ℕ)))^2 = B * (m+1 : ℕ) := Real.sq_sqrt (by positivity)
  have h0 := norm_nonneg (matrixCoreJetLinear d r s m K hK P hPK hP f)
  have h4 := norm_nonneg (schwartzJetLinear d r m f)
  have h5 := Real.sqrt_nonneg (B * (m+1 : ℕ))
  have hsq : ‖matrixCoreJetLinear d r s m K hK P hPK hP f‖^2 ≤
      (Real.sqrt (B * (m+1 : ℕ)) * ‖schwartzJetLinear d r m f‖)^2 := by
    calc
      _ ≤ B * ((m+1 : ℕ) * ‖schwartzJetLinear d r m f‖^2) := h1.trans (h2.trans h3)
      _ = _ := by rw [mul_pow, hs]; ring
  exact (sq_le_sq₀ h0 (mul_nonneg h5 h4)).mp hsq


end NativeCompactMultipliers
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactMultipliers.matrixCoreJet_norm_bound
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactMultipliers.schwartzJet_sum_norm_sq
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactMultipliers.matrixCoreJet_sum_norm_sq
