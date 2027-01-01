import HomogeneousJet

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1100000

open Filter Topology
open scoped BigOperators ContDiff

namespace Knot036.Gaussian

local notation "Z" => (Fin 4 → ℝ)

theorem homogeneous_congr (k : ℕ) {f g : Z → ℝ} (h : f =ᶠ[𝓝 0] g) :
    homogeneous k f = homogeneous k g := by
  have hd := (h.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds
  simp only [homogeneous, hd]

theorem homogeneous_zero_fun (k : ℕ) : homogeneous k (fun _ : Z => (0 : ℝ)) = 0 := by
  rw [homogeneous, iteratedFDeriv_fun_zero] <;>
    exact Finset.sum_eq_zero (fun σ _ => by simp)

theorem homogeneous_add (k : ℕ) (f g : Z → ℝ)
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    homogeneous k (fun z => f z + g z) = homogeneous k f + homogeneous k g := by
  have hd : iteratedFDeriv ℝ k (fun z => f z + g z) 0 =
      iteratedFDeriv ℝ k f 0 + iteratedFDeriv ℝ k g 0 :=
    iteratedFDeriv_add_apply (hf.of_le (by simp)) (hg.of_le (by simp))
  have hAt (v : Fin k → Z) : iteratedFDeriv ℝ k (fun z => f z + g z) 0 v =
      iteratedFDeriv ℝ k f 0 v + iteratedFDeriv ℝ k g 0 v := by
    rw [hd] <;> exact map_add (ContinuousMultilinearMap.applyAddHom v) _ _
  simp only [homogeneous, hAt, mul_add, map_add, add_mul, Finset.sum_add_distrib]

theorem homogeneous_sub (k : ℕ) (f g : Z → ℝ)
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    homogeneous k (fun z => f z - g z) = homogeneous k f - homogeneous k g := by
  have hd : iteratedFDeriv ℝ k (fun z => f z - g z) 0 =
      iteratedFDeriv ℝ k f 0 - iteratedFDeriv ℝ k g 0 :=
    iteratedFDeriv_sub_apply (hf.of_le (by simp)) (hg.of_le (by simp))
  have hAt (v : Fin k → Z) : iteratedFDeriv ℝ k (fun z => f z - g z) 0 v =
      iteratedFDeriv ℝ k f 0 v - iteratedFDeriv ℝ k g 0 v := by
    rw [hd]
    rfl
  simp only [homogeneous, hAt, mul_sub, map_sub, sub_mul, Finset.sum_sub_distrib]

theorem homogeneous_sum {ι : Type*} [Fintype ι] (k : ℕ) (f : ι → Z → ℝ)
    (hf : ∀ i, ContDiffAt ℝ ∞ (f i) 0) :
    homogeneous k (fun z => ∑ i, f i z) = ∑ i, homogeneous k (f i) := by
  have hd : iteratedFDeriv ℝ k (fun z => ∑ i, f i z) 0 =
      ∑ i, iteratedFDeriv ℝ k (f i) 0 :=
    iteratedFDeriv_fun_sum_apply (u := Finset.univ) (fun i _ => (hf i).of_le (by simp))
  have hAt (v : Fin k → Z) : iteratedFDeriv ℝ k (fun z => ∑ i, f i z) 0 v =
      ∑ i, iteratedFDeriv ℝ k (f i) 0 v := by
    rw [hd] <;> exact map_sum (ContinuousMultilinearMap.applyAddHom v) _ _
  simp only [homogeneous, hAt, Finset.mul_sum, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

theorem homogeneous_one (f : Z → ℝ) :
    homogeneous 1 f = ∑ j : Fin 4,
      MvPolynomial.C (fderiv ℝ f 0 (Pi.single j 1)) * MvPolynomial.X j := by
  let e : (Fin 1 → Fin 4) ≃ Fin 4 :=
    ⟨fun σ => σ 0, fun j _ => j,
      fun σ => funext (fun j => congrArg σ (Subsingleton.elim 0 j)), fun _ => rfl⟩
  unfold homogeneous
  refine Fintype.sum_equiv e _ _ (fun σ => ?_)
  simp only [iteratedFDeriv_one_apply, Fin.prod_univ_one, Nat.factorial_one, Nat.cast_one, inv_one,
    one_mul, e]
  rfl

#print axioms homogeneous_congr
#print axioms homogeneous_zero_fun
#print axioms homogeneous_add
#print axioms homogeneous_sub
#print axioms homogeneous_sum
#print axioms homogeneous_one

end Knot036.Gaussian

end
