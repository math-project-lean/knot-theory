import KnotHolonomy.ContractRevision20261109.SourceSmoothTensorPullback

/-! A finite average of the actual derivative pullbacks of a positive
smooth tensor. Positivity uses its identity summand. The exact finite
period makes the average invariant; no invariant metric is an input. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261109.SourceFiniteDeckMetricAverage
open SourceSmoothTensorPullback
variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

def finiteDeckMetricAverage (D : M → M) (n : ℕ)
    (g : ∀ z : M, TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (z : M) : TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ :=
  (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, smoothTensorPullback I I (D^[j]) g z

theorem finiteDeckMetricAverage_apply (D : M → M) (n : ℕ)
    (g : ∀ z : M, TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (z : M) (u v : TangentSpace I z) :
    finiteDeckMetricAverage I D n g z u v=
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, smoothTensorPullback I I (D^[j]) g z u v := by
  simp only [finiteDeckMetricAverage,sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]

theorem smooth_iterate (D : M → M) (hD : ContMDiff I I ∞ D) (j : ℕ) :
    ContMDiff I I ∞ (D^[j]) := by
  induction j with
  | zero => exact contMDiff_id
  | succ j ih =>
      apply (hD.comp ih).congr
      exact fun z => Function.iterate_succ_apply' D j z

theorem positiveTensor_nonneg
    (g : ∀ z : M, TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (hg : ∀ z u, u≠0 → 0<g z u u) (z : M) (u : TangentSpace I z) : 0≤g z u u := by
  by_cases hu : u=0
  · subst u
    simp only [map_zero,ContinuousLinearMap.zero_apply,le_refl]
  · exact (hg z u hu).le

theorem finiteDeckMetricAverage_positive (D : M → M) (n : ℕ) (hn : 0<n)
    (g : ∀ z : M, TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (hg : ∀ z u, u≠0 → 0<g z u u) (z : M) (u : TangentSpace I z) (hu : u≠0) :
    0<finiteDeckMetricAverage I D n g z u u := by
  rw [finiteDeckMetricAverage_apply]
  apply mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn))
  apply Finset.sum_pos'
  · intro j _
    exact smoothTensorPullback_nonneg I I _ g (positiveTensor_nonneg I g hg) z u
  · refine ⟨0,Finset.mem_range.mpr hn,?_⟩
    simpa only [Function.iterate_zero,smoothTensorPullback_id] using hg z u hu

theorem finiteDeckMetricAverage_symmetric (D : M → M) (n : ℕ)
    (g : ∀ z : M, TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (hg : ∀ z u v, g z u v=g z v u) (z : M) (u v : TangentSpace I z) :
    finiteDeckMetricAverage I D n g z u v=finiteDeckMetricAverage I D n g z v u := by
  rw [finiteDeckMetricAverage_apply,finiteDeckMetricAverage_apply]
  apply congrArg (fun r : ℝ => (n : ℝ)⁻¹*r)
  exact Finset.sum_congr rfl (fun j _ => smoothTensorPullback_symmetric I I _ g hg z u v)

theorem finiteDeckMetricAverage_quadratic_smooth (D : M → M) (hD : ContMDiff I I ∞ D)
    (n : ℕ) (g : ∀ z : M, TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (hg : ContMDiff I.tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle I M => g z.proj z.2 z.2)) :
    ContMDiff I.tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle I M => finiteDeckMetricAverage I D n g z.proj z.2 z.2) := by
  classical
  have hterm (j : ℕ) := smoothTensorPullback_quadratic_smooth I I (D^[j]) (smooth_iterate I D hD j) g hg
  have hsum : ∀ s : Finset ℕ, ContMDiff I.tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle I M => ∑ j ∈ s, smoothTensorPullback I I (D^[j]) g z.proj z.2 z.2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (contMDiff_const (c := (0:ℝ)))
    | @insert j s hj ih =>
        simp only [Finset.sum_insert hj]
        exact contDiff_add.comp_contMDiff ((hterm j).prodMk_space ih)
  have hs := contDiff_mul.comp_contMDiff
    ((contMDiff_const (c := (n:ℝ)⁻¹)).prodMk_space (hsum (Finset.range n)))
  apply hs.congr
  exact fun z => finiteDeckMetricAverage_apply I D n g z.proj z.2 z.2

theorem finiteDeckMetricAverage_invariant (D : M → M) (hD : ContMDiff I I ∞ D)
    (n : ℕ) (hn : ∀ z, D^[n] z=z)
    (g : ∀ z : M, TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (z : M) (u v : TangentSpace I z) :
    finiteDeckMetricAverage I D n g (D z) (mfderiv I I D z u) (mfderiv I I D z v)=
      finiteDeckMetricAverage I D n g z u v := by
  let a : ℕ → ℝ := fun j => smoothTensorPullback I I (D^[j]) g z u v
  have hterm (j : ℕ) :
      smoothTensorPullback I I (D^[j]) g (D z) (mfderiv I I D z u) (mfderiv I I D z v)=a (j+1) := by
    change smoothTensorPullback I I D (smoothTensorPullback I I (D^[j]) g) z u v=_
    rw [smoothTensorPullback_comp I I I D (D^[j]) g (hD.mdifferentiable (by simp))
      ((smooth_iterate I D hD j).mdifferentiable (by simp))]
    have he : D^[j] ∘ D=D^[j+1] := funext (fun y => (Function.iterate_succ_apply D j y).symm)
    rw [he]
  have hperiod : D^[n]=id := funext hn
  have ha : a n=a 0 := by
    dsimp [a]
    rw [hperiod]
  have hsum : (∑ j ∈ Finset.range n, a (j+1))=∑ j ∈ Finset.range n, a j := by
    have he := Finset.sum_range_succ a n
    rw [Finset.sum_range_succ',ha] at he
    exact add_right_cancel he
  rw [finiteDeckMetricAverage_apply,finiteDeckMetricAverage_apply]
  apply congrArg (fun r : ℝ => (n : ℝ)⁻¹*r)
  exact (Finset.sum_congr rfl (fun j _ => hterm j)).trans hsum

#print axioms finiteDeckMetricAverage_positive
#print axioms finiteDeckMetricAverage_quadratic_smooth
#print axioms finiteDeckMetricAverage_invariant
end KnotHolonomy.ContractRevision20261109.SourceFiniteDeckMetricAverage
