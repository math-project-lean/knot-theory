import KnotHolonomy.ContractRevision20261020.NativeCompactCutoffs

/-! Local freezing of actual smooth chart coefficients. A single
genuine cutoff works for the finite coefficient family, agrees with one
on a neighborhood of the chosen point, and gives arbitrarily small
global coefficient amplitudes. Derivative bounds are derived from
compact support; no smallness of those derivatives is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter
open scoped Topology ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- One finite bound for the literal derivatives of a finite family of
smooth compactly supported functions. -/
theorem nativeFiniteCompactSmoothDerivativeBound
    (f : ι → Model n → ℝ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hc : ∀ i, HasCompactSupport (f i)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ i x, ‖fderiv ℝ (f i) x‖ ≤ D := by
  have hder (i : ι) : HasCompactSupport (fderiv ℝ (f i)) :=
    HasCompactSupport.fderiv ℝ (hc i)
  choose R hR using fun i => (hder i).exists_bound_of_continuous
    ((hf i).continuous_fderiv (by simp))
  refine ⟨∑ i, |R i|,Finset.sum_nonneg (fun i _ => abs_nonneg _),?_⟩
  intro i x
  exact (hR i x).trans ((le_abs_self _).trans
    (Finset.single_le_sum (fun j _ => abs_nonneg (R j)) (Finset.mem_univ i)))

/-- Actual local coefficients can be frozen at x₀ with one common
cutoff. The resulting global coefficients are compactly supported,
arbitrarily small, and coincide with g(x)-g(x₀) near x₀. -/
theorem nativeFrozenCoefficientCutoffs_exists
    (U : Set (Model n)) (hU : IsOpen U) (g : ι → Model n → ℝ)
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) U) (x₀ : Model n) (hx₀ : x₀ ∈ U)
    (eta : ℝ) (heta : 0 < eta) :
    ∃ (Q : Set (Model n)) (psi : Model n → ℝ),
      IsOpen Q ∧ x₀ ∈ Q ∧ Q ⊆ U ∧
      ContDiff ℝ ∞ psi ∧ HasCompactSupport psi ∧ tsupport psi ⊆ U ∧
      (∀ x ∈ Q, psi x = 1) ∧ (∀ x, psi x ∈ Icc 0 1) ∧
      (∀ i, ContDiff ℝ ∞ (fun x => psi x * (g i x-g i x₀))) ∧
      (∀ i, HasCompactSupport (fun x => psi x * (g i x-g i x₀))) ∧
      (∀ i x, ‖psi x * (g i x-g i x₀)‖ ≤ eta) ∧
      (∃ D : ℝ, 0 ≤ D ∧ ∀ i x,
        ‖fderiv ℝ (fun y => psi y * (g i y-g i x₀)) x‖ ≤ D) := by
  have hsmall : ∀ᶠ x in 𝓝 x₀, ∀ i, ‖g i x-g i x₀‖ < eta := by
    apply Filter.eventually_all.2
    intro i
    have hi : ContinuousAt (fun x => ‖g i x-g i x₀‖) x₀ :=
      (((hg i).continuousOn.continuousAt (hU.mem_nhds hx₀)).sub continuousAt_const).norm
    have hi0 : ‖g i x₀-g i x₀‖ < eta := by simpa only [sub_self,norm_zero] using heta
    exact hi.eventually (gt_mem_nhds hi0)
  have hnhds : {x : Model n | x ∈ U ∧ ∀ i, ‖g i x-g i x₀‖ < eta} ∈ 𝓝 x₀ :=
    inter_mem (hU.mem_nhds hx₀) hsmall
  obtain ⟨O,hOsub,hO,hxO⟩ := mem_nhds_iff.mp hnhds
  obtain ⟨C,hC,hxC,hCO⟩ := exists_compact_between isCompact_singleton hO
    (singleton_subset_iff.mpr hxO)
  obtain ⟨psi,hpsi,hpc,hpO,hpC,hprange⟩ := nativeCompactCutoff_exists C O hC hO hCO
  have hpU : tsupport psi ⊆ U := fun x hx => (hOsub (hpO hx)).1
  have hsmooth (i : ι) : ContDiff ℝ ∞ (fun x => psi x * (g i x-g i x₀)) :=
    nativeLocalCutoff_contDiff U hU (fun x => g i x-g i x₀)
      ((hg i).sub contDiffOn_const) psi hpsi hpU
  have hcompact (i : ι) : HasCompactSupport (fun x => psi x * (g i x-g i x₀)) :=
    hpc.mul_right
  refine ⟨interior C,psi,isOpen_interior,hxC (mem_singleton x₀),?_,
    hpsi,hpc,hpU,?_,hprange,hsmooth,hcompact,?_,?_⟩
  · intro x hx
    exact (hOsub (hCO (interior_subset hx))).1
  · intro x hx
    exact hpC x (interior_subset hx)
  · intro i x
    by_cases hx : psi x = 0
    · simp only [hx,zero_mul,norm_zero]
      exact heta.le
    · have hxO' : x ∈ O := hpO (subset_tsupport psi hx)
      have hdiff : ‖g i x-g i x₀‖ ≤ eta := ((hOsub hxO').2 i).le
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (hprange x).1]
      calc
        psi x * ‖g i x-g i x₀‖ ≤ 1*eta :=
          mul_le_mul (hprange x).2 hdiff (norm_nonneg _) zero_le_one
        _ = eta := one_mul _
  · exact nativeFiniteCompactSmoothDerivativeBound _ hsmooth hcompact

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
