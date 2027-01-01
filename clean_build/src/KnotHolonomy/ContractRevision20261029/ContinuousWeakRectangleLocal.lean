import KnotHolonomy.ContractRevision20261029.ContinuousWeakRectangle
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Localization of continuous weak rectangle Stokes on arbitrary open charts.
The smooth function used below is only a test cutoff. The one-form and its
weak curl retain their original C0 regularity and their original values on
the whole finite rectangle, including all four boundary sides. -/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261029.ContinuousWeakRectangleLocal
open KnotHolonomy.ContractRevision20261029.ContinuousWeakRectangle

private theorem product_test_derivatives
    (α β : ℝ → ℝ) (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β)
    (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => α q.1 * β q.2) p (1,0) = deriv α p.1 * β p.2 ∧
    fderiv ℝ (fun q : ℝ × ℝ => α q.1 * β q.2) p (0,1) = α p.1 * deriv β p.2 := by
  have hp := ((hα.differentiable (by simp)).differentiableAt.comp p differentiableAt_fst)
  have hq := ((hβ.differentiable (by simp)).differentiableAt.comp p differentiableAt_snd)
  change DifferentiableAt ℝ (fun q : ℝ × ℝ => α q.1) p at hp
  change DifferentiableAt ℝ (fun q : ℝ × ℝ => β q.2) p at hq
  have hdf : fderiv ℝ (fun q : ℝ × ℝ => α q.1) p =
      (fderiv ℝ α p.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) :=
    ((hα.differentiable (by simp)).differentiableAt.hasFDerivAt.comp p hasFDerivAt_fst).fderiv
  have hdg : fderiv ℝ (fun q : ℝ × ℝ => β q.2) p =
      (fderiv ℝ β p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) :=
    ((hβ.differentiable (by simp)).differentiableAt.hasFDerivAt.comp p hasFDerivAt_snd).fderiv
  rw [fderiv_fun_mul hp hq, hdf, hdg]
  simp [fderiv_apply_one_eq_deriv, mul_comm]

/-- Global continuous weak Stokes with the ordinary distributional test equation. -/
theorem rectangle_stokes_of_continuous_weak_curl
    (a b c : ℝ × ℝ → ℝ) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hweak : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ p : ℝ × ℝ, c p * φ p + b p * fderiv ℝ φ p (1,0) -
        a p * fderiv ℝ φ p (0,1)) = 0)
    (x₀ x₁ y₀ y₁ : ℝ) :
    (∫ y in y₀..y₁, ∫ x in x₀..x₁, c (x,y)) =
      (∫ y in y₀..y₁, b (x₁,y)-b (x₀,y)) -
      (∫ x in x₀..x₁, a (x,y₁)-a (x,y₀)) := by
  apply rectangle_stokes_of_product_tests a b c ha hb hc ?_ x₀ x₁ y₀ y₁
  intro α β hα hcα hβ hcβ
  let φ : ℝ × ℝ → ℝ := fun p => α p.1 * β p.2
  have hφ : ContDiff ℝ ∞ φ := (hα.comp contDiff_fst).mul (hβ.comp contDiff_snd)
  have hφsupp : tsupport φ ⊆ tsupport α ×ˢ tsupport β := by
    apply closure_minimal ?_ ((isClosed_tsupport α).prod (isClosed_tsupport β))
    intro p hp
    exact ⟨subset_tsupport α (fun h => hp (by simp [φ,h])),
      subset_tsupport β (fun h => hp (by simp [φ,h]))⟩
  have hφc : HasCompactSupport φ :=
    (hcα.isCompact.prod hcβ.isCompact).of_isClosed_subset (isClosed_tsupport φ) hφsupp
  have hD₀ : Continuous (fun p : ℝ × ℝ => fderiv ℝ φ p (1,0)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hD₁ : Continuous (fun p : ℝ × ℝ => fderiv ℝ φ p (0,1)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs₀ : HasCompactSupport (fun p : ℝ × ℝ => fderiv ℝ φ p (1,0)) :=
    hφc.fderiv_apply ℝ _
  have hs₁ : HasCompactSupport (fun p : ℝ × ℝ => fderiv ℝ φ p (0,1)) :=
    hφc.fderiv_apply ℝ _
  have hiC : Integrable (fun p => c p * φ p) :=
    (hc.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
  have hiB : Integrable (fun p => b p * fderiv ℝ φ p (1,0)) :=
    (hb.mul hD₀).integrable_of_hasCompactSupport hs₀.mul_left
  have hiA : Integrable (fun p => a p * fderiv ℝ φ p (0,1)) :=
    (ha.mul hD₁).integrable_of_hasCompactSupport hs₁.mul_left
  have hiCB : Integrable (fun p => c p * φ p + b p * fderiv ℝ φ p (1,0)) := hiC.add hiB
  have h := hweak φ hφ hφc
  rw [integral_sub hiCB hiA, integral_add hiC hiB] at h
  simpa only [φ, (product_test_derivatives α β hα hβ _).1,
    (product_test_derivatives α β hα hβ _).2] using h

theorem compact_smooth_cutoff
    (U K : Set (ℝ × ℝ)) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ χ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      EqOn χ (fun _ => 1) K ∧ ∀ p ∈ K, fderiv ℝ χ p = 0 := by
  obtain ⟨W,hWo,hKW,hWc⟩ := exists_isOpen_superset_and_isCompact_closure hK
  obtain ⟨V,hVo,hKV,hVU⟩ := hK.exists_isOpen_closure_subset
    ((hU.inter hWo).mem_nhdsSet.mpr (fun p hp => ⟨hKU hp,hKW hp⟩))
  obtain ⟨χ,hχ,hχrange,hχsupp,hχone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hVo hK.isClosed hKV
  have hs : tsupport χ = closure V := by rw [tsupport, hχsupp]
  refine ⟨χ,hχ,?_,?_,?_,?_⟩
  · rw [HasCompactSupport, hs]
    exact hWc.of_isClosed_subset isClosed_closure (fun p hp => subset_closure (hVU hp).2)
  · rw [hs]
    exact fun p hp => (hVU hp).1
  · exact fun p hp => (hχone p).mp hp
  · intro p hp
    have hmax : IsLocalMax χ p := by
      apply Filter.Eventually.of_forall
      intro q
      rw [(hχone p).mp hp]
      exact (hχrange (mem_range_self q)).2
    exact hmax.fderiv_eq_zero

theorem continuous_cutoff_mul
    (U : Set (ℝ × ℝ)) (hU : IsOpen U) (f χ : ℝ × ℝ → ℝ)
    (hf : ContinuousOn f U) (hχ : Continuous χ) (hχU : tsupport χ ⊆ U) :
    Continuous (fun p => χ p * f p) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p ∈ tsupport χ
  · exact hχ.continuousAt.mul ((hf p (hχU hp)).continuousAt (hU.mem_nhds (hχU hp)))
  · have he : (fun q => χ q * f q) =ᶠ[𝓝 p] (fun _ => 0) := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hp] with q hq
      simp [image_eq_zero_of_notMem_tsupport hq]
    exact he.continuousAt

/-- Finite Stokes on every closed rectangle contained in an arbitrary open
source. Local weak tests and the original local C0 coefficients suffice;
no smooth extension, smooth trace, or boundary formula is assumed. -/
theorem rectangle_stokes_of_local_continuous_weak_curl
    (U : Set (ℝ × ℝ)) (hU : IsOpen U)
    (a b c : ℝ × ℝ → ℝ)
    (ha : ContinuousOn a U) (hb : ContinuousOn b U) (hc : ContinuousOn c U)
    (hweak : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ p : ℝ × ℝ, c p * φ p + b p * fderiv ℝ φ p (1,0) -
        a p * fderiv ℝ φ p (0,1)) = 0)
    (x₀ x₁ y₀ y₁ : ℝ) (hrect : uIcc x₀ x₁ ×ˢ uIcc y₀ y₁ ⊆ U) :
    (∫ y in y₀..y₁, ∫ x in x₀..x₁, c (x,y)) =
      (∫ y in y₀..y₁, b (x₁,y)-b (x₀,y)) -
      (∫ x in x₀..x₁, a (x,y₁)-a (x,y₀)) := by
  let K : Set (ℝ × ℝ) := uIcc x₀ x₁ ×ˢ uIcc y₀ y₁
  obtain ⟨χ,hχ,hχc,hχU,hχone,hχzero⟩ :=
    compact_smooth_cutoff U K hU (isCompact_uIcc.prod isCompact_uIcc) hrect
  let D₀ : ℝ × ℝ → ℝ := fun p => fderiv ℝ χ p (1,0)
  let D₁ : ℝ × ℝ → ℝ := fun p => fderiv ℝ χ p (0,1)
  have hD₀ : Continuous D₀ := (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hD₁ : Continuous D₁ := (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs₀ : tsupport D₀ ⊆ U := (tsupport_fderiv_apply_subset ℝ (1,0)).trans hχU
  have hs₁ : tsupport D₁ ⊆ U := (tsupport_fderiv_apply_subset ℝ (0,1)).trans hχU
  let aχ : ℝ × ℝ → ℝ := fun p => χ p * a p
  let bχ : ℝ × ℝ → ℝ := fun p => χ p * b p
  let cχ : ℝ × ℝ → ℝ := fun p => χ p * c p + D₀ p * b p - D₁ p * a p
  have haχ : Continuous aχ := continuous_cutoff_mul U hU a χ ha hχ.continuous hχU
  have hbχ : Continuous bχ := continuous_cutoff_mul U hU b χ hb hχ.continuous hχU
  have hcχ : Continuous cχ :=
    ((continuous_cutoff_mul U hU c χ hc hχ.continuous hχU).add
      (continuous_cutoff_mul U hU b D₀ hb hD₀ hs₀)).sub
        (continuous_cutoff_mul U hU a D₁ ha hD₁ hs₁)
  have hwχ : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ p : ℝ × ℝ, cχ p * φ p + bχ p * fderiv ℝ φ p (1,0) -
        aχ p * fderiv ℝ φ p (0,1)) = 0 := by
    intro φ hφ hφc
    let η : ℝ × ℝ → ℝ := fun p => χ p * φ p
    have hη : ContDiff ℝ ∞ η := hχ.mul hφ
    have hηc : HasCompactSupport η := hχc.mul_right
    have hηU : tsupport η ⊆ U := tsupport_mul_subset_left.trans hχU
    calc
      _ = ∫ p : ℝ × ℝ, c p * η p + b p * fderiv ℝ η p (1,0) -
          a p * fderiv ℝ η p (0,1) := by
        apply integral_congr_ae
        filter_upwards with p
        have hd := fderiv_fun_mul
          ((hχ.differentiable (by simp)).differentiableAt (x := p))
          ((hφ.differentiable (by simp)).differentiableAt (x := p))
        change fderiv ℝ η p = _ at hd
        rw [hd]
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
        dsimp only [aχ,bχ,cχ,D₀,D₁,η]
        ring
      _ = 0 := hweak η hη hηc hηU
  have haeq : EqOn aχ a K := by
    intro p hp
    simp only [aχ, hχone hp, one_mul]
  have hbeq : EqOn bχ b K := by
    intro p hp
    simp only [bχ, hχone hp, one_mul]
  have hceq : EqOn cχ c K := by
    intro p hp
    simp [cχ, D₀, D₁, hχone hp, hχzero p hp]
  have hvol : (∫ y in y₀..y₁, ∫ x in x₀..x₁, cχ (x,y)) =
      ∫ y in y₀..y₁, ∫ x in x₀..x₁, c (x,y) := by
    apply intervalIntegral.integral_congr
    intro y hy
    apply intervalIntegral.integral_congr
    intro x hx
    exact hceq ⟨hx,hy⟩
  have hsideB : (∫ y in y₀..y₁, bχ (x₁,y)-bχ (x₀,y)) =
      ∫ y in y₀..y₁, b (x₁,y)-b (x₀,y) := by
    apply intervalIntegral.integral_congr
    intro y hy
    change bχ (x₁,y)-bχ (x₀,y) = b (x₁,y)-b (x₀,y)
    rw [hbeq (show (x₁,y) ∈ K from ⟨right_mem_uIcc,hy⟩),
      hbeq (show (x₀,y) ∈ K from ⟨left_mem_uIcc,hy⟩)]
  have hsideA : (∫ x in x₀..x₁, aχ (x,y₁)-aχ (x,y₀)) =
      ∫ x in x₀..x₁, a (x,y₁)-a (x,y₀) := by
    apply intervalIntegral.integral_congr
    intro x hx
    change aχ (x,y₁)-aχ (x,y₀) = a (x,y₁)-a (x,y₀)
    rw [haeq (show (x,y₁) ∈ K from ⟨hx,right_mem_uIcc⟩),
      haeq (show (x,y₀) ∈ K from ⟨hx,left_mem_uIcc⟩)]
  have h := rectangle_stokes_of_continuous_weak_curl aχ bχ cχ haχ hbχ hcχ hwχ x₀ x₁ y₀ y₁
  rwa [hvol,hsideB,hsideA] at h

#print axioms rectangle_stokes_of_local_continuous_weak_curl

#print axioms rectangle_stokes_of_continuous_weak_curl

end KnotHolonomy.ContractRevision20261029.ContinuousWeakRectangleLocal
end
