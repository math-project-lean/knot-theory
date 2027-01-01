import P046SymbolRegularity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Filter
open scoped ContDiff Topology BigOperators Matrix.Norms.Elementwise

namespace P046.SymbolHomogeneity
open I07FourierCore P046.SymbolRegularity
variable {d N : ℕ}

theorem p1dag_frequency_smul (C : Fin d → Point d → Mat N) (x ξ : Point d) (t : ℝ) :
    p1dag C x (t • ξ) = (t : ℂ) • p1dag C x ξ := by
  ext i k
  simp only [p1dag,Matrix.smul_apply,Matrix.sum_apply,PiLp.smul_apply,smul_eq_mul,
    Complex.ofReal_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem inverse_frequency_smul (C : Fin d → Point d → Mat N) (x ξ : Point d)
    (hinv : IsUnit (p1dag C x ξ).det) (t : ℝ) (ht : t ≠ 0) :
    (p1dag C x (t • ξ))⁻¹ = (t : ℂ)⁻¹ • (p1dag C x ξ)⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [p1dag_frequency_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ (show (t : ℂ) ≠ 0 by exact_mod_cast ht), one_smul,
    Matrix.mul_nonsing_inv _ hinv]

/-- The exact uncut inverse multiplied only by the E16 spatial cutoff. -/
def baseQ (C : Fin d → Point d → Mat N) (χ : Point d → ℝ) : Point d → Point d → Mat N :=
  q C χ (fun _ => 1)

def baseB (C : Fin d → Point d → Mat N) (C₀ : Point d → Mat N) (χ : Point d → ℝ) :
    Point d → Point d → Mat N := b C C₀ χ (fun _ => 1)

theorem baseQ_homogeneous (C : Fin d → Point d → Mat N) (χ : Point d → ℝ)
    (x ξ : Point d) (hinv : IsUnit (p1dag C x ξ).det) (t : ℝ) (ht : t ≠ 0) :
    baseQ C χ x (t • ξ) = t⁻¹ • baseQ C χ x ξ := by
  rw [baseQ, q_eq_original_formula, q_eq_original_formula,
    inverse_frequency_smul C x ξ hinv t ht]
  ext i j
  simp only [mul_one, Matrix.smul_apply, smul_smul, smul_eq_mul,
    Complex.real_smul, Complex.ofReal_inv]
  ring

theorem q_highpass_factor (C : Fin d → Point d → Mat N) (χ r : Point d → ℝ)
    (x ξ : Point d) : q C χ r x ξ = r ξ • baseQ C χ x ξ := by
  rw [baseQ, q_eq_original_formula, q_eq_original_formula]
  ext i j
  simp only [mul_one, Matrix.smul_apply, smul_smul, smul_eq_mul,
    Complex.real_smul, Complex.ofReal_mul]
  ring

theorem b_highpass_factor (C : Fin d → Point d → Mat N) (C₀ : Point d → Mat N)
    (χ r : Point d → ℝ) (x ξ : Point d) :
    b C C₀ χ r x ξ = r ξ • baseB C C₀ χ x ξ := by
  have hq : (fun y => q C χ r y ξ) = r ξ • (fun y => baseQ C χ y ξ) := by
    funext y
    exact q_highpass_factor C χ r y ξ
  have hd : fderiv ℝ (fun y => q C χ r y ξ) x =
      r ξ • fderiv ℝ (fun y => baseQ C χ y ξ) x := by
    rw [hq, fderiv_const_smul_field]
    rfl
  simp only [b, baseB, spatialPartial, hd, ContinuousLinearMap.smul_apply]
  rw [q_highpass_factor]
  simp only [Matrix.mul_smul, ← Finset.smul_sum, ← smul_add]
  rfl

theorem baseQ_joint_smooth {U K : Set (Point d)}
    (C : Fin d → Point d → Mat N) (χ : Point d → ℝ)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    (hC : ∀ j, ContDiffOn ℝ ∞ (C j) U)
    (hInv : ∀ x ∈ U, ∀ ξ : Point d, ξ ≠ 0 → IsUnit (p1dag C x ξ).det) :
    ContDiffOn ℝ ∞ (Function.uncurry (baseQ C χ))
      (Set.univ ×ˢ ({0}ᶜ : Set (Point d))) :=
  q_joint_smooth_offzero C χ (fun _ => 1) hU hK hKU hχ hχK contDiff_const hC hInv

theorem baseQ_spatialFDeriv_smooth (C : Fin d → Point d → Mat N) (χ : Point d → ℝ)
    (hq : ContDiffOn ℝ ∞ (Function.uncurry (baseQ C χ))
      (Set.univ ×ˢ ({0}ᶜ : Set (Point d)))) :
    ContDiffOn ℝ ∞ (fun p : Point d × Point d => fderiv ℝ (fun x => baseQ C χ x p.2) p.1)
      (Set.univ ×ˢ ({0}ᶜ : Set (Point d))) := by
  intro p hp
  have hs : ContDiffAt ℝ ∞ (Function.uncurry (baseQ C χ)) p := hq.contDiffAt
    ((isOpen_univ.prod isClosed_singleton.isOpen_compl).mem_nhds hp)
  have hc : ContDiffAt ℝ ∞
      (fun z : (Point d × Point d) × Point d => baseQ C χ z.2 z.1.2) (p,p.1) :=
    hs.comp (f := fun z : (Point d × Point d) × Point d => (z.2,z.1.2))
      (p,p.1) (contDiffAt_snd.prodMk contDiffAt_fst.snd)
  exact (hc.fderiv contDiffAt_fst (by simp)).contDiffWithinAt

theorem baseB_joint_smooth {U K : Set (Point d)}
    (C : Fin d → Point d → Mat N) (C₀ : Point d → Mat N) (χ : Point d → ℝ)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hχK : tsupport χ ⊆ K)
    (hC : ∀ j, ContDiffOn ℝ ∞ (C j) U) (hC₀ : ContDiffOn ℝ ∞ C₀ U)
    (hq : ContDiffOn ℝ ∞ (Function.uncurry (baseQ C χ))
      (Set.univ ×ˢ ({0}ᶜ : Set (Point d)))) :
    ContDiffOn ℝ ∞ (Function.uncurry (baseB C C₀ χ))
      (Set.univ ×ˢ ({0}ᶜ : Set (Point d))) := by
  have hd := baseQ_spatialFDeriv_smooth C χ hq
  have hlocal : ContDiffOn ℝ ∞ (Function.uncurry (baseB C C₀ χ))
      (U ×ˢ ({0}ᶜ : Set (Point d))) := by
    unfold baseB b Function.uncurry spatialPartial
    apply ContDiffOn.add
    · apply ContDiffOn.sum
      intro j _
      exact matrix_mul_smooth ((hC j).comp contDiffOn_fst (fun _ h => h.1))
        ((hd.clm_apply contDiffOn_const).mono (Set.prod_mono (Set.subset_univ _) Subset.rfl))
    · exact matrix_mul_smooth (hC₀.comp contDiffOn_fst (fun _ h => h.1))
        (hq.mono (Set.prod_mono (Set.subset_univ _) Subset.rfl))
  intro p hp
  by_cases hx : p.1 ∈ U
  · exact (hlocal.contDiffAt
      ((hU.prod isClosed_singleton.isOpen_compl).mem_nhds ⟨hx,hp.2⟩)).contDiffWithinAt
  · have hxK : p.1 ∉ K := fun h => hx (hKU h)
    apply ContDiffAt.contDiffWithinAt
    apply contDiffAt_const.congr_of_eventuallyEq
    have hn : ∀ᶠ y : Point d × Point d in 𝓝 p, y.1 ∉ K :=
      continuous_fst.continuousAt.preimage_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hxK)
    filter_upwards [hn] with y hy
    change b C C₀ χ (fun _ => 1) y.1 y.2 = 0
    exact image_eq_zero_of_notMem_tsupport (f := fun x => b C C₀ χ (fun _ => 1) x y.2)
      (fun h => hy (hχK (P046.CutoffGeometry.b_support C C₀ χ (fun _ => 1) y.2 h)))

theorem baseB_homogeneous {U : Set (Point d)}
    (C : Fin d → Point d → Mat N) (C₀ : Point d → Mat N) (χ : Point d → ℝ)
    (hU : IsOpen U)
    (hInv : ∀ x ∈ U, ∀ ξ : Point d, ξ ≠ 0 → IsUnit (p1dag C x ξ).det)
    (x : Point d) (hx : x ∈ U) (ξ : Point d) (hξ : ξ ≠ 0) (t : ℝ) (ht : t ≠ 0) :
    baseB C C₀ χ x (t • ξ) = t⁻¹ • baseB C C₀ χ x ξ := by
  have he : (fun y => baseQ C χ y (t • ξ)) =ᶠ[𝓝 x] (t⁻¹ • fun y => baseQ C χ y ξ) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact baseQ_homogeneous C χ y ξ (hInv y hy ξ hξ) t ht
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_const_smul_field] at hd
  have hval := baseQ_homogeneous C χ x ξ (hInv x hx ξ hξ) t ht
  unfold baseB b spatialPartial
  change (∑ j, C j x * fderiv ℝ (fun y => baseQ C χ y (t • ξ)) x (EuclideanSpace.single j 1)) +
      C₀ x * baseQ C χ x (t • ξ) = _
  rw [hd,hval]
  simp only [Pi.smul_apply,ContinuousLinearMap.smul_apply,Matrix.mul_smul,
    ← Finset.smul_sum,← smul_add]
  rfl

end P046.SymbolHomogeneity
