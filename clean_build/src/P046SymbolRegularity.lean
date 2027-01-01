import P046CutoffGeometry
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.CStarAlgebra.Matrix

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Filter
open scoped ContDiff Topology BigOperators Matrix.Norms.Elementwise

namespace P046.SymbolRegularity
open I07FourierCore

section Matrices
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {N : ℕ} {U : Set X}

theorem matrix_det_smooth {a : X → Mat N} (ha : ContDiffOn ℝ ∞ a U) :
    ContDiffOn ℝ ∞ (fun x => (a x).det) U := by
  simp_rw [Matrix.det_apply]
  apply ContDiffOn.sum
  intro σ _
  apply ContDiffOn.const_smul
  apply contDiffOn_prod
  intro i _
  exact contDiffOn_pi.mp (contDiffOn_pi.mp ha (σ i)) i

theorem matrix_adjugate_smooth {a : X → Mat N} (ha : ContDiffOn ℝ ∞ a U) :
    ContDiffOn ℝ ∞ (fun x => (a x).adjugate) U := by
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  simp_rw [Matrix.adjugate_apply]
  apply matrix_det_smooth
  apply contDiffOn_pi.mpr
  intro k
  apply contDiffOn_pi.mpr
  intro l
  by_cases h : j = k
  · subst k
    simp only [Matrix.updateRow_apply, if_pos rfl]
    exact contDiffOn_const
  · simpa [Matrix.updateRow_apply,h,Ne.symm h] using
      (contDiffOn_pi.mp (contDiffOn_pi.mp ha k) l)

theorem matrix_inverse_smooth {a : X → Mat N} (ha : ContDiffOn ℝ ∞ a U)
    (hinv : ∀ x ∈ U, IsUnit (a x).det) :
    ContDiffOn ℝ ∞ (fun x => (a x)⁻¹) U := by
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv]
  exact ((matrix_det_smooth ha).inv (fun x hx => (hinv x hx).ne_zero)).smul
    (matrix_adjugate_smooth ha)

theorem matrix_mul_smooth {a b : X → Mat N}
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
    ContDiffOn ℝ ∞ (fun x => a x * b x) U := by
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  simp_rw [Matrix.mul_apply]
  apply ContDiffOn.sum
  intro k _
  exact (contDiffOn_pi.mp (contDiffOn_pi.mp ha i) k).mul
    (contDiffOn_pi.mp (contDiffOn_pi.mp hb k) j)

end Matrices

section PartialJets
variable {X Z Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {U : Set X} {V : Set Z} {a : X → Z → Y}

/-- Smooth dependence of the actual spatial iterated Fréchet derivative on
both variables. Frequency is held fixed; no coordinate derivative surrogate. -/
theorem spatialJet_smooth (hU : IsOpen U) (hV : IsOpen V)
    (ha : ContDiffOn ℝ ∞ (Function.uncurry a) (U ×ˢ V)) (m : ℕ) :
    ContDiffOn ℝ ∞ (fun p : X × Z => iteratedFDeriv ℝ m (fun x => a x p.2) p.1)
      (U ×ˢ V) := by
  induction m with
  | zero =>
    change ContDiffOn ℝ ∞ ((continuousMultilinearCurryFin0 ℝ X Y).symm ∘ Function.uncurry a) (U ×ˢ V)
    exact (continuousMultilinearCurryFin0 ℝ X Y).symm.contDiff.comp_contDiffOn ha
  | succ m ih =>
    intro p hp
    have hs := (ih p hp).contDiffAt ((hU.prod hV).mem_nhds hp)
    have hc : ContDiffAt ℝ ∞
        (fun z : (X × Z) × X => iteratedFDeriv ℝ m (fun x => a x z.1.2) z.2)
        (p,p.1) := by
      exact hs.comp (p,p.1) (contDiffAt_snd.prodMk contDiffAt_fst.snd)
    have hd : ContDiffAt ℝ ∞
        (fun z : X × Z => fderiv ℝ (fun x => iteratedFDeriv ℝ m (fun y => a y z.2) x) z.1) p :=
      hc.fderiv contDiffAt_fst (by simp)
    have hh := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) => X) Y).symm.contDiff.contDiffAt.comp p hd
    exact hh.contDiffWithinAt

end PartialJets

section Principal
variable {d N : ℕ} {U : Set (Point d)}
  (C : Fin d → Point d → Mat N)

theorem p1dag_joint_smooth (hC : ∀ j, ContDiffOn ℝ ∞ (C j) U) :
    ContDiffOn ℝ ∞ (Function.uncurry (p1dag C)) (U ×ˢ Set.univ) := by
  unfold p1dag Function.uncurry
  apply ContDiffOn.const_smul
  apply ContDiffOn.sum
  intro j _
  have hj : ContDiffOn ℝ ∞ (fun p : Point d × Point d => (p.2 j : ℂ)) (U ×ˢ Set.univ) := by
    apply Complex.ofRealCLM.contDiff.comp_contDiffOn
    fun_prop
  exact hj.smul ((hC j).comp contDiffOn_fst (fun _ h => h.1))

theorem inverse_joint_smooth (hC : ∀ j, ContDiffOn ℝ ∞ (C j) U)
    (hInv : ∀ x ∈ U, ∀ ξ : Point d, ξ ≠ 0 → IsUnit (p1dag C x ξ).det) :
    ContDiffOn ℝ ∞ (fun p : Point d × Point d => (p1dag C p.1 p.2)⁻¹)
      (U ×ˢ ({0}ᶜ : Set (Point d))) := by
  apply matrix_inverse_smooth
  · exact (p1dag_joint_smooth C hC).mono (Set.prod_mono Subset.rfl (Set.subset_univ _))
  · intro p hp
    exact hInv p.1 hp.1 p.2 hp.2

end Principal

section CutoffSymbols
variable {d N : ℕ} {U K : Set (Point d)}
  (C : Fin d → Point d → Mat N) (C₀ : Point d → Mat N)
  (χ r : Point d → ℝ)

theorem q_joint_smooth_offzero (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K) (hr : ContDiff ℝ ∞ r)
    (hC : ∀ j, ContDiffOn ℝ ∞ (C j) U)
    (hInv : ∀ x ∈ U, ∀ ξ : Point d, ξ ≠ 0 → IsUnit (p1dag C x ξ).det) :
    ContDiffOn ℝ ∞ (Function.uncurry (q C χ r))
      (Set.univ ×ˢ ({0}ᶜ : Set (Point d))) := by
  intro p hp
  by_cases hx : p.1 ∈ U
  · have hi := (inverse_joint_smooth C hC hInv).contDiffAt
      ((hU.prod isClosed_singleton.isOpen_compl).mem_nhds ⟨hx,hp.2⟩)
    have hs : ContDiffAt ℝ ∞ (fun y : Point d × Point d => ((χ y.1 * r y.2 : ℝ) : ℂ)) p := by
      exact Complex.ofRealCLM.contDiff.contDiffAt.comp p
        ((hχ.contDiffAt.comp p contDiffAt_fst).mul
          (hr.contDiffAt.comp p contDiffAt_snd))
    have hout := hs.smul hi
    have he : Function.uncurry (q C χ r) =
        (fun y : Point d × Point d => ((χ y.1 * r y.2 : ℝ) : ℂ) • (p1dag C y.1 y.2)⁻¹) := by
      funext y
      exact q_eq_original_formula C χ r y.1 y.2
    rw [he]
    exact hout.contDiffWithinAt
  · have hxK : p.1 ∉ K := fun h => hx (hKU h)
    apply ContDiffAt.contDiffWithinAt
    apply contDiffAt_const.congr_of_eventuallyEq
    have hn : ∀ᶠ y : Point d × Point d in 𝓝 p, y.1 ∉ K :=
      (continuous_fst.continuousAt.preimage_mem_nhds
        (hK.isClosed.isOpen_compl.mem_nhds hxK))
    filter_upwards [hn] with y hy
    exact q_of_spatial_cutoff_zero C χ r y.1 y.2
      (image_eq_zero_of_notMem_tsupport (fun h => hy (hχK h)))

theorem q_joint_smooth (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K) (hr : ContDiff ℝ ∞ r)
    (hrzero : r =ᶠ[𝓝 (0 : Point d)] 0)
    (hC : ∀ j, ContDiffOn ℝ ∞ (C j) U)
    (hInv : ∀ x ∈ U, ∀ ξ : Point d, ξ ≠ 0 → IsUnit (p1dag C x ξ).det) :
    ContDiff ℝ ∞ (Function.uncurry (q C χ r)) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p.2 = 0
  · apply contDiffAt_const.congr_of_eventuallyEq
    have hz : ∀ᶠ y : Point d × Point d in 𝓝 p, r y.2 = 0 := by
      have ht : Tendsto (fun y : Point d × Point d => y.2) (𝓝 p) (𝓝 (0 : Point d)) := by
        rw [← hp]
        exact continuous_snd.continuousAt
      exact hrzero.comp_tendsto ht
    filter_upwards [hz] with y hy
    exact q_of_frequency_cutoff_zero C χ r y.1 y.2 hy
  · exact (q_joint_smooth_offzero C χ r hU hK hKU hχ hχK hr hC hInv).contDiffAt
      ((isOpen_univ.prod isClosed_singleton.isOpen_compl).mem_nhds ⟨mem_univ _,hp⟩)

theorem q_spatialFDeriv_joint_smooth
    (hq : ContDiff ℝ ∞ (Function.uncurry (q C χ r))) :
    ContDiff ℝ ∞ (fun p : Point d × Point d => fderiv ℝ (fun x => q C χ r x p.2) p.1) := by
  have hc : ContDiff ℝ ∞
      (fun p : (Point d × Point d) × Point d => q C χ r p.2 p.1.2) :=
    hq.comp (contDiff_snd.prodMk contDiff_fst.snd)
  exact hc.fderiv contDiff_fst (by simp)

theorem b_joint_smooth (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hχK : tsupport χ ⊆ K)
    (hC : ∀ j, ContDiffOn ℝ ∞ (C j) U) (hC₀ : ContDiffOn ℝ ∞ C₀ U)
    (hq : ContDiff ℝ ∞ (Function.uncurry (q C χ r))) :
    ContDiff ℝ ∞ (Function.uncurry (b C C₀ χ r)) := by
  have hd := q_spatialFDeriv_joint_smooth C χ r hq
  have hlocal : ContDiffOn ℝ ∞ (Function.uncurry (b C C₀ χ r)) (U ×ˢ Set.univ) := by
    unfold b Function.uncurry spatialPartial
    apply ContDiffOn.add
    · apply ContDiffOn.sum
      intro j _
      exact matrix_mul_smooth ((hC j).comp contDiffOn_fst (fun _ h => h.1))
        ((hd.clm_apply contDiff_const).contDiffOn)
    · exact matrix_mul_smooth (hC₀.comp contDiffOn_fst (fun _ h => h.1)) hq.contDiffOn
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hx : p.1 ∈ U
  · exact hlocal.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hx,mem_univ _⟩)
  · have hxK : p.1 ∉ K := fun h => hx (hKU h)
    apply contDiffAt_const.congr_of_eventuallyEq
    have hn : ∀ᶠ y : Point d × Point d in 𝓝 p, y.1 ∉ K :=
      continuous_fst.continuousAt.preimage_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hxK)
    filter_upwards [hn] with y hy
    change b C C₀ χ r y.1 y.2 = 0
    exact image_eq_zero_of_notMem_tsupport (f := fun x => b C C₀ χ r x y.2) (fun h => hy
      (hχK (P046.CutoffGeometry.b_support C C₀ χ r y.2 h)))

end CutoffSymbols

end P046.SymbolRegularity
