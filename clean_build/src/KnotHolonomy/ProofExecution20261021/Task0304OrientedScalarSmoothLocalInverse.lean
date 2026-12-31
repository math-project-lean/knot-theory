import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

noncomputable section
open scoped Manifold ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000

namespace KnotHolonomy.ProofExecution20261021.Task0304OrientedScalarSmoothLocalInverse

open Set Filter Manifold

private theorem interval_in_nhds (a b : ℝ) (hb : 0 < b)
    {S : Set ℝ} (hS : S ∈ 𝓝 a) :
    ∃ r : ℝ, 0 < r ∧ r < b ∧ Set.Ioo (a - r) (a + r) ⊆ S := by
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp hS
  let r := min b R / 2
  have hmin : 0 < min b R := lt_min hb hR
  have hr : 0 < r := half_pos hmin
  have hrmin : r < min b R := half_lt_self hmin
  have hrb : r < b := lt_of_lt_of_le hrmin (min_le_left b R)
  have hrR : r < R := lt_of_lt_of_le hrmin (min_le_right b R)
  refine ⟨r, hr, hrb, ?_⟩
  intro y hy
  apply hball
  apply Metric.mem_ball.mpr
  rw [Real.dist_eq]
  have habs : |y - a| < r := abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  exact lt_trans habs hrR

private theorem strictMono_order_iff {f : ℝ → ℝ} {W : Set ℝ} {x y : ℝ}
    (hm : StrictMonoOn f W) (hx : x ∈ W) (hy : y ∈ W) :
    (f y < f x ↔ y < x) ∧ (f x ≤ f y ↔ x ≤ y) := by
  have hlt : f y < f x ↔ y < x := by
    constructor
    · intro h
      by_contra hn
      have hxy : x ≤ y := le_of_not_gt hn
      obtain hxy | heq := lt_or_eq_of_le hxy
      · have hp := hm hx hy hxy
        linarith
      · have he := congrArg f heq
        linarith
    · exact hm hy hx
  exact ⟨hlt, by simpa only [not_lt] using (not_congr hlt)⟩

private theorem strictAnti_order_iff {f : ℝ → ℝ} {W : Set ℝ} {x y : ℝ}
    (hm : StrictAntiOn f W) (hx : x ∈ W) (hy : y ∈ W) :
    (f y < f x ↔ x < y) ∧ (f x ≤ f y ↔ y ≤ x) := by
  have hlt : f y < f x ↔ x < y := by
    constructor
    · intro h
      by_contra hn
      have hyx : y ≤ x := le_of_not_gt hn
      obtain hyx | heq := lt_or_eq_of_le hyx
      · have hp := hm hy hx hyx
        linarith
      · have he := congrArg f heq
        linarith
    · exact hm hx hy
  exact ⟨hlt, by simpa only [not_lt] using (not_congr hlt)⟩

theorem oriented_scalar_smooth_local_inverse
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (x b d : ℝ)
    (hx : f x = 0) (hdf : deriv f x ≠ 0) (hb : 0 < b) (hd : 0 < d) :
    ∃ (eta : ℝ) (heta : 0 < eta), eta < b ∧
      ∃ V : TopologicalSpace.Opens ℝ, x ∈ V ∧
        (V : Set ℝ) ⊆ Set.Ioo (x - d) (x + d) ∧
        let T : TopologicalSpace.Opens ℝ :=
          ⟨Set.Ioo (-eta) eta, isOpen_Ioo⟩
        ∃ rho : Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ↥T ↥V ∞,
          (rho ⟨0, by constructor <;> linarith⟩ : ℝ) = x ∧
          (∀ s : ↥T, f (rho s) = s.val) ∧
          (∀ y : ↥V, (rho.symm y : ℝ) = f y) ∧
          (0 < deriv f x → ∀ s : ↥T,
            (s.val < 0 ↔ (rho s : ℝ) < x) ∧
            (0 ≤ s.val ↔ x ≤ (rho s : ℝ))) ∧
          (deriv f x < 0 → ∀ s : ↥T,
            (s.val < 0 ↔ x < (rho s : ℝ)) ∧
            (0 ≤ s.val ↔ (rho s : ℝ) ≤ x)) := by
  classical
  have hdiff : Differentiable ℝ f := (contDiff_infty_iff_deriv.mp hf).1
  have hfx : HasDerivAt f (deriv f x) x := (hdiff x).hasDerivAt
  let A : ℝ ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv f x) hdf)
  have hfd : HasFDerivAt f (A : ℝ →L[ℝ] ℝ) x := hfx.hasFDerivAt_equiv hdf
  let e : OpenPartialHomeomorph ℝ ℝ :=
    hf.contDiffAt.toOpenPartialHomeomorph f hfd (by simp)
  have hxsource : x ∈ e.source :=
    hf.contDiffAt.mem_toOpenPartialHomeomorph_source hfd (by simp)
  have hxtarget : f x ∈ e.target :=
    hf.contDiffAt.image_mem_toOpenPartialHomeomorph_target hfd (by simp)
  have hzerotarget : 0 ∈ e.target := by
    simpa only [hx] using hxtarget
  have hinvzero : e.symm 0 = x := by
    have he := e.left_inv hxsource
    change e.symm (f x) = x at he
    simpa only [hx] using he
  have hdercont : Continuous (deriv f) := hf.continuous_deriv (by simp)
  let G : Set ℝ := {y | 0 < deriv f y * deriv f x}
  have hGopen : IsOpen G :=
    isOpen_lt continuous_const (hdercont.mul_const (deriv f x))
  have hxG : x ∈ G := by
    change 0 < deriv f x * deriv f x
    obtain hneg | hpos := lt_or_gt_of_ne hdf
    · exact mul_pos_of_neg_of_neg hneg hneg
    · exact mul_pos hpos hpos
  obtain ⟨w, hw, hwd, hWG⟩ := interval_in_nhds x d hd (hGopen.mem_nhds hxG)
  let W : Set ℝ := Set.Ioo (x - w) (x + w)
  have hWopen : IsOpen W := isOpen_Ioo
  have hxW : x ∈ W := ⟨by linarith, by linarith⟩
  have hWwindow : W ⊆ Set.Ioo (x - d) (x + d) := by
    intro y hy
    constructor <;> linarith [hy.1, hy.2]
  have hWproduct (y : ℝ) (hy : y ∈ W) : 0 < deriv f y * deriv f x := hWG hy
  have hWne (y : ℝ) (hy : y ∈ W) : deriv f y ≠ 0 := by
    intro hz
    have hp := hWproduct y hy
    rw [hz, zero_mul] at hp
    exact (lt_irrefl 0) hp
  have hWpos (hpos : 0 < deriv f x) (y : ℝ) (hy : y ∈ W) : 0 < deriv f y := by
    obtain ⟨hypos, _⟩ | ⟨_, hxneg⟩ := mul_pos_iff.mp (hWproduct y hy)
    · exact hypos
    · linarith
  have hWneg (hneg : deriv f x < 0) (y : ℝ) (hy : y ∈ W) : deriv f y < 0 := by
    obtain ⟨_, hxpos⟩ | ⟨hyneg, _⟩ := mul_pos_iff.mp (hWproduct y hy)
    · linarith
    · exact hyneg
  have hinvat : ContinuousAt e.symm 0 :=
    e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hzerotarget)
  have hWzero : W ∈ 𝓝 (e.symm 0) := by
    simpa only [hinvzero] using hWopen.mem_nhds hxW
  have hR : e.target ∩ e.symm ⁻¹' W ∈ 𝓝 (0 : ℝ) :=
    inter_mem (e.open_target.mem_nhds hzerotarget) (hinvat.preimage_mem_nhds hWzero)
  obtain ⟨eta, heta, hetab, hTsub0⟩ := interval_in_nhds 0 b hb hR
  have hTsub : Set.Ioo (-eta) eta ⊆ e.target ∩ e.symm ⁻¹' W := by
    simpa only [zero_sub, zero_add] using hTsub0
  let T : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (-eta) eta, isOpen_Ioo⟩
  let V : TopologicalSpace.Opens ℝ :=
    ⟨e.source ∩ (f ⁻¹' (T : Set ℝ) ∩ W),
      e.open_source.inter ((T.isOpen.preimage hf.continuous).inter hWopen)⟩
  have hVx : x ∈ V := by
    refine ⟨hxsource, ?_, hxW⟩
    change f x ∈ Set.Ioo (-eta) eta
    rw [hx]
    constructor <;> linarith
  have hVwindow : (V : Set ℝ) ⊆ Set.Ioo (x - d) (x + d) := by
    intro y hy
    exact hWwindow hy.2.2
  have hinvright (s : ↥T) : f (e.symm s.val) = s.val :=
    e.right_inv ((hTsub s.property).1)
  let forward : ↥T → ↥V := fun s =>
    ⟨e.symm s.val, e.map_target ((hTsub s.property).1), by
      change f (e.symm s.val) ∈ (T : Set ℝ)
      rw [hinvright s]
      exact s.property, (hTsub s.property).2⟩
  let backward : ↥V → ↥T := fun y => ⟨f y.val, y.property.2.1⟩
  let rEquiv : ↥T ≃ ↥V :=
    { toFun := forward
      invFun := backward
      left_inv := by
        intro s
        apply Subtype.ext
        change f (e.symm s.val) = s.val
        exact hinvright s
      right_inv := by
        intro y
        apply Subtype.ext
        change e.symm (f y.val) = y.val
        exact e.left_inv y.property.1 }
  have hinvsmooth (s : ↥T) : ContDiffAt ℝ ∞ e.symm s.val := by
    have hne : deriv f (e.symm s.val) ≠ 0 := hWne _ ((hTsub s.property).2)
    have hder : HasDerivAt e (deriv f (e.symm s.val)) (e.symm s.val) :=
      (hdiff (e.symm s.val)).hasDerivAt
    exact e.contDiffAt_symm_deriv hne ((hTsub s.property).1) hder hf.contDiffAt
  have hforward_smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ forward := by
    apply (ContMDiff.subtypeVal_comp_iff V forward).mp
    change ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun s : ↥T => e.symm s.val)
    intro s
    exact (hinvsmooth s).contMDiffAt.comp s (contMDiff_subtype_val s)
  have hbackward_smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ backward := by
    apply (ContMDiff.subtypeVal_comp_iff T backward).mp
    change ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun y : ↥V => f y.val)
    exact hf.contMDiff.comp contMDiff_subtype_val
  let rho : Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ↥T ↥V ∞ :=
    { toEquiv := rEquiv
      contMDiff_toFun := hforward_smooth
      contMDiff_invFun := hbackward_smooth }
  have hrho (s : ↥T) : f (rho s) = s.val := by
    change f (e.symm s.val) = s.val
    exact hinvright s
  have hrhoW (s : ↥T) : (rho s : ℝ) ∈ W := by
    change e.symm s.val ∈ W
    exact (hTsub s.property).2
  refine ⟨eta, heta, hetab, V, hVx, hVwindow, rho, ?_, hrho, ?_, ?_, ?_⟩
  · change e.symm 0 = x
    exact hinvzero
  · intro y
    rfl
  · intro hpos s
    have hm : StrictMonoOn f W :=
      strictMonoOn_of_deriv_pos (convex_Ioo _ _) hf.continuous.continuousOn
        (fun y hy => hWpos hpos y (interior_subset hy))
    have ho := strictMono_order_iff hm hxW (hrhoW s)
    simpa only [hrho s, hx] using ho
  · intro hneg s
    have hm : StrictAntiOn f W :=
      strictAntiOn_of_deriv_neg (convex_Ioo _ _) hf.continuous.continuousOn
        (fun y hy => hWneg hneg y (interior_subset hy))
    have ho := strictAnti_order_iff hm hxW (hrhoW s)
    simpa only [hrho s, hx] using ho

end KnotHolonomy.ProofExecution20261021.Task0304OrientedScalarSmoothLocalInverse
