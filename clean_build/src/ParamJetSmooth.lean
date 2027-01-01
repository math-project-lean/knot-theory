import Mathlib.Analysis.Calculus.ContDiff.Comp
import ParamTransport

noncomputable section

open Set
open scoped BigOperators ContDiff

namespace Knot036.Gaussian

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

local notation "E₄" => (Fin 4 → ℝ)

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem partial_jet_eq (U : Set Y) (W : Set E₄) (hu : IsOpen U) (hw : IsOpen W)
    (n : ℕ) (f : Y → E₄ → ℝ) (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (U ×ˢ W))
    (y : Y) (z : E₄) (hy : y ∈ U) (hz : z ∈ W) :
    iteratedFDeriv ℝ n (f y) z =
      (iteratedFDeriv ℝ n (Function.uncurry f) (y, z)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ Y E₄) := by
  let L : E₄ →L[ℝ] Y × E₄ := ContinuousLinearMap.inr ℝ Y E₄
  let a : Y × E₄ := (y, 0)
  let T : Set (Y × E₄) := (fun q => a + q) ⁻¹' (U ×ˢ W)
  let F : Y × E₄ → ℝ := fun q => Function.uncurry f (a + q)
  have hPoint (q : E₄) : a + L q = (y, q) := by
    change (y + 0, 0 + q) = (y, q)
    simp
  have hT : IsOpen T := (hu.prod hw).preimage (continuous_const.add continuous_id)
  have hPre : IsOpen (L ⁻¹' T) := hT.preimage L.continuous
  have hLz : L z ∈ T := by
    change a + L z ∈ U ×ˢ W
    rw [hPoint z]
    exact ⟨hy, hz⟩
  have hF : ContDiffOn ℝ ∞ F T := by
    have hShift : ContDiff ℝ ∞ (fun q : Y × E₄ => a + q) := contDiff_const.add contDiff_id
    exact hf.comp hShift.contDiffOn (fun _ hq => hq)
  have hFL : ContDiffOn ℝ ∞ (F ∘ L) (L ⁻¹' T) := hF.comp_continuousLinearMap L
  have hChain := L.iteratedFDerivWithin_comp_right hF hT.uniqueDiffOn hPre.uniqueDiffOn
    hLz (i := n) (by simp)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hPre.uniqueDiffOn
      ((hFL.contDiffAt (hPre.mem_nhds hLz)).of_le (by simp)) hLz,
    iteratedFDerivWithin_eq_iteratedFDeriv hT.uniqueDiffOn
      ((hF.contDiffAt (hT.mem_nhds hLz)).of_le (by simp)) hLz] at hChain
  have hFun : F ∘ L = f y := by
    funext q
    exact congrArg (Function.uncurry f) (hPoint q)
  rw [hFun] at hChain
  have hShift := iteratedFDeriv_comp_add_left (𝕜 := ℝ)
    (f := Function.uncurry f) n a (L z)
  change iteratedFDeriv ℝ n F (L z) =
    iteratedFDeriv ℝ n (Function.uncurry f) (a + L z) at hShift
  rw [hShift, hPoint z] at hChain
  exact hChain

theorem partial_jet_continuous (U : Set Y) (W : Set E₄) (hu : IsOpen U) (hw : IsOpen W)
    (n : ℕ) (f : Y → E₄ → ℝ) (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (U ×ˢ W)) :
    ContinuousOn (fun p : Y × E₄ => iteratedFDeriv ℝ n (f p.1) p.2) (U ×ˢ W) := by
  let R : ContinuousMultilinearMap ℝ (fun _ : Fin n => Y × E₄) ℝ →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin n => E₄) ℝ :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => ContinuousLinearMap.inr ℝ Y E₄)
  have hJoint : ContinuousOn (iteratedFDeriv ℝ n (Function.uncurry f)) (U ×ˢ W) :=
    fun p hp => ((hf.contDiffAt ((hu.prod hw).mem_nhds hp)).continuousAt_iteratedFDeriv (k := n) (by simp)).continuousWithinAt
  apply (R.continuous.comp_continuousOn hJoint).congr
  intro p hp
  exact partial_jet_eq U W hu hw n f hf p.1 p.2 hp.1 hp.2

theorem param_homogeneous (U : Set Y) (W : Set E₄) (hu : IsOpen U) (hw : IsOpen W)
    (h0 : (0 : E₄) ∈ W) (n : ℕ) (f : Y → E₄ → ℝ)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (U ×ˢ W)) :
    ParamPoly U (fun y => homogeneous n (f y)) := by
  classical
  have hIncl : Continuous (fun y : Y => (y, (0 : E₄))) :=
    continuous_id.prodMk continuous_const
  have hMap : MapsTo (fun y : Y => (y, (0 : E₄))) U (U ×ˢ W) :=
    fun _ hy => ⟨hy, h0⟩
  have hValue : ContinuousOn (fun y => iteratedFDeriv ℝ n (f y) 0) U :=
    (partial_jet_continuous U W hu hw n f hf).comp hIncl.continuousOn hMap
  unfold homogeneous
  refine ParamPoly.sum Finset.univ _ (fun σ _ => ?_)
  let monomial : Poly := ∏ j : Fin n, MvPolynomial.X (σ j)
  have hScalar : ContinuousOn (fun y =>
      (n.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ n (f y) 0 (fun j => Pi.single (σ j) 1)) U :=
    continuousOn_const.mul (hValue.eval_const (fun j => Pi.single (σ j) 1))
  simpa only [MvPolynomial.smul_eq_C_mul, monomial] using
    (ParamPoly.const (U := U) monomial).scale hScalar

theorem partial_jet_bound (U : Set Y) (W : Set E₄) (hu : IsOpen U) (hw : IsOpen W)
    (K : Set Y) (D : Set E₄) (hk : IsCompact K) (hd : IsCompact D)
    (hku : K ⊆ U) (hdw : D ⊆ W) (n : ℕ) (f : Y → E₄ → ℝ)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (U ×ˢ W)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ y ∈ K, ∀ z ∈ D, ‖iteratedFDeriv ℝ n (f y) z‖ ≤ L := by
  let q : Y × E₄ → ℝ := fun p => ‖iteratedFDeriv ℝ n (f p.1) p.2‖
  have hSub : K ×ˢ D ⊆ U ×ˢ W := fun _ hp => ⟨hku hp.1, hdw hp.2⟩
  have hc : ContinuousOn q (K ×ˢ D) :=
    (partial_jet_continuous U W hu hw n f hf).norm.mono hSub
  obtain ⟨b, hb⟩ := (hk.prod hd).bddAbove_image hc
  refine ⟨max 0 b, le_max_left _ _, fun y hy z hz => ?_⟩
  have hm : q (y, z) ∈ q '' (K ×ˢ D) := ⟨(y, z), ⟨hy, hz⟩, rfl⟩
  exact (hb hm).trans (le_max_right _ _)

theorem param_smooth_jet {I : Type*} [Fintype I]
    (U : Set Y) (W : Set E₄) (hu : IsOpen U) (hw : IsOpen W) (h0 : (0 : E₄) ∈ W)
    (A : Y → I → I → Fin 4 → Fin 4 → E₄ → ℝ)
    (B : Y → I → I → Fin 4 → E₄ → ℝ) (C : Y → I → I → E₄ → ℝ)
    (hA : ∀ i b j k, ContDiffOn ℝ ∞ (Function.uncurry (fun y => A y i b j k)) (U ×ˢ W))
    (hB : ∀ i b j, ContDiffOn ℝ ∞ (Function.uncurry (fun y => B y i b j)) (U ×ˢ W))
    (hC : ∀ i b, ContDiffOn ℝ ∞ (Function.uncurry (fun y => C y i b)) (U ×ˢ W)) :
    ParamJet U (fun y => smoothJet (A y) (B y) (C y)) := by
  refine ⟨fun r i b j k => ?_, fun r i b j => ?_, fun r i b => ?_⟩
  · exact param_homogeneous U W hu hw h0 (r + 1) (fun y => A y i b j k) (hA i b j k)
  · exact param_homogeneous U W hu hw h0 r (fun y => B y i b j) (hB i b j)
  · exact param_homogeneous U W hu hw h0 r (fun y => C y i b) (hC i b)

#print axioms partial_jet_continuous
#print axioms param_homogeneous
#print axioms partial_jet_bound
#print axioms param_smooth_jet

end Knot036.Gaussian
end
