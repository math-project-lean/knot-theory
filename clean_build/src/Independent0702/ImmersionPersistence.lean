import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
Parameter-uniform local injectivity from an actual injective derivative.
SOURCE candidate; the independent session records native validation separately.
The centered projection removes the parameter derivative before applying IFT.
-/
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
set_option autoImplicit false

namespace Independent0702.ImmersionPersistence

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ G]

/-- A genuine smooth parameter family with an immersive zero slice has one
fixed source neighborhood on which every sufficiently small slice is injective.
No injectivity of the entire zero slice is required. -/
theorem exists_uniform_local_injOn
    (F : ℝ × E → G) (hF : ContDiff ℝ ∞ F) (p : E)
    (hinj : Injective (fderiv ℝ (fun x : E => F (0, x)) p)) :
    ∃ U : Set E, IsOpen U ∧ p ∈ U ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), InjOn (fun x => F (t, x)) U := by
  let A : (ℝ × E) →L[ℝ] G := fderiv ℝ F (0, p)
  let L : E →L[ℝ] G := fderiv ℝ (fun x : E => F (0, x)) p
  let P : G →L[ℝ] E := LinearMap.toContinuousLinearMap L.toLinearMap.leftInverse
  have hPL : ∀ v : E, P (L v) = v := by
    intro v
    exact LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hinj) v
  have hFD : HasFDerivAt F A (0, p) :=
    (hF.differentiable (by simp) (0, p)).hasFDerivAt
  have hSlice : HasFDerivAt (fun x : E => F (0, x))
      (A.comp ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E))) p := by
    exact hFD.comp p ((hasFDerivAt_const (0 : ℝ) p).prodMk (hasFDerivAt_id p))
  have hPA : ∀ v : E, P (A (0, v)) = v := by
    intro v
    have h := hPL v
    dsimp only [L] at h
    rw [hSlice.fderiv] at h
    exact h
  let H : ℝ × E → ℝ × E := fun q => (q.1, P (F q - F (q.1, p)))
  have hCenter : ContDiff ℝ ∞ (fun q : ℝ × E => F (q.1, p)) :=
    hF.comp (contDiff_fst.prodMk contDiff_const)
  have hH : ContDiff ℝ ∞ H :=
    contDiff_fst.prodMk (P.contDiff.comp (hF.sub hCenter))
  have hCenterD : HasFDerivAt (fun q : ℝ × E => F (q.1, p))
      (A.comp ((ContinuousLinearMap.fst ℝ ℝ E).prod (0 : (ℝ × E) →L[ℝ] E)))
      (0, p) := by
    exact hFD.comp (0, p) (hasFDerivAt_fst.prodMk (hasFDerivAt_const p (0, p)))
  have hHD : HasFDerivAt H (ContinuousLinearEquiv.refl ℝ (ℝ × E) :
      (ℝ × E) →L[ℝ] (ℝ × E)) (0, p) := by
    convert (hasFDerivAt_fst.prodMk
      (P.hasFDerivAt.comp (0, p) (hFD.sub hCenterD))) using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro q
      apply Prod.ext
      · rfl
      · change q.2 = P (A q - A (q.1, 0))
        rw [← map_sub]
        have hq : q - (q.1, (0 : E)) = (0, q.2) := by ext <;> simp
        rw [hq, hPA]
  let e := hH.contDiffAt.toOpenPartialHomeomorph H hHD (by simp)
  have hep : (0, p) ∈ e.source :=
    hH.contDiffAt.mem_toOpenPartialHomeomorph_source hHD (by simp)
  obtain ⟨J, U, hJ, hU, h0J, hpU, hrect⟩ :=
    isOpen_prod_iff.mp e.open_source 0 p hep
  refine ⟨U, hU, hpU, ?_⟩
  filter_upwards [hJ.mem_nhds h0J] with t ht
  intro x hx y hy hxy
  have hHxy : H (t, x) = H (t, y) := by simp only [H, hxy]
  have heq : (t, x) = (t, y) :=
    e.injOn (hrect ⟨ht, hx⟩) (hrect ⟨ht, hy⟩) hHxy
  exact congrArg Prod.snd heq

end Independent0702.ImmersionPersistence