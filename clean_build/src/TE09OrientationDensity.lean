import TE09Reflection
import KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold IsManifold Module
open scoped Topology ContDiff Manifold
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

namespace P018.TE09

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The original inverse-chart tangent frame is an actual basis on the chart target. -/
theorem original_chartFrame_is_basis (a : M) {x : Model n}
    (hx : x ∈ (extChartAt (𝓡 n) a).target) :
    ∃ b : Basis (Fin n) ℝ (TangentSpace (𝓡 n) ((extChartAt (𝓡 n) a).symm x)),
      ∀ i, b i = chartFrame a x i := by
  have hi : (mfderiv 𝓘(ℝ, Model n) (𝓡 n) (extChartAt (𝓡 n) a).symm x).IsInvertible := by
    simpa only [mfld_simps, mfderivWithin_univ] using
      (isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 n) hx)
  obtain ⟨e, he⟩ := hi
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map
    (((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm).trans e).toLinearEquiv
  refine ⟨b, ?_⟩
  intro i
  change e.toContinuousLinearMap
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
        (EuclideanSpace.basisFun (Fin n) ℝ i)) = _
  rw [he]
  rfl

/-- The density of the original supplied top form in the original inverse-chart frame. -/
def orientationDensity (O : SmoothOrientation (n := n) M) (a : M) (x : Model n) : ℝ :=
  O.topForm ((extChartAt (𝓡 n) a).symm x) (chartFrame a x)

theorem orientationDensity_ne_zero (O : SmoothOrientation (n := n) M) (a : M)
    {x : Model n} (hx : x ∈ (extChartAt (𝓡 n) a).target) :
    orientationDensity O a x ≠ 0 := by
  obtain ⟨b, hb⟩ := original_chartFrame_is_basis a hx
  have hbasis : (fun i => b i) = chartFrame a x := funext hb
  have hn := continuousAlternatingMap_basis_ne_zero
    (O.topForm ((extChartAt (𝓡 n) a).symm x)) b
    (O.nonvanishing ((extChartAt (𝓡 n) a).symm x))
  change O.topForm ((extChartAt (𝓡 n) a).symm x) (fun i => b i) ≠ 0 at hn
  rw [hbasis] at hn
  exact hn

omit [IsManifold (𝓡 n) ∞ M] in
theorem orientationDensity_continuousOn (O : SmoothOrientation (n := n) M) (a : M) :
    ContinuousOn (orientationDensity O a) (extChartAt (𝓡 n) a).target :=
  (O.coefficients_smooth a).continuousOn

/-- Every point in an original chart target has an open neighborhood on which one fixed sign
makes the original orientation density positive. -/
theorem orientationDensity_signed_neighborhood (O : SmoothOrientation (n := n) M) (a : M)
    {x : Model n} (hx : x ∈ (extChartAt (𝓡 n) a).target) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ W : Set (Model n),
      IsOpen W ∧ x ∈ W ∧ W ⊆ (extChartAt (𝓡 n) a).target ∧
        ∀ u ∈ W, 0 < σ * orientationDensity O a u := by
  have hopen := isOpen_extChartAt_target (I := 𝓡 n) a
  have hcont := orientationDensity_continuousOn O a
  rcases lt_or_gt_of_ne (orientationDensity_ne_zero O a hx) with hneg | hpos
  · refine ⟨-1, Or.inr rfl,
      (extChartAt (𝓡 n) a).target ∩ orientationDensity O a ⁻¹' Set.Iio 0,
      hcont.isOpen_inter_preimage hopen isOpen_Iio, ⟨hx, hneg⟩, inter_subset_left, ?_⟩
    intro u hu
    simpa only [neg_one_mul] using neg_pos.mpr hu.2
  · refine ⟨1, Or.inl rfl,
      (extChartAt (𝓡 n) a).target ∩ orientationDensity O a ⁻¹' Set.Ioi 0,
      hcont.isOpen_inter_preimage hopen isOpen_Ioi, ⟨hx, hpos⟩, inter_subset_left, ?_⟩
    intro u hu
    simpa only [one_mul] using (show 0 < orientationDensity O a u from hu.2)

end P018.TE09

#print axioms P018.TE09.orientationDensity_ne_zero
#print axioms P018.TE09.orientationDensity_signed_neighborhood
