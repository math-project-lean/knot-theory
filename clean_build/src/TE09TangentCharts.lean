import TE09BundleAtlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold IsManifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09
universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold 𝓘(ℝ, Plane) ∞ M]

abbrev SmoothBaseChart (M : Type u) [TopologicalSpace M] [ChartedSpace Plane M] :=
  {e : OpenPartialHomeomorph M Plane // e ∈ maximalAtlas 𝓘(ℝ, Plane) ∞ M}

namespace SmoothBaseChart
variable (a b : SmoothBaseChart M)

theorem smooth_one : a.1 ∈ maximalAtlas 𝓘(ℝ, Plane) 1 M :=
  maximalAtlas_subset_of_le (by simp) a.2

theorem derivative_inverse {y : M} (hy : y ∈ a.1.source) :
    (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) a.1 y).comp
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) a.1.symm (a.1 y)) =
      ContinuousLinearMap.id ℝ Plane := by
  convert! mfderiv_extend_comp_mfderivWithin_extend_symm' a.smooth_one
    (by simpa only [mfld_simps] using hy) using 1 <;>
    simp only [mfld_simps, mfderivWithin_univ]

theorem inverse_derivative {y : M} (hy : y ∈ a.1.source) :
    (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) a.1.symm (a.1 y)).comp
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) a.1 y) =
      ContinuousLinearMap.id ℝ Plane := by
  convert! mfderivWithin_extend_symm_comp_mfderiv_extend' a.smooth_one hy using 1 <;>
    simp only [mfld_simps, mfderivWithin_univ]

/-- The differential of the actual base chart, extended by the identity off its source. -/
def tangentFrame (y : M) : TangentSpace 𝓘(ℝ, Plane) y ≃L[ℝ] Plane := by
  classical
  exact if hy : y ∈ a.1.source then
    ContinuousLinearEquiv.equivOfInverse'
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) a.1 y)
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) a.1.symm (a.1 y))
      (a.derivative_inverse hy) (a.inverse_derivative hy)
  else ContinuousLinearEquiv.refl ℝ Plane

theorem tangentFrame_eq {y : M} (hy : y ∈ a.1.source) :
    (a.tangentFrame y).toContinuousLinearMap =
      mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) a.1 y := by
  simp [tangentFrame, hy]

theorem tangentFrame_symm_eq {y : M} (hy : y ∈ a.1.source) :
    (a.tangentFrame y).symm.toContinuousLinearMap =
      mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) a.1.symm (a.1 y) := by
  simp [tangentFrame, hy]

def tangentChart : BundleChart (TangentSpace 𝓘(ℝ, Plane) : M → Type _) where
  base := a.1
  base_smooth := a.2
  frame y := (a.tangentFrame y).toLinearEquiv

theorem tangent_change_eq {y : M} (ha : y ∈ a.1.source) (hb : y ∈ b.1.source) :
    (a.tangentChart.change b.tangentChart y : Plane →L[ℝ] Plane) =
      fderiv ℝ (a.1 ∘ b.1.symm) (b.1 y) := by
  have hc := mfderiv_comp_of_eq
    (mdifferentiableAt_of_mem_maximalAtlas a.smooth_one ha)
    (mdifferentiableAt_symm_of_mem_maximalAtlas b.smooth_one (b.1.map_source hb))
    (b.1.left_inv hb)
  rw [mfderiv_eq_fderiv] at hc
  have hc' : fderiv ℝ (a.1 ∘ b.1.symm) (b.1 y) =
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) a.1 (b.1.symm (b.1 y))).comp
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) b.1.symm (b.1 y)) := by
    convert! hc using 1
  rw [b.1.left_inv hb] at hc'
  rw [hc']
  apply ContinuousLinearMap.ext
  intro v
  change (a.tangentFrame y).toContinuousLinearMap
    ((b.tangentFrame y).symm.toContinuousLinearMap v) = _
  rw [a.tangentFrame_eq ha, b.tangentFrame_symm_eq hb]
  rfl

def overlap : Set Plane := a.1.target ∩ a.1.symm ⁻¹' b.1.source

theorem overlap_open : IsOpen (a.overlap b) :=
  a.1.symm.isOpen_inter_preimage b.1.open_source

theorem coordinateChange_smooth :
    ContDiffOn ℝ ∞ (b.1 ∘ a.1.symm) (a.overlap b) := by
  apply ContMDiffOn.contDiffOn
  exact (contMDiffOn_of_mem_maximalAtlas b.2).comp
    ((contMDiffOn_symm_of_mem_maximalAtlas a.2).mono inter_subset_left)
    (fun _ hu => hu.2)

theorem coordinateChange_mapsTo :
    MapsTo (b.1 ∘ a.1.symm) (a.overlap b) (b.overlap a) := by
  intro u hu
  exact ⟨b.1.map_source hu.2, by
    change b.1.symm (b.1 (a.1.symm u)) ∈ a.1.source
    rw [b.1.left_inv hu.2]
    exact a.1.map_target hu.1⟩

theorem tangent_change_smooth :
    ContDiffOn ℝ ∞
      (fun u => (a.tangentChart.change b.tangentChart (a.1.symm u) : Plane →L[ℝ] Plane))
      (a.overlap b) := by
  have hd := (b.coordinateChange_smooth a).fderiv_of_isOpen
    (b.overlap_open a) (m := ∞) (by simp)
  refine (hd.comp (a.coordinateChange_smooth b) (a.coordinateChange_mapsTo b)).congr ?_
  intro u hu
  exact a.tangent_change_eq b (a.1.map_target hu.1) hu.2

end SmoothBaseChart

/-- Smooth positive base coordinates; positivity refers to their transition determinants. -/
structure PositiveBaseAtlas (M : Type u) [TopologicalSpace M] [ChartedSpace Plane M] where
  Index : Type u
  chart : Index → SmoothBaseChart M
  cover : univ ⊆ ⋃ i, (chart i).1.source
  change_positive : ∀ i j u, u ∈ (chart i).overlap (chart j) →
    0 < (fderiv ℝ ((chart j).1 ∘ (chart i).1.symm) u).det

namespace PositiveBaseAtlas
variable (A : PositiveBaseAtlas M)

def tangentAtlas : OrientedBundleAtlas (TangentSpace 𝓘(ℝ, Plane) : M → Type _) where
  Index := A.Index
  chart i := (A.chart i).tangentChart
  cover := A.cover
  frame_change_smooth := fun i j => (A.chart i).tangent_change_smooth (A.chart j)
  frame_change_positive := by
    intro i j y hi hj
    rw [(A.chart i).tangent_change_eq (A.chart j) hi hj]
    apply A.change_positive j i
    exact ⟨(A.chart j).1.map_source hj, by
      change (A.chart j).1.symm ((A.chart j).1 y) ∈ (A.chart i).1.source
      rwa [(A.chart j).1.left_inv hj]⟩
  base_change_positive := A.change_positive

end PositiveBaseAtlas
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09
