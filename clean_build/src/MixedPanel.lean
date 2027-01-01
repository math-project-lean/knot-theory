import MixedSegment
import BinEstimate
import PlaneGreen
import RowEvolution
import MixedReturn
import KernelGauge
import PrimalAverage

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
open Set
open Filter
open Topology
open MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian


variable {U V K D : Set Plane} {b c : Plane → ℝ} {k l : Fin 12} {F E L R G C H S : Kernel}

/-- The second test can use another trivialization on a smaller open set.
The remainder bound is independent of both centres. -/
theorem mixed_panel (hf : GaussianPanel U K b k F E L R) (hg : GaussianPanel V D c l G C H S)
    (hu : IsOpen U) (hv : IsOpen V) (hs : V ⊆ U)
    (T : ZeroMatrix) (hT : ContDiffOn ℝ ∞ T U)
    (hgreen : ∀ t, 0 < t → ∀ r, 0 < r → ∀ y z,
      inner ℝ (bin (L t y)) (bin (deform T G r z)) =
        inner ℝ (bin (F t y)) (bin (deform T H r z))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc (0:ℝ) 1, ∀ y z,
      |b y * T y (G t z y) k - c z * adjointField T z (F t y z) l| ≤ M*t := by
  have hTD := hT.continuousOn.mono (hg.inside.trans hs)
  have hTV := hT.mono hs
  have hTU := adjoint_smooth T hT
  obtain ⟨A,hA,hf₀⟩ := hf.base_bounds
  obtain ⟨B,hB,hf₁⟩ := hf.residual_bounds
  obtain ⟨J,hJ,hg₀⟩ := bound_deform hg T hTD
  let M := B*J + J*A
  have hM : 0 ≤ M := add_nonneg (mul_nonneg hB hJ) (mul_nonneg hJ hA)
  refine ⟨2*M,by positivity,?_⟩
  intro t ht y z
  have h₁ := mixed_return hf hg.value T hT hTD y z t ht.1 (hg.test t z).1.contDiffOn
  have h₂ := mixed_return hg hf.value (adjointField T) (hTU.mono hs)
    (hTU.continuousOn.mono hf.inside) z y t ht.1 (hf.test t y).1.contDiffOn
  have h₂' : Tendsto (fun s => inner ℝ (bin (deform T G s z)) (bin (F (t-s) y)))
      (𝓝[>] (0:ℝ)) (𝓝 (c z * adjointField T z (F t y z) l)) := by
    apply h₂.congr'
    exact Eventually.of_forall fun s =>
      ((hf.test (t-s) y).transfer_inner (hg.test s z) T
        ((hf.test (t-s) y).deform_by hu (adjointField T) hTU)
        ((hg.test s z).deform_by hv T hTV)).symm
  refine ShortIndex.mixed_segment (fun s => bin (F s y)) (fun s => bin (L s y))
    (fun s => bin (R s y)) (fun s => bin (deform T G s z)) (fun s => bin (deform T H s z))
    (fun s => bin (deform T S s z)) _ _ M t ht.1 hM
    (fun s h => kernel_velocity hf.value hf.remainder hf.laplace hf.derivative s h y)
    (fun s h => velocity_deform hg T hTD s h z)
    (fun s h => hgreen s h.1 _ (sub_pos.mpr h.2) y z) ?_ h₁ h₂'
  intro s h
  have ha : s ∈ Ioc (0:ℝ) 1 := ⟨h.1,h.2.le.trans ht.2⟩
  have hd : t-s ∈ Ioc (0:ℝ) 1 := ⟨sub_pos.mpr h.2,(sub_le_self _ h.1.le).trans ht.2⟩
  constructor
  · apply le_trans _ (show B*J ≤ M from le_add_of_nonneg_right (mul_nonneg hJ hA))
    exact (hf.residual s h.1 y).pair_bound ((hg.test (t-s) z).deform_by hv T hTV)
      B J hB (hf₁ s ha y).2 (hg₀ (t-s) hd z).1
  · rw [real_inner_comm]
    apply le_trans _ (show J*A ≤ M from le_add_of_nonneg_left (mul_nonneg hB hJ))
    exact ((hg.residual (t-s) hd.1 z).deform_by hv T hTV).pair_bound (hf.test s y)
      J A hJ (hg₀ (t-s) hd z).2 ((hf₀ s ha).2 y).2.1

#print axioms mixed_panel
end Knot036.Chart
end
