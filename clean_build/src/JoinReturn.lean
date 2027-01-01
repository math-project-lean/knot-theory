import JoinTime
import RowEvolution
import PrimalAverage

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 950000

open Set
open Filter
open Topology
open MeasureTheory
open scoped Topology BigOperators

namespace Knot036.Chart

open Knot036.ShortIndex

section Rows

variable (I : Type*) [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

local notation "ν" => (Measure.count : Measure I).prod (volume : Measure Plane)
local notation "J" => join_rows I (volume : Measure Plane)

def join_return (v r : I → Panel H) (d : I → ℝ → Plane → ℝ)
    (h : ∀ i, ReturnValue (v i) (r i) (1 / 2) (d i)) :
    ReturnValue ((J) v) ((J) r) (1 / 2) (fun t p => d p.1 t p.2) where
  g p := (h p.1).g p.2
  ig := (join_integral I (volume : Measure Plane) (fun i => (h i).g) (fun i => (h i).ig)).1
  integrable t ht :=
    (join_integral I (volume : Measure Plane) (fun i => d i (2 * t)) (fun i => (h i).integrable t ht)).1
  reflection t ht := by
    apply (row_ae I (volume : Measure Plane) _).mpr
    intro i
    exact (h i).reflection t ht

theorem join_trace (v r : I → Panel H) (d : I → ℝ → Plane → ℝ)
    (h : ∀ i, ReturnValue (v i) (r i) (1 / 2) (d i))
    (t : ℝ) (ht : t ∈ Ioc 0 (1 / 2 : ℝ)) :
    (∫ p : I × Plane, d p.1 (2 * t) p.2 ∂(ν)) =
      ∑ i, ∫ z, d i (2 * t) z ∂(volume : Measure Plane) :=
  (join_integral I (volume : Measure Plane) (fun i => d i (2 * t)) (fun i => (h i).integrable t ht)).2

end Rows

section Trace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem trace_integrand_measurable (v : Panel H) (t s : ℝ) (hs : 0 < s) (hst : s < 2 * t) :
    AEStronglyMeasurable (fun y : Plane => inner ℝ (v.val s y) (v.val (2 * t - s) y)) volume := by
  have hInner : Continuous (fun p : H × H => inner ℝ p.1 p.2) := continuous_inner
  exact hInner.comp_aestronglyMeasurable
    ((v.mem s hs).aestronglyMeasurable.prodMk ((v.mem (2 * t - s) (sub_pos.mpr hst)).aestronglyMeasurable))

theorem trace_measurable (v : Panel H) (t : ℝ) (ht : 0 < t) (d : Plane → ℝ)
    (hd : ∀ᵐ y ∂(volume : Measure Plane),
      Tendsto (fun s => inner ℝ (v.val s y) (v.val (2 * t - s) y)) (𝓝[>] (0 : ℝ)) (𝓝 (d y))) :
    AEStronglyMeasurable d volume := by
  classical
  let F (s : ℝ) (y : Plane) : ℝ :=
    if s ∈ Ioo 0 (2 * t) then inner ℝ (v.val s y) (v.val (2 * t - s) y) else 0
  have hF (s : ℝ) : AEStronglyMeasurable (F s) (volume : Measure Plane) := by
    by_cases hs : s ∈ Ioo 0 (2 * t)
    · simpa only [F, if_pos hs] using trace_integrand_measurable v t s hs.1 hs.2
    · simpa only [F, if_neg hs] using
        (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : Plane => (0 : ℝ)) volume)
  have hPositive : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  have hUpper : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < 2 * t :=
    nhdsWithin_le_nhds (isOpen_Iio.mem_nhds
      (show (0 : ℝ) ∈ Iio (2 * t) from mul_pos (by norm_num) ht))
  have hNear : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 (2 * t) := hPositive.and hUpper
  apply aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0 : ℝ)) hF
  filter_upwards [hd] with y hy
  exact hy.congr' (hNear.mono (fun s hs => by simp only [F, if_pos hs]))

end Trace

#print axioms join_return
#print axioms join_trace
#print axioms trace_integrand_measurable
#print axioms trace_measurable

end Knot036.Chart
end
