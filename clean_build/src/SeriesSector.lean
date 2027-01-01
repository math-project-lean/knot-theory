import RowEvolution
import PulseWindow

noncomputable section

open Set
open Filter
open Topology
open MeasureTheory
open scoped BigOperators

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false

variable {U : Set Plane} {R : Plane → Frame4} {b : Plane → ℝ}

def sectorEntry (b : Plane → ℝ) (δ : Plane → Plane) (W : Plane → Fibre →L[ℝ] Fibre)
    (F : Fin 12 → Kernel) (t : ℝ) (y : Plane) : ℝ :=
  ∑ k, b y * (W y (F k t y (δ y))) k

def sectorSum (b : Plane → ℝ) (δ : Plane → Plane) (W : Plane → Fibre →L[ℝ] Fibre)
    (F : Fin 12 → Kernel) (t : ℝ) : ℝ :=
  ∫ y, sectorEntry b δ W F t y

private theorem window_weighted_integrable (d : Window U R b) (f : Plane → ℝ)
    (hf : ContinuousOn f U) : Integrable (fun y => b y * f y) volume := by
  have hOn : ContinuousOn (fun y => b y * f y) U :=
    d.weight.continuous.continuousOn.mul hf
  have hSupport : HasCompactSupport (fun y => b y * f y) := d.support.mul_right
  refine (continuous_iff_continuousAt.mpr (fun y => ?_)).integrable_of_hasCompactSupport hSupport
  by_cases hy : y ∈ U
  · exact hOn.continuousAt (d.domain.mem_nhds hy)
  · have hy' : y ∉ tsupport b := fun h => hy (d.inU (d.inV h))
    refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds hy'] with z hz
    change b z * f z = 0
    rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]

theorem sector_row_integrable (d : Window U R b) (δ : Plane → Plane)
    (W : Plane → Fibre →L[ℝ] Fibre) (F : Kernel) (hd : ContinuousOn δ U)
    (hw : ContinuousOn W U) (hF : Confined d.L F) (t : ℝ) (ht : 0 < t) (k : Fin 12) :
    Integrable (fun y => b y * (W y (F t y (δ y))) k) volume := by
  have hPath : ContinuousOn (fun y : Plane => (t, y, δ y)) U :=
    continuousOn_const.prodMk (continuousOn_id.prodMk hd)
  have hMap : MapsTo (fun y : Plane => (t, y, δ y)) U
      (Ioi (0 : ℝ) ×ˢ (univ : Set (Plane × Plane))) :=
    fun _ _ => ⟨ht, mem_univ _⟩
  have hField : ContinuousOn (fun y => F t y (δ y)) U := hF.jointly.comp hPath hMap
  let L : Fibre →L[ℝ] ℝ := EuclideanSpace.proj k
  exact window_weighted_integrable d _ (L.continuous.comp_continuousOn (hw.clm_apply hField))

theorem sector_integrable (d : Window U R b) (δ : Plane → Plane)
    (W : Plane → Fibre →L[ℝ] Fibre) (F : Fin 12 → Kernel) (hd : ContinuousOn δ U)
    (hw : ContinuousOn W U) (hF : ∀ k, Confined d.L (F k)) (t : ℝ) (ht : 0 < t) :
    Integrable (sectorEntry b δ W F t) volume := by
  unfold sectorEntry
  exact integrable_finsetSum Finset.univ
    (fun k _ => sector_row_integrable d δ W (F k) hd hw (hF k) t ht k)

theorem blend_integral {G : Type*} [Fintype G] (d : Window U R b) (c : ℝ)
    (δ : G → Plane → Plane) (W : G → Plane → Fibre →L[ℝ] Fibre) (F : Fin 12 → Kernel)
    (hd : ∀ g, ContinuousOn (δ g) U) (hw : ∀ g, ContinuousOn (W g) U)
    (hF : ∀ k, Confined d.L (F k)) (t : ℝ) (ht : 0 < t) :
    (∑ k, ∫ y, rowTrace (blend c δ W) b k (F k) t y) =
      c * ∑ g, sectorSum b (δ g) (W g) F t := by
  let f (g : G) (k : Fin 12) (y : Plane) := b y * (W g y (F k t y (δ g y))) k
  have hInt (g : G) (k : Fin 12) : Integrable (f g k) volume :=
    sector_row_integrable d (δ g) (W g) (F k) (hd g) (hw g) (hF k) t ht k
  have hRow (k : Fin 12) :
      (∫ y, rowTrace (blend c δ W) b k (F k) t y) = c * ∑ g, ∫ y, f g k y := by
    calc
      _ = ∫ y, c * ∑ g, f g k y := by
        apply integral_congr_ae
        exact Eventually.of_forall fun y => by
          let L : Fibre →L[ℝ] ℝ := EuclideanSpace.proj k
          change b y * L (c • ∑ g, W g y (F k t y (δ g y))) =
            c * ∑ g, b y * L (W g y (F k t y (δ g y)))
          simp only [map_smul, map_sum, smul_eq_mul, ← Finset.mul_sum]
          ring
      _ = _ := by
        rw [integral_const_mul, integral_finsetSum Finset.univ (fun g _ => hInt g k)]
  calc
    _ = ∑ k : Fin 12, c * ∑ g, ∫ y, f g k y :=
      Finset.sum_congr rfl (fun k _ => hRow k)
    _ = c * ∑ g, ∑ k : Fin 12, ∫ y, f g k y := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ = _ := by
      congr 1
      refine Finset.sum_congr rfl (fun g _ => ?_)
      exact (integral_finsetSum Finset.univ (fun k _ => hInt g k)).symm

theorem sectorSum_identity (d : Window U R b) (δ : Plane → Plane)
    (W : Plane → Fibre →L[ℝ] Fibre) (F : Fin 12 → Kernel)
    (hδ : ∀ y ∈ U, δ y = y) (hw : ∀ y ∈ U, ∀ v, W y v = v) (t : ℝ) :
    sectorSum b δ W F t = ∫ y, ∑ k, b y * F k t y y k := by
  unfold sectorSum sectorEntry
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    by_cases hy : y ∈ U
    · simp only [hδ y hy, hw y hy]
    · have hb : b y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (d.inU (d.inV h)))
      simp only [hb, zero_mul]

#print axioms sectorEntry
#print axioms sectorSum
#print axioms sector_row_integrable
#print axioms sector_integrable
#print axioms blend_integral
#print axioms sectorSum_identity

end Knot036.Chart
end
