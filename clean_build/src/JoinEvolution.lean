import JoinTime
import RowEvolution
import PrimalAverage

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1200000

open Set
open Filter
open MeasureTheory
open scoped Topology InnerProductSpace RealInnerProductSpace BigOperators

namespace Knot036.Chart

open Knot036.ShortIndex

variable (I : Type*) [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  {H G σ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

local notation "ν" => (Measure.count : Measure I).prod (volume : Measure Plane)
local notation "J" => join_rows I (volume : Measure Plane)

theorem join_evolution (u : σ → H) (b : I → σ → Plane → ℝ)
    (v l r : I → Panel H) (c : I → Panel G) (M : I → ℝ)
    (j : H →ₗᵢ[ℝ] Lp ℝ 2 (ν))
    (hj : ∀ x, (fun p => j (u x) p) =ᵐ[(ν)] (fun p => b p.1 x p.2))
    (h : ∀ i, RowEvolution u (b i) (v i) (l i) (r i) (c i) (M i))
    (L : ℝ) (hL : ∑ i, M i ≤ L) :
    Evolution j u (J v) (J l) (J r) (1 / 2) L ∧ (J c).Regular ∧
      ∀ t ∈ Ioc 0 (1 / 2 : ℝ), ‖(J c).atTime 0 t‖ ≤ L / Real.sqrt t := by
  classical
  have hM (i : I) : 0 ≤ M i := (h i).positive
  have hL₀ : 0 ≤ L := (Finset.sum_nonneg (fun i _ => hM i)).trans hL
  have hRegL : (J l).Regular := join_regular I volume l (fun i => (h i).majorL)
  have hRegR : (J r).Regular := join_regular I volume r (fun i => (h i).majorR)
  refine ⟨?_, join_regular I volume c (fun i => (h i).regular), ?_⟩
  · refine {
      positive := by norm_num
      finite := hL₀
      norm := ?_
      size := ?_
      residual := ?_
      derivative := ?_
      majorant := ?_
      initial := ?_ }
    · intro t ht
      exact (join_norm I volume v M hM t ht.1 (fun i => (h i).norm t ht)).trans hL
    · intro t ht
      have hN (i : I) : 0 ≤ M i / t := div_nonneg (hM i) ht.1.le
      have hSum : (∑ i, M i / t) ≤ L / t := by
        rw [← Finset.sum_div]
        exact div_le_div_of_nonneg_right hL ht.1.le
      exact (join_size I volume v (fun i => M i / t) hN t ht.1
        (fun i => (h i).size t ht)).trans
        (pow_le_pow_left₀ (Finset.sum_nonneg (fun i _ => hN i)) hSum 2)
    · intro t ht
      have hN (i : I) : 0 ≤ M i * t := mul_nonneg (hM i) ht.1.le
      have hSum : (∑ i, M i * t) ≤ L * t := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hL ht.1.le
      exact (join_size I volume r (fun i => M i * t) hN t ht.1
        (fun i => (h i).residual t ht)).trans
        (pow_le_pow_left₀ (Finset.sum_nonneg (fun i _ => hN i)) hSum 2)
    · exact Eventually.of_forall (fun p => (h p.1).derivative p.2)
    · intro t ht
      obtain ⟨gr, hgr, hr⟩ := hRegR.2 t ht
      obtain ⟨gl, hgl, hl⟩ := hRegL.2 t ht
      refine ⟨fun p => gr p + gl p, hgr.add hgl, ?_⟩
      filter_upwards [hr, hl] with p hrp hlp
      intro s hs
      exact (norm_sub_le _ _).trans (add_le_add (hrp s hs) (hlp s hs))
    · intro x
      choose g hg hBound hLimit using fun i => (h i).initial x
      let gAll (p : I × Plane) := g p.1 p.2
      refine ⟨gAll, (memlp_rows I volume gAll).mpr hg, ?_, ?_⟩
      · intro t ht
        exact Eventually.of_forall (fun p => hBound p.1 t ht p.2)
      · filter_upwards [hj x] with p hp
        have hRead : j (u x) p = b p.1 x p.2 := hp
        simpa only [join_rows, hRead] using hLimit p.1 p.2
  · intro t ht
    have hN (i : I) : 0 ≤ M i / Real.sqrt t :=
      div_nonneg (hM i) (Real.sqrt_nonneg t)
    have hSum : (∑ i, M i / Real.sqrt t) ≤ L / Real.sqrt t := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right hL (Real.sqrt_nonneg t)
    exact (join_norm I volume c (fun i => M i / Real.sqrt t) hN t ht.1
      (fun i => (h i).cross t ht)).trans hSum

#print axioms join_evolution

end Knot036.Chart
