import ReturnTest
import ChartObservation

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 800000

open Set Filter Topology MeasureTheory
open scoped Topology InnerProductSpace

namespace Knot036.Chart

variable {σ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U : Set Plane} {u : σ → H} {S : LocalL2 →L[ℝ] H} {r : σ → Plane → Fibre} {D : Reading}

theorem Observation.return_at (h : Observation U u S r D) (ha : DenseRange u)
    (y : Plane) (k : Fin 12) (b : ℝ) (hy : b ≠ 0 → y ∈ U)
    (f : ℝ → Plane → Fibre) (htest : ∀ t, 0 < t → TestIn U (f t))
    (hw : ∀ x, Tendsto (fun s => ∫ z in U, inner ℝ (r x z) (f s z))
      (𝓝[>] (0 : ℝ)) (𝓝 (b * r x y k)))
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖S (bin (f s))‖ ≤ M / s)
    (t : ℝ) (ht : 0 < t) (hd : DifferentiableAt ℝ (fun s => S (bin (f s))) t) :
    Tendsto (fun s => inner ℝ (S (bin (f s))) (S (bin (f (t - s)))))
      (𝓝[>] (0 : ℝ)) (𝓝 (b * D (f t) y k)) := by
  let v : ℝ → H := fun s => S (bin (f s))
  have hPos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  have hObserved (x : σ) :
      Tendsto (fun s => inner ℝ (v s) (u x)) (𝓝[>] (0 : ℝ)) (𝓝 (b * r x y k)) := by
    apply (hw x).congr'
    filter_upwards [hPos] with s hs
    exact (h.test x (f s) (htest s hs)).symm.trans (real_inner_comm (v s) (u x))
  obtain ⟨x, hx, hRead⟩ := h.realize (f t) (htest t ht)
  have hValue : b * r x y k = b * D (f t) y k := by
    by_cases hb₀ : b = 0
    · simp only [hb₀, zero_mul]
    · exact congrArg (fun w : Fibre => b * w k) (hRead (hy hb₀))
  have hFixed := hObserved x
  rw [hx, hValue] at hFixed
  exact Knot036.ShortIndex.return_test u ha v M hM hb
    (fun x => ⟨b * r x y k, hObserved x⟩) t hd _ hFixed

#print axioms Observation.return_at

end Knot036.Chart
