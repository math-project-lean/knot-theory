import TE09SectionZeros

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold IsManifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold 𝓘(ℝ, Plane) ∞ M] [T2Space M] [CompactSpace M]
  {E : M → Type v} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]

namespace BundleChart
variable (a b : BundleChart E)

def baseChange : Plane → Plane := b.base ∘ a.base.symm

theorem baseChange_smooth : ContDiffOn ℝ ∞ (a.baseChange b) (a.overlap b) := by
  exact ((contMDiffOn_of_mem_maximalAtlas b.base_smooth).comp
    (a.base_inverse_smooth.mono inter_subset_left) (fun _ hu => hu.2)).contDiffOn

theorem coefficient_change (s : ∀ y, E y) {u : Plane} (hu : u ∈ a.overlap b) :
    a.coefficient s u = a.change b (a.base.symm u)
      (b.coefficient s (a.baseChange b u)) := by
  have hb : b.coefficient s (a.baseChange b u) =
      b.frame (a.base.symm u) (s (a.base.symm u)) := b.coefficient_at s hu.2
  rw [hb]
  simp only [change_apply, LinearEquiv.symm_apply_apply]
  rfl

end BundleChart

namespace OrientedBundleAtlas
variable (A : OrientedBundleAtlas.{u,v,w} E)

/-- The derivative of the same section in two actual frames at an actual zero.
The derivative-of-frame term is proved to vanish, rather than omitted. -/
theorem derivative_change_at_zero {s : ∀ y, E y} (hs : A.Smooth s)
    (i j : A.Index) (y : M) (hi : y ∈ (A.chart i).base.source)
    (hj : y ∈ (A.chart j).base.source) (hz : s y = 0) :
    fderiv ℝ ((A.chart i).coefficient s) ((A.chart i).base y) =
      ((A.chart i).change (A.chart j) y : Plane →L[ℝ] Plane).comp
        ((fderiv ℝ ((A.chart j).coefficient s) ((A.chart j).base y)).comp
          (fderiv ℝ ((A.chart i).baseChange (A.chart j)) ((A.chart i).base y))) := by
  let a := A.chart i
  let b := A.chart j
  let u := a.base y
  have hlu : a.base.symm u = y := a.base.left_inv hi
  have hou : u ∈ a.overlap b := ⟨a.base.map_source hi, by
    change a.base.symm u ∈ b.base.source
    rw [hlu]
    exact hj⟩
  have hmap : a.baseChange b u = b.base y := by simp only [BundleChart.baseChange, Function.comp_apply, hlu]
  have hf := ((hs i).contDiffAt (a.base.open_target.mem_nhds hou.1)).differentiableAt (by simp)
  have hg := ((hs j).contDiffAt (b.base.open_target.mem_nhds (b.base.map_source hj))).differentiableAt (by simp)
  have hh := ((a.baseChange_smooth b).contDiffAt ((a.overlap_open b).mem_nhds hou)).differentiableAt (by simp)
  have hB := ((A.frame_change_smooth i j).contDiffAt ((a.overlap_open b).mem_nhds hou)).differentiableAt (by simp)
  have hg' : DifferentiableAt ℝ (b.coefficient s) (a.baseChange b u) := by rw [hmap]; exact hg
  have hgz : (b.coefficient s ∘ a.baseChange b) u = 0 := by
    simp only [Function.comp_apply, hmap]
    exact (b.coefficient_zero_iff s hj).mpr hz
  have heq : a.coefficient s =ᶠ[𝓝 u]
      fun z => (a.change b (a.base.symm z) : Plane →L[ℝ] Plane)
        ((b.coefficient s ∘ a.baseChange b) z) := by
    filter_upwards [(a.overlap_open b).mem_nhds hou] with z hz
    exact a.coefficient_change b s hz
  have hd := TE09LocalAnalysis.zero_frame_derivative (b.coefficient s ∘ a.baseChange b)
    (fun z => (a.change b (a.base.symm z) : Plane →L[ℝ] Plane)) u
    (hg'.comp u hh) hB hgz
  rw [← heq.fderiv_eq, fderiv_comp u hg' hh, hlu, hmap] at hd
  exact hd

/-- A product identity with positive left and right determinants preserves sign. -/
theorem sign_of_positive_left_right (F G B H : Plane →L[ℝ] Plane)
    (heq : F = B.comp (G.comp H)) (hB : 0 < B.det) (hH : 0 < H.det) :
    SignType.sign F.det = SignType.sign G.det := by
  have hd : F.det = B.det * (G.det * H.det) := by
    rw [heq]
    change LinearMap.det (B.toLinearMap.comp (G.toLinearMap.comp H.toLinearMap)) = _
    rw [LinearMap.det_comp, LinearMap.det_comp]
  have hpos : 0 < F.det ↔ 0 < G.det := by
    rw [hd, mul_pos_iff_of_pos_left hB, mul_pos_iff_of_pos_right hH]
  have hneg : F.det < 0 ↔ G.det < 0 := by
    rw [hd]
    calc
      B.det * (G.det * H.det) < 0 ↔ G.det * H.det < 0 := by
        simpa only [mul_zero] using
          (mul_lt_mul_iff_of_pos_left hB : B.det * (G.det * H.det) < B.det * 0 ↔ G.det * H.det < 0)
      _ ↔ G.det < 0 := by
        simpa only [zero_mul] using
          (mul_lt_mul_iff_of_pos_right hH : G.det * H.det < 0 * H.det ↔ G.det < 0)
  simp only [sign_apply, hpos, hneg]

theorem derivative_sign_independent {s : ∀ y, E y} (hs : A.Smooth s)
    (i j : A.Index) (y : M) (hi : y ∈ (A.chart i).base.source)
    (hj : y ∈ (A.chart j).base.source) (hz : s y = 0) :
    SignType.sign (fderiv ℝ ((A.chart i).coefficient s) ((A.chart i).base y)).det =
      SignType.sign (fderiv ℝ ((A.chart j).coefficient s) ((A.chart j).base y)).det := by
  apply sign_of_positive_left_right _ _ _ _ (A.derivative_change_at_zero hs i j y hi hj hz)
    (A.frame_change_positive i j y hi hj)
  apply A.base_change_positive i j
  exact ⟨(A.chart i).base.map_source hi, by
    change (A.chart i).base.symm ((A.chart i).base y) ∈ (A.chart j).base.source
    rw [(A.chart i).base.left_inv hi]
    exact hj⟩

#print axioms derivative_change_at_zero
#print axioms derivative_sign_independent
end OrientedBundleAtlas
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09
