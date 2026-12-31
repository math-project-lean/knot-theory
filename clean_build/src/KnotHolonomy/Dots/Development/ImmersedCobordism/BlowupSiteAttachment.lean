import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupRealProjection

/-! # Actual attaching maps for the fixed signed double-point sites

These are proved maps and inverse identities. No quotient gluing, oriented
blown-up manifold or proper transform is asserted here.
-/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal ComplexConjugate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

/-- Composition of the genuine nonexceptional blowdown chart with an actual ambient chart. -/
def blowupAttachment (e : OpenPartialHomeomorph E4 E4) : OpenPartialHomeomorph LocalBlowup E4 :=
  realBlowdownOpenPartialHomeomorph.trans e

@[simp] theorem blowupAttachment_apply (e : OpenPartialHomeomorph E4 E4) (x : LocalBlowup) :
    blowupAttachment e x = e (realBlowdown x) := rfl

@[simp] theorem blowupAttachment_symm_apply (e : OpenPartialHomeomorph E4 E4) (v : E4) :
    (blowupAttachment e).symm v = realBlowdownInverse (e.symm v) := rfl

theorem blowupAttachment_source (e : OpenPartialHomeomorph E4 E4) :
    (blowupAttachment e).source = {x | realBlowdown x ≠ 0 ∧ realBlowdown x ∈ e.source} := rfl

theorem blowupAttachment_target (e : OpenPartialHomeomorph E4 E4) :
    (blowupAttachment e).target = {v | v ∈ e.target ∧ e.symm v ≠ 0} := rfl

/-- The attaching map is the unchanged signed site chart after actual Euclidean blowdown. -/
def siteBlowdown {d : ImmersedDisk K} {y : ActualDoublePoint d} (s : DoublePointSite d y) : LocalBlowup → E4 :=
  fun x => s.chart (realBlowdown x)

theorem siteBlowdown_smooth {d : ImmersedDisk K} {y : ActualDoublePoint d} (s : DoublePointSite d y) :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, E4) ∞ (siteBlowdown s) :=
  s.smooth.contMDiff.comp realBlowdown_smooth

/-- The genuine attachment target is exactly the original chart target minus its actual image center. -/
theorem siteAttachment_target {d : ImmersedDisk K} {y : ActualDoublePoint d} (s : DoublePointSite d y) :
    (blowupAttachment s.chart).target = s.chart.target \ {y.val} := by
  rw [blowupAttachment_target]
  ext v
  constructor
  · rintro ⟨hv, hn⟩
    refine ⟨hv, ?_⟩
    intro heq
    apply hn
    have hy : v = y.val := heq
    rw [hy, ← s.chart_zero, s.chart.left_inv s.zero_mem]
  · rintro ⟨hv, hn⟩
    refine ⟨hv, ?_⟩
    intro hz
    apply hn
    change v = y.val
    calc
      v = s.chart (s.chart.symm v) := (s.chart.right_inv hv).symm
      _ = y.val := by rw [hz, s.chart_zero]

/-- The entire compact local radius cut maps into the already constructed shell interior. -/
theorem siteBlowdown_closedBall_subset {d : ImmersedDisk K} {y : ActualDoublePoint d} (s : DoublePointSite d y) :
    siteBlowdown s '' localBlowupClosedBall s.radius ⊆ interior (PuncturedSpace d) := by
  rintro v ⟨x, hx, rfl⟩
  exact s.closed_image_interior ⟨realBlowdown x, hx, rfl⟩

/-- The lifted first sheet maps to the actual first disk sheet, with its original parameter order. -/
theorem siteBlowdown_firstAxisLift {d : ImmersedDisk K} {y : ActualDoublePoint d} (s : DoublePointSite d y) (u : ℂ) :
    siteBlowdown s (firstAxisLift u) = d.map (s.first + Complex.orthonormalBasisOneI.repr u) := by
  rw [siteBlowdown, realBlowdown_firstAxisLift, s.first_plane]

theorem siteBlowdown_secondAxisLift {d : ImmersedDisk K} {y : ActualDoublePoint d} (s : DoublePointSite d y) (u : ℂ) :
    siteBlowdown s (secondAxisLift u) = d.map (s.second + Complex.orthonormalBasisOneI.repr u) := by
  rw [siteBlowdown, realBlowdown_secondAxisLift, s.second_plane]

/-- The actual radius-level preimage. It is not yet asserted to be an intrinsic manifold boundary. -/
def localBlowupRadiusSphere (r : ℝ) : Set LocalBlowup := realBlowdown ⁻¹' Metric.sphere (0 : E4) r

theorem localBlowupRadiusSphere_isCompact (r : ℝ) : IsCompact (localBlowupRadiusSphere r) :=
  realBlowdown_isProperMap.isCompact_preimage (isCompact_sphere (0 : E4) r)

/-- Exact normalization of the local radius-level image to the existing actual coordinate sphere. -/
theorem siteBlowdown_image_radiusSphere {d : ImmersedDisk K} {y : ActualDoublePoint d} (s : DoublePointSite d y) :
    siteBlowdown s '' localBlowupRadiusSphere s.radius = coordinateSphere s.chart s.radius := by
  apply Subset.antisymm
  · rintro v ⟨x, hx, rfl⟩
    exact ⟨realBlowdown x, hx, rfl⟩
  · rintro v ⟨w, hw, rfl⟩
    have hw0 : w ≠ 0 := by
      intro h
      subst w
      have hh : (0 : ℝ) = s.radius := by simpa using hw
      linarith [s.radius_pos]
    refine ⟨realBlowdownInverse w, ?_, ?_⟩
    · change realBlowdown (realBlowdownInverse w) ∈ Metric.sphere (0 : E4) s.radius
      rwa [realBlowdown_inverse w hw0]
    · change s.chart (realBlowdown (realBlowdownInverse w)) = s.chart w
      rw [realBlowdown_inverse w hw0]

end KnotHolonomy.Dots.Development.ImmersedCobordism
