import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15TransportConsumer

/- Actual GG15 production starting point, not GG15 completion. This constructs
the native sequential candidate and consumes its actual original-B stage ODE.
Zero curvature, commuting the remaining derivatives, and all-direction
parallelism are NOT assumed or asserted here. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.GaugeGeometry
open ASDAdjoint
local instance StrictTailEndGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance StrictTailEndSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (p : Completion.Surface d) (z : Model 4)


/-- Positive native box and ALL sequential paths are produced inside the
ORIGINAL strict tail. No zero-curvature or flat-frame assumption occurs. -/
theorem actualStrictTail_transport_box
    (hz : z ∈ actualStrictTail S p) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ (GG14Data.ofActual S hS p z hz.1).clockRadius ∧
      fixedNativeBox z δ ⊆ actualStrictTail S p ∧
      ∀ a ∈ fixedClockBox δ, ∀ (k : Fin 4) (t : ℝ),
        |t| ≤ 2*δ →
        coordinatePath (coordinateVertex z a k.val) k t ∈ actualStrictTail S p := by
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp (actualStrictTail_open S p) z hz
  let D := GG14Data.ofActual S hS p z hz.1
  let δ := min D.clockRadius (r/(4*nativeClockSize))
  have hL := nativeClockSize_pos
  have hδ : 0 < δ := lt_min D.clockRadius_pos (div_pos hr (by positivity))
  have hδD : δ ≤ D.clockRadius := min_le_left _ _
  have hscale : δ*nativeClockSize ≤ r/4 := by
    have h := (le_div_iff₀ (show 0 < 4*nativeClockSize by positivity)).mp (min_le_right D.clockRadius (r/(4*nativeClockSize)))
    change δ*(4*nativeClockSize) ≤ r at h
    nlinarith
  have hcoords (a : Fin 4 → ℝ) (ha : a ∈ fixedClockBox δ) :
      ∀ i : Fin 4, |a i| ≤ δ := by
    have hn : ‖a‖ < δ := by simpa [fixedClockBox,Metric.mem_ball,dist_zero_right] using ha
    intro i
    have hi : |a i| ≤ ‖a‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm a i
    exact hi.trans hn.le
  refine ⟨δ,hδ,hδD,?_,?_⟩
  · rintro x ⟨a,ha,rfl⟩
    apply hball
    rw [Metric.mem_ball, ← coordinateVertex_eq_nativeClockMap]
    exact lt_of_le_of_lt (coordinateVertex_dist_le z a 4 hδ.le (hcoords a ha)) (by linarith)
  · intro a ha k t ht
    have hb : ‖EuclideanSpace.basisFun (Fin 4) ℝ k‖ ≤ nativeClockSize := by
      have h := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) =>
        norm_nonneg (EuclideanSpace.basisFun (Fin 4) ℝ i)) (Finset.mem_univ k)
      unfold nativeClockSize
      linarith
    have hp : dist (coordinatePath (coordinateVertex z a k.val) k t)
        (coordinateVertex z a k.val) ≤ 2*δ*nativeClockSize := by
      simp only [coordinatePath,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul ht hb (norm_nonneg _) (by positivity)
    apply hball
    rw [Metric.mem_ball]
    have hv := coordinateVertex_dist_le z a k.val hδ.le (hcoords a ha)
    have htri := dist_triangle (coordinatePath (coordinateVertex z a k.val) k t)
      (coordinateVertex z a k.val) z
    linarith

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.actualStrictTail_transport_box
