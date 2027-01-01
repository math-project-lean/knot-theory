import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02Interpolation
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

theorem actualMesh_index_measurable (n : ℕ) : Measurable (fun t : ℝ=>⌊t*((n:ℝ)+1)⌋) := by
  have h : Measurable (fun t : ℝ=>⌊t⌋) := (show Monotone (fun t : ℝ=>⌊t⌋) from fun _ _ h=>Int.floor_mono h).measurable
  exact h.comp (measurable_id.mul_const _)

theorem actualMesh_left_measurable (n : ℕ) : Measurable (meshLeft n) :=
  (measurable_of_countable (fun k : ℤ=>(k:ℝ)/((n:ℝ)+1))).comp (actualMesh_index_measurable n)
theorem actualMesh_right_measurable (n : ℕ) : Measurable (meshRight n) :=
  (measurable_of_countable (fun k : ℤ=>((k:ℝ)+1)/((n:ℝ)+1))).comp (actualMesh_index_measurable n)

/-- The finite knot samples are measurable even for a function only known
smooth on its actual compact parameter interval. No global regularity is added. -/
theorem actualMesh_sample_left_measurable (f : ℝ→Model 4) (n : ℕ) :
    Measurable (fun t=>f (meshLeft n t)) :=
  (measurable_of_countable (fun k : ℤ=>f ((k:ℝ)/((n:ℝ)+1)))).comp (actualMesh_index_measurable n)
theorem actualMesh_sample_right_measurable (f : ℝ→Model 4) (n : ℕ) :
    Measurable (fun t=>f (meshRight n t)) :=
  (measurable_of_countable (fun k : ℤ=>f (((k:ℝ)+1)/((n:ℝ)+1)))).comp (actualMesh_index_measurable n)

theorem actualMesh_velocity_measurable (f : ℝ→Model 4) (n : ℕ) :
    Measurable (fun t=>actualChordVelocity f (meshLeft n t) (meshRight n t)) := by
  exact ((actualMesh_right_measurable n).sub (actualMesh_left_measurable n)).inv.smul
    ((actualMesh_sample_right_measurable f n).sub (actualMesh_sample_left_measurable f n))

theorem actualMesh_position_measurable (f : ℝ→Model 4) (n : ℕ) :
    Measurable (actualMeshPosition f n) := by
  exact (actualMesh_sample_left_measurable f n).add
    ((measurable_id.sub (actualMesh_left_measurable n)).smul (actualMesh_velocity_measurable f n))

/-- Purely measurable extension of the SAME speed, used only to apply DCT.
It is not a new metric and is not differentiated across the boundary. -/
def compactSpeedExtension (g : CoordinateMetric) (K : Set (Model 4×Model 4)) :
    Model 4×Model 4→ℝ := by
  classical
  exact K.piecewise (coordinateMetricSpeed g) (fun _=>0)

theorem compactSpeedExtension_on (g : CoordinateMetric) (K : Set (Model 4×Model 4))
    (z : Model 4×Model 4) (hz : z∈K) : compactSpeedExtension g K z=coordinateMetricSpeed g z := by
  classical
  simp [compactSpeedExtension,hz]

theorem compactSpeedExtension_measurable (g : CoordinateMetric) (K : Set (Model 4×Model 4))
    (hK : IsCompact K) (hg : ContinuousOn (fun z : Model 4×Model 4=>g z.1 z.2 z.2) K) :
    Measurable (compactSpeedExtension g K) := by
  classical
  exact (Real.continuous_sqrt.comp_continuousOn hg).measurable_piecewise continuousOn_const hK.measurableSet

theorem compactSpeedExtension_bound (g : CoordinateMetric) (K : Set (Model 4×Model 4))
    (hK : IsCompact K) (hg : ContinuousOn (fun z : Model 4×Model 4=>g z.1 z.2 z.2) K) :
    ∃C:ℝ,0<C ∧ ∀z,‖compactSpeedExtension g K z‖≤C := by
  classical
  obtain ⟨C,hC,hb⟩ := coordinateMetricSpeed_compact_bound g K hK hg
  refine ⟨C,hC,?_⟩
  intro z
  by_cases hz : z∈K
  · rw [compactSpeedExtension_on g K z hz]
    exact hb z hz
  · simpa [compactSpeedExtension,hz] using hC.le
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.actualMesh_position_measurable
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.compactSpeedExtension_bound
