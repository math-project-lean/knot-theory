import KnotHolonomy.ContractRevision20261020.PositiveWeightMetricGram
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeFrames

/-! Fixed original chart frames form actual tangent bases, and the literal
coordinate metric has strictly positive determinant throughout its chart. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

def actualChartTangentBasis (a : M) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) a).target) :
    Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) ((extChartAt (𝓡 n) a).symm z)) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map
    (((trivializationAt (Model n) (TangentSpace (𝓡 n)) a).continuousLinearEquivAt ℝ
      ((extChartAt (𝓡 n) a).symm z)
      (by simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
        (extChartAt (𝓡 n) a).map_target hz)).symm.toLinearEquiv)

theorem actualChartTangentBasis_apply (a : M) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) a).target) (i : Fin n) :
    actualChartTangentBasis a z hz i = chartFrame a z i := by
  unfold actualChartTangentBasis
  simp only [Module.Basis.map_apply]
  rw [NativeCovariantCalculus.chartFrame_eq_native_symmL a z hz i]
  exact congrFun (Bundle.Trivialization.symm_continuousLinearEquivAt_eq
    (trivializationAt (Model n) (TangentSpace (𝓡 n)) a) (R := ℝ) _) _

theorem actualChartMetric_posDef (g : SmoothMetric (n := n) M) (a : M)
    (z : Model n) (hz : z ∈ (extChartAt (𝓡 n) a).target) :
    (chartMetric g a z).PosDef := by
  let q := (extChartAt (𝓡 n) a).symm z
  have h : (actualMetricBilinear g q).toQuadraticMap.PosDef := by
    intro v hv
    exact g.positive q v hv
  have hp := ((actualMetricBilinear g q).posDef_toQuadraticMap_iff_matrix
    (actualChartTangentBasis a z hz) (actualMetricBilinear_symmetric g q)).mp h
  have he : (actualMetricBilinear g q).toMatrix (actualChartTangentBasis a z hz) =
      chartMetric g a z := by
    ext i j
    simp only [LinearMap.BilinForm.toMatrix_apply, actualChartTangentBasis_apply]
    rfl
  rw [he] at hp
  exact hp

theorem actualChartMetric_det_pos (g : SmoothMetric (n := n) M) (a : M)
    (z : Model n) (hz : z ∈ (extChartAt (𝓡 n) a).target) :
    0 < (chartMetric g a z).det := (actualChartMetric_posDef g a z hz).det_pos

theorem actualChartDensity_pos (g : SmoothMetric (n := n) M) (a : M)
    (z : Model n) (hz : z ∈ (extChartAt (𝓡 n) a).target) :
    0 < Real.sqrt (chartMetric g a z).det :=
  Real.sqrt_pos.2 (actualChartMetric_det_pos g a z hz)

theorem actualChartMetric_continuousOn (g : SmoothMetric (n := n) M) (a : M) :
    ContinuousOn (chartMetric g a) (extChartAt (𝓡 n) a).target := by
  apply continuousOn_pi.2
  intro i
  apply continuousOn_pi.2
  intro j
  exact (g.coefficients_smooth a i j).continuousOn

theorem actualChartDensity_continuousOn (g : SmoothMetric (n := n) M) (a : M) :
    ContinuousOn (fun z => Real.sqrt (chartMetric g a z).det)
      (extChartAt (𝓡 n) a).target := by
  apply ContinuousOn.sqrt
  have hdet : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => A.det) := continuous_id.matrix_det
  exact hdet.comp_continuousOn (actualChartMetric_continuousOn g a)

theorem actualChartDensity_compact_bounds (g : SmoothMetric (n := n) M) (a : M)
    (s : Set (Model n)) (hs : IsCompact s) (hsub : s ⊆ (extChartAt (𝓡 n) a).target) :
    ∃ c C : ℝ, 0 < c ∧ ∀ z ∈ s,
      c ≤ Real.sqrt (chartMetric g a z).det ∧ Real.sqrt (chartMetric g a z).det ≤ C := by
  by_cases hn : s.Nonempty
  · have hc := (actualChartDensity_continuousOn g a).mono hsub
    obtain ⟨x, hx, hmin⟩ := hs.exists_isMinOn hn hc
    obtain ⟨y, hy, hmax⟩ := hs.exists_isMaxOn hn hc
    exact ⟨_, _, actualChartDensity_pos g a x (hsub hx),
      fun z hz => ⟨hmin hz, hmax hz⟩⟩
  · refine ⟨1, 1, one_pos, ?_⟩
    intro z hz
    exact (hn ⟨z,hz⟩).elim

end KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
