import KnotHolonomy.ContractRevision20261020.NativeNormalChartVolume

/-! Positivity and compact comparison constants for the actual normal
coordinate volume density. They follow from the SAME original surface
metric, including at points on the normal axis. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeNormalSurfaceDensityBounds
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open NativeConeVolumeDeterminant NativeNormalChartVolume NativeMetricCoordinates
open NativeNormalCoverMetricCoordinates

/-- This is the Gram matrix of the original positive bilinear form in
the canonical Euclidean tangent basis, not in a separately selected
pointwise metric frame. -/
theorem actualSurfaceGram_posDef (b : SmoothMetric (n := 2) (Model 2)) (z : Model 4) :
    (actualSurfaceGram b z).PosDef := by
  let x := ASDGeometry.baseCoordinates z
  let e : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) x) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toLinearEquiv
  have hp : (actualMetricBilinear b x).toQuadraticMap.PosDef := by
    intro v hv
    exact b.positive x v hv
  have h := ((actualMetricBilinear b x).posDef_toQuadraticMap_iff_matrix
    e (actualMetricBilinear_symmetric b x)).mp hp
  have he : (actualMetricBilinear b x).toMatrix e = actualSurfaceGram b z := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    rfl
  rwa [he] at h

theorem actualSurfaceGram_det_pos (b : SmoothMetric (n := 2) (Model 2)) (z : Model 4) :
    0 < (actualSurfaceGram b z).det := (actualSurfaceGram_posDef b z).det_pos

theorem actualNormalSurfaceDensity_pos (nu : ℕ) (hnu : 0 < nu)
    (b : SmoothMetric (n := 2) (Model 2)) (z : Model 4) :
    0 < actualNormalSurfaceDensity nu b z := by
  exact div_pos (Real.sqrt_pos.mpr (actualSurfaceGram_det_pos b z))
    (by exact_mod_cast hnu)

/-- Every compact full normal-coordinate set has one strictly positive
lower density bound, independent of its distance from the axis. -/
theorem actualNormalSurfaceDensity_compact_lower_bound (nu : ℕ) (hnu : 0 < nu)
    (b : SmoothMetric (n := 2) (Model 2)) (Q : Set (Model 4)) (hQ : IsCompact Q) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ Q, c ≤ actualNormalSurfaceDensity nu b z := by
  by_cases hne : Q.Nonempty
  · obtain ⟨z,hz,hmin⟩ := hQ.exists_isMinOn hne
      (actualNormalSurfaceDensity_continuous nu b).continuousOn
    exact ⟨actualNormalSurfaceDensity nu b z,actualNormalSurfaceDensity_pos nu hnu b z,
      fun w hw => (isMinOn_iff.mp hmin) w hw⟩
  · exact ⟨1,zero_lt_one,fun z hz => (hne ⟨z,hz⟩).elim⟩

/-- The actual covering map fixes the surface coordinates, so the same
continuous volume density is unchanged by its full angular covering. -/
theorem actualNormalSurfaceDensity_uniformizing (nu : ℕ)
    (b : SmoothMetric (n := 2) (Model 2)) (z : Model 4) :
    actualNormalSurfaceDensity nu b (ASDGeometry.normalUniformizingCoordinates nu z) =
      actualNormalSurfaceDensity nu b z := by
  have he : actualSurfaceGram b (ASDGeometry.normalUniformizingCoordinates nu z) =
      actualSurfaceGram b z := by
    exact congrArg (fun x : Model 2 => fun i j : Fin 2 => b.tensor x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (EuclideanSpace.basisFun (Fin 2) ℝ i))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (EuclideanSpace.basisFun (Fin 2) ℝ j)))
      (actualBaseCoordinates_uniformizing nu z)
  simp only [actualNormalSurfaceDensity,he]

#print axioms actualSurfaceGram_posDef
#print axioms actualNormalSurfaceDensity_compact_lower_bound

end KnotHolonomy.ContractRevision20261020.NativeNormalSurfaceDensityBounds
