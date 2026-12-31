import KnotHolonomy.Dots.Development.GaugeGeometry.NativeExterior

/-!
# Genuine commuting coordinate fields in actual manifold charts

The vector fields are Mathlib's native pullbacks of actual constant coordinate
fields. Their regularity, inverse-chart velocity and vanishing true Lie bracket
are derived on the genuine chart domain. No global frame is assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set NormedSpace FiberBundle VectorField
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.GaugeGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The literal native pullback of a constant coordinate tangent field. -/
def nativeChartCoordinateField (a : M) (u : E) : (p : M) → TangentSpace I p :=
  VectorField.mpullback I 𝓘(ℝ, E) (extChartAt I a)
    (fun x => (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)

/-- The coordinate fields are genuinely C1 on the actual chart source. -/
theorem nativeChartCoordinateField_contMDiffAt (a : M) (u : E) {p : M}
    (hp : p ∈ (extChartAt I a).source) :
    ContMDiffAt I I.tangent 1
      (fun q => (nativeChartCoordinateField I a u q : TangentBundle I M)) p := by
  have hu : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun x : E => (⟨x, (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u⟩ :
        TangentBundle 𝓘(ℝ, E) E)) (extChartAt I a p) :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
  exact hu.mpullback_vectorField_preimage
    (contMDiffAt_extChartAt' (n := ∞) (by simpa only [extChartAt_source] using hp))
    (isInvertible_mfderiv_extChartAt hp) (by simp)

/-- The actual coordinate field agrees with the genuine derivative of the
inverse chart at every point of its real open target. -/
theorem nativeChartCoordinateField_inverseChart (a : M) (u : E) {x : E}
    (hx : x ∈ (extChartAt I a).target) :
    nativeChartCoordinateField I a u ((extChartAt I a).symm x) =
      mfderiv 𝓘(ℝ, E) I (extChartAt I a).symm x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u) := by
  unfold nativeChartCoordinateField
  rw [VectorField.mpullback_apply]
  apply (isInvertible_mfderiv_extChartAt ((extChartAt I a).map_target hx)).inverse_apply_eq.mpr
  have hc := DFunLike.congr_fun (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hx)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hc
  convert hc.symm using 1 <;> rfl

/-- The genuine manifold Lie bracket of the actual coordinate fields is
zero wherever the chosen chart is valid. -/
theorem nativeChartCoordinateField_mlieBracket (a : M) (u w : E) {p : M}
    (hp : p ∈ (extChartAt I a).source) :
    VectorField.mlieBracket I (nativeChartCoordinateField I a u)
      (nativeChartCoordinateField I a w) p = 0 := by
  have hu : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun x : E => (⟨x, (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u⟩ :
        TangentBundle 𝓘(ℝ, E) E)) (extChartAt I a p) :=
    (contMDiffAt_vectorSpace_iff_contDiffAt.mpr
      (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : E => u) (extChartAt I a p))).mdifferentiableAt (by norm_num)
  have hw : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun x : E => (⟨x, (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w⟩ :
        TangentBundle 𝓘(ℝ, E) E)) (extChartAt I a p) :=
    (contMDiffAt_vectorSpace_iff_contDiffAt.mpr
      (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : E => w) (extChartAt I a p))).mdifferentiableAt (by norm_num)
  haveI : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := ∞) (by simp [minSmoothness])
  have hc := VectorField.mpullback_mlieBracket hu hw
    (contMDiffAt_extChartAt' (I := I) (x := a) (n := ∞)
      (by simpa only [extChartAt_source] using hp)) (by simp)
  have hz : VectorField.mlieBracket 𝓘(ℝ, E)
      (fun x => (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
      (fun x => (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w) = 0 := by
    rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin,
      VectorField.lieBracketWithin_univ]
    ext x
    change (fderiv ℝ (fun _ : E => w) x) u - (fderiv ℝ (fun _ : E => u) x) w = 0
    simp
  rw [hz] at hc
  simpa only [nativeChartCoordinateField, VectorField.mpullback_zero, Pi.zero_apply] using hc.symm

end KnotHolonomy.Dots.Development.GaugeGeometry
