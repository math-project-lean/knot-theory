import KnotHolonomy.ContractRevision20261020.NativeOrbifoldTensorDeck
import KnotHolonomy.ContractRevision20261029.ActualTangentialNormalCover

/-!
The genuine original deck law extends to a CONTINUOUS full-source lift of the
same physical tensor. This is the regularity actually required by the original
AxisCurvatureRelation, without promoting it to smoothness. On the actual axis,
genuine tangent slots are fixed by the original normal rotation; their lifted
value is consequently fixed by the literal original adjoint deck character.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open Completion ASDSectors ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeOrbifoldDeckDifferential
open KnotHolonomy.ContractRevision20261020.NativeOrbifoldTensorDeck
open KnotHolonomy.ContractRevision20261020.NativeAxisCurvatureUniqueness
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverScalarEnergy
open KnotHolonomy.ContractRevision20261029.ActualTangentialNormalCover

namespace KnotHolonomy.ContractRevision20261029.ActualContinuousAxisIsotropy

theorem original_deckCoordinates_axis (nu : ℕ) (k : ℤ) (z : Model 4)
    (hz : normalProjection z = 0) : deckCoordinates nu k z = z := by
  simp only [deckCoordinates, hz, map_zero, add_zero]
  exact tangentialProjection_eq_of_normal_zero z hz

theorem original_deckDerivative_tangential (nu : ℕ) (k : ℤ)
    (z v : Model 4) (hv : normalProjection v = 0) :
    fderiv ℝ (deckCoordinates nu k) z v = v := by
  rw [actualDeckCoordinates_fderiv]
  change deckCoordinates nu k v = v
  exact original_deckCoordinates_axis nu k v hv

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Geometry d}
    (E : FramedSU2Bundle.{u} d G) {nu : ℕ} {omega : ℝ} (C : OrbifoldChart E nu omega)

/-- Continuity suffices for the original physical tensor's complete deck
identity. The proof uses the inherited off-axis native derivative and fiber
law, then actual density of that same punctured uniformizing source. -/
theorem continuousCoverTensor_deck {p : ℕ} (T : CovariantTensor E p)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (hf : ContinuousOn f (uniformizingSource G nu C.chart))
    (heq : ∀ (z : OffAxisSource (G := G) nu C.chart) (v : Fin p → Model 4),
      f z.val v = C.fiberIsometry z (T (coverPoint nu C.chart z)
        (fun j => coverTangent nu C.chart z (v j))))
    (k : ℤ) (z : Model 4) (hz : z ∈ uniformizingSource G nu C.chart)
    (v : Fin p → Model 4) :
    f (deckCoordinates nu k z) (fun j => fderiv ℝ (deckCoordinates nu k) z (v j)) =
      C.isotropy k (f z v) := by
  let U := uniformizingSource G nu C.chart
  let w : Fin p → Model 4 := fun j => actualDeckLinear nu k (v j)
  have hl : ContinuousOn (fun y => f (deckCoordinates nu k y) w) U :=
    (actualCoverTensorEvaluation w).continuous.comp_continuousOn
      (hf.comp (actualDeckCoordinates_contDiff nu k).continuous.continuousOn (C.deck_source k))
  have hr : ContinuousOn (fun y => C.isotropy k (f y v)) U :=
    (C.isotropy k).continuous.comp_continuousOn
      ((actualCoverTensorEvaluation v).continuous.comp_continuousOn hf)
  have hon : EqOn (fun y => f (deckCoordinates nu k y) w)
      (fun y => C.isotropy k (f y v)) (OffAxisSource (G := G) nu C.chart) := by
    intro y hy
    simpa only [actualDeckCoordinates_fderiv,w] using
      actualTensorLift_deck_offAxis E C (coverPoint nu C.chart ⟨y,hy⟩) T f heq k ⟨y,hy⟩ v
  have hfull := actualContinuousExtension_unique G nu C.chart _ _ hl hr hon
  simpa only [actualDeckCoordinates_fderiv,w] using hfull hz

/-- Genuine tangential axis values lie in the fixed space of the SAME
original isotropy, for every deck element. No diagonal conclusion or higher
regularity is used as an input. -/
theorem continuousCoverTensor_axis_fixed {p : ℕ} (T : CovariantTensor E p)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (hf : ContinuousOn f (uniformizingSource G nu C.chart))
    (heq : ∀ (z : OffAxisSource (G := G) nu C.chart) (v : Fin p → Model 4),
      f z.val v = C.fiberIsometry z (T (coverPoint nu C.chart z)
        (fun j => coverTangent nu C.chart z (v j))))
    (z : Model 4) (hz : z ∈ uniformizingSource G nu C.chart)
    (haxis : normalProjection z = 0) (v : Fin p → Model 4)
    (hv : ∀ j, normalProjection (v j) = 0) (k : ℤ) :
    C.isotropy k (f z v) = f z v := by
  have h := continuousCoverTensor_deck E C T f hf heq k z hz v
  rw [original_deckCoordinates_axis nu k z haxis] at h
  have hslots : (fun j => fderiv ℝ (deckCoordinates nu k) z (v j)) = v :=
    funext (fun j => original_deckDerivative_tangential nu k z (v j) (hv j))
  rw [hslots] at h
  exact h.symm

/-- In an actual surface chart the original embedding supplies the required
axis point and tangent slots. This applies to continuous weak physical lifts
as well as to smooth reference lifts. -/
theorem continuousCoverTensor_surface_fixed {p : ℕ} (T : CovariantTensor E p)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (hf : ContinuousOn f (uniformizingSource G nu C.chart))
    (heq : ∀ (z : OffAxisSource (G := G) nu C.chart) (v : Fin p → Model 4),
      f z.val v = C.fiberIsometry z (T (coverPoint nu C.chart z)
        (fun j => coverTangent nu C.chart z (v j))))
    (q : Surface d) (hq : surfaceMap d q ∈ C.chart.chart.target)
    (v : letI := G.surfaceCharts; Fin p → TangentSpace (𝓡 2) q) (k : ℤ) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    let c := fun r : Surface d => C.chart.chart.symm (surfaceMap d r)
    C.isotropy k (f (c q) (fun j => mfderiv (𝓡 2) 𝓘(ℝ,Model 4) c q (v j))) =
      f (c q) (fun j => mfderiv (𝓡 2) 𝓘(ℝ,Model 4) c q (v j)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  let c := fun r : Surface d => C.chart.chart.symm (surfaceMap d r)
  have hz := actualSurfaceCoordinates_mem_uniformizingSource G nu C.chart q hq
  have haxis : normalProjection (c q) = 0 := by
    apply (normalProjection_eq_zero_iff (c q)).mpr
    apply (C.chart.surface_iff (c q) (C.chart.chart.map_target hq)).mp
    rw [C.chart.chart.right_inv hq]
    exact Set.mem_range_self q
  exact continuousCoverTensor_axis_fixed E C T f hf heq (c q) hz haxis _
    (fun j => surface_normal_coordinates_tangent G C.chart q hq (v j)) k

#print axioms continuousCoverTensor_deck
#print axioms continuousCoverTensor_axis_fixed
#print axioms continuousCoverTensor_surface_fixed
end KnotHolonomy.ContractRevision20261029.ActualContinuousAxisIsotropy
end
