import KnotHolonomy.ContractRevision20261029.ActualOriginalAxisMatrix

/-!
The original reference cover coefficient has zero first-diagonal action on
the actual tangential axis values of a continuous physical lift. This is
derived from the EXACT half-trace inner product and the metric skewness in
the original CoverConnectionCondition. It is not a diagonal connection or
parallel Cartan assumption, and it does not set the lifted one-form to zero.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff Bundle Matrix Matrix.Norms.Elementwise InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open Completion ASDSectors ASDGeometry ASDAdjoint
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2Coordinates
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open KnotHolonomy.ContractRevision20261020.NativeCurvatureTraceBounds
open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature
open KnotHolonomy.ContractRevision20261020.NativeAxisCurvatureUniqueness
open KnotHolonomy.ContractRevision20261029.ActualContinuousAxisIsotropy
open KnotHolonomy.ContractRevision20261029.ActualAxisDiagonalReduction

namespace KnotHolonomy.ContractRevision20261029.ActualAxisCoverCoefficient
attribute [local instance] LieRing.ofAssociativeRing
local instance actualAxisCoefficientSU2Module : Module ℝ su2 :=
  (inferInstance : NormedSpace ℝ su2).toModule

private theorem firstDiagonal_re_zero_from_original_su2 (T : AdjointModel) :
    (modelMatrix T 0 0).re = 0 := by
  have h := congrArg (fun M : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2 =>
    (M 0 0).re) (modelMatrix_mem_su2 T).1
  change (star (modelMatrix T 0 0)).re = (-modelMatrix T 0 0).re at h
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at h
  linarith

def originalCartan : AdjointModel := actualToNative diagonalLie

theorem originalCartan_native : nativeToActual originalCartan = diagonalLie :=
  nativeToActual_actualToNative diagonalLie

theorem originalCartan_matrix : modelMatrix originalCartan = H :=
  congrArg (fun X : su2 => (X : Matrix2)) originalCartan_native

/-- The literal first-diagonal imaginary part is the actual half-trace
inner product with the ORIGINAL Cartan generator. -/
theorem originalCartan_inner_first (T : AdjointModel) :
    inner ℝ T originalCartan = (modelMatrix T 0 0).im := by
  have hs : modelMatrix T 0 0 + modelMatrix T 1 1 = 0 := by
    simpa only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using (modelMatrix_mem_su2 T).2
  have h11 : modelMatrix T 1 1 = -(modelMatrix T 0 0) := by
    linear_combination hs
  have ht : (Matrix.trace (modelMatrix T * H)).re = -2 * (modelMatrix T 0 0).im := by
    simp [Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, H, h11, Complex.mul_re]
    <;> ring
  have h := modelMatrix_traceProduct T originalCartan
  rw [originalCartan_matrix, ht, realTraceProduct_eq] at h
  linarith

/-- Metric skewness forces the first-diagonal coefficient on the original
Cartan line to vanish. No invariance of the entire coefficient is assumed. -/
theorem original_skew_first_Cartan_zero
    (A : AdjointModel →L[ℝ] AdjointModel)
    (hA : ∀ T U : AdjointModel, inner ℝ (A T) U + inner ℝ T (A U) = 0) :
    modelMatrix (A originalCartan) 0 0 = 0 := by
  have h := hA originalCartan originalCartan
  have hsym : inner ℝ originalCartan (A originalCartan) =
      inner ℝ (A originalCartan) originalCartan := real_inner_comm _ _
  rw [hsym, originalCartan_inner_first] at h
  apply Complex.ext
  · simpa only [Complex.zero_re] using firstDiagonal_re_zero_from_original_su2 (A originalCartan)
  · change (modelMatrix (A originalCartan) 0 0).im = 0
    linarith

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Geometry d}
    (E : FramedSU2Bundle.{u} d G) {nu : ℕ} {omega : ℝ} (C : OrbifoldChart E nu omega)

theorem original_skew_first_fixed_zero
    (h0 : 0 < omega) (hhalf : omega < 1/2)
    (A : AdjointModel →L[ℝ] AdjointModel)
    (hA : ∀ T U : AdjointModel, inner ℝ (A T) U + inner ℝ T (A U) = 0)
    (T : AdjointModel) (hT : C.isotropy 1 T = T) :
    modelMatrix (A T) 0 0 = 0 := by
  obtain ⟨a,ha⟩ := original_isotropy_fixed_diagonal E C h0 hhalf T hT
  have he : T = a • originalCartan := by
    apply nativeToActual_injective
    rw [map_smul, originalCartan_native]
    exact Subtype.ext ha
  rw [he, map_smul]
  have hm := congrArg (fun X : su2 => (X : Matrix2) 0 0)
    (nativeToActual.map_smul a (A originalCartan))
  change modelMatrix (a • A originalCartan) 0 0 = a • modelMatrix (A originalCartan) 0 0 at hm
  rw [hm, original_skew_first_Cartan_zero A hA, smul_zero]

variable (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

/-- The exact original cover connection condition supplies the skewness
used here, including the actual axis. No new coefficient hypothesis occurs. -/
theorem referenceCoverCoefficient_first_fixed_zero
    (h0 : 0 < omega) (hhalf : omega < 1/2) (s : Surface d)
    (z : Model 4) (hz : z ∈ uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (v : Model 4) (T : AdjointModel) (hT : (S.atlas.charts s).isotropy 1 T = T) :
    modelMatrix (referenceCoverCoefficients S hS s z v T) 0 0 = 0 :=
  original_skew_first_fixed_zero S.bundle (S.atlas.charts s) h0 hhalf
    (referenceCoverCoefficients S hS s z v)
    ((referenceCoverCoefficients_condition S hS s).2.1 z hz v) T hT

/-- The reference coefficient contributes zero to the actual scalar
surface derivative of the SAME continuous physical one-form lift. -/
theorem referenceCoverCoefficient_first_surface_zero
    (h0 : 0 < omega) (hhalf : omega < 1/2) (s : Surface d)
    (a : CovariantTensor S.bundle 1)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (hf : ContinuousOn f (uniformizingSource S.completion nu (S.atlas.charts s).chart))
    (heq : ∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (v : Fin 1 → Model 4), f z.val v = (S.atlas.charts s).fiberIsometry z
        (a (coverPoint nu (S.atlas.charts s).chart z)
          (fun j => coverTangent nu (S.atlas.charts s).chart z (v j))))
    (p : Surface d) (hp : surfaceMap d p ∈ (S.atlas.charts s).chart.chart.target)
    (v w : letI := S.completion.surfaceCharts; TangentSpace (𝓡 2) p) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.completion.surfaceCharts; letI := S.completion.surfaceManifold;
    let c := fun q : Surface d => (S.atlas.charts s).chart.chart.symm (surfaceMap d q)
    modelMatrix (referenceCoverCoefficients S hS s (c p)
      (mfderiv (𝓡 2) 𝓘(ℝ,Model 4) c p v)
      (f (c p) (fun _ => mfderiv (𝓡 2) 𝓘(ℝ,Model 4) c p w))) 0 0 = 0 := by
  dsimp only
  exact referenceCoverCoefficient_first_fixed_zero S hS h0 hhalf s _
    (actualSurfaceCoordinates_mem_uniformizingSource S.completion nu (S.atlas.charts s).chart p hp) _ _
    (continuousCoverTensor_surface_fixed S.bundle (S.atlas.charts s) a f hf heq p hp (fun _ => w) 1)

#print axioms originalCartan_inner_first
#print axioms original_skew_first_fixed_zero
#print axioms referenceCoverCoefficient_first_fixed_zero
#print axioms referenceCoverCoefficient_first_surface_zero
end KnotHolonomy.ContractRevision20261029.ActualAxisCoverCoefficient
end
