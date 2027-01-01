import KnotHolonomy.ContractRevision20261029.ActualAxisDiagonalReduction

/-!
The ORIGINAL axis relation forces the complete diagonal curvature matrix in
the same supplied frame. This applies to every given physical F and Omega,
not just the reference. The actual tangential values of a continuous physical
one-form lift also have zero genuine quadratic commutator at the axis; no
perturbation or physical curvature is set to zero.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff Bundle Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open Completion ASDSectors ASDGeometry ASDAdjoint EndpointIndexContracts
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open KnotHolonomy.ContractRevision20261020.NativeSharpCommutatorBound
open KnotHolonomy.ContractRevision20261029.ActualContinuousAxisIsotropy
open KnotHolonomy.ContractRevision20261029.ActualAxisDiagonalReduction

namespace KnotHolonomy.ContractRevision20261029.ActualOriginalAxisMatrix
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Geometry d}
    (E : FramedSU2Bundle.{u} d G) {nu : ℕ} {omega : ℝ} (C : OrbifoldChart E nu omega)

/-- The genuine quadratic commutator of actual fixed axis values vanishes;
each value itself and the diagonal physical curvature may be nonzero. -/
theorem original_axis_fixed_commutator_zero
    (h0 : 0 < omega) (hhalf : omega < 1/2) (A B : AdjointModel)
    (hA : C.isotropy 1 A = A) (hB : C.isotropy 1 B = B) :
    actualCommutator SU2Model A B = 0 := by
  obtain ⟨a,ha⟩ := original_isotropy_fixed_diagonal E C h0 hhalf A hA
  obtain ⟨b,hb⟩ := original_isotropy_fixed_diagonal E C h0 hhalf B hB
  apply nativeToActual_injective
  rw [map_zero]
  apply Subtype.ext
  change modelMatrix (actualCommutator SU2Model A B) = 0
  rw [modelMatrix_actualCommutator, ha, hb]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm a b, sub_self]

/-- Even an arbitrary original coefficient has zero first-diagonal
commutator with an actual fixed tangential axis value. -/
theorem original_axis_fixed_commutator_first_zero
    (h0 : 0 < omega) (hhalf : omega < 1/2) (A B : AdjointModel)
    (hB : C.isotropy 1 B = B) :
    modelMatrix (actualCommutator SU2Model A B) 0 0 = 0 := by
  obtain ⟨b,hb⟩ := original_isotropy_fixed_diagonal E C h0 hhalf B hB
  rw [modelMatrix_actualCommutator, hb]
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
    H, Complex.real_smul, mul_comm]

/-- In particular the true quadratic term of the same continuous physical
one-form lift vanishes on actual surface tangents, without assuming a zero
axis perturbation or a smooth gauge. -/
theorem continuousPhysicalOneForm_axis_quadratic_zero
    (h0 : 0 < omega) (hhalf : omega < 1/2) (a : CovariantTensor E 1)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (hf : ContinuousOn f (uniformizingSource G nu C.chart))
    (heq : ∀ (z : OffAxisSource (G := G) nu C.chart) (v : Fin 1 → Model 4),
      f z.val v = C.fiberIsometry z (a (coverPoint nu C.chart z)
        (fun j => coverTangent nu C.chart z (v j))))
    (q : Surface d) (hq : surfaceMap d q ∈ C.chart.chart.target)
    (v w : letI := G.surfaceCharts; TangentSpace (𝓡 2) q) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    let c := fun r : Surface d => C.chart.chart.symm (surfaceMap d r)
    actualCommutator SU2Model
      (f (c q) (fun _ => mfderiv (𝓡 2) 𝓘(ℝ,Model 4) c q v))
      (f (c q) (fun _ => mfderiv (𝓡 2) 𝓘(ℝ,Model 4) c q w)) = 0 := by
  dsimp only
  exact original_axis_fixed_commutator_zero E C h0 hhalf _ _
    (continuousCoverTensor_surface_fixed E C a f hf heq q hq (fun _ => v) 1)
    (continuousCoverTensor_surface_fixed E C a f hf heq q hq (fun _ => w) 1)

/-- Every witness of the ORIGINAL axis relation has the full literal matrix
diag(Omega,-Omega) on genuine surface tangents. The same F, Omega, original
chart, original lift, and all points/tangents are retained. -/
theorem originalAxisCurvatureRelation_full_matrix
    (S : ASDSetup.Raw.{u} d nu omega) (h0 : 0 < omega) (hhalf : omega < 1/2)
    (F : ASDClosedGraph.TwoForm S.bundle) (Omega : SurfaceCurvature S.completion)
    (hAxis : AxisCurvatureRelation S F Omega) (s : Surface d) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.completion.surfaceCharts; letI := S.completion.surfaceManifold;
    ∃ f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel,
      ContinuousOn f (uniformizingSource S.completion nu (S.atlas.charts s).chart) ∧
      (∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
        (v : Fin 2 → Model 4), f z.val v = (S.atlas.charts s).fiberIsometry z
          (F (coverPoint nu (S.atlas.charts s).chart z)
            (fun j => coverTangent nu (S.atlas.charts s).chart z (v j)))) ∧
      ∀ (p : Surface d), surfaceMap d p ∈ (S.atlas.charts s).chart.chart.target →
        let c := fun q : Surface d => (S.atlas.charts s).chart.chart.symm (surfaceMap d q)
        ContMDiffAt (𝓡 2) 𝓘(ℝ,Model 4) ∞ c p ∧
        ∀ v : Fin 2 → TangentSpace (𝓡 2) p,
          modelMatrix (f (c p) (fun j => mfderiv (𝓡 2) 𝓘(ℝ,Model 4) c p (v j))) =
            !![Omega p v, 0; 0, -(Omega p v)] := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  obtain ⟨f,hf,hfF,hvalue⟩ := hAxis s
  refine ⟨f,hf,hfF,?_⟩
  intro p hp
  refine ⟨(hvalue p hp).1,?_⟩
  intro v
  have h := continuousCoverTensor_surface_diagonal S.bundle (S.atlas.charts s) h0 hhalf
    (fun q => (F q).toContinuousMultilinearMap) f hf hfF p hp v
  dsimp only at h ⊢
  rw [(hvalue p hp).2 v] at h
  exact h

#print axioms original_axis_fixed_commutator_zero
#print axioms original_axis_fixed_commutator_first_zero
#print axioms continuousPhysicalOneForm_axis_quadratic_zero
#print axioms originalAxisCurvatureRelation_full_matrix
end KnotHolonomy.ContractRevision20261029.ActualOriginalAxisMatrix
end
