import KnotHolonomy.ContractRevision20261029.ActualAmbientStokesCutoff

/-! Restriction of the actual ambient exhaustion to the SAME original
surface. Compactness follows from the original closed smooth embedding;
there is no additional properness or trace assumption. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261029.ActualSurfaceStokesCutoff
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261029.ActualAmbientStokesCutoff

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

def actualSurfaceStokesCutoff (n : ℕ) (p : Completion.Surface d) : ℝ :=
  actualAmbientStokesCutoff n (Completion.surfaceMap d p)

include G in
theorem actualSurfaceTime_sublevel_isCompact (R : ℝ) :
    IsCompact {p : Completion.Surface d | actualAttachedTime d (Completion.surfaceMap d p) ≤ R} := by
  letI := G.ambientCharts; letI := G.surfaceCharts
  exact G.surfaceEmbedding.isEmbedding.isInducing.isCompact_preimage G.surfaceClosed
    (nativeAttachedTime_sublevel_isCompact d R)

theorem actualSurfaceStokesCutoff_contMDiff (n : ℕ) :
    letI := G.surfaceCharts; letI := G.surfaceManifold
    ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ (actualSurfaceStokesCutoff (d := d) n) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  exact (actualAmbientStokesCutoff_contMDiff G n).comp G.surfaceEmbedding.contMDiff

include G in
theorem actualSurfaceStokesCutoff_continuous (n : ℕ) :
    Continuous (actualSurfaceStokesCutoff (d := d) n) := by
  letI := G.surfaceCharts; letI := G.surfaceManifold
  exact (actualSurfaceStokesCutoff_contMDiff G n).continuous

include G in
theorem actualSurfaceStokesCutoff_hasCompactSupport (n : ℕ) :
    HasCompactSupport (actualSurfaceStokesCutoff (d := d) n) := by
  letI := G.ambientCharts; letI := G.surfaceCharts
  apply (G.surfaceEmbedding.isEmbedding.isInducing.isCompact_preimage G.surfaceClosed
    (actualAmbientStokesCutoff_hasCompactSupport (d := d) n)).of_isClosed_subset
      (isClosed_tsupport _)
  exact tsupport_comp_subset_preimage _ G.surfaceEmbedding.isEmbedding.continuous

theorem actualSurfaceStokesCutoff_eq_one (n : ℕ) (p : Completion.Surface d)
    (ht : actualAttachedTime d (Completion.surfaceMap d p) ≤ (n : ℝ)+2) :
    actualSurfaceStokesCutoff n p = 1 := stokesCutoffScalar_eq_one n _ ht

theorem actualSurfaceStokesCutoff_eq_zero (n : ℕ) (p : Completion.Surface d)
    (ht : (n : ℝ)+3 ≤ actualAttachedTime d (Completion.surfaceMap d p)) :
    actualSurfaceStokesCutoff n p = 0 := stokesCutoffScalar_eq_zero n _ ht

theorem actualSurfaceStokesCutoff_core (n : ℕ)
    (p : KnotHolonomy.Dots.Development.ImmersedCobordism.PuncturedSource d) :
    actualSurfaceStokesCutoff n (Completion.surfaceCore d p) = 1 := by
  apply actualSurfaceStokesCutoff_eq_one
  change (0 : ℝ) ≤ (n : ℝ)+2
  positivity

/-- An actual tensor density vanishing beyond the original compact middle
is unchanged by this explicitly constructed compact surface cutoff. -/
theorem actualSurfaceStokesCutoff_mul_eq {X : Type*} (base : X → Completion.Surface d)
    (H : X → ℝ)
    (htail : ∀ x, 1 < actualAttachedTime d (Completion.surfaceMap d (base x)) → H x = 0) :
    (fun x => actualSurfaceStokesCutoff 0 (base x) * H x) = H := by
  funext x
  by_cases ht : actualAttachedTime d (Completion.surfaceMap d (base x)) ≤ 1
  · rw [actualSurfaceStokesCutoff_eq_one 0 (base x) (by norm_num; linarith),one_mul]
  · rw [htail x (lt_of_not_ge ht),mul_zero]

#print axioms actualSurfaceTime_sublevel_isCompact
#print axioms actualSurfaceStokesCutoff_hasCompactSupport
#print axioms actualSurfaceStokesCutoff_core
#print axioms actualSurfaceStokesCutoff_mul_eq
end KnotHolonomy.ContractRevision20261029.ActualSurfaceStokesCutoff
end
