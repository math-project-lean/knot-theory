import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG02IntrinsicStarPair
noncomputable section
set_option autoImplicit false
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG02
open GC03 GC04 GC07
variable {m : ℕ} {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Y] [ChartedSpace H Y]
    [IsManifold I ∞ Y]
local notation "Iv" => 𝓘(ℝ,Coord m)
theorem native_tangent_smooth {E' H' Y' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Y'] [ChartedSpace H' Y']
    [IsManifold J ∞ Y'] (f : Y → Y') {U : Set Y} (ou : IsOpen U) (sm : ContMDiffOn I J ∞ f U) :
    ContMDiffOn I.tangent J.tangent ∞ (tangentMap I J f) (Bundle.TotalSpace.proj ⁻¹' U) := by
  apply (sm.contMDiffOn_tangentMapWithin (m:=∞) (by simp) ou.uniqueMDiffOn).congr
  intro z hz
  refine Bundle.TotalSpace.ext (x := tangentMap I J f z) (y := tangentMapWithin I J f U z) rfl ?_
  apply heq_of_eq
  change mfderiv _ _ f _ _ = mfderivWithin _ _ f _ _ _
  rw [mfderivWithin_eq_mfderiv (ou.uniqueMDiffOn z.proj hz) ((sm.contMDiffAt (ou.mem_nhds hz)).mdifferentiableAt (by simp))]
theorem model_to_phase : ContMDiff (Iv).tangent (Iv).tangent ∞
    (fun z : ModelProd (Coord m) (Coord m) => (show Phase m from (z.1,z.2))) := by
  intro z
  apply contMDiffAt_iff.mpr
  exact ⟨continuousAt_id,show ContDiffWithinAt ℝ ∞ id _ _ from contDiffWithinAt_id⟩
theorem phase_to_model : ContMDiff (Iv).tangent (Iv).tangent ∞
    (fun z : Phase m => (show ModelProd (Coord m) (Coord m) from (z.1,z.2))) := by
  intro z
  apply contMDiffAt_iff.mpr
  exact ⟨continuousAt_id,show ContDiffWithinAt ℝ ∞ id _ _ from contDiffWithinAt_id⟩
theorem intrinsicTangentChart_smooth (e : OrdinaryChart (M:=Y) I m) :
    ContMDiffOn I.tangent (Iv).tangent ∞ (intrinsicTangentChart e) (intrinsicTangentChart e).source ∧
    ContMDiffOn (Iv).tangent I.tangent ∞ (intrinsicTangentChart e).symm (intrinsicTangentChart e).target := by
  constructor
  · exact (((model_to_phase (m:=m)).comp contMDiff_tangentBundleModelSpaceHomeomorph).comp_contMDiffOn
      (native_tangent_smooth _ e.chart.open_source e.smooth)).mono inter_subset_left
  · exact (native_tangent_smooth _ e.chart.open_target e.inverse).comp
      (contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp (phase_to_model (m:=m))).contMDiffOn inter_subset_right
#print axioms intrinsicTangentChart_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG02
