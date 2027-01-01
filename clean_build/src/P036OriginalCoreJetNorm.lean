import P036OriginalJetIntegrability

/-! The literal original jetMap uses the sum of the actual L2 jet norms.
This is an equality for the existing map and the existing measurable jets. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 300000
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.P036OriginalCoreJetNorm
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
universe u v w

theorem toLp_norm_sq_integral {α : Type v} {E : Type w}
    [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure α} (f : α → E) (hf : MemLp f 2 μ) :
    ‖MemLp.toLp f hf‖ ^ 2 = ∫ q, ‖f q‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with q hq
  rw [hq, real_inner_self_eq_norm_sq]

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)
local instance : FiberBundle ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ ASDAdjoint.AdjointModel
    (ASDAdjoint.Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
attribute [local instance] originalComplementMeasurableSpace originalComplementBorelSpace

abbrev OriginalCore (r m : ℕ) :=
  ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint r m

theorem originalJetMap_norm_sq (r m : ℕ) (a : OriginalCore S r m) :
    ‖ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint r m a‖ ^ 2 =
      ∫ q : ASDGeometry.Complement S.completion,
        (∑ n ∈ Finset.range (m+1),
        ‖ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
          S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
          (fun _ => 1) a.val.val n q‖ ^ 2) ∂S.measure := by
  let f (n : ℕ) := ContractRevision20261021.CovariantSobolev.weightedJet
    ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
    ASDDomains.coefficientBasis (fun _ => 1) a.val.val n
  have hf (j : Fin (m+1)) : MemLp (f j.val) 2 S.measure := a.val.property.2 j
  have hi (j : Fin (m+1)) : Integrable (fun q => ‖f j.val q‖ ^ 2) S.measure :=
    (memLp_two_iff_integrable_sq_norm (hf j).aestronglyMeasurable).mp (hf j)
  change ‖WithLp.toLp 2 (fun j : Fin (m+1) => MemLp.toLp (f j.val) (hf j))‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [WithLp.ofLp_toLp]
  simp_rw [toLp_norm_sq_integral]
  calc
    (∑ j : Fin (m+1), ∫ q, ‖f j.val q‖ ^ 2 ∂S.measure) =
        ∫ q, (∑ j : Fin (m+1), ‖f j.val q‖ ^ 2) ∂S.measure :=
      (integral_finset_sum Finset.univ (fun j _ => hi j)).symm
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun q =>
        Fin.sum_univ_eq_sum_range (fun n => ‖f n q‖ ^ 2) (m+1))

#print axioms toLp_norm_sq_integral
#print axioms originalJetMap_norm_sq
end KnotHolonomy.P036OriginalCoreJetNorm
