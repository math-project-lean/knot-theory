import KnotHolonomy.ContractRevision20261021.SmoothNormalCoverTransport
import KnotHolonomy.ContractRevision20261029.ActualCompactOrbifoldCore

/-!
SOURCE_ONLY: not elaborated or kernel checked.

Only the local-test admission needed for the actual reference adjoint.
A smooth tensor supported in a compact subset of the actual complement
has a literal full-cover lift, zero near every axis point. Existing deck
and compact-energy theorems then place that SAME tensor in the original
orbifold core at the original order. No maximal/minimal domain equality,
unrestricted H1 density, or new axis admissibility assumption is used.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261030.ActualCompactOffAxisCore
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261021.SmoothNormalCoverTransport
open KnotHolonomy.ContractRevision20261029.ActualCompactOrbifoldCore
open KnotHolonomy.ContractRevision20261020.NativeOrbifoldTensorDeck

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- Literal original pullback off axis, with zero at every other point. -/
def actualCompactOffAxisLift {p : ℕ} (T : CovariantTensor S.bundle p)
    (s : Completion.Surface d) (z : Model 4) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel := by
  classical
  exact if hz : z ∈ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart then
      ((S.atlas.charts s).fiberIsometry ⟨z,hz⟩).toContinuousLinearMap.compContinuousMultilinearMap
        ((T (coverPoint nu (S.atlas.charts s).chart ⟨z,hz⟩)).compContinuousLinearMap
          (fun _ => coverTangent nu (S.atlas.charts s).chart ⟨z,hz⟩))
    else 0

theorem actualCompactOffAxisLift_apply {p : ℕ} (T : CovariantTensor S.bundle p)
    (s : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (v : Fin p → Model 4) :
    actualCompactOffAxisLift S T s z.val v = (S.atlas.charts s).fiberIsometry z
      (T (coverPoint nu (S.atlas.charts s).chart z)
        (fun j => coverTangent nu (S.atlas.charts s).chart z (v j))) := by
  rw [actualCompactOffAxisLift,dif_pos z.property]
  rfl

/-- Continuity of the original radius-preserving base cover suffices at
the axis: compact complement support makes this actual lift locally zero. -/
theorem actualCompactOffAxisLift_contDiffOn {p : ℕ}
    (T : CovariantTensor S.bundle p)
    (hT : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      CovariantSobolev.SmoothTensor AdjointModel T)
    (C : Set (ASDGeometry.Complement S.completion)) (hC : IsCompact C)
    (hzero : ∀ q ∉ C, T q = 0) (s : Completion.Surface d) :
    ContDiffOn ℝ ∞ (actualCompactOffAxisLift S T s)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have hoff := actualTensorLift_contDiffOn_offAxis S.bundle S.adjoint (S.atlas.charts s)
    T (actualCompactOffAxisLift S T s) (actualCompactOffAxisLift_apply S T s) hT
  let L : Set (Completion.Ambient d) := Subtype.val '' C
  have hL : IsCompact L := hC.image continuous_subtype_val
  intro z hz
  by_cases hzoff : z ∈ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart
  · exact (hoff.contDiffAt ((S.atlas.charts s).offAxis_open.mem_nhds hzoff)).contDiffWithinAt
  · have hsurface : ASDGeometry.uniformizingMap S.completion nu (S.atlas.charts s).chart z ∈
        range (Completion.surfaceMap d) := by
      by_contra hnot
      exact hzoff ⟨hz,hnot⟩
    have hnotL : ASDGeometry.uniformizingMap S.completion nu (S.atlas.charts s).chart z ∉ L := by
      rintro ⟨q,hq,hqeq⟩
      rw [← hqeq] at hsurface
      exact q.property hsurface
    have hcont : ContinuousAt
        (ASDGeometry.uniformizingMap S.completion nu (S.atlas.charts s).chart) z :=
      ((S.atlas.charts s).chart.chart.continuousAt hz).comp
        (ASDGeometry.normalUniformizingCoordinates_continuous nu).continuousAt
    have hnear : ∀ᶠ w in 𝓝 z,
        ASDGeometry.uniformizingMap S.completion nu (S.atlas.charts s).chart w ∉ L :=
      hcont.eventually (hL.isClosed.isOpen_compl.mem_nhds hnotL)
    apply ContDiffAt.contDiffWithinAt
    apply (contDiffAt_const : ContDiffAt ℝ ∞
      (fun _ : Model 4 => (0 : ContinuousMultilinearMap ℝ
        (fun _ : Fin p => Model 4) AdjointModel)) z).congr_of_eventuallyEq
    filter_upwards [hnear] with w hw
    by_cases hwoff : w ∈ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart
    · have hpnot : coverPoint nu (S.atlas.charts s).chart ⟨w,hwoff⟩ ∉ C := by
        intro hp
        exact hw ⟨coverPoint nu (S.atlas.charts s).chart ⟨w,hwoff⟩,hp,rfl⟩
      apply ContinuousMultilinearMap.ext
      intro v
      rw [actualCompactOffAxisLift_apply S T s ⟨w,hwoff⟩ v,hzero _ hpnot]
      simp only [ContinuousMultilinearMap.zero_apply,map_zero]
    · rw [actualCompactOffAxisLift,dif_neg hwoff]

/-- The exact original full-source extension and deck law are outputs. -/
theorem actualCompactOffAxisTensor_orbifold {p : ℕ}
    (T : CovariantTensor S.bundle p)
    (hT : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      CovariantSobolev.SmoothTensor AdjointModel T)
    (C : Set (ASDGeometry.Complement S.completion)) (hC : IsCompact C)
    (hzero : ∀ q ∉ C, T q = 0) : OrbifoldSmoothTensor S.bundle S.atlas p T := by
  intro s
  exact actualOrbifoldSmoothTensorInChart_of_smooth_pullback S.bundle (S.atlas.charts s)
    T (actualCompactOffAxisLift S T s)
    (actualCompactOffAxisLift_contDiffOn S T hT C hC hzero s)
    (actualCompactOffAxisLift_apply S T s)

/-- The admitted local test has the SAME value at EVERY physical point,
and belongs to the original core at any required finite order. -/
def actualCompactOffAxisOriginalCore (hS : S.GeometryConditions) {p : ℕ}
    (T : CovariantTensor S.bundle p)
    (hT : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      CovariantSobolev.SmoothTensor AdjointModel T)
    (C : Set (ASDGeometry.Complement S.completion)) (hC : IsCompact C)
    (hzero : ∀ q ∉ C, T q = 0) (k : ℕ) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k :=
  compactOriginalOrbifoldCore S hS T hT
    (actualCompactOffAxisTensor_orbifold S T hT C hC hzero)
    (Subtype.val '' C) (hC.image continuous_subtype_val)
    (fun q hq => hzero q (fun hqC => hq ⟨q,hqC,rfl⟩)) k

theorem actualCompactOffAxisOriginalCore_value (hS : S.GeometryConditions) {p : ℕ}
    (T : CovariantTensor S.bundle p)
    (hT : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      CovariantSobolev.SmoothTensor AdjointModel T)
    (C : Set (ASDGeometry.Complement S.completion)) (hC : IsCompact C)
    (hzero : ∀ q ∉ C, T q = 0) (k : ℕ) :
    (actualCompactOffAxisOriginalCore S hS T hT C hC hzero k).val.val = T := rfl

#print axioms actualCompactOffAxisLift_contDiffOn
#print axioms actualCompactOffAxisTensor_orbifold
#print axioms actualCompactOffAxisOriginalCore
#print axioms actualCompactOffAxisOriginalCore_value
end KnotHolonomy.ContractRevision20261030.ActualCompactOffAxisCore
end
