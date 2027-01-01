import KnotHolonomy.ContractRevision20261021.ActualTensorOperationsLp
import KnotHolonomy.ContractRevision20261021.ASDDomains
import KnotHolonomy.ContractRevision20261021.CoreFiniteJetNorm

/-! Slot permutations preserve the SAME original orbifold core, at every
covariant jet order, with its actual regular-cover lift and Lp admission. -/

/-!
E21 UNVERIFIED DRAFT. The actual metric contraction/slot permutation and full
orbifold lift are unchanged. ActualTensorOperationsLp derives the new output
jet's measurability from its smooth tensor before using pointwise norm bounds.
Old vector Lp membership is never used to qualify a new core tensor.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261021.CoreReindex
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus KnotHolonomy.ContractRevision20261020.NativeTensorReindexLp KnotHolonomy.ContractRevision20261020.NativeOrbifoldTensorDeck
open KnotHolonomy.ContractRevision20261021.CoreFiniteJetNorm KnotHolonomy.ContractRevision20261020.NativeFiniteJetNorm

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
local instance nativeOriginalCoreReindexMeasurable : MeasurableSpace
    (ASDGeometry.Complement S.completion) := borel (ASDGeometry.Complement S.completion)

theorem originalOrbifoldTensor_reindex_inChart (s : Completion.Surface d) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ∀ {p r : ℕ} (e : Fin p ≃ Fin r) (T : CovariantTensor S.bundle p),
      OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p T →
      OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) r
        (nativeTensorReindex e T) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro p r e T hT
  obtain ⟨f,hf,heq,hdeck⟩ := hT
  let fR := fun z => (f z).domDomCongr e
  have hfR : ContDiffOn ℝ ∞ fR
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :=
    (ContinuousMultilinearMap.domDomCongrₗᵢ ℝ (Model 4) AdjointModel e).contDiff.comp_contDiffOn hf
  apply actualOrbifoldSmoothTensorInChart_of_smooth_pullback S.bundle (S.atlas.charts s)
    (nativeTensorReindex e T) fR hfR
  intro z v
  exact heq z (fun i => v (e i))

def originalCoreTensorReindex {p r : ℕ} (e : Fin p ≃ Fin r) (k : ℕ)
    (b : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint r k := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  refine ⟨⟨nativeTensorReindex e b.val.val,
    nativeTensorReindex_smooth ASDAdjoint.AdjointModel e b.val.val b.val.property.1,?_⟩,?_⟩
  · intro j
    apply lt_of_le_of_lt ((KnotHolonomy.ContractRevision20261021.ActualTensorOperationsLp.actualWeightedJet_reindex_eLpNorm_eq S.bundle S.adjoint KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis S.metricData.metric S.measure S.nativeAdjoint.val S.nativeAdjoint.property.1 e b.val.val b.val.property.1 j.val 2).le)
    exact (b.val.property.2 j).eLpNorm_lt_top
  · intro s
    exact originalOrbifoldTensor_reindex_inChart S s e b.val.val (b.property s)

theorem originalCoreTensorReindex_value {p r : ℕ} (e : Fin p ≃ Fin r) (k : ℕ)
    (b : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    (originalCoreTensorReindex S e k b).val.val = nativeTensorReindex e b.val.val := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  rfl

theorem originalCoreTensorReindex_component_norm_le {p r : ℕ}
    (e : Fin p ≃ Fin r) (k : ℕ)
    (b : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k) (j : Fin (k+1)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint r k (originalCoreTensorReindex S e k b) j‖ₑ ≤
      eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) b.val.val j.val) 2 S.measure := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  apply le_of_eq_of_le (Lp.enorm_toLp ((originalCoreTensorReindex S e k b).val.property.2 j))
  exact (KnotHolonomy.ContractRevision20261021.ActualTensorOperationsLp.actualWeightedJet_reindex_eLpNorm_eq S.bundle S.adjoint KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis S.metricData.metric S.measure S.nativeAdjoint.val S.nativeAdjoint.property.1 e b.val.val b.val.property.1 j.val 2).le

theorem originalCoreTensorReindex_jetMap_norm_bound {p r : ℕ}
    (e : Fin p ≃ Fin r) (k : ℕ)
    (b : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k) :
    ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint r k (originalCoreTensorReindex S e k b)‖ₑ ≤
      ((k+1 : ℕ) : ℝ≥0∞) *
        ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint p k b‖ₑ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  calc
    _ ≤ ∑ j : Fin (k+1), ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint r k
          (originalCoreTensorReindex S e k b) j‖ₑ := nativeFiniteJet_enorm_le_sum _
    _ ≤ ∑ _j : Fin (k+1), ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k b‖ₑ := by
      apply Finset.sum_le_sum
      intro j hj
      exact (originalCoreTensorReindex_component_norm_le S e k b j).trans
        (originalCoreJet_L2_le_jet_norm S p k j b)
    _ = _ := by simp

#print axioms originalCoreTensorReindex
#print axioms originalCoreTensorReindex_jetMap_norm_bound

end KnotHolonomy.ContractRevision20261021.CoreReindex
