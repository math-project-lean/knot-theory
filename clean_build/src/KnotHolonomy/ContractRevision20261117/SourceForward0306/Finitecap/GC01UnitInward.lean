import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01FieldPositivity
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel


theorem actualInwardPreSection_apply (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
    actualInwardPreSection x d n hn p = ∑ i : ActualBoundaryChartIndex x d n hn,
      (actualBoundaryPartition x d n hn i) p • actualLocalInwardVector x d n hn i p := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  let ev : ContMDiffSection (modelWithCornersEuclideanHalfSpace 4) (EuclideanSpace ℝ (Fin 4)) ∞
      (TangentSpace (modelWithCornersEuclideanHalfSpace 4) : CapFilledCarrier x d n → Type) →+
      TangentSpace (modelWithCornersEuclideanHalfSpace 4) p :=
    { toFun := fun s => s p, map_zero' := rfl, map_add' := fun s t => rfl }
  exact map_sum ev (fun i => actualWeightedInwardSection x d n hn i) Finset.univ

theorem actualInwardPreSectionSpeed_sum (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) :
    actualInwardPreSectionSpeed x d n hn p = ∑ i : ActualBoundaryChartIndex x d n hn,
      (actualBoundaryPartition x d n hn i) p *
        actualScalarDerivativeOnVector x d n hn (actualBoundaryDefiningCandidate x d n hn) p
          (actualLocalInwardVector x d n hn i p) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  change (tangentSpaceCastModel (modelWithCornersSelf ℝ ℝ) (actualBoundaryDefiningCandidate x d n hn p))
    ((mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersSelf ℝ ℝ)
      (actualBoundaryDefiningCandidate x d n hn) p) (actualInwardPreSection x d n hn p)) = _
  rw [actualInwardPreSection_apply, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul]
  rfl

theorem actualInwardPreSectionSpeed_boundary_pos (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) (hp : p ∈ actualBoundary x d n hn) :
    0 < actualInwardPreSectionSpeed x d n hn p := by
  classical
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let w := fun i : ActualBoundaryChartIndex x d n hn => (actualBoundaryPartition x d n hn i) p
  let a := fun i : ActualBoundaryChartIndex x d n hn => if p ∈ actualBoundaryChartSource x d n hn i then
    actualScalarDerivativeOnVector x d n hn (actualBoundaryDefiningCandidate x d n hn) p
      (actualLocalInwardVector x d n hn i p) else 1
  have ha : ∀ i, 0 < a i := by
    intro i
    dsimp [a]
    split_ifs with hs
    · exact actualLocalInwardVector_candidate_speed_pos x d n hn i p hp hs
    · norm_num
  have hw : ∀ i, 0 ≤ w i := fun i => (actualBoundaryPartition x d n hn).nonneg i p
  have hw1 : ∑ i, w i = 1 := by
    have h := actualBoundaryPartition_sum x d n hn p hp
    rwa [finsum_eq_sum_of_fintype] at h
  have heq : actualInwardPreSectionSpeed x d n hn p = ∑ i, w i * a i := by
    rw [actualInwardPreSectionSpeed_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hs : p ∈ actualBoundaryChartSource x d n hn i
    · simp only [w,a,if_pos hs]
    · have hz : w i = 0 := by
        by_contra h
        exact hs (actualBoundaryPartition_subordinate x d n hn i (subset_closure h))
      change w i * _ = w i * _
      rw [hz,zero_mul,zero_mul]
  rw [heq]
  exact partition_normal_coefficient_positive w a hw ha hw1

theorem actualBoundary_subset_positiveSpeedRegion (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    actualBoundary x d n hn ⊆ actualPositiveSpeedRegion x d n hn :=
  fun p hp => actualInwardPreSectionSpeed_boundary_pos x d n hn p hp

theorem actualNormalizedInwardVector_smoothOn (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
    ContMDiffOn (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4).tangent ∞
      (fun p => (⟨p,actualNormalizedInwardVector x d n hn p⟩ :
        TangentBundle (modelWithCornersEuclideanHalfSpace 4) (CapFilledCarrier x d n)))
      (actualPositiveSpeedRegion x d n hn) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  have hinv := (actualInwardPreSectionSpeed_smooth x d n hn).contMDiffOn.inv₀
    (s := actualPositiveSpeedRegion x d n hn) (fun p hp => ne_of_gt hp)
  exact hinv.smul_section (actualInwardPreSection x d n hn).contMDiff.contMDiffOn
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.actualInwardPreSectionSpeed_boundary_pos
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.actualBoundary_subset_positiveSpeedRegion
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.actualNormalizedInwardVector_smoothOn
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.actualNormalizedInwardVector_unit_speed
