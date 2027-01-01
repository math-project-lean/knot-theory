import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualDoubleAtlasFromSeam
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualSeamPairSmooth
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01DoubleInteriorSameCopy
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01DoubleInteriorDifferentCopies
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01InteriorToSeamSmooth
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01SeamToInteriorSmooth
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

theorem selfModel_pair_mem_groupoid {M E : Type*} [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : OpenPartialHomeomorph M E)
    (hab : ContDiffOn ℝ ∞ (fun u => b (a.symm u)) (a.target ∩ a.symm ⁻¹' b.source))
    (hba : ContDiffOn ℝ ∞ (fun u => a (b.symm u)) (b.target ∩ b.symm ⁻¹' a.source)) :
    a.symm.trans b ∈ contDiffGroupoid ∞ (modelWithCornersSelf ℝ E) := by
  change ContDiffOn ℝ ∞ (fun u => b (a.symm u))
      ((id : E → E) ⁻¹' (a.target ∩ a.symm ⁻¹' b.source) ∩ range (id : E → E)) ∧
    ContDiffOn ℝ ∞ (fun u => a (b.symm u))
      ((id : E → E) ⁻¹' (b.target ∩ b.symm ⁻¹' a.source) ∩ range (id : E → E))
  simpa only [preimage_id,range_id,inter_univ] using And.intro hab hba

/-- Explicit atlas factory for one actual original collar. Its definition
retains the exact original interior/seam atlas for later orientation and
first-copy inclusion readbacks; no proof is lost behind a bare atlas choice. -/
def actualDoubleChartedSpaceOfCollar (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (ε : ℝ) (hε : 0 < ε) (γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n)
    (H : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) ≃ₜ
      ↥(range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val)))
    (hH : ∀ z, (H z).val = γ z.val)
    (hU : IsOpen (range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val)))
    (hi : ∀ b ∈ actualBoundary x d n hn, γ (b,0) = b)
    (hr : ∀ z, actualBoundaryDefiningCandidate x d n hn (H z).val = z.val.2) :
    ChartedSpace ((Fin 3 → ℝ) × ℝ) (ActualAuxiliaryDouble x d n hn) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let B := actualBoundary x d n hn
  let U := range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)
  let e := collarProductHomeomorph B ε γ H
  have he : ∀ z, e z ∈ subsetBoundary B U ↔ z ∈ boundedHalfBoundary B ε :=
    collarProductHomeomorph_boundary B ε γ H hH hi (actualBoundaryDefiningCandidate x d n hn)
      (actualBoundaryDefiningCandidate_zero x d n hn) hr
  let c := fun p : B => collarDoubleEuclideanSeam B U ε hU e he p
    (actualBoundaryPartialChart x d n hn p)
  have hc : ∀ (p : B) (side : Bool), inclusion B side p.val ∈ (c p).source := by
    intro p side
    let z : BoundedHalfProduct B ε := (p,⟨0,le_rfl,hε⟩)
    have hw : (collarDoubleHomeomorph B U ε hU e he
        (inclusion (boundedHalfBoundary B ε) side z)).val = inclusion B side p.val := by
      rw [collarDoubleHomeomorph_copy]
      have hh := collarProductHomeomorph_readback B ε γ H hH z
      change (e z).val = γ (p.val,0) at hh
      rw [hi p.val p.property] at hh
      exact congrArg (inclusion B side) hh
    rw [← hw]
    exact (collarDoubleEuclideanSeam_source_copy B U ε hU e he p
      (actualBoundaryPartialChart x d n hn p) side z).mpr
        (actualBoundaryPartialChart_center x d n hn p)
  exact doubleChartedSpaceFromSeam x d n hn c hc

/-- All four smooth compatibility cases for that SAME explicit atlas.
The two smoothness laws are the exact native forward/inverse collar laws
already constructed from the original F, not new SOURCE hypotheses. -/
theorem actualDoubleChartedSpaceOfCollar_isManifold (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (ε : ℝ) (hε : 0 < ε) (γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n)
    (H : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) ≃ₜ
      ↥(range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val)))
    (hH : ∀ z, (H z).val = γ z.val)
    (hU : IsOpen (range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val)))
    (hi : ∀ b ∈ actualBoundary x d n hn, γ (b,0) = b)
    (hr : ∀ z, actualBoundaryDefiningCandidate x d n hn (H z).val = z.val.2) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    letI := actualDoubleChartedSpaceOfCollar x d n hn ε hε γ H hH hU hi hr
    let I := modelWithCornersEuclideanHalfSpace 4
    ContMDiffOn (I.prod (modelWithCornersSelf ℝ ℝ)) I ∞ γ
      (actualBoundary x d n hn ×ˢ Set.Ico 0 ε) →
    ContMDiffOn I (I.prod (modelWithCornersSelf ℝ ℝ)) ∞
      (collarInverseMap (actualBoundary x d n hn) ε γ H)
      (range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val)) →
    IsManifold (modelWithCornersSelf ℝ ((Fin 3 → ℝ) × ℝ)) ∞
      (ActualAuxiliaryDouble x d n hn) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := actualDoubleChartedSpaceOfCollar x d n hn ε hε γ H hH hU hi hr
  let B := actualBoundary x d n hn
  let U := range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)
  let e := collarProductHomeomorph B ε γ H
  have he : ∀ z, e z ∈ subsetBoundary B U ↔ z ∈ boundedHalfBoundary B ε :=
    collarProductHomeomorph_boundary B ε γ H hH hi (actualBoundaryDefiningCandidate x d n hn)
      (actualBoundaryDefiningCandidate_zero x d n hn) hr
  let c := fun p : B => collarDoubleEuclideanSeam B U ε hU e he p
    (actualBoundaryPartialChart x d n hn p)
  dsimp only
  intro hforward hinverse
  refine { compatible := ?_ }
  intro a b ha hb
  change a ∈ range c ∪ range (fun q : Bool × CapFilledCarrier x d n =>
    actualDoubleInteriorChart x d n hn q.1 q.2) at ha
  change b ∈ range c ∪ range (fun q : Bool × CapFilledCarrier x d n =>
    actualDoubleInteriorChart x d n hn q.1 q.2) at hb
  rcases ha with ha | ha
  · obtain ⟨p,rfl⟩ := ha
    rcases hb with hb | hb
    · obtain ⟨q,rfl⟩ := hb
      exact selfModel_pair_mem_groupoid (c p) (c q)
        (actualOriginalSeamPair_smooth x d n hn U ε hU e he p q)
        (actualOriginalSeamPair_smooth x d n hn U ε hU e he q p)
    · obtain ⟨⟨side,q⟩,rfl⟩ := hb
      exact selfModel_pair_mem_groupoid (c p) (actualDoubleInteriorChart x d n hn side q)
        (actualSeamToInterior_smooth x d n hn ε γ H hH hU he p side q hforward)
        (actualInteriorToSeam_smooth x d n hn ε γ H hU he p side q hinverse)
  · obtain ⟨⟨side,p⟩,rfl⟩ := ha
    rcases hb with hb | hb
    · obtain ⟨q,rfl⟩ := hb
      exact selfModel_pair_mem_groupoid (actualDoubleInteriorChart x d n hn side p) (c q)
        (actualInteriorToSeam_smooth x d n hn ε γ H hU he q side p hinverse)
        (actualSeamToInterior_smooth x d n hn ε γ H hH hU he q side p hforward)
    · obtain ⟨⟨other,q⟩,rfl⟩ := hb
      by_cases hs : side = other
      · subst other
        exact selfModel_pair_mem_groupoid (actualDoubleInteriorChart x d n hn side p)
          (actualDoubleInteriorChart x d n hn side q)
          (actualDoubleInteriorChart_same_smooth x d n hn side p q)
          (actualDoubleInteriorChart_same_smooth x d n hn side q p)
      · exact selfModel_pair_mem_groupoid (actualDoubleInteriorChart x d n hn side p)
          (actualDoubleInteriorChart x d n hn other q)
          (actualDoubleInteriorChart_different_smooth x d n hn side other hs p q)
          (actualDoubleInteriorChart_different_smooth x d n hn other side (Ne.symm hs) q p)

/-- Closed original-input construction of a smooth literal auxiliary double.
The explicit factory and its laws remain available for subsequent orientation
and original-inclusion proofs; no collar premise is added here. -/
theorem actualDouble_smoothAtlas_exists (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    ∃ C : ChartedSpace ((Fin 3 → ℝ) × ℝ) (ActualAuxiliaryDouble x d n hn),
      letI := C
      IsManifold (modelWithCornersSelf ℝ ((Fin 3 → ℝ) × ℝ)) ∞ (ActualAuxiliaryDouble x d n hn) := by
  obtain ⟨ε,hε,γ,H,hH,hU,hforward,hinverse,hi,hr,hd⟩ := actualBoundary_bismooth_collar x d n hn
  exact ⟨actualDoubleChartedSpaceOfCollar x d n hn ε hε γ H hH hU hi hr,
    actualDoubleChartedSpaceOfCollar_isManifold x d n hn ε hε γ H hH hU hi hr hforward hinverse⟩

/-- An actual smooth atlas is selected only AFTER all four compatibility
cases have been proved for the same constructed collar. -/
def actualDoubleSmoothChartedSpace (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    ChartedSpace ((Fin 3 → ℝ) × ℝ) (ActualAuxiliaryDouble x d n hn) :=
  Classical.choose (actualDouble_smoothAtlas_exists x d n hn)

theorem actualDouble_isManifold (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    letI := actualDoubleSmoothChartedSpace x d n hn
    IsManifold (modelWithCornersSelf ℝ ((Fin 3 → ℝ) × ℝ)) ∞ (ActualAuxiliaryDouble x d n hn) :=
  Classical.choose_spec (actualDouble_smoothAtlas_exists x d n hn)

#print axioms actualDoubleChartedSpaceOfCollar_isManifold
#print axioms actualDouble_smoothAtlas_exists
#print axioms actualDoubleSmoothChartedSpace
#print axioms actualDouble_isManifold
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
