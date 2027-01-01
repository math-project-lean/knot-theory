import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01SeamReflectionJacobian
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11DifferentCentersCommonStar
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11ActualCapCompactPieces
noncomputable section
set_option autoImplicit false
open Set Filter Bundle Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel



/-- Original GC01 chart signs, not a choice of orientation after constructing
the balls. The real signed seam reflection corrects the negative branch. -/
theorem actualDoubleCalibrationWindows (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0<n) :
    let W := actualGC01Data x d n hn
    let M := ActualAuxiliaryDouble x d n hn
    ∃ G : ActualDoubleGenerator x d n hn → OpenPartialHomeomorph M DoubleCoordinates,
      ProducedGeneratorOrientationLaws x d n hn G W.atlas ∧
      ∀ p : M, ∃ i : ActualDoubleGenerator x d n hn, G i = W.atlas.chartAt p ∧
        ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ (G i).source ∧
        ∃ R : DoubleCoordinates →L[ℝ] DoubleCoordinates, (R = ContinuousLinearMap.id ℝ _ ∨ R = signedSeamReflection4) ∧
          ∀ y ∈ U,0 < R.det * actualDoubleGeneratorCalibration x d n hn i (G i y) := by
  intro W M
  have H := W.certificate
  unfold ActualDoubleCertificate at H
  dsimp only at H
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,H,_⟩ := H
  refine ⟨_,H,?_⟩
  obtain ⟨⟨J,hJ⟩,sq,loc,_⟩ := H
  intro p
  let i := J p
  let c := W.atlas.chartAt p
  have hp : p ∈ c.source := W.atlas.mem_chart_source p
  have h1 : c p ∈ c.target := c.map_source hp
  have he := hJ p
  have loc' : ∀ᶠ v in 𝓝 (c p),actualDoubleGeneratorCalibration x d n hn i v =
      actualDoubleGeneratorCalibration x d n hn i (c p) := by
    apply loc
    rw [he]; exact h1
  obtain ⟨V,hV,vo,pV⟩ := mem_nhds_iff.mp loc'
  let U := c.source ∩ c ⁻¹' V
  have uo : IsOpen U := c.continuousOn.isOpen_inter_preimage c.open_source vo
  refine ⟨i,he,U,uo,⟨hp,pV⟩,?_,?_⟩
  · rw [he]; exact inter_subset_left
  · let a := actualDoubleGeneratorCalibration x d n hn i (c p)
    have a2 : a^2 = 1 := sq _ _
    by_cases a0 : 0 < a
    · refine ⟨ContinuousLinearMap.id ℝ _,Or.inl rfl,?_⟩
      intro y hy
      rw [he,hV hy.2]
      simpa [ContinuousLinearMap.det] using a0
    · refine ⟨signedSeamReflection4,Or.inr rfl,?_⟩
      intro y hy
      rw [he,hV hy.2]
      change 0 < signedSeamReflection4.toLinearMap.det * a
      rw [signedSeamReflection4_det]; nlinarith
#print axioms actualDoubleCalibrationWindows
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
