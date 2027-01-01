import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01DoubleSeamChartSource
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- Actual reflected Euclidean seam chart family on the literal auxiliary
double, constructed from the original F alone. Its exact source and signed
coordinate formula hold on the SAME uniform original collar on both copies. -/
theorem actualDouble_Euclidean_seam_family (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n,
    ∃ c : actualBoundary x d n hn →
      OpenPartialHomeomorph (Double (actualBoundary x d n hn)) ((Fin 3 → ℝ) × ℝ),
      (∀ b ∈ actualBoundary x d n hn, γ (b,0) = b) ∧
      (∀ (p b : actualBoundary x d n hn) (side : Bool) (t : ℝ), t ∈ Set.Ico 0 ε →
        (inclusion (actualBoundary x d n hn) side (γ (b.val,t)) ∈ (c p).source ↔
          b ∈ (actualBoundaryPartialChart x d n hn p).source) ∧
        c p (inclusion (actualBoundary x d n hn) side (γ (b.val,t))) =
          (actualBoundaryPartialChart x d n hn p b,signedNormal side t)) := by
  obtain ⟨ε,hε,γ,H,hH,hopen,hforward,hinverse,hi,hr,hd⟩ :=
    actualBoundary_bismooth_collar x d n hn
  let B := actualBoundary x d n hn
  let U := range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)
  let e := collarProductHomeomorph B ε γ H
  have hzero : ∀ b ∈ B, actualBoundaryDefiningCandidate x d n hn b = 0 :=
    fun b hb => actualBoundaryDefiningCandidate_zero x d n hn b hb
  have he : ∀ z, e z ∈ subsetBoundary B U ↔ z ∈ boundedHalfBoundary B ε :=
    collarProductHomeomorph_boundary B ε γ H hH hi
      (actualBoundaryDefiningCandidate x d n hn) hzero hr
  let c := fun p : B => collarDoubleEuclideanSeam B U ε hopen e he p
    (actualBoundaryPartialChart x d n hn p)
  refine ⟨ε,hε,γ,c,hi,?_⟩
  intro p b side t ht
  let z : BoundedHalfProduct B ε := (b,⟨t,ht⟩)
  have hw : (collarDoubleHomeomorph B U ε hopen e he
      (inclusion (boundedHalfBoundary B ε) side z)).val =
        inclusion B side (γ (b.val,t)) := by
    rw [collarDoubleHomeomorph_copy]
    exact congrArg (inclusion B side) (collarProductHomeomorph_readback B ε γ H hH z)
  rw [← hw]
  exact ⟨collarDoubleEuclideanSeam_source_copy B U ε hopen e he p
      (actualBoundaryPartialChart x d n hn p) side z,
    collarDoubleEuclideanSeam_readback B U ε hopen e he p
      (actualBoundaryPartialChart x d n hn p) side z⟩

#print axioms actualDouble_Euclidean_seam_family
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
