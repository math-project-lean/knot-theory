import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01Data
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualSameFlowCalibratedFirstCopy
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Filter Topology
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel


/-- Original cap inputs produce a single fixed GC01 carrier package.
All collar, atlas, seam laws and both calibrations in the proof use the same witnesses. -/
theorem actualGC01Data_nonempty (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    Nonempty (GC01Data x d n hn) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  have hall := actualBoundary_allGenerator_orientation_collar x d n hn
  dsimp only at hall
  refine hall.elim (fun ε hεrest => ?_)
  have hε := hεrest.1
  refine hεrest.2.elim (fun γ hγ => ?_)
  refine hγ.elim (fun H hHrest => ?_)
  have hH := hHrest.1
  refine hHrest.2.elim (fun hU hs => ?_)
  have hf := hs.1
  have hi := hs.2.1
  have h0 := hs.2.2.1
  have hclock := hs.2.2.2.1
  have hODE := hs.2.2.2.2.1
  refine hs.2.2.2.2.2.elim (fun he hgs => ?_)
  let B := actualBoundary x d n hn
  let U := range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)
  let e := collarProductHomeomorph B ε γ H
  let c := fun p : B => collarDoubleEuclideanSeam B U ε hU e he p (actualBoundaryPartialChart x d n hn p)
  have hc : ∀ (p : B) (side : Bool), inclusion B side p.val ∈ (c p).source := by
    intro p side
    let z : BoundedHalfProduct B ε := (p,⟨0,le_rfl,hε⟩)
    have hh := (collarDoubleEuclideanSeam_source_copy B U ε hU e he p
      (actualBoundaryPartialChart x d n hn p) side z).2 (actualBoundaryPartialChart_center x d n hn p)
    have hw : (collarDoubleHomeomorph B U ε hU e he (inclusion (boundedHalfBoundary B ε) side z)).val =
        inclusion B side p.val := by
      rw [collarDoubleHomeomorph_copy]
      exact congrArg (inclusion B side) ((collarProductHomeomorph_readback B ε γ H hH z).trans (h0 p.val p.property))
    rw [hw] at hh
    exact hh
  let A := actualDoubleChartedSpaceOfCollar x d n hn ε hε γ H hH hU h0 hclock
  refine ⟨⟨A, ?_⟩⟩
  unfold ActualDoubleCertificate
  refine ⟨ε,hε,γ,H,hH,hf,hi,hU,he, actualDoubleChartedSpaceOfCollar_isManifold x d n hn ε hε γ H hH hU h0 hclock hf hi, rfl,
    actualAuxiliaryDouble_compact x d n hn, actualAuxiliaryDouble_hausdorff x d n hn,
    ⟨actualDoubleChartAt_generatorSelection x d n hn ε hε γ H hH hU h0 hclock he, hgs⟩, ?_, ?_, ?_, ?_, (fun p => h0 p.val p.property), ?_⟩
  · intro p b side t ht
    let z : BoundedHalfProduct B ε := (b,⟨t,ht⟩)
    have hw : (collarDoubleHomeomorph B U ε hU e he
       (inclusion (boundedHalfBoundary B ε) side z)).val = inclusion B side (γ (b.val,t)) :=
      (collarDoubleHomeomorph_copy B U ε hU e he side z).trans
        (congrArg (inclusion B side) (collarProductHomeomorph_readback B ε γ H hH z))
    rw [←hw]
    exact ⟨collarDoubleEuclideanSeam_source_copy B U ε hU e he p (actualBoundaryPartialChart x d n hn p) side z,
      collarDoubleEuclideanSeam_readback B U ε hU e he p (actualBoundaryPartialChart x d n hn p) side z⟩
  · intro p side u
    exact collarDoubleSeam_inverse_on_copy B ε γ H hH hU he p (actualBoundaryPartialChart x d n hn p) side u
  · exact actualFirstCopy_canonical_interior_positive x d n hn
  · intro p
    exact ⟨Or.inl ⟨p,rfl⟩,hc p⟩
  intro p
  obtain ⟨C⟩ := actualGlobalFlow_local_calibrated_chart x d n hn p.val p.property γ ε hε
    hf.continuousOn h0 hODE
  refine ⟨C,?_⟩
  dsimp only
  intro side z hu hb ht
  refine ⟨actualCopySeam_sameFlow_signed_inverse_germ x d n hn p ε γ H hH hU he
    C.toOrientedLocalBoundaryFlowChart.toLocalBoundaryFlowChart side z hu hb ht,
    actualCopySeam_sameFlow_signed_det x d n hn p ε γ H hH hU he
      C.toOrientedLocalBoundaryFlowChart side z hu hb ht, ?_⟩
  intro hside
  subst side
  exact actualSameFlowFirstCopy_calibrated_seam_positive x d n hn p ε γ H hH hU he C z hu hb ht

noncomputable def actualGC01Data (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) : GC01Data x d n hn :=
  Classical.choice (actualGC01Data_nonempty x d n hn)
#print axioms actualGC01Data_nonempty
#print axioms actualGC01Data
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
