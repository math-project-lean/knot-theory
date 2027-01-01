import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC02SignedCollarChartCriterion
noncomputable section
set_option autoImplicit false
open Set Filter Bundle Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- Smoothness in both directions for W's literal signed collar, keeping its
original half-collar γ and signed time. b0 is only the off-source default. -/
theorem actualSignedCollar_bismooth_with_zero {x : TargetSpectralPoint}
    {d : SourceEndpointContracts.SourceWorkingDisk x} {n : ℕ} {hn : 0 < n}
    (W : GC01Data x d n hn) (b0 : actualBoundary x d n hn) :
    let B := actualBoundary x d n hn
    let M := ActualAuxiliaryDouble x d n hn
    letI := W.atlas
    letI := actualBoundaryChartedSpace x d n hn
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n,
    ∃ Φ : OpenPartialHomeomorph M (B × ℝ),
      (∀ b : B, γ (b.val,0) = b.val) ∧
      Φ.source = range (doubleSubsetMap B (range (fun z : ↥(B ×ˢ Ico 0 ε) => γ z.val))) ∧
      Φ.target = {z : B × ℝ | |z.2| < ε} ∧
      (∀ (b : B) (side : Bool) (t : ℝ), t ∈ Ico 0 ε →
        Φ (inclusion B side (γ (b.val,t))) = (b,signedNormal side t)) ∧
      ContMDiffOn DoubleModel SignedProductModel ∞ Φ Φ.source ∧
      ContMDiffOn SignedProductModel DoubleModel ∞ Φ.symm Φ.target := by
  have H := W.certificate
  unfold ActualDoubleCertificate at H
  dsimp only at H
  obtain ⟨ε,hε,γ,H,hH,hf,hi,hU,he,hA,hAeq,hK,hT,hG,hc,hinv,hint,hgen,hzero,hrest⟩ := H
  let B := actualBoundary x d n hn
  let M := ActualAuxiliaryDouble x d n hn
  let U := range (fun z : ↥(B ×ˢ Ico 0 ε) => γ z.val)
  let e := collarProductHomeomorph B ε γ H
  let Φ := collarDoublePartialSeam B U ε hU e he b0
  let c := fun p : B => collarDoubleEuclideanSeam B U ε hU e he p (actualBoundaryPartialChart x d n hn p)
  letI := W.atlas
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  letI : IsManifold DoubleModel ∞ M := hA
  have hfcopy : ∀ (b : B) (side : Bool) (t : ℝ), t ∈ Ico 0 ε →
      Φ (inclusion B side (γ (b.val,t))) = (b,signedNormal side t) := by
    intro b side t ht
    let z : BoundedHalfProduct B ε := (b,⟨t,ht⟩)
    have hw : (collarDoubleHomeomorph B U ε hU e he
        (inclusion (boundedHalfBoundary B ε) side z)).val =
        inclusion B side (γ (b.val,t)) := by
      rw [collarDoubleHomeomorph_copy]
      exact congrArg (inclusion B side) (collarProductHomeomorph_readback B ε γ H hH z)
    rw [← hw]
    exact collarDoublePartialSeam_readback B U ε hU e he b0 side z
  refine ⟨ε,hε,γ,Φ,hzero,rfl,boundedSeamForward_range B ε,hfcopy,?_⟩
  apply signedCollar_bismooth_of_chart_readback Φ c (fun b => (hgen b).1)
  intro q hq p hqp
  let Q : range (doubleSubsetMap B U) := ⟨q,hq⟩
  let E := collarDoubleHomeomorph B U ε hU e he
  obtain ⟨side,z,hz⟩ := every_point_on_original_copy (boundedHalfBoundary B ε) (E.symm Q)
  have hqeq : q = inclusion B side (γ (z.1.val,z.2.val)) := by
    have eq := congrArg (fun w => (E w).val) hz
    rw [Homeomorph.apply_symm_apply] at eq
    change (E (inclusion (boundedHalfBoundary B ε) side z)).val = q at eq
    rw [← eq]
    exact (collarDoubleHomeomorph_copy B U ε hU e he side z).trans
      (congrArg (inclusion B side) (collarProductHomeomorph_readback B ε γ H hH z))
  rw [hqeq, hfcopy z.1 side z.2.val z.2.property] at hqp
  change z.1 ∈ (actualBoundaryPartialChart x d n hn p).source at hqp
  rw [hqeq, hfcopy z.1 side z.2.val z.2.property]
  have hh := hc p z.1 side z.2.val z.2.property
  exact ⟨hh.1.mpr hqp,hh.2⟩

#print axioms actualSignedCollar_bismooth_with_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
