import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC02ActualCopyRestrictedCollar
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07OriginalSignedCollarZero
noncomputable section
set_option autoImplicit false
open Set Filter Bundle Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

private theorem restrictedConsumerAtlasClasses {x : TargetSpectralPoint}
    {d : SourceEndpointContracts.SourceWorkingDisk x} {n : ℕ} {hn : 0 < n}
    (W : GC01Data x d n hn) :
    (letI := W.atlas; IsManifold DoubleModel ∞ (ActualAuxiliaryDouble x d n hn)) ∧
    CompactSpace (ActualAuxiliaryDouble x d n hn) ∧ T2Space (ActualAuxiliaryDouble x d n hn) := by
  have H := W.certificate
  unfold ActualDoubleCertificate at H
  dsimp only at H
  obtain ⟨_, _, _, _, _, _, _, _, _, hA, _, hK, hT, _⟩ := H
  exact ⟨hA,hK,hT⟩

/-- Exact product agreement on the full domain of the bismooth restricted
original GC01 collar. The quotient image and its inverse are both explicit. -/
theorem originalCap_exact_with_boundary_zero
    (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (b₀ : actualBoundary x d n hn) {Physical : Type*} (gphysical : Physical) :
    let W := actualGC01Data x d n hn
    let B := actualBoundary x d n hn
    let M := ActualAuxiliaryDouble x d n hn
    letI := W.atlas
    letI := (restrictedConsumerAtlasClasses W).1
    letI := (restrictedConsumerAtlasClasses W).2.1
    letI := (restrictedConsumerAtlasClasses W).2.2
    letI := actualBoundaryChartedSpace x d n hn
    letI := actualBoundary_smoothAtlas x d n hn
    letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
    letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
    letI : CompactSpace B := isCompact_iff_compactSpace.mp (actualBoundary_closed x d n hn).isCompact
    ∃ (C : SignedProductCollarData (M := M) (B := B) DoubleModel BoundaryModel)
      (γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n)
      (hdim : Module.finrank ℝ DoubleCoordinates = 2 ∨ Module.finrank ℝ DoubleCoordinates = 4),
      let D := buildGC02 DoubleModel BoundaryModel hdim (some C) gphysical

      ∃ (C' : SignedProductCollarData (M := M) (B := B) DoubleModel BoundaryModel)
        (hB : FibreTensor (M := B) BoundaryModel),
        (∀ b : B, γ (b.val,0) = b.val) ∧
        C'.radius = C.radius / 2 ∧
        C'.toProduct.source = range (doubleSubsetMap B (range (fun z : ↥(B ×ˢ Ico 0 C'.radius) => γ z.val))) ∧
        C'.toProduct.target = (univ : Set B) ×ˢ Ioo (-C'.radius) C'.radius ∧
        (∀ (b : B) (side : Bool) (t : ℝ), t ∈ Ico 0 C'.radius →
          C'.toProduct (inclusion B side (γ (b.val,t))) = (b,signedNormal side t)) ∧
        (∀ z ∈ C'.toProduct.target, C'.toProduct.symm z =
          inclusion B (if 0 ≤ z.2 then true else false) (γ (z.1.val,|z.2|))) ∧
        IsFiniteChartAssembled BoundaryModel hB ∧
        (∀ q ∈ C'.toProduct.source,
          D.metric q = genericSignedCollarProductPullback DoubleModel BoundaryModel C'.toProduct hB q) ∧
        D.retainedPhysical = gphysical := by
  dsimp only
  let W := actualGC01Data x d n hn
  let B := actualBoundary x d n hn
  let M := ActualAuxiliaryDouble x d n hn
  letI := W.atlas
  letI := (restrictedConsumerAtlasClasses W).1
  letI := (restrictedConsumerAtlasClasses W).2.1
  letI := (restrictedConsumerAtlasClasses W).2.2
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  letI : CompactSpace B := isCompact_iff_compactSpace.mp (actualBoundary_closed x d n hn).isCompact
  obtain ⟨ε,hε,γ,Φ,hzero,hsrc,htar,hread,hsm,hsmi⟩ := actualSignedCollar_bismooth_with_zero W b₀
  let C : SignedProductCollarData (M := M) (B := B) DoubleModel BoundaryModel :=
    ⟨Φ,ε,hε,htar,hsm,hsmi⟩
  have hdim : Module.finrank ℝ DoubleCoordinates = 2 ∨ Module.finrank ℝ DoubleCoordinates = 4 := by
    right
    simp [DoubleCoordinates, Module.finrank_prod]
  let D := buildGC02 DoubleModel BoundaryModel hdim (some C) gphysical

  obtain ⟨C',hB,hrad,hs,ht,hmap,hinv,hfin,hBsm,hBpos,hprod⟩ :=
    GC02Data_collarProduct_on_entire_restriction DoubleModel BoundaryModel gphysical C D
  have hs' : C.toProduct.source = originalDoubleCollarImage B γ C.radius :=
    hsrc.trans (originalDoubleCollarImage_eq_range B γ C.radius).symm
  have ht' : C'.toProduct.target = signedSlab B (C.radius / 2) :=
    ht.trans (signedSlab_eq_product B (C.radius / 2)).symm
  obtain ⟨hrsource,hrforward,hrinv⟩ := originalDoubleCollar_restricted_geometry
    B γ C.radius (C.radius / 2) (by change ε/2 ≤ ε; linarith) C.toProduct C'.toProduct
    hs' hread hs ht' hmap
  refine ⟨C,γ,hdim,C',hB,hzero,hrad,?_,?_,?_,hrinv,hfin,hprod,D.physical_unchanged⟩
  · rw [hrad]
    exact hrsource.trans (originalDoubleCollarImage_eq_range B γ (C.radius / 2))
  · simpa only [hrad] using ht
  · simpa only [hrad] using hrforward

#print axioms originalCap_exact_with_boundary_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
