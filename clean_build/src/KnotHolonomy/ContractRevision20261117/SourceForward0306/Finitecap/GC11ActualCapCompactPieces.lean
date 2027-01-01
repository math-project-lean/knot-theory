import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11CompactNativeRefinement
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07OriginalSignedCollarZero
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07OrdinaryManifoldChart
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07ExactCapZeroCollarMetric
noncomputable section
set_option autoImplicit false
open Set Filter Bundle Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

private theorem cofinalAtlasClasses {x : TargetSpectralPoint}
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
theorem actualCap_cofinal_pieces
    (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (b₀ : actualBoundary x d n hn) {Physical : Type*} (gphysical : Physical) :
    let W := actualGC01Data x d n hn
    let B := actualBoundary x d n hn
    let M := ActualAuxiliaryDouble x d n hn
    letI := W.atlas
    letI := (cofinalAtlasClasses W).1
    letI := (cofinalAtlasClasses W).2.1
    letI := (cofinalAtlasClasses W).2.2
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
        D.retainedPhysical = gphysical ∧
        ∃ L : DoubleCoordinates ≃L[ℝ] GC03.Coord 4,
          ∀ (K U : Set M), IsCompact K → IsOpen U → K ⊆ U →
          ∃ (s : K → Set M) (a : Finset K),
            (∀ p : K, GC07.IsNativeBallAt DoubleModel D.metric (GC07.ordinaryManifoldChart L p.val) p.val (s p) ∧
              IsOpen (s p) ∧ p.val ∈ s p ∧ closure (s p) ⊆ U) ∧
            K ⊆ interior (GC11.hull s a) ∧ IsCompact (GC11.hull s a) ∧
            closure (GC11.hull s a) ⊆ U ∧
            ∀ J : Set K, J.Nonempty → GC07.GeodesicBallLaws (m:=4) DoubleModel D.metric (⋂ p ∈ J,s p) := by
  dsimp only
  let W := actualGC01Data x d n hn
  let B := actualBoundary x d n hn
  let M := ActualAuxiliaryDouble x d n hn
  letI := W.atlas
  letI := (cofinalAtlasClasses W).1
  letI := (cofinalAtlasClasses W).2.1
  letI := (cofinalAtlasClasses W).2.2
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  letI : CompactSpace B := isCompact_iff_compactSpace.mp (actualBoundary_closed x d n hn).isCompact
  classical
  obtain ⟨C,γ,hd,C',hB,hzero,rad,src,tar,read,inv,fin,pull,phys⟩ :=
    originalCap_exact_with_boundary_zero x d n hn b₀ gphysical
  refine ⟨C,γ,hd,C',hB,hzero,rad,src,tar,read,inv,fin,pull,phys,?_⟩
  let D := buildGC02 DoubleModel BoundaryModel hd (some C) gphysical
  let L : DoubleCoordinates ≃L[ℝ] GC03.Coord 4 := ContinuousLinearEquiv.ofFinrankEq (by simp [DoubleCoordinates,GC03.Coord,Module.finrank_prod])
  refine ⟨L,?_⟩
  intro K U hK hU hKU
  obtain ⟨s,a,v,w,balls,_,inside,cc,sub,inter⟩ := GC11.common_native_refinement DoubleModel D.metric
    D.metric_smooth D.metric_symm D.metric_pos hK hU hKU (fun p => GC07.ordinaryManifoldChart L p.val)
    (fun p => GC07.ordinaryManifoldChart_center L p.val)
    (fun _ : Unit => (univ : Set M)) (fun _ : Unit => (univ : Set M)) (fun _ => isOpen_univ) (fun _ => isOpen_univ)
    (fun _ _ => mem_iUnion.mpr ⟨(),mem_univ _⟩) (fun _ _ => mem_iUnion.mpr ⟨(),mem_univ _⟩)
  exact ⟨s,a,fun p => ⟨(balls p).1,(balls p).2.1,(balls p).2.2.1,fun _ h => ((balls p).2.2.2 h).1.1⟩,inside,cc,sub,inter⟩
#print axioms actualCap_cofinal_pieces
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
