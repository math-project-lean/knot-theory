import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11SignedClosedIntersections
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

def signedClosedStarCover {Y : Type*} [TopologicalSpace Y] [ChartedSpace DoubleCoordinates Y]
    [IsManifold DoubleModel ∞ Y] [CompactSpace Y] [T2Space Y]
    (G : FibreTensor (M:=Y) DoubleModel) (L : DoubleCoordinates ≃L[ℝ] GC03.Coord 4) (F N : Set Y) : Prop :=
  ∀ (K : Set Y), IsCompact K → K ⊆ F → ∀ U : K → Set Y, (∀ p,IsOpen (U p)) → (∀ p : K,p.val ∈ U p) →
    ∃ (P : (p : K) → GC11.ClosedNativePatch DoubleModel G (GC07.ordinaryManifoldChart L p.val) p.val) (a : Finset K),
      (∀ p : K,p.val ∈ (P p).inside ∧ (P p).carrier ⊆ U p) ∧
      K ⊆ interior (⋃ p ∈ a,(P p).carrier) ∧ IsCompact (⋃ p ∈ a,(P p).carrier) ∧
      ∀ T : Set Y, T = F ∨ T = N → ∀ J : Set K, ∀ j ∈ J, ∀ q ∈ (⋂ i ∈ J,(P i).carrier) ∩ T,
        StarConvex ℝ 0 ((P j).coord q '' ((⋂ i ∈ J,(P i).carrier) ∩ T))
private theorem signedClosedStarAtlasClasses {x : TargetSpectralPoint}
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
theorem actualCap_signed_different_centers_closed_star
    (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (b₀ : actualBoundary x d n hn) {Physical : Type*} (gphysical : Physical) :
    let W := actualGC01Data x d n hn
    let B := actualBoundary x d n hn
    let M := ActualAuxiliaryDouble x d n hn
    letI := W.atlas
    letI := (signedClosedStarAtlasClasses W).1
    letI := (signedClosedStarAtlasClasses W).2.1
    letI := (signedClosedStarAtlasClasses W).2.2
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

        ∃ L : DoubleCoordinates ≃L[ℝ] GC03.Coord 4, signedClosedStarCover D.metric L (range (inclusion B true)) (range (actualInteriorInclusion x d n hn)) := by
  dsimp only
  let W := actualGC01Data x d n hn
  let B := actualBoundary x d n hn
  let M := ActualAuxiliaryDouble x d n hn
  letI := W.atlas
  letI := (signedClosedStarAtlasClasses W).1
  letI := (signedClosedStarAtlasClasses W).2.1
  letI := (signedClosedStarAtlasClasses W).2.2
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  letI : CompactSpace B := isCompact_iff_compactSpace.mp (actualBoundary_closed x d n hn).isCompact

  have Z := originalCap_full_clipped_cover x d n hn b₀ gphysical
  dsimp only at Z
  obtain ⟨C,γ,hd,C',hB,hzero,rad,src,tar,read,inv,fin,pull,phys,L,S,a,balls,cover,inter⟩ := Z
  let D := buildGC02 DoubleModel BoundaryModel hd (some C) gphysical
  let F := range (inclusion B true)
  let U := range (actualInteriorInclusion x d n hn)
  have uf : U ⊆ F := by rintro _ ⟨z,rfl⟩; exact ⟨z.val,rfl⟩
  let A : GC07Data DoubleModel 4 D.metric F U C'.toProduct.source (fun y => (C'.toProduct y).2) :=
    ⟨a,S,fun p => ⟨_,(balls p).1⟩,fun p => (balls p).2.1,fun p => (balls p).2.2.1,
      fun p => (balls p).2.2.2.1,fun p hp q hq => ((balls p).2.2.2.2 hp hq).1,cover,uf.trans cover,
      fun j hj => ⟨(inter j hj).1,(inter j hj).2.1,(inter j hj).2.2.1⟩,
      fun j p hp => (inter j ⟨p,hp⟩).2.2.2 p hp⟩
  refine ⟨C,γ,hd,C',hB,hzero,rad,src,tar,read,inv,fin,pull,phys,L,?_⟩
  intro K hK kf
  exact GC11.different_centers_signed_closed_star DoubleModel D.metric D.metric_smooth D.metric_symm D.metric_pos A
    K hK kf (fun p => GC07.ordinaryManifoldChart L p.val) (fun p => GC07.ordinaryManifoldChart_center L p.val)
#print axioms actualCap_signed_different_centers_closed_star
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
