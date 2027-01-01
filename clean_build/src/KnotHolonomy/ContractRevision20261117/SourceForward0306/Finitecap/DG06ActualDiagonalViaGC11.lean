import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11ActualCapSupplier
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG06ConsumesCanonicalGC11
noncomputable section
set_option autoImplicit false
open Set Filter Bundle Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

private theorem diagonalCapAtlasClasses {x : TargetSpectralPoint}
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
theorem actualCap_diagonal_support_via_GC11Data
    (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (b₀ : actualBoundary x d n hn) {Physical : Type*} (gphysical : Physical) :
    let W := actualGC01Data x d n hn
    let B := actualBoundary x d n hn
    let M := ActualAuxiliaryDouble x d n hn
    letI := W.atlas
    letI := (diagonalCapAtlasClasses W).1
    letI := (diagonalCapAtlasClasses W).2.1
    letI := (diagonalCapAtlasClasses W).2.2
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

        ∃ L : DoubleCoordinates ≃L[ℝ] GC03.Coord 4, ∃ Gen : ActualDoubleGenerator x d n hn → OpenPartialHomeomorph M DoubleCoordinates,
          ProducedGeneratorOrientationLaws x d n hn Gen W.atlas ∧
∃ (i : M → ActualDoubleGenerator x d n hn) (R : M → DoubleCoordinates →L[ℝ] DoubleCoordinates),
            (∀ p,Gen (i p) = W.atlas.chartAt p ∧ (R p = ContinuousLinearMap.id ℝ _ ∨ R p = signedSeamReflection4)) ∧
            GC11Data L D.metric (range (inclusion B true)) (range (actualInteriorInclusion x d n hn))
              C'.toProduct.source (fun y => (C'.toProduct y).2) R (fun p y => actualDoubleGeneratorCalibration x d n hn (i p) (Gen (i p) y)) ∧
            ∀ (K : Set M), IsCompact K → ∀ U : Set (M×M), IsOpen U → (∀ p ∈ K,(p,p) ∈ U) →
    let diag := fun y : M => (y,y)
    let X := diag '' K
    ∃ (A : (p : X) → GC11.ClosedNativePatch DoubleModel D.metric (GC07.ordinaryManifoldChart L p.val.1) p.val.1)
      (B : (p : X) → GC11.ClosedNativePatch DoubleModel D.metric (GC07.ordinaryManifoldChart L p.val.2) p.val.2) (a : Finset X),
      let Z := ⋃ p ∈ a,(A p).carrier ×ˢ (B p).carrier
      X ⊆ interior Z ∧ IsCompact Z ∧ closure Z ⊆ U ∧
      K ⊆ interior (diag ⁻¹' Z) ∧ IsCompact (diag ⁻¹' Z) ∧
      closure (diag ⁻¹' Z) ⊆ diag ⁻¹' U := by
  dsimp only
  let W := actualGC01Data x d n hn
  let B := actualBoundary x d n hn
  let M := ActualAuxiliaryDouble x d n hn
  letI := W.atlas
  letI := (diagonalCapAtlasClasses W).1
  letI := (diagonalCapAtlasClasses W).2.1
  letI := (diagonalCapAtlasClasses W).2.2
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  letI : CompactSpace B := isCompact_iff_compactSpace.mp (actualBoundary_closed x d n hn).isCompact

  have Q := actualCap_GC11Data x d n hn b₀ gphysical
  dsimp only at Q
  obtain ⟨C,γ,hd,C',hB,hzero,rad,src,tar,read,inv,fin,pull,phys,L,Gen,gL,i,R,ref,A⟩ := Q
  exact ⟨C,γ,hd,C',hB,hzero,rad,src,tar,read,inv,fin,pull,phys,L,Gen,gL,i,R,ref,A,
    fun K kc U uo ku => GC11.diagonal_radial_support_from_GC11 A K kc U uo ku⟩
#print axioms actualCap_diagonal_support_via_GC11Data
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
