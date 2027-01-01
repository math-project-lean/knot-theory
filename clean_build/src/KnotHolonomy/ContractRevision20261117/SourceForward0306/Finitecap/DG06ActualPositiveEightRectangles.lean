import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG06CalibratedPhysicalProduct
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11ActualDoubleOrientationWindows
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11ActualCapSignedClosedStar
noncomputable section
set_option autoImplicit false
open Set Filter Bundle Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

def positiveEightData {Y : Type*} [TopologicalSpace Y] [ChartedSpace DoubleCoordinates Y]
    [IsManifold DoubleModel ∞ Y] [CompactSpace Y] [T2Space Y]
    (G : FibreTensor (M:=Y) DoubleModel) (L : DoubleCoordinates ≃L[ℝ] GC03.Coord 4)
    (R : Y → DoubleCoordinates →L[ℝ] DoubleCoordinates) (s : Y → Y → ℝ) : Prop :=
    ∀ (K O : Set (Y × Y)), IsCompact K → IsOpen O → K ⊆ O →
    ∃ (A : (p : K) → GC11.ClosedNativePatch DoubleModel G (GC07.ordinaryManifoldChart L p.val.1) p.val.1)
      (B : (p : K) → GC11.ClosedNativePatch DoubleModel G (GC07.ordinaryManifoldChart L p.val.2) p.val.2) (a : Finset K),
      (∀ p : K,p.val ∈ (A p).inside ×ˢ (B p).inside ∧ (A p).carrier ×ˢ (B p).carrier ⊆ O) ∧
      (let C := ⋃ p ∈ a,(A p).carrier ×ˢ (B p).carrier
       K ⊆ interior C ∧ IsCompact C ∧ closure C ⊆ O) ∧
      ∀ J : Set K, ∀ j ∈ J, let Z := ⋂ p ∈ J,(A p).carrier ×ˢ (B p).carrier
      ∀ x ∈ Z, let f := GC11.productFactorCoordinate L (A j) x.1 (R j.val.1)
               let g := GC11.productFactorCoordinate L (B j) x.2 (R j.val.2)
               let c := fun z : Y × Y => (chartAt DoubleCoordinates j.val.1 z.1,chartAt DoubleCoordinates j.val.2 z.2)
               StarConvex ℝ 0 ((fun z => GC11.productModelEight L (Prod.map f g (c z))) '' Z) ∧
               ∀ z ∈ Z,0 < (fderiv ℝ (Prod.map f g) (c z)).det * (s j.val.1 z.1 * s j.val.2 z.2)
private theorem actualProductChartClasses {x : TargetSpectralPoint}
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
theorem actualCap_positive_eight_rectangles
    (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (b₀ : actualBoundary x d n hn) {Physical : Type*} (gphysical : Physical) :
    let W := actualGC01Data x d n hn
    let B := actualBoundary x d n hn
    let M := ActualAuxiliaryDouble x d n hn
    letI := W.atlas
    letI := (actualProductChartClasses W).1
    letI := (actualProductChartClasses W).2.1
    letI := (actualProductChartClasses W).2.2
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
            positiveEightData D.metric L R (fun p y => actualDoubleGeneratorCalibration x d n hn (i p) (Gen (i p) y)) := by
  dsimp only
  let W := actualGC01Data x d n hn
  let B := actualBoundary x d n hn
  let M := ActualAuxiliaryDouble x d n hn
  letI := W.atlas
  letI := (actualProductChartClasses W).1
  letI := (actualProductChartClasses W).2.1
  letI := (actualProductChartClasses W).2.2
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  letI : CompactSpace B := isCompact_iff_compactSpace.mp (actualBoundary_closed x d n hn).isCompact

  have Q := actualCap_signed_different_centers_closed_star x d n hn b₀ gphysical
  dsimp only at Q
  obtain ⟨C,γ,hd,C',hB,hzero,rad,src,tar,read,inv,fin,pull,phys,L,half⟩ := Q
  let D := buildGC02 DoubleModel BoundaryModel hd (some C) gphysical
  obtain ⟨Gen,gL,gwin⟩ := actualDoubleCalibrationWindows x d n hn
  refine ⟨C,γ,hd,C',hB,hzero,rad,src,tar,read,inv,fin,pull,phys,L,Gen,gL,?_⟩
  classical
  choose i hi V vo vp vs R rr rc using gwin
  refine ⟨i,R,fun p => ⟨hi p,rr p⟩,?_⟩
  intro K O kc oo ko
  exact GC11.eight_calibrated_physical_support D.metric D.metric_smooth D.metric_symm D.metric_pos
    L K O kc oo ko V vo vp R _ rc
#print axioms actualCap_positive_eight_rectangles
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
