import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06GenuineClosedCapCofinal
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11OriginalCapNoExtraPoint
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG06OrderedChartReadback
noncomputable section
set_option autoImplicit false
open Set Filter Bundle Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

private theorem pd06PhysicalAtlasClasses {x : TargetSpectralPoint}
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
theorem actualCap_positiveCofinalClass
    (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    {Physical : Type*} (gphysical : Physical) :
    let W := actualGC01Data x d n hn
    let B := actualBoundary x d n hn
    let M := ActualAuxiliaryDouble x d n hn
    letI := W.atlas
    letI := (pd06PhysicalAtlasClasses W).1
    letI := (pd06PhysicalAtlasClasses W).2.1
    letI := (pd06PhysicalAtlasClasses W).2.2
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
          ∃ gL : ProducedGeneratorOrientationLaws x d n hn Gen W.atlas,
∃ (i : M → ActualDoubleGenerator x d n hn) (R : M → DoubleCoordinates →L[ℝ] DoubleCoordinates),
            (∀ p,Gen (i p) = W.atlas.chartAt p ∧ (R p = ContinuousLinearMap.id ℝ _ ∨ R p = signedSeamReflection4)) ∧
            let F := range (inclusion B true)
            let a := fun p : M => PD05.convertChartModel tangentNormalSplit4.symm
              (PD05.signedNativePointChart (Gen (i p)) (actualDoubleGeneratorCalibration x d n hn (i p) (Gen (i p) p)) (gL.2.1 _ _))
            ∃ (ac : ∀ p,p ∈ (a p).source) (z : PD05.supportH 4 F),
              PD05.positiveReadback 4 (PD05.trueFourPointOrientation a ac) z ∧
              ∀ (K : Set M) (kf : K ⊆ F), PD05.positiveReadback 4 (PD05.trueFourPointOrientation a ac) (PD05.supportRestriction 4 kf z) ∧
                ∀ (C : PD06.FourHull a) (kc : K ⊆ C.carrier) (cf : C.carrier ⊆ F),
                  PD05.supportRestriction 4 kf z = C.onSubset ac kc := by
  dsimp only
  let W := actualGC01Data x d n hn
  let B := actualBoundary x d n hn
  let M := ActualAuxiliaryDouble x d n hn
  letI := W.atlas
  letI := (pd06PhysicalAtlasClasses W).1
  letI := (pd06PhysicalAtlasClasses W).2.1
  letI := (pd06PhysicalAtlasClasses W).2.2
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  letI : CompactSpace B := isCompact_iff_compactSpace.mp (actualBoundary_closed x d n hn).isCompact
  have W0 := actualCap_GC11_no_boundary_premise x d n hn gphysical
  dsimp only at W0
  obtain ⟨C,γ,hd,C',hB,h0,rad,src,tar,read,inv,fin,pull,phys,L,Gen,gL,i,R,hR,core,_⟩ := W0
  let D := buildGC02 DoubleModel BoundaryModel hd (some C) gphysical
  refine ⟨C,γ,hd,C',hB,h0,rad,src,tar,read,inv,fin,pull,phys,L,Gen,gL,i,R,hR,?_⟩
  have rn (p : M) : (R p).det ≠ 0 := by
    rcases (hR p).2 with eq|eq
    · rw [eq]; simp [ContinuousLinearMap.det]
    · rw [eq]; change signedSeamReflection4.toLinearMap.det ≠ 0; rw [signedSeamReflection4_det]; norm_num
  exact ⟨_,PD06.actual_GC11_four_cofinal_on_closed_clip x d n hn Gen gL i (fun p => (hR p).1)
    core D.metric_smooth D.metric_symm D.metric_pos rn (isCompact_range (inclusion_continuous B true)).isClosed⟩
#print axioms actualCap_positiveCofinalClass
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
