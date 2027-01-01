import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC02ActualCopyRestrictedCollar
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07OriginalSignedCollarZero
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07GlobalNativeCover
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
theorem originalCap_finite_native_cover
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
        D.retainedPhysical = gphysical ∧
        let F := range (inclusion B true)
        let U := range (actualInteriorInclusion x d n hn)
        ∃ (L : DoubleCoordinates ≃L[ℝ] GC03.Coord 4) (S : F → Set M) (a : Finset F),
          (∀ p : F, GC07.IsNativeBallAt DoubleModel D.metric (GC07.ordinaryManifoldChart L p.val) p.val (S p) ∧
            IsOpen (S p) ∧ p.val ∈ S p ∧ (p.val ∈ U → closure (S p) ⊆ U) ∧
            (p.val ∉ U → closure (S p) ⊆ C'.toProduct.source ∩
             (fun y => (C'.toProduct y).1) ⁻¹' (chartAt BoundaryCoordinates (C'.toProduct p.val).1).source)) ∧
          F ⊆ ⋃ p ∈ a, S p ∧
          ∀ j : Set F, j.Nonempty → GC07.GeodesicBallLaws (m:=4) DoubleModel D.metric (⋂ p ∈ j, S p) := by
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
  classical
  obtain ⟨C,γ,hd,C',hB,hzero,rad,src,tar,read,inv,fin,pull,phys⟩ :=
    originalCap_exact_with_boundary_zero x d n hn b₀ gphysical
  refine ⟨C,γ,hd,C',hB,hzero,rad,src,tar,read,inv,fin,pull,phys,?_⟩
  let D := buildGC02 DoubleModel BoundaryModel hd (some C) gphysical
  let F : Set M := range (inclusion B true)
  let U : Set M := range (actualInteriorInclusion x d n hn)
  let L : DoubleCoordinates ≃L[ℝ] GC03.Coord 4 := ContinuousLinearEquiv.ofFinrankEq (by simp [DoubleCoordinates,GC03.Coord,Module.finrank_prod])
  let slab := fun p : F => C'.toProduct.source ∩ (fun y => (C'.toProduct y).1) ⁻¹'
    (chartAt BoundaryCoordinates (C'.toProduct p.val).1).source
  let dom := fun p : F => if p.val ∈ U then U else slab p
  have closedF : IsCompact F := isCompact_range (inclusion_continuous B true)
  have oU : IsOpen U := actualInteriorInclusion_open_range x d n hn
  have opens (p : F) : IsOpen (dom p) := by
    dsimp [dom]; split
    · exact oU
    · exact C'.toProduct.continuousOn_toFun.fst.isOpen_inter_preimage C'.toProduct.open_source (chartAt BoundaryCoordinates _).open_source
  have centers (p : F) : p.val ∈ dom p := by
    dsimp [dom]; split <;> rename_i h
    · exact h
    · obtain ⟨z,eq⟩ := p.property
      have zb : z ∈ B := by
        intro nB
        exact h ⟨⟨z,nB⟩,eq⟩
      let b : B := ⟨z,zb⟩
      have ht : (b,(0:ℝ)) ∈ C'.toProduct.target := by
        rw [tar]
        exact ⟨mem_univ _,by simpa using C'.radius_pos, C'.radius_pos⟩
      have ez : C'.toProduct.symm (b,0) = inclusion B true z := by simpa only [le_refl,if_true,abs_zero,hzero b] using inv (b,0) ht
      exact ⟨(ez.trans eq) ▸ C'.toProduct.map_target ht,mem_chart_source BoundaryCoordinates (C'.toProduct p.val).1⟩
  obtain ⟨S,a,balls,cover,inter⟩ := GC07.finite_global_native_cover DoubleModel D.metric D.metric_smooth
    D.metric_symm D.metric_pos F closedF (fun p => GC07.ordinaryManifoldChart L p.val)
    (fun p => GC07.ordinaryManifoldChart_center L p.val) dom opens centers
  refine ⟨L,S,a,?_,cover,inter⟩
  intro p
  refine ⟨(balls p).1,(balls p).2.1,(balls p).2.2.1,?_,?_⟩
  · intro h; change p.val ∈ U at h; simpa only [dom,if_pos h] using (balls p).2.2.2
  · intro h; change p.val ∉ U at h; simpa only [dom,if_neg h,slab] using (balls p).2.2.2
#print axioms originalCap_finite_native_cover
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
