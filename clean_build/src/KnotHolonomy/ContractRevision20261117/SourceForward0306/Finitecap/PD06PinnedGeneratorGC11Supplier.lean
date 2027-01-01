import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11OriginalCapNoExtraPoint
noncomputable section
set_option autoImplicit false
open Set Filter Bundle Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

private theorem pinnedDoubleCalibrationWindows (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (W : GC01Data x d n hn)
    (G : ActualDoubleGenerator x d n hn → OpenPartialHomeomorph (ActualAuxiliaryDouble x d n hn) DoubleCoordinates)
    (H : ProducedGeneratorOrientationLaws x d n hn G W.atlas) :
    let M := ActualAuxiliaryDouble x d n hn
    ∀ p : M, ∃ i : ActualDoubleGenerator x d n hn, G i = W.atlas.chartAt p ∧
        ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ (G i).source ∧
        ∃ R : DoubleCoordinates →L[ℝ] DoubleCoordinates, (R = ContinuousLinearMap.id ℝ _ ∨ R = signedSeamReflection4) ∧
          ∀ y ∈ U,0 < R.det * actualDoubleGeneratorCalibration x d n hn i (G i y) := by
  intro M
  obtain ⟨⟨J,hJ⟩,sq,loc,_⟩ := H
  intro p
  let i := J p
  let c := W.atlas.chartAt p
  have hp : p ∈ c.source := W.atlas.mem_chart_source p
  have h1 : c p ∈ c.target := c.map_source hp
  have he := hJ p
  have loc' : ∀ᶠ v in 𝓝 (c p),actualDoubleGeneratorCalibration x d n hn i v =
      actualDoubleGeneratorCalibration x d n hn i (c p) := by
    apply loc
    rw [he]; exact h1
  obtain ⟨V,hV,vo,pV⟩ := mem_nhds_iff.mp loc'
  let U := c.source ∩ c ⁻¹' V
  have uo : IsOpen U := c.continuousOn.isOpen_inter_preimage c.open_source vo
  refine ⟨i,he,U,uo,⟨hp,pV⟩,?_,?_⟩
  · rw [he]; exact inter_subset_left
  · let a := actualDoubleGeneratorCalibration x d n hn i (c p)
    have a2 : a^2 = 1 := sq _ _
    by_cases a0 : 0 < a
    · refine ⟨ContinuousLinearMap.id ℝ _,Or.inl rfl,?_⟩
      intro y hy
      rw [he,hV hy.2]
      simpa [ContinuousLinearMap.det] using a0
    · refine ⟨signedSeamReflection4,Or.inr rfl,?_⟩
      intro y hy
      rw [he,hV hy.2]
      change 0 < signedSeamReflection4.toLinearMap.det * a
      rw [signedSeamReflection4_det]; nlinarith

private theorem pinnedGC11PhysicalAtlasClasses {x : TargetSpectralPoint}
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
theorem actualCap_pinnedGeneratorGC11Data
    (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    {Physical : Type*} (gphysical : Physical)
    (Gen : ActualDoubleGenerator x d n hn → OpenPartialHomeomorph (ActualAuxiliaryDouble x d n hn) DoubleCoordinates)
    (gL : ProducedGeneratorOrientationLaws x d n hn Gen (actualGC01Data x d n hn).atlas) :
    let W := actualGC01Data x d n hn
    let B := actualBoundary x d n hn
    let M := ActualAuxiliaryDouble x d n hn
    letI := W.atlas
    letI := (pinnedGC11PhysicalAtlasClasses W).1
    letI := (pinnedGC11PhysicalAtlasClasses W).2.1
    letI := (pinnedGC11PhysicalAtlasClasses W).2.2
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
∃ (i : M → ActualDoubleGenerator x d n hn) (R : M → DoubleCoordinates →L[ℝ] DoubleCoordinates),
            (∀ p,Gen (i p) = W.atlas.chartAt p ∧ (R p = ContinuousLinearMap.id ℝ _ ∨ R p = signedSeamReflection4)) ∧
            GC11Data L D.metric (range (inclusion B true)) (range (actualInteriorInclusion x d n hn))
              C'.toProduct.source (fun y => (C'.toProduct y).2) R (fun p y => actualDoubleGeneratorCalibration x d n hn (i p) (Gen (i p) y)) := by
  dsimp only
  let W := actualGC01Data x d n hn
  let B := actualBoundary x d n hn
  let M := ActualAuxiliaryDouble x d n hn
  letI := W.atlas
  letI := (pinnedGC11PhysicalAtlasClasses W).1
  letI := (pinnedGC11PhysicalAtlasClasses W).2.1
  letI := (pinnedGC11PhysicalAtlasClasses W).2.2
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  letI : CompactSpace B := isCompact_iff_compactSpace.mp (actualBoundary_closed x d n hn).isCompact

  have Z := originalCap_full_clipped_cover x d n hn (GC11.originalBoundaryAxisPoint x d n hn) gphysical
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
  have gwin := pinnedDoubleCalibrationWindows x d n hn W Gen gL
  classical
  choose i hi V vo vp vs R rr rc using gwin
  refine ⟨C,γ,hd,C',hB,hzero,rad,src,tar,read,inv,fin,pull,phys,L,i,R,fun p => ⟨hi p,rr p⟩,?_⟩
  exact GC11.buildGC11 L D.metric D.metric_smooth D.metric_symm D.metric_pos A
    (by omega) V vo vp R _ rc
#print axioms actualCap_pinnedGeneratorGC11Data
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
