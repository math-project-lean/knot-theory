import P013SameWitnessGeometry
import P013ActualPrismTransfer
import P013SelectedChartTransport

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

open Set Filter Function Manifold Topology Bundle CategoryTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open GC12 GC01 GC02 GC03 GC04 GC05 GC06 GC07 P013SmoothPrism P013Actual
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SphereIntegration

private theorem sameWitnessSmoothAtlasClasses {x : TargetSpectralPoint}
    {d : SourceWorkingDisk x} {n : ℕ} {hn : 0<n} (G : GC01Data x d n hn) :
    (letI := G.atlas; IsManifold DoubleModel ∞ (ActualAuxiliaryDouble x d n hn)) ∧
    CompactSpace (ActualAuxiliaryDouble x d n hn) ∧
    T2Space (ActualAuxiliaryDouble x d n hn) := by
  have H := G.certificate
  unfold ActualDoubleCertificate at H
  dsimp only at H
  obtain ⟨_,_,_,_,_,_,_,_,_,hA,_,hK,hT,_⟩ := H
  exact ⟨hA,hK,hT⟩

/-- The single original geometric witness has the exact smooth prism in both
its clipped and selected presentations. The boundary branch retains its
original normal arc, collar height, fixed point and face-preserving homotopy. -/
theorem actualAD04_sameWitnessSmooth
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (gphysical : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega) :
    let G := actualGC01Data x d n hn
    let B := actualBoundary x d n hn
    let M := ActualAuxiliaryDouble x d n hn
    letI := G.atlas
    letI := (sameWitnessSmoothAtlasClasses G).1
    letI := (sameWitnessSmoothAtlasClasses G).2.1
    letI := (sameWitnessSmoothAtlasClasses G).2.2
    letI := actualBoundaryChartedSpace x d n hn
    letI := actualBoundary_smoothAtlas x d n hn
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
    letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
    letI : CompactSpace B := isCompact_iff_compactSpace.mp (actualBoundary_closed x d n hn).isCompact
    let F := range (inclusion B true)
    let U := range (actualInteriorInclusion x d n hn)
    ∃ (C : SignedProductCollarData (M:=M) (B:=B) DoubleModel BoundaryModel)
      (hdim : Module.finrank ℝ DoubleCoordinates = 2 ∨ Module.finrank ℝ DoubleCoordinates = 4)
      (C' : SignedProductCollarData (M:=M) (B:=B) DoubleModel BoundaryModel)
      (L₄ : DoubleCoordinates ≃L[ℝ] Coord 4) (S : F → Set M) (a : Finset F),
      let D := buildGC02 DoubleModel BoundaryModel hdim (some C) gphysical
      let Q : ↥a → Set F := fun i => Subtype.val ⁻¹' S i.val
      D.retainedPhysical = gphysical ∧
      ((∀ i, IsOpen (Q i)) ∧ (univ : Set F) ⊆ ⋃ i : ↥a, Q i) ∧
      (∀ (J : Set F), J.Nonempty → ∀ (hJa : J ⊆ (↑a : Set F))
        (p₀ : F), p₀ ∈ J → p₀.val ∈ U →
        let W := (⋂ p ∈ J,S p) ∩ F
        W.Nonempty →
        ∃ (b : ↥W) (H : (ContinuousMap.id ↥W).Homotopy (ContinuousMap.const ↥W b)),
          W ⊆ U ∧ ({y : ↥W | y.val ∈ F \ U} : Set ↥W) = ∅ ∧
          (∀ t : unitInterval, H (t,b) = b) ∧
          ChartPrismExtension (𝓡∂ 4) (clippedIntoCap x d n hn S J) H.toContinuousMap ∧
          ChartPrismExtension (𝓡∂ 4) (DR03.localIntoCap x d n hn S a J).hom
            (actualSelectedIntersectionConjugateH x d n hn S a J hJa b H).toContinuousMap) ∧
      (∀ (J : Set F), J.Nonempty → ∀ (hJa : J ⊆ (↑a : Set F)),
        (∀ p ∈ J,p.val ∉ U) →
        let W := (⋂ p ∈ J,S p) ∩ F
        W.Nonempty →
        ∃ (x₀ b : ↥W) (H : (ContinuousMap.id ↥W).Homotopy (ContinuousMap.const ↥W b))
          (A : M × ℝ → M) (N : Set (M × ℝ)),
          b.val = prZero1102 C'.toProduct x₀.val ∧ b.val ∈ F \ U ∧
          (∀ q : unitInterval × ↥W,(H q).val = A (q.2.val,q.1.val)) ∧
          IsOpen N ∧ (∀ q : unitInterval × ↥W,(q.2.val,q.1.val) ∈ N) ∧
          ContMDiffOn (DoubleModel.prod 𝓘(ℝ,ℝ)) DoubleModel ∞ A N ∧
          (∀ q : unitInterval × ↥W,
            (C'.toProduct (H q).val).2 = (1-q.1.val)*(C'.toProduct q.2.val).2) ∧
          (∀ q : unitInterval × ↥W,q.2.val ∈ F \ U → (H q).val ∈ F \ U) ∧
          (∀ t : unitInterval,H (t,b) = b) ∧
          ChartPrismExtension (𝓡∂ 4) (clippedIntoCap x d n hn S J) H.toContinuousMap ∧
          ChartPrismExtension (𝓡∂ 4) (DR03.localIntoCap x d n hn S a J).hom
            (actualSelectedIntersectionConjugateH x d n hn S a J hJa b H).toContinuousMap) := by
  let G := actualGC01Data x d n hn
  let B := actualBoundary x d n hn
  let M := ActualAuxiliaryDouble x d n hn
  letI := G.atlas
  letI := (sameWitnessSmoothAtlasClasses G).1
  letI := (sameWitnessSmoothAtlasClasses G).2.1
  letI := (sameWitnessSmoothAtlasClasses G).2.2
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  letI : CompactSpace B := isCompact_iff_compactSpace.mp (actualBoundary_closed x d n hn).isCompact
  have h := actualAD04_sameWitnessGeometry x d n hn gphysical
  dsimp only at h ⊢
  obtain ⟨C,hd,C',L₄,S,a,phys,hrel,hi,hb⟩ := h
  refine ⟨C,hd,C',L₄,S,a,phys,hrel,?_,?_⟩
  · intro J hJ hJa p₀ hp₀ hpU hW
    obtain ⟨b,H,hWU,hFaceEmpty,hfix,he⟩ := hi J hJ hJa p₀ hp₀ hpU hW
    exact ⟨b,H,hWU,hFaceEmpty,hfix,he,selectedChartExtension x d n hn S a J hJa b H he⟩
  · intro J hJ hJa hboundary hW
    obtain ⟨x₀,b,H,A,N,hbzero,hb,hArc,hN,hNW,hSmooth,hheight,hH,hfix⟩ :=
      hb J hJ hJa hboundary hW
    let F : Set M := range (inclusion B true)
    let W : Set M := (⋂ p ∈ J,S p) ∩ F
    have hFirst (w : ↥W) : inclusion B true (projection B w.val) = w.val := by
      obtain ⟨u,hu⟩ := w.property.2
      rw [← hu]
      rfl
    have he : ChartPrismExtension (𝓡∂ 4) (clippedIntoCap x d n hn S J) H.toContinuousMap := by
      apply actualChartPrismExtension x d n hn (clippedIntoCap x d n hn S J)
        H.toContinuousMap A N hN
      · intro q
        change (inclusion B true (projection B q.2.val),q.1.val) ∈ N
        rw [hFirst q.2]
        exact hNW q
      · exact hSmooth
      · intro q
        change A (inclusion B true (projection B q.2.val),q.1.val) =
          inclusion B true (projection B (H q).val)
        rw [hFirst q.2,hFirst (H q)]
        exact (hArc q).symm
    exact ⟨x₀,b,H,A,N,hbzero,hb,hArc,hN,hNW,hSmooth,hheight,hH,hfix,he,
      selectedChartExtension x d n hn S a J hJa b H he⟩

#print axioms actualAD04_sameWitnessSmooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306
