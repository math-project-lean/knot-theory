import P013SameWitnessSmooth
import P013LocalLaws
import P013SameWitnessPairReadback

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
open GC12 GC01 GC02 GC03 GC04 GC05 GC06 GC07 P013SmoothPrism P013Actual SC20Actual
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SphereIntegration

private theorem ad04CanonicalAtlasClasses {x : TargetSpectralPoint}
    {d : SourceWorkingDisk x} {n : ℕ} {hn : 0<n} (G : GC01Data x d n hn) :
    (letI := G.atlas; IsManifold DoubleModel ∞ (ActualAuxiliaryDouble x d n hn)) ∧
    CompactSpace (ActualAuxiliaryDouble x d n hn) ∧
    T2Space (ActualAuxiliaryDouble x d n hn) := by
  have H := G.certificate
  unfold ActualDoubleCertificate at H
  dsimp only at H
  obtain ⟨_,_,_,_,_,_,_,_,_,hA,_,hK,hT,_⟩ := H
  exact ⟨hA,hK,hT⟩

/-- C0306-260. The original GC12 cover and original local homotopies carry
the ordinary and fixed SC20 admissible prisms together. Interior intersections
retain their constant endpoint. Boundary intersections contract at the actual
relative quotient because that same endpoint lies in the same relative face.

The two presentations are the literal clipped carrier and its original selected
intersection transport. No extra chart-extension assumption is part of the data. -/
structure AD04Data
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (gphysical : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega) : Prop where
  sameWitness :
    let G := actualGC01Data x d n hn
    let B := actualBoundary x d n hn
    let M := ActualAuxiliaryDouble x d n hn
    letI := G.atlas
    letI := (ad04CanonicalAtlasClasses G).1
    letI := (ad04CanonicalAtlasClasses G).2.1
    letI := (ad04CanonicalAtlasClasses G).2.2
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
          W ⊆ U ∧ (clippedFace x d n hn S J : Set ↥W) = ∅ ∧
          (∀ t : unitInterval, H (t,b) = b) ∧
          ∃ hH : ∀ q : unitInterval × ↥W,
            q.2.val ∈ F \ U → (H q).val ∈ F \ U,
            P013Local.Certificate x d n hn (clippedFace x d n hn S J)
              (clippedIntoCap x d n hn S J) b H (clippedFaceLaw x d n hn S J b H hH) ∧
            P013Local.Certificate x d n hn (selectedFace x d n hn S a J)
              (DR03.localIntoCap x d n hn S a J).hom
              (actualSelectedIntersectionCarrierHomeomorph x d n hn S a J hJa b)
              (actualSelectedIntersectionConjugateH x d n hn S a J hJa b H)
              (selectedFaceLaw x d n hn S a J hJa b H hH)) ∧
      (∀ (J : Set F), J.Nonempty → ∀ (hJa : J ⊆ (↑a : Set F)),
        (∀ p ∈ J,p.val ∉ U) →
        let W := (⋂ p ∈ J,S p) ∩ F
        W.Nonempty →
        ∃ (x₀ b : ↥W) (H : (ContinuousMap.id ↥W).Homotopy (ContinuousMap.const ↥W b))
          (hb : b.val ∈ F \ U)
          (hH : ∀ q : unitInterval × ↥W, q.2.val ∈ F \ U → (H q).val ∈ F \ U),
          b.val = prZero1102 C'.toProduct x₀.val ∧
          (∀ q : unitInterval × ↥W,
            (C'.toProduct (H q).val).2 = (1-q.1.val)*(C'.toProduct q.2.val).2) ∧
          (∀ t : unitInterval,H (t,b) = b) ∧
          P013Local.BoundaryCertificate x d n hn (clippedFace x d n hn S J)
            (clippedIntoCap x d n hn S J) b H (clippedFaceLaw x d n hn S J b H hH) hb ∧
          P013Local.BoundaryCertificate x d n hn (selectedFace x d n hn S a J)
            (DR03.localIntoCap x d n hn S a J).hom
            (actualSelectedIntersectionCarrierHomeomorph x d n hn S a J hJa b)
            (actualSelectedIntersectionConjugateH x d n hn S a J hJa b H)
            (selectedFaceLaw x d n hn S a J hJa b H hH) (by exact hb))
  original_quotient :
    SSet.chainComplexMap (filledSmoothBoundaryInclusion x d n hn).right rationalCoeff ≫
      (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).chainComplexπ rationalCoeff =
    (filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff ≫
      (SC20.actual.carrier x d n hn).relativeComparison

namespace AD04Data

/-- The actual original producer. The geometric witness is selected once;
both ordinary and admissible certificates use the original b and H from it. -/
theorem actual
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (gphysical : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega) :
    AD04Data x d n hn gphysical where
  sameWitness := by
    let G := actualGC01Data x d n hn
    let B := actualBoundary x d n hn
    let M := ActualAuxiliaryDouble x d n hn
    letI := G.atlas
    letI := (ad04CanonicalAtlasClasses G).1
    letI := (ad04CanonicalAtlasClasses G).2.1
    letI := (ad04CanonicalAtlasClasses G).2.2
    letI := actualBoundaryChartedSpace x d n hn
    letI := actualBoundary_smoothAtlas x d n hn
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
    letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
    letI : CompactSpace B := isCompact_iff_compactSpace.mp (actualBoundary_closed x d n hn).isCompact
    have h := actualAD04_sameWitnessSmooth x d n hn gphysical
    dsimp only at h ⊢
    obtain ⟨C,hd,C',L₄,S,a,phys,hrel,hi,hb⟩ := h
    refine ⟨C,hd,C',L₄,S,a,phys,hrel,?_,?_⟩
    · intro J hJ hJa p₀ hp₀ hpU hW
      obtain ⟨b,H,hWU,hEmpty,hfix,he,he'⟩ := hi J hJ hJa p₀ hp₀ hpU hW
      have hH : ∀ q : unitInterval × ↥((⋂ p ∈ J,S p) ∩ range (inclusion B true)),
          q.2.val ∈ range (inclusion B true) \ range (actualInteriorInclusion x d n hn) →
            (H q).val ∈ range (inclusion B true) \ range (actualInteriorInclusion x d n hn) := by
        intro q hq
        have hq' : q.2 ∈ ({y | y.val ∈ range (inclusion B true) \
            range (actualInteriorInclusion x d n hn)} : Set ↥((⋂ p ∈ J,S p) ∩ range (inclusion B true))) := hq
        rw [hEmpty] at hq'
        exact False.elim hq'
      exact ⟨b,H,hWU,hEmpty,hfix,hH,
        P013Local.certificate x d n hn (clippedFace x d n hn S J)
          (clippedIntoCap x d n hn S J) b H (clippedFaceLaw x d n hn S J b H hH) he,
        P013Local.certificate x d n hn (selectedFace x d n hn S a J)
          (DR03.localIntoCap x d n hn S a J).hom
          (actualSelectedIntersectionCarrierHomeomorph x d n hn S a J hJa b)
          (actualSelectedIntersectionConjugateH x d n hn S a J hJa b H)
          (selectedFaceLaw x d n hn S a J hJa b H hH) he'⟩
    · intro J hJ hJa hboundary hW
      obtain ⟨x₀,b,H,A,N,hbzero,hb,hArc,hN,hNW,hSmooth,hheight,hH,hfix,he,he'⟩ :=
        hb J hJ hJa hboundary hW
      exact ⟨x₀,b,H,hb,hH,hbzero,hheight,hfix,
        P013Local.boundaryCertificate x d n hn (clippedFace x d n hn S J)
          (clippedIntoCap x d n hn S J) b H (clippedFaceLaw x d n hn S J b H hH) he hb,
        P013Local.boundaryCertificate x d n hn (selectedFace x d n hn S a J)
          (DR03.localIntoCap x d n hn S a J).hom
          (actualSelectedIntersectionCarrierHomeomorph x d n hn S a J hJa b)
          (actualSelectedIntersectionConjugateH x d n hn S a J hJa b H)
          (selectedFaceLaw x d n hn S a J hJa b H hH) he' (by exact hb)⟩
  original_quotient := AD01Data.actual.original_quotient x d n hn

#check @AD04Data.actual
#print axioms AD04Data.actual
end AD04Data
end KnotHolonomy.ContractRevision20261117.SourceForward0306
