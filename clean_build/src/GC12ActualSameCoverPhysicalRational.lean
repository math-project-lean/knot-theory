import GC12ActualV5RationalH0ClassifiedFace
import GC12ActualSelectedRelativeCover
import GC12ActualTransportedPairHQuotient01
import GC12ActualPhysicalRelativeH0TransportV2

universe uRaw36

noncomputable section
set_option autoImplicit false

open Set Filter Function Manifold Topology Bundle CategoryTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12
open GC01 GC02 GC03 GC04 GC05 GC06 GC07

section ActualH
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SphereIntegration

private theorem wrapperPhysicalQuotientAtlasClasses1107 {x : TargetSpectralPoint}
    {d : SourceWorkingDisk x} {n : ℕ} {hn : 0<n}
    (W : GC01Data x d n hn) :
    (letI := W.atlas; IsManifold DoubleModel ∞ (ActualAuxiliaryDouble x d n hn)) ∧
    CompactSpace (ActualAuxiliaryDouble x d n hn) ∧ T2Space (ActualAuxiliaryDouble x d n hn) := by
  have H := W.certificate
  unfold ActualDoubleCertificate at H
  dsimp only at H
  obtain ⟨_,_,_,_,_,_,_,_,_,hA,_,hK,hT,_⟩ := H
  exact ⟨hA,hK,hT⟩


theorem actualCapSameCoverGeometryPhysicalRational1107
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (gphysical : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega) :
    let W := actualGC01Data x d n hn
    let B := actualBoundary x d n hn
    let M := ActualAuxiliaryDouble x d n hn
    letI := W.atlas
    letI := (wrapperPhysicalQuotientAtlasClasses1107 W).1
    letI := (wrapperPhysicalQuotientAtlasClasses1107 W).2.1
    letI := (wrapperPhysicalQuotientAtlasClasses1107 W).2.2
    letI := actualBoundaryChartedSpace x d n hn
    letI := actualBoundary_smoothAtlas x d n hn
    letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
    letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
    letI : CompactSpace B := isCompact_iff_compactSpace.mp (actualBoundary_closed x d n hn).isCompact
    ∃ (C : SignedProductCollarData (M:=M) (B:=B) DoubleModel BoundaryModel)
      (γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n)
      (hdim : Module.finrank ℝ DoubleCoordinates = 2 ∨ Module.finrank ℝ DoubleCoordinates = 4),
      let D := buildGC02 DoubleModel BoundaryModel hdim (some C) gphysical
      ∃ (C' : SignedProductCollarData (M:=M) (B:=B) DoubleModel BoundaryModel)
        (hB : FibreTensor (M:=B) BoundaryModel),
        (∀ b : B, γ (b.val,0) = b.val) ∧ C'.radius = C.radius / 2 ∧
        C'.toProduct.target = (univ : Set B) ×ˢ Ioo (-C'.radius) C'.radius ∧
        (∀ (b : B) (side : Bool) (t : ℝ), t ∈ Ico 0 C'.radius →
          C'.toProduct (inclusion B side (γ (b.val,t))) = (b,signedNormal side t)) ∧
        (∀ z ∈ C'.toProduct.target, C'.toProduct.symm z =
          inclusion B (if 0 ≤ z.2 then true else false) (γ (z.1.val,|z.2|))) ∧
        (∀ q ∈ C'.toProduct.source,
          D.metric q = genericSignedCollarProductPullback DoubleModel BoundaryModel C'.toProduct hB q) ∧
        D.retainedPhysical = gphysical ∧
        let F := range (inclusion B true)
        let U := range (actualInteriorInclusion x d n hn)
        ∃ (L₄ : DoubleCoordinates ≃L[ℝ] Coord 4) (L : F → Set M),
          (∀ p : F, IsOpen (L p) ∧ p.val ∈ L p ∧
            L p ⊆ (ordinaryManifoldChart L₄ p.val).chart.source ∧
            (p.val ∈ U → L p ⊆ U) ∧
            (p.val ∉ U → L p ⊆ C'.toProduct.source ∩
              (fun y => (C'.toProduct y).1) ⁻¹' (chartAt BoundaryCoordinates (C'.toProduct p.val).1).source ∧
              MapsTo (prZero1102 C'.toProduct) (L p) (L p))) ∧
          let e := fun p : F => ordinaryManifoldChart L₄ p.val
          let Φ := C'.toProduct
          ∃ (S : F → Set M) (a : Finset F),
            let Q : ↥a → Set F := fun i => Subtype.val ⁻¹' S i.val
            (∀ p, IsNativeBallAt DoubleModel D.metric (e p) p.val (S p) ∧
              IsOpen (S p) ∧ p.val ∈ S p ∧ closure (S p) ⊆ L p) ∧
            F ⊆ ⋃ p ∈ a, S p ∧
            (∀ J : Set F, J.Nonempty →
              GeodesicBallLaws (m:=4) DoubleModel D.metric (⋂ p ∈ J, S p)) ∧
            (∀ p ∈ a,
              (p.val ∈ U → S p ⊆ U ∧ S p ∩ F = S p) ∧
              (p.val ∉ U → S p ⊆ Φ.source ∧ S p ∩ F = {q | q ∈ S p ∧ 0 ≤ (Φ q).2})) ∧
            (∀ q : M, q ∈ Φ.source → (q ∈ F \ U ↔ (Φ q).2 = 0)) ∧
            ((∀ i, IsOpen (Q i)) ∧ (univ : Set F) ⊆ ⋃ i : ↥a, Q i) ∧
            ∃ P : GC10Data F (↥a) (fun i => S i.val) (ContMDiff DoubleModel 𝓘(ℝ,ℝ) ∞),
              (∀ i : P.labels, tsupport (P.weight i.val) ⊆ S (P.index i).val) ∧
              (∀ y ∈ F, ∑ p ∈ P.labels, P.weight p y = 1) ∧
              (∀ (p : F), p ∈ a → p.val ∉ U → MapsTo (prZero1102 Φ) (S p) (S p)) ∧
              ∀ (J : Set F), J.Nonempty → ∀ (hJa : J ⊆ (↑a : Set F)),
                (∀ p ∈ J, p.val ∉ U) →
                let W := (⋂ p ∈ J, S p) ∩ F
                W.Nonempty →
                ∃ (x₀ : ↥W) (p₀ : F), p₀ ∈ J ∧
                ∃ b : ↥W, b.val = prZero1102 Φ x₀.val ∧
                  ∃ hb : b.val ∈ F \ U,
                  let E₀ := e p₀
                  let O := E₀.chart.target
                  let z₀ := E₀.chart p₀.val
                  let g := nativeChartMatrix DoubleModel D.metric E₀.chart
                  ∃ (D₀ : GC03Data g {z₀} O O) (B₀ : GC05Data D₀) (r w : ℝ),
                    0 < r ∧ 0 < w ∧ StrongNormalBall B₀ O z₀ r w ∧
                    pathBall g O z₀ r ⊆ O ∧ S p₀ = E₀.chart.symm '' pathBall g O z₀ r ∧
                    ∃ H : (ContinuousMap.id ↥W).Homotopy (ContinuousMap.const ↥W b),
                      (∀ q : unitInterval × ↥W, (H q).val =
                        originalNormalArc1106 DoubleModel D.metric E₀ B₀ q.2.val b.val q.1.val) ∧
                      (∀ x : ↥W, NativeGeo (m:=4) DoubleModel D.metric
                        (originalNormalArc1106 DoubleModel D.metric E₀ B₀ x.val b.val)) ∧
                      (∀ q : unitInterval × ↥W, (Φ (H q).val).2 = (1-q.1.val)*(Φ q.2.val).2) ∧
                      ∃ hH : ∀ q : unitInterval × ↥W, q.2.val ∈ F \ U → (H q).val ∈ F \ U,
                        (∀ t : unitInterval, H (t,b) = b) ∧
                        let X : TopCat.{0} := TopCat.of ↥W
                        let E : Set X := {y | y.val ∈ F \ U}
                        let A : TopPair.{0} := TopPair.ofSubset (X := X) E
                        let K := clippedWitnessPairK F U S J b H hH
                        (DG01.RationalCap.pairπ A 0 ≫ (K.singularChainComplexMap DG01.coeff).hom 0 1 =
                          (K.fst.toSSet.chainComplexMap DG01.coeff).hom 0 1 ≫
                            DG01.RationalCap.pairπ A 1) ∧
                        CategoryTheory.Limits.IsZero (A.singularHomology DG01.coeff 0) ∧
                        let Ja : Set (↥a) := {i | i.val ∈ J}
                        let Y : TopCat.{0} := TopCat.of ↥(⋂ i ∈ Ja, Q i)
                        let E' : Set Y := {y | y.val.val ∈ F \ U}
                        let A' := TopPair.ofSubset (X := Y) E'
                        let K' := actualSelectedIntersectionTransportedPairH x d n hn S a J hJa b H hb hH
                        (DG01.RationalCap.pairπ A' 0 ≫ (K'.singularChainComplexMap DG01.coeff).hom 0 1 =
                          (K'.fst.toSSet.chainComplexMap DG01.coeff).hom 0 1 ≫
                            DG01.RationalCap.pairπ A' 1) ∧
                        CategoryTheory.Limits.IsZero (A'.singularHomology DG01.coeff 0) := by
  dsimp only
  let W := actualGC01Data x d n hn
  let B := actualBoundary x d n hn
  let M := ActualAuxiliaryDouble x d n hn
  let := W.atlas
  let := (wrapperPhysicalQuotientAtlasClasses1107 W).1
  let := (wrapperPhysicalQuotientAtlasClasses1107 W).2.1
  let := (wrapperPhysicalQuotientAtlasClasses1107 W).2.2
  let := actualBoundaryChartedSpace x d n hn
  let := actualBoundary_smoothAtlas x d n hn
  let := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  let := SourceCapFilledHausdorff.capFilled_t2Space x d n
  let : CompactSpace B := isCompact_iff_compactSpace.mp (actualBoundary_closed x d n hn).isCompact
  obtain ⟨C,γ,hd,C',hB,hzero,rad,tar,read,inv,pull,phys,L₄,L,win,
    S,a,balls,cover,inter,hclass,hface,P,sub,unity,proj,geometry⟩ :=
    actualCapSameCoverGeometryClassifiedFaceRationalH01107 x d n hn gphysical
  have hrel := actualSelectedRelativeOpenCover x d n hn S a (fun p => (balls p).2.1) cover
  refine ⟨C,γ,hd,C',hB,hzero,rad,tar,read,inv,pull,phys,L₄,L,win,
    S,a,balls,cover,inter,hclass,hface,hrel,P,sub,unity,proj,?_⟩
  intro J hJ hJa hU hW
  obtain ⟨x₀,p₀,hp₀,b,hbProj,hb,D₀,B₀,r,w,hr,hw,nb,fit,hball,H,
    harc,hgeo,hheight,hH,hfix,hπ,h0⟩ := geometry J hJ hJa hU hW
  exact ⟨x₀,p₀,hp₀,b,hbProj,hb,D₀,B₀,r,w,hr,hw,nb,fit,hball,H,
    harc,hgeo,hheight,hH,hfix,hπ,h0,
    actualSelectedIntersectionTransportedPairH_pairπ_zero_one x d n hn S a J hJa b H hb hH,
    actualSelectedPhysicalIntersection_rationalRelativeH0_isZero x d n hn S a J hJa b H hb hH⟩

#print axioms actualCapSameCoverGeometryPhysicalRational1107

end ActualH
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12
