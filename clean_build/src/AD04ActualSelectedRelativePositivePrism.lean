import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC12

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open Set Filter Function Manifold Topology Bundle CategoryTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open GC12
open GC01 GC02 GC03 GC04 GC05 GC06 GC07

section ActualH
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SphereIntegration

private theorem ad04ChosenIndexCanonicalAtlasClasses {x : TargetSpectralPoint}
    {d : SourceWorkingDisk x} {n : ℕ} {hn : 0<n}
    (W : GC01Data x d n hn) :
    (letI := W.atlas; IsManifold DoubleModel ∞ (ActualAuxiliaryDouble x d n hn)) ∧
    CompactSpace (ActualAuxiliaryDouble x d n hn) ∧ T2Space (ActualAuxiliaryDouble x d n hn) := by
  have H := W.certificate
  unfold ActualDoubleCertificate at H
  dsimp only at H
  obtain ⟨_,_,_,_,_,_,_,_,_,hA,_,hK,hT,_⟩ := H
  exact ⟨hA,hK,hT⟩


/-- Positive-degree contracting identity on the actual selected-index
physical boundary intersection, transported from the identical chosen H. -/
theorem actualAD04_selectedRelativePositivePrism
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (gphysical : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega) :
    let W := actualGC01Data x d n hn
    let B := actualBoundary x d n hn
    let M := ActualAuxiliaryDouble x d n hn
    letI := W.atlas
    letI := (ad04ChosenIndexCanonicalAtlasClasses W).1
    letI := (ad04ChosenIndexCanonicalAtlasClasses W).2.1
    letI := (ad04ChosenIndexCanonicalAtlasClasses W).2.2
    letI := actualBoundaryChartedSpace x d n hn
    letI := actualBoundary_smoothAtlas x d n hn
    letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
    letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
    letI : CompactSpace B := isCompact_iff_compactSpace.mp (actualBoundary_closed x d n hn).isCompact
    let F := range (inclusion B true)
    let U := range (actualInteriorInclusion x d n hn)
    ∃ (S : F → Set M) (a : Finset F),
      let Q : ↥a → Set F := fun i => Subtype.val ⁻¹' S i.val
      ((∀ i, IsOpen (Q i)) ∧ (univ : Set F) ⊆ ⋃ i : ↥a, Q i) ∧
      ∀ (J : Set F), J.Nonempty → ∀ (_hJa : J ⊆ (↑a : Set F)),
        (∀ p ∈ J, p.val ∉ U) →
        let W := (⋂ p ∈ J, S p) ∩ F
        W.Nonempty →
        ∃ (b : ↥W) (H : (ContinuousMap.id ↥W).Homotopy (ContinuousMap.const ↥W b)),
          ∃ (_hb : b.val ∈ F \ U)
              (hH : ∀ q : unitInterval × ↥W, q.2.val ∈ F \ U → (H q).val ∈ F \ U),
            let Ja : Set (↥a) := {i | i.val ∈ J}
            let Y : TopCat.{0} := TopCat.of ↥(⋂ i ∈ Ja, Q i)
            let E' : Set Y := {y | y.val.val ∈ F \ U}
            let A := TopPair.ofSubset (X := Y) E'
            let K := actualSelectedIntersectionTransportedPairH x d n hn S a J _hJa b H _hb hH
            let L := K.singularChainComplexMap DG01.coeff
            let Cq := A.singularChainComplex DG01.coeff
            ∀ k : ℕ,
              (Cq.d (k+1) k ≫ L.hom k (k+1)) +
                (L.hom (k+1) (k+2) ≫ Cq.d (k+2) (k+1)) =
                  𝟙 (Cq.X (k+1)) := by
  have h := (GC12Data.actual x d n hn gphysical).sameWitness
  dsimp only at h ⊢
  obtain ⟨C,γ,hd,C',hB,hzero,rad,tar,read,inv,pull,phys,L₄,L,win,
    S,a,balls,cover,inter,hclass,hface,hrel,P,sub,unity,proj,geometry⟩ := h
  refine ⟨S,a,hrel,?_⟩
  intro J hJ hJa hU hW
  obtain ⟨x₀,p₀,hp₀,b,hbProj,hb,D₀,B₀,r,w,hr,hw,nb,fit,hball,H,
    harc,hgeo,hheight,hH,hfix,hπ,h0,hπPhysical,h0Physical⟩ := geometry J hJ hJa hU hW
  refine ⟨b,H,hb,hH,?_⟩
  let F := range (inclusion (actualBoundary x d n hn) true)
  let U := range (actualInteriorInclusion x d n hn)
  let Q : ↥a → Set F := fun i => Subtype.val ⁻¹' S i.val
  let Ja : Set (↥a) := {i | i.val ∈ J}
  let V := ⋂ i ∈ Ja, Q i
  let Y : TopCat.{0} := TopCat.of ↥V
  let E : Set Y := {y | y.val.val ∈ F \ U}
  let A := TopPair.ofSubset (X := Y) E
  let e := actualSelectedIntersectionCarrierHomeomorph x d n hn S a J hJa
  have he : e b ∈ E :=
    (actualSelectedIntersectionCarrier_overAmbient x d n hn S a J hJa b).2.mpr hb
  let k : Y ⟶ Y := TopCat.ofHom (ContinuousMap.const ↥V (e b))
  let f : A ⟶ A := TopPair.ofSubsetMap k (fun _ _ => he)
  let i : A ⟶ A := TopPair.ofSubsetMap (𝟙 Y) (fun (_ : Y) hx => hx)
  let K : TopPair.Homotopy i f := actualSelectedIntersectionTransportedPairH x d n hn S a J hJa b H hb hH
  let L := K.singularChainComplexMap DG01.coeff
  let g : A.fst ⟶ A.snd := TopCat.ofHom (ContinuousMap.const Y (⟨e b,he⟩ : ↥E))
  have hg : g ≫ A.map = TopPair.Hom.fst f := by
    ext y
    rfl
  have hz : A.singularChainComplexMap f DG01.coeff = 0 :=
    TopPair.singularChainComplexMap_eq_zero_of_fac f DG01.coeff g hg
  have hi : i = 𝟙 A := TopPair.ofSubsetMap_id (B := E) (fun _ hx => hx)
  have hm : A.singularChainComplexMap (𝟙 A) DG01.coeff =
      𝟙 (A.singularChainComplex DG01.coeff) := by
    exact _root_.CategoryTheory.Functor.map_id
      ((TopPair.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj DG01.coeff) A
  intro k
  have hid : (A.singularChainComplexMap i DG01.coeff).f (k+1) =
      𝟙 ((A.singularChainComplex DG01.coeff).X (k+1)) := by
    (rw [hi, hm]; rfl)
  have hzero : (A.singularChainComplexMap f DG01.coeff).f (k+1) = 0 := by
    (rw [hz]; rfl)
  have hdeg := L.comm (k+1)
  rw [Homotopy.dNext_succ_chainComplex L.hom k, Homotopy.prevD_chainComplex L.hom (k+1)] at hdeg
  exact ((hid.symm).trans (by simpa only [hzero, add_zero] using hdeg)).symm

#print axioms actualAD04_selectedRelativePositivePrism
end ActualH
end KnotHolonomy.ContractRevision20261117.SourceForward0306
