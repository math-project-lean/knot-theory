import AD04ActualSeamClosedHalfspace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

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

private theorem ad04SeamCofinalityAtlasClasses {x : TargetSpectralPoint}
    {d : SourceWorkingDisk x} {n : ℕ} {hn : 0<n}
    (W : GC01Data x d n hn) :
    (letI := W.atlas; IsManifold DoubleModel ∞ (ActualAuxiliaryDouble x d n hn)) ∧
    CompactSpace (ActualAuxiliaryDouble x d n hn) ∧ T2Space (ActualAuxiliaryDouble x d n hn) := by
  have H := W.certificate
  unfold ActualDoubleCertificate at H
  dsimp only at H
  obtain ⟨_,_,_,_,_,_,_,_,_,hA,_,hK,hT,_⟩ := H
  exact ⟨hA,hK,hT⟩


local notation "LE" => EuclideanSpace ℝ (Fin 4)
local notation "IE" => modelWithCornersEuclideanHalfSpace 4

/-- The original reduced GC12 collar is cofinal with the existing GC01
reference seam chart at the literal original seam. Its smooth transition,
followed on the retained side by the calibrated chart, is precisely the
original filled coordinate. This is not an ambient extension of the
calibrated chart across the seam. -/
theorem actualAD04_boundarySeamCofinality
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (gphysical : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega) :
    let W := actualGC01Data x d n hn
    let B := actualBoundary x d n hn
    let M := ActualAuxiliaryDouble x d n hn
    letI := W.atlas
    letI := (ad04SeamCofinalityAtlasClasses W).1
    letI := (ad04SeamCofinalityAtlasClasses W).2.1
    letI := (ad04SeamCofinalityAtlasClasses W).2.2
    letI := actualBoundaryChartedSpace x d n hn
    letI := actualBoundary_smoothAtlas x d n hn
    letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
    letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
    letI : CompactSpace B := isCompact_iff_compactSpace.mp (actualBoundary_closed x d n hn).isCompact
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let F := range (inclusion B true)
    let U := range (actualInteriorInclusion x d n hn)
    ∃ (C' : SignedProductCollarData (M:=M) (B:=B) DoubleModel BoundaryModel)
      (S : F → Set M) (a : Finset F),
      let Q : ↥a → Set F := fun i => Subtype.val ⁻¹' S i.val
      ((∀ i, IsOpen (Q i)) ∧ (univ : Set F) ⊆ ⋃ i : ↥a, Q i) ∧
      (∀ p ∈ a, p.val ∉ U → S p ⊆ C'.toProduct.source) ∧
      ∀ p : B,
        let bc := actualBoundaryPartialChart x d n hn p
        let P := C'.toProduct
        ∃ (γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n)
          (c : OpenPartialHomeomorph M ((Fin 3 → ℝ) × ℝ))
          (K : CalibratedLocalBoundaryFlowChart B γ p.val
            (actualFilledPointCalibration x d n hn p.val)),
          let O := P.target ∩ P.symm ⁻¹' c.source
          let T : B × ℝ → LE := fun z => tangentNormalSplit4.symm (c (P.symm z))
          c ∈ W.atlas.atlas ∧ IsOpen O ∧ (p,0) ∈ O ∧
          P.symm (p,0) = inclusion B true p.val ∧
          (bc.symm (bc p)).val ∈ K.domain ∧ 0 < K.time ∧
          T (p,0) ∈ K.chart.source ∩ positiveHalf4 ∧
          (∀ z ∈ O, ContMDiffAt (BoundaryModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,LE) ∞ T z) ∧
          ∀ z ∈ O, P.symm z ∈ F →
            (bc.symm (c (P.symm z)).1).val ∈ K.domain →
            (c (P.symm z)).2 < K.time →
            T z ∈ K.chart.source ∩ positiveHalf4 ∧
            extChartAt IE p.val (projection B (P.symm z)) = K.chart (T z) := by
  let W := actualGC01Data x d n hn
  let B := actualBoundary x d n hn
  let M := ActualAuxiliaryDouble x d n hn
  let := W.atlas
  let := (ad04SeamCofinalityAtlasClasses W).1
  let := (ad04SeamCofinalityAtlasClasses W).2.1
  let := (ad04SeamCofinalityAtlasClasses W).2.2
  let := actualBoundaryChartedSpace x d n hn
  let := actualBoundary_smoothAtlas x d n hn
  let := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  let := SourceCapFilledHausdorff.capFilled_t2Space x d n
  let : CompactSpace B := isCompact_iff_compactSpace.mp (actualBoundary_closed x d n hn).isCompact
  let := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  have h := (GC12Data.actual x d n hn gphysical).sameWitness
  dsimp only at h ⊢
  obtain ⟨C,γ,hd,C',hB,hzero,rad,tar,read,inv,pull,phys,L₄,L,win,
    S,a,balls,cover,inter,hclass,hface,hrel,G,sub,unity,proj,geometry⟩ := h
  refine ⟨C',S,a,hrel,fun p hp hu => ((hclass p hp).2 hu).1,?_⟩
  intro p
  let P := C'.toProduct
  have hR := actualAD04_firstCopySeamClosedHalfspace x d n hn p
  dsimp only at hR
  obtain ⟨γ₀,c,K,hc,hp,hpos,hbc,hdom,hK,hvalue⟩ := hR
  let O : Set (B × ℝ) := P.target ∩ P.symm ⁻¹' c.source
  have hopen : IsOpen O := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hz₀ : z ∈ P.target := hz.1
    have hz₁ : P.symm z ∈ c.source := hz.2
    have ht : P.target ∈ 𝓝 z := P.open_target.mem_nhds hz₀
    have hcont : ContinuousAt (P.symm : B × ℝ → M) z :=
      P.continuousOn_invFun.continuousAt ht
    exact Filter.inter_mem ht (hcont.tendsto (c.open_source.mem_nhds hz₁))
  have htarg : (p,(0:ℝ)) ∈ P.target := by
    change (p,(0:ℝ)) ∈ C'.toProduct.target
    rw [tar]
    exact ⟨mem_univ p,neg_lt_zero.mpr C'.radius_pos,C'.radius_pos⟩
  have hP0 : P.symm (p,0) = inclusion B true p.val := by
    have hz := inv (p,0) htarg
    change P.symm (p,0) =
      inclusion B (if 0 ≤ (0:ℝ) then true else false) (γ (p.val,|(0:ℝ)|)) at hz
    rw [ite_eq_left (le_refl (0:ℝ)),abs_zero,hzero] at hz
    exact hz
  have hpO : (p,(0:ℝ)) ∈ O := by
    refine ⟨htarg,?_⟩
    change P.symm (p,0) ∈ c.source
    rw [hP0]
    exact hp
  let bc := actualBoundaryPartialChart x d n hn p
  have hF0 : P.symm (p,0) ∈ range (inclusion B true) := by
    rw [hP0]
    exact ⟨p.val,rfl⟩
  have hD0 : (bc.symm (c (P.symm (p,0))).1).val ∈ K.domain := by
    rw [hP0,hpos]
    exact hdom
  have hK0 : (c (P.symm (p,0))).2 < K.time := by
    rw [hP0,hpos]
    exact hK
  have hZ0 := (hvalue (P.symm (p,0)) hF0 hpO.2 hD0 hK0).2.2.1
  refine ⟨γ₀,c,K,hc,hopen,hpO,hP0,hdom,hK,hZ0,?_,?_⟩
  · intro z hz
    have ht : P.target ∈ 𝓝 z := P.open_target.mem_nhds hz.1
    have hPinv : ContMDiffAt (BoundaryModel.prod 𝓘(ℝ,ℝ)) DoubleModel ∞
        (P.symm : B × ℝ → M) z := C'.smooth_inv.contMDiffAt ht
    have hcm : c ∈ IsManifold.maximalAtlas DoubleModel ∞ M := IsManifold.subset_maximalAtlas hc
    have hcs : ContMDiffAt DoubleModel 𝓘(ℝ,DoubleCoordinates) ∞
        (c : M → DoubleCoordinates) (P.symm z) := contMDiffAt_of_mem_maximalAtlas hcm hz.2
    have hlin : ContMDiffAt 𝓘(ℝ,DoubleCoordinates) 𝓘(ℝ,LE) ∞
        (tangentNormalSplit4.symm : DoubleCoordinates → LE) (c (P.symm z)) :=
      tangentNormalSplit4.symm.toContinuousLinearMap.contDiff.contDiffAt.contMDiffAt
    exact hlin.comp z (hcs.comp z hPinv)
  · intro z hz hzF hzK hzTime
    exact (hvalue (P.symm z) hzF hz.2 hzK hzTime).2.2

#print axioms actualAD04_boundarySeamCofinality
end ActualH
end KnotHolonomy.ContractRevision20261117.SourceForward0306
