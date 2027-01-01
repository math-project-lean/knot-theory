import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC02ActualCopyRestrictedCollar
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07OriginalSignedCollarZero
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07GlobalNativeCover
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07OrdinaryManifoldChart
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07ExactCapZeroCollarMetric
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07OriginalCapFiniteCover
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07NativeGeodesicSignedHeight
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07ClipIntrinsicIntersection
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
theorem originalCap_full_clipped_cover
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
          ∀ j : Set F, j.Nonempty →
            let V := ⋂ p ∈ j, S p
            GC07.GeodesicBallLaws (m:=4) DoubleModel D.metric V ∧
            GC07.GeodesicBallLaws (m:=4) DoubleModel D.metric (V ∩ F) ∧
            GC07.GeodesicBallLaws (m:=4) DoubleModel D.metric (V ∩ U) ∧
            (∀ p ∈ j, p.val ∉ U → ∀ c : ℝ → M, GC07.NativeGeo (m:=4) DoubleModel D.metric c →
              MapsTo c (Icc 0 1) V → ∀ t ∈ Icc (0:ℝ) 1,
              (C'.toProduct (c t)).2 = (1-t)*(C'.toProduct (c 0)).2+t*(C'.toProduct (c 1)).2 ∧
                (c 0 ∈ U → c 1 ∈ U → 0 < (C'.toProduct (c t)).2)) := by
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
  obtain ⟨C,γ,hd,C',hB,hzero,rad,src,tar,read,inv,fin,pull,phys,L,S,a,balls,cover,inter⟩ :=
    originalCap_finite_native_cover x d n hn b₀ gphysical
  let D := buildGC02 DoubleModel BoundaryModel hd (some C) gphysical
  let F : Set M := range (inclusion B true)
  let U : Set M := range (actualInteriorInclusion x d n hn)
  have ueq : U = inclusion B true '' Bᶜ := by
    ext z
    constructor
    · rintro ⟨p,rfl⟩; exact ⟨p.val,fun h => h p.property,rfl⟩
    · rintro ⟨p,hp,rfl⟩; exact ⟨⟨p,Classical.not_not.mp hp⟩,rfl⟩
  have uf : U ⊆ F := by rintro _ ⟨p,rfl⟩; exact ⟨p.val,rfl⟩
  refine ⟨C,γ,hd,C',hB,hzero,rad,src,tar,read,inv,fin,pull,phys,L,S,a,balls,cover,?_⟩
  intro j hj
  let V := ⋂ p ∈ j, S p
  have law := inter j hj
  have fits (p : F) (hp : p ∈ j) (outside : p.val ∉ U) (q : M) (hq : q ∈ V) :=
    (balls p).2.2.2.2 outside (subset_closure (mem_iInter₂.mp hq p hp))
  have aff (p : F) (hp : p ∈ j) (out : p.val ∉ U) (c : ℝ → M)
      (cg : GC07.NativeGeo (m:=4) DoubleModel D.metric c) (cm : MapsTo c (Icc 0 1) V) :=
    GC07.native_geodesic_signed_height DoubleModel C' (C'.toProduct p.val).1 D.metric D.metric_smooth
      D.metric_symm D.metric_pos hB pull c cg (fun t ht => fits p hp out _ (cm ht))
  have domain (p : F) (hp : p ∈ j) (out : p.val ∉ U) (q : M) (hq : q ∈ V) :
      (q ∈ F ↔ 0 ≤ (C'.toProduct q).2) ∧ (q ∈ U ↔ 0 < (C'.toProduct q).2) := by
    rw [ueq]
    exact GC07.signed_domain_criterion B C'.radius γ C'.toProduct tar hzero read inv q (fits p hp out q hq).1
  refine ⟨law,?_,?_,?_⟩
  · obtain ⟨p,hp⟩ := hj
    by_cases out : p.val ∈ U
    · have su : V ⊆ U := fun q hq => (balls p).2.2.2.1 out (subset_closure (mem_iInter₂.mp hq p hp))
      change GC07.GeodesicBallLaws (m:=4) DoubleModel D.metric (V ∩ F)
      rw [inter_eq_left.mpr (su.trans uf)]; exact law
    · exact (GC07.clip_intrinsic_intersection DoubleModel D.metric V F U law (fun q => (C'.toProduct q).2)
        (domain p hp out) (aff p hp out)).1
  · obtain ⟨p,hp⟩ := hj
    by_cases out : p.val ∈ U
    · have su : V ⊆ U := fun q hq => (balls p).2.2.2.1 out (subset_closure (mem_iInter₂.mp hq p hp))
      change GC07.GeodesicBallLaws (m:=4) DoubleModel D.metric (V ∩ U)
      rw [inter_eq_left.mpr su]; exact law
    · exact (GC07.clip_intrinsic_intersection DoubleModel D.metric V F U law (fun q => (C'.toProduct q).2)
        (domain p hp out) (aff p hp out)).2
  · intro p hp out c cg cm t ht
    have hh := aff p hp out c cg cm t ht
    refine ⟨hh,?_⟩
    intro h0 h1
    have v0 := (domain p hp out _ (cm (by norm_num : (0:ℝ) ∈ Icc 0 1))).2.mp h0
    have v1 := (domain p hp out _ (cm (by norm_num : (1:ℝ) ∈ Icc 0 1))).2.mp h1
    rw [hh]
    by_cases z : t = 0
    · simpa [z] using v0
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) v0.le) (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm z)) v1)
#print axioms originalCap_full_clipped_cover
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
