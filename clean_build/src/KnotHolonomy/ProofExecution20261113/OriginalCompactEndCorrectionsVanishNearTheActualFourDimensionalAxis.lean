import KnotHolonomy.ProofExecution20261113.OriginalCompactEndCoresShareTheirActualSpatialSupport
import KnotHolonomy.ProofExecution20261113.OriginalScalarMixedEndHasItsActualWeakTimeCells

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 10000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ENNReal ContDiff Manifold BigOperators InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SphereIntegration
open OriginalEndGraphPrimitiveRecoversItsPhysicalCurl
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalScalarMixedEndHasItsActualWeakTimeCells
open OriginalCompactEndCoresShareTheirActualSpatialSupport

namespace KnotHolonomy.ProofExecution20261113.OriginalCompactEndCorrectionsVanishNearTheActualFourDimensionalAxis

universe u

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

/-- Compactness in positive time needs the strict lower bound on the
closed interval. In particular this does not use compactness of an
interval approaching the gluing seam. -/
private theorem window_compact :
    IsCompact {p : Completion.PositiveTime | 5 / 4 ≤ p.val ∧ p.val ≤ 7 / 4} := by
  let f : Icc (5 / 4 : ℝ) (7 / 4) → Completion.PositiveTime := fun p =>
    ⟨p.val, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 5 / 4) p.property.1⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have he : f '' univ = {p : Completion.PositiveTime | 5 / 4 ≤ p.val ∧ p.val ≤ 7 / 4} := by
    ext p
    constructor
    · rintro ⟨x, _, rfl⟩
      exact x.property
    · intro hp
      exact ⟨⟨p.val, hp⟩, mem_univ _, Subtype.ext rfl⟩
  rw [← he]
  exact isCompact_univ.image hf

/-- Each physical end embedding has the literal boundary knot as its
surface preimage at every positive time. -/
private theorem end_carrier (G : Completion.Geometry disk) (e : Bool)
    (D : Set UnitS3) (hd : IsCompact D)
    (hsep : Disjoint D (range (ASDGeometry.endKnot (K := K) e))) :
    let T := {p : Completion.PositiveTime | 5 / 4 ≤ p.val ∧ p.val ≤ 7 / 4}
    let E := ASDGeometry.openEndMap (d := disk) e '' (D ×ˢ T)
    IsCompact E ∧ Disjoint E (range (Completion.surfaceMap disk)) := by
  intro T E
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  have hc : Continuous (ASDGeometry.openEndMap (d := disk) e) := by
    unfold ASDGeometry.openEndMap
    cases e
    · exact G.innerOpenEnd_immersion.contMDiff.continuous
    · exact G.outerOpenEnd_immersion.contMDiff.continuous
  refine ⟨(hd.prod window_compact).image hc, Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨p, hp, rfl⟩ hs
  apply Set.disjoint_left.mp hsep hp.1
  cases e
  · change p ∈ Completion.innerOpenEnd disk ⁻¹' range (Completion.surfaceMap disk) at hs
    rw [G.innerOpenEnd_surface_preimage] at hs
    exact hs
  · change p ∈ Completion.outerOpenEnd disk ⁻¹' range (Completion.surfaceMap disk) at hs
    rw [G.outerOpenEnd_surface_preimage] at hs
    exact hs

/-- The uniformizing map need only be continuous on its actual source.
In particular no differentiability at the axis is used here. -/
private theorem axis_neighborhood (G : Completion.Geometry disk) (n : ℕ)
    (C : ASDGeometry.AdaptedNormalChart G)
    (E : Set (Completion.Ambient disk)) (he : IsClosed E)
    (hsep : Disjoint E (range (Completion.surfaceMap disk))) :
    let U := ASDGeometry.uniformizingSource G n C
    let F := ASDGeometry.uniformizingMap G n C
    let O := U ∩ F ⁻¹' Eᶜ
    IsOpen O ∧ O ⊆ U ∧
    (∀ z ∈ U, ASDGeometry.normalProjection z = 0 → z ∈ O) ∧
    (∀ z ∈ U, ASDGeometry.normalProjection z = 0 → ∀ᶠ y in 𝓝 z, y ∈ U ∧ F y ∉ E) ∧
    ∀ y : ASDAdjoint.OffAxisSource n C, y.val ∈ O →
      (ASDAdjoint.coverPoint n C y).val ∉ E := by
  intro U F O
  have hf : ContinuousOn F U :=
    C.chart.continuousOn.comp
      (ASDGeometry.normalUniformizingCoordinates_continuous n).continuousOn (fun _ hx => hx)
  have ho : IsOpen O :=
    hf.isOpen_inter_preimage (ASDGeometry.uniformizingSource_isOpen G n C) he.isOpen_compl
  have hz (z : Model 4) (h : z ∈ U) (ha : ASDGeometry.normalProjection z = 0) : z ∈ O := by
    refine ⟨h, ?_⟩
    have hsurf : F z ∈ range (Completion.surfaceMap disk) := by
      apply (C.surface_iff (ASDGeometry.normalUniformizingCoordinates n z) h).mpr
      have hcover : NormalCone.coverMap n (ASDGeometry.normalProjection z) = 0 := by
        simp [ha, NormalCone.coverMap]
      simp [ASDGeometry.normalUniformizingCoordinates, hcover, ASDGeometry.tangentialProjection,
        EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
    exact fun hy => Set.disjoint_left.mp hsep hy hsurf
  exact ⟨ho, inter_subset_left, hz, fun z h ha => ho.mem_nhds (hz z h ha),
    fun _ hy => hy.2⟩

/-- Transfer the support statement to actual physical points. The
homeomorphism is identified with the prescribed embedding by the point
component of the signed frame agreement. -/
private theorem physical_strip (S : ASDSetup.Raw.{u} disk ν omega) (e : Bool)
    (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e))
    (D : Set UnitS3)
    (B : ∀ x : NativeEndCylinder K e, TangentSpace (𝓡 3) x.1 →L[ℝ] ℝ)
    (hb : ∀ x, B x ≠ 0 → x.1.val ∈ D ∧ x.2.val ∈ Ioo (5 / 4 : ℝ) (7 / 4)) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ frame : ∀ q : nativeEndRegion G e, Fin 4 → TangentSpace (𝓡 4) q.val,
    SameSignedEndFrame S e c frame →
    let T := {p : Completion.PositiveTime | 5 / 4 ≤ p.val ∧ p.val ≤ 7 / 4}
    ∀ x, B x ≠ 0 →
      (c x).val.val ∈ ASDGeometry.openEndMap (d := disk) e '' (D ×ˢ T) := by
  intro G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro frame hframe T x hx
  obtain ⟨hspace, hleft, hright⟩ := hb x hx
  let p : UnitS3 × Completion.PositiveTime :=
    (x.1.val, ⟨x.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) x.2.property⟩)
  obtain ⟨hp, he, _⟩ := hframe x
  refine ⟨p, ⟨hspace, hleft.le, hright.le⟩, ?_⟩
  exact congrArg (fun q : ASDGeometry.Complement G => q.val) he

/-- A correction may be glued independently on each open end. Only the
zero test on the cylinder and the literal exterior zero are needed.
This applies equally to the result of any fiberwise linear pullback. -/
private theorem glued_zero (G : Completion.Geometry disk)
    (E : Set (Completion.Ambient disk))
    (c : ∀ e, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e))
    (B : ∀ e, ∀ x : NativeEndCylinder K e, TangentSpace (𝓡 3) x.1 →L[ℝ] ℝ)
    (hb : ∀ e x, B e x ≠ 0 → (c e x).val.val ∈ E) :
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ η : Bool → ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
    (∀ e q, q ∉ nativeEndRegion G e → η e q = 0) →
    (∀ e x, B e x = 0 → η e (c e x).val = 0) →
    ∀ q : P, q.val ∉ E → ∀ e, η e q = 0 := by
  intro P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro η hout hon q hq e
  by_cases he : q ∈ nativeEndRegion G e
  · let p : nativeEndRegion G e := ⟨q, he⟩
    let x := (c e).symm p
    have hx : c e x = p := (c e).apply_symm_apply p
    have hz : B e x = 0 := by
      by_contra h
      have hn := hb e x h
      rw [hx] at hn
      exact hq hn
    have h := hon e x hz
    rw [hx] at h
    exact h
  · exact hout e q he

/-- Both end corrections have one compact support away from the entire
surface. The same chart neighborhood works for all profiles and all
zero-preserving realizations of the signed correction. -/
theorem compact_end_corrections_vanish_near_the_actual_four_dimensional_axis :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hG : S.GeometryConditions)
    (hn : (ν : ℝ) ≠ 0) (m : Bool → ℕ)
    (b : ∀ e : Bool, Fin (m e) → Core (ASDGeometry.endKnot (K := K) e) ν hn)
    (_hb : ∀ e i, IsCompact (closure {q | (b e i).val q ≠ 0})),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let D := fun e => (Subtype.val : EndBase K e → UnitS3) ''
      (⋃ i, closure {q | (b e i).val q ≠ 0})
    let T := {p : Completion.PositiveTime | 5 / 4 ≤ p.val ∧ p.val ≤ 7 / 4}
    let E := ⋃ e, ASDGeometry.openEndMap (d := disk) e '' (D e ×ˢ T)
    (∀ e, IsCompact (D e) ∧ Disjoint (D e) (range (ASDGeometry.endKnot (K := K) e))) ∧
    IsCompact E ∧ Disjoint E (range (Completion.surfaceMap disk)) ∧
    IsOpen Eᶜ ∧ range (Completion.surfaceMap disk) ⊆ Eᶜ ∧
    (∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart
      let U := ASDGeometry.uniformizingSource G ν C
      let F := ASDGeometry.uniformizingMap G ν C
      let O := U ∩ F ⁻¹' Eᶜ
      IsOpen O ∧ O ⊆ U ∧
      (∀ z ∈ U, ASDGeometry.normalProjection z = 0 → z ∈ O) ∧
      ∀ z ∈ U, ASDGeometry.normalProjection z = 0 → ∀ᶠ y in 𝓝 z, y ∈ U ∧ F y ∉ E) ∧
    ∀ (w : ∀ e, Fin (m e) → ℝ → ℝ) (χ' : ℝ → ℝ),
      (∀ t ≤ (5 : ℝ) / 4, χ' t = 0) → (∀ t ≥ (7 : ℝ) / 4, χ' t = 0) →
      let A := fun (e : Bool) (t : ℝ) (q : EndBase K e) => ∑ i, w e i t • (b e i).val q
      let B := fun (e : Bool) (x : NativeEndCylinder K e) => χ' x.2.val • A e x.2.val x.1
      (∀ e x, B e x ≠ 0 → x.1.val ∈ D e ∧ x.2.val ∈ Ioo (5 / 4 : ℝ) (7 / 4)) ∧
      (∀ e (x : NativeEndCylinder K e), x.2.val < 5 / 4 ∨ 7 / 4 < x.2.val →
        ∀ᶠ y in 𝓝 x, B e y = 0) ∧
      (∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e))
        (frame : ∀ q : nativeEndRegion G e, Fin 4 → TangentSpace (𝓡 4) q.val),
        SameSignedEndFrame S e c frame →
        ∀ x, B e x ≠ 0 → (c x).val.val ∈ E) ∧
      ∀ (c : ∀ e, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e))
        (frame : ∀ e, ∀ q : nativeEndRegion G e, Fin 4 → TangentSpace (𝓡 4) q.val),
        (∀ e, SameSignedEndFrame S e (c e) (frame e)) →
        ∀ η : Bool → ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
        (∀ e q, q ∉ nativeEndRegion G e → η e q = 0) →
        (∀ e x, B e x = 0 → η e (c e x).val = 0) →
        let a := fun q : P => η false q + η true q
        let H := (Subtype.val : P → Completion.Ambient disk) '' {q | a q ≠ 0}
        (∀ q : P, q.val ∉ E → ∀ᶠ p in 𝓝 q, (∀ e, η e p = 0) ∧ a p = 0) ∧
        closure H ⊆ E ∧ IsCompact (closure H) ∧
        Disjoint (closure H) (range (Completion.surfaceMap disk)) ∧
        ∀ s : Completion.Surface disk,
          let C := (S.atlas.charts s).chart
          let U := ASDGeometry.uniformizingSource G ν C
          let F := ASDGeometry.uniformizingMap G ν C
          let O := U ∩ F ⁻¹' Eᶜ
          IsOpen O ∧ (∀ z ∈ U, ASDGeometry.normalProjection z = 0 → z ∈ O) ∧
          (∀ y : ASDAdjoint.OffAxisSource ν C, y.val ∈ O →
            let q := ASDAdjoint.coverPoint ν C y
            (∀ e, η e q = 0) ∧ a q = 0 ∧ (a q).comp (ASDAdjoint.coverTangent ν C y) = 0) ∧
          ∃ f : Model 4 → Model 4 →L[ℝ] ℝ, ContDiff ℝ ∞ f ∧
            (∀ x ∈ O, f x = 0) ∧
            ∀ y : ASDAdjoint.OffAxisSource ν C, y.val ∈ O →
              f y.val = (a (ASDAdjoint.coverPoint ν C y)).comp (ASDAdjoint.coverTangent ν C y) := by
  intro K disk ν omega S _hG hn m b hb G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro D T E
  have hcore := fun e : Bool => compact_end_cores_share_their_actual_spatial_support
    (ASDGeometry.endKnot (K := K) e) ν hn (m e) (b e) (hb e)
  have hd (e : Bool) :
      IsCompact (D e) ∧ Disjoint (D e) (range (ASDGeometry.endKnot (K := K) e)) :=
    ⟨(hcore e).2.1, (hcore e).2.2.1⟩
  have hpiece := fun e : Bool => end_carrier G e (D e) (hd e).1 (hd e).2
  have hc : IsCompact E := isCompact_iUnion fun e => (hpiece e).1
  have hdis : Disjoint E (range (Completion.surfaceMap disk)) := by
    apply Set.disjoint_left.mpr
    intro y hy hs
    obtain ⟨e, he⟩ := mem_iUnion.mp hy
    exact Set.disjoint_left.mp (hpiece e).2 he hs
  have hopen : IsOpen Eᶜ := hc.isClosed.isOpen_compl
  have hsub : range (Completion.surfaceMap disk) ⊆ Eᶜ :=
    fun _ hs he => Set.disjoint_left.mp hdis he hs
  have haxis := fun s : Completion.Surface disk =>
    axis_neighborhood G ν (S.atlas.charts s).chart E hc.isClosed hdis
  refine ⟨hd, hc, hdis, hopen, hsub, ?_, ?_⟩
  · intro s C U F O
    obtain ⟨ho, hu, hz, hnear, _⟩ := haxis s
    exact ⟨ho, hu, hz, hnear⟩
  intro w χ' hl hr A B
  have hactive (e : Bool) (x : NativeEndCylinder K e) (h : B e x ≠ 0) :
      x.1.val ∈ D e ∧ x.2.val ∈ Ioo (5 / 4 : ℝ) (7 / 4) := by
    have hspace : A e x.2.val x.1 ≠ 0 := by
      intro ha
      exact h (by simp [B, ha])
    have htime : χ' x.2.val ≠ 0 := by
      intro ht
      exact h (by simp [B, ht])
    have hsum := (hcore e).2.2.2.2.2.2 (w e)
    exact ⟨hsum.1 x.2.val x.1 hspace, lt_of_not_ge (fun hle => htime (hl _ hle)),
      lt_of_not_ge (fun hle => htime (hr _ hle))⟩
  have htail (e : Bool) (x : NativeEndCylinder K e)
      (hx : x.2.val < 5 / 4 ∨ 7 / 4 < x.2.val) :
      ∀ᶠ y in 𝓝 x, B e y = 0 := by
    have ht : Continuous (fun y : NativeEndCylinder K e => y.2.val) :=
      continuous_subtype_val.comp continuous_snd
    have hout : x.2.val ∉ Icc (5 / 4 : ℝ) (7 / 4) := by
      intro h
      exact hx.elim (fun hlt => not_lt_of_ge h.1 hlt) (fun hgt => not_lt_of_ge h.2 hgt)
    have hclosed : IsClosed (Icc (5 / 4 : ℝ) (7 / 4)) := isClosed_Icc
    filter_upwards [(hclosed.isOpen_compl.preimage ht).mem_nhds hout] with y hy
    by_contra h
    obtain ⟨_, hl', hr'⟩ := hactive e y h
    exact hy ⟨hl'.le, hr'.le⟩
  have hphysical (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e))
      (frame : ∀ q : nativeEndRegion G e, Fin 4 → TangentSpace (𝓡 4) q.val)
      (hf : SameSignedEndFrame S e c frame)
      (x : NativeEndCylinder K e) (hx : B e x ≠ 0) : (c x).val.val ∈ E := by
    exact mem_iUnion.mpr ⟨e, physical_strip S e c (D e) (B e) (hactive e) frame hf x hx⟩
  refine ⟨hactive, htail, hphysical, ?_⟩
  intro c frame hf η hout hon a H
  have hz := glued_zero G E c B (fun e => hphysical e (c e) (frame e) (hf e)) η hout hon
  have ha (q : P) (hq : q.val ∉ E) : a q = 0 := by
    unfold a
    rw [hz q hq false, hz q hq true, add_zero]
  have hclose : closure H ⊆ E := by
    apply closure_minimal _ hc.isClosed
    rintro _ ⟨q, hq, rfl⟩
    by_contra he
    exact hq (ha q he)
  refine ⟨?_, hclose, hc.of_isClosed_subset isClosed_closure hclose, hdis.mono_left hclose, ?_⟩
  · intro q hq
    have hval : Continuous (Subtype.val : P → Completion.Ambient disk) := continuous_subtype_val
    filter_upwards [(hopen.preimage hval).mem_nhds hq] with p hp
    exact ⟨hz p hp, ha p hp⟩
  intro s C U F O
  obtain ⟨ho, _, haxis', _, hoff⟩ := haxis s
  have hpull (y : ASDAdjoint.OffAxisSource ν C) (hy : y.val ∈ O) :
      (a (ASDAdjoint.coverPoint ν C y)).comp (ASDAdjoint.coverTangent ν C y) = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [ha _ (hoff y hy)]
    rfl
  refine ⟨ho, haxis', ?_, fun _ => 0, contDiff_const, fun _ _ => rfl, ?_⟩
  · intro y hy q
    exact ⟨hz q (hoff y hy), ha q (hoff y hy), hpull y hy⟩
  · exact fun y hy => (hpull y hy).symm

end KnotHolonomy.ProofExecution20261113.OriginalCompactEndCorrectionsVanishNearTheActualFourDimensionalAxis
