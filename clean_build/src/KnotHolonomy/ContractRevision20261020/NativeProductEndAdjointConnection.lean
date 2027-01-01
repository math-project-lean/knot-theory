import KnotHolonomy.ContractRevision20261020.NativeEndAdjointConnection

/-! The original induced derivative on the literal product-end source.
Its temporal coefficient vanishes by the original EndReferenceCondition;
there is no temporal gauge choice or transported surrogate connection. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeProductEndAdjointConnection
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open NativeEndFrameRegularity NativeEndReferenceCalculus NativeEndAdjointConnection
open NativeCovariantCalculus PositiveWeightSupply

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

def nativeProductEndAdjointColumn (side : Bool) (T : Section E) (v : SU2Model)
    (p : UnitS3 × Completion.PositiveTime) : SU2Model := by
  classical
  exact if hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)
    then nativeEndAdjointValue E side (ASDGeometry.endPoint G side p hp)
      (T (ASDGeometry.endPoint G side p hp)) v else 0

theorem nativeProductEndAdjointColumn_apply (side : Bool) (T : Section E) (v : SU2Model)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    nativeProductEndAdjointColumn E side T v p =
      nativeEndAdjointValue E side (ASDGeometry.endPoint G side p hp)
        (T (ASDGeometry.endPoint G side p hp)) v := by
  simp only [nativeProductEndAdjointColumn,dif_pos hp]

theorem endSection_constant_germ (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (s : OriginalSection E) (v : SU2Model)
    (hs : ∀ᶠ q in 𝓝 (ASDGeometry.endPoint G side p hp),
      ASDReference.endCoefficient E side q (s q) = v) :
    ASDReference.endSection E side s =ᶠ[𝓝 p] (fun _ => v) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let q := ASDGeometry.endPoint G side p hp
  have hb := (endBaseExtension_contMDiffAt (G := G) side q p hp).continuousAt.tendsto
  rw [endBaseExtension_apply (G := G) side q p hp] at hb
  have hc := hb.eventually hs
  filter_upwards [hc,(endSource (G := G) side).isOpen.mem_nhds hp] with r hr hrsource
  have hroff : ASDGeometry.openEndMap (d := d) side r ∉ range (Completion.surfaceMap d) := hrsource
  rw [endBaseExtension_apply (G := G) side q r hroff] at hr
  simpa only [ASDReference.endSection,dif_pos hroff] using hr

theorem nativeProductEndAdjointColumn_eq_endSection_germ (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (T : Section E) (s : OriginalSection E) (v : SU2Model)
    (hs : ASDReference.endSection E side s =ᶠ[𝓝 p] (fun _ => v)) :
    nativeProductEndAdjointColumn E side T v =ᶠ[𝓝 p]
      ASDReference.endSection E side (fun q => AdjointFiber.toEnd _ (T q) (s q)) := by
  filter_upwards [hs,(endSource (G := G) side).isOpen.mem_nhds hp] with r hr hrsource
  have hroff : ASDGeometry.openEndMap (d := d) side r ∉ range (Completion.surfaceMap d) := hrsource
  simp only [ASDReference.endSection,dif_pos hroff] at hr ⊢
  rw [nativeProductEndAdjointColumn_apply E side T v r hroff,← hr]
  exact nativeEndAdjointValue_action E side (ASDGeometry.endPoint G side r hroff)
    ⟨r,rfl⟩ (T _) (s _)

variable (J : ASDAdjoint.Geometry E)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  (B : ASDReference.BoundaryConnections (K := K))
  (hA : ASDReference.EndReferenceCondition E B Aref)

include hA in
/-- The exact same original end map, endSpatialVector and boundary
connection occur in this product-source formula. -/
theorem nativeProductEndAdjointConnection_column
    (side : Bool) (T : Section E) (hT : SmoothSection E J T)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (ht : 1 < p.2.val) (X : TangentSpace Completion.ambientEndModel p) (v : SU2Model) :
    letI := G.ambientCharts; letI := G.ambientManifold
    let q := ASDGeometry.endPoint G side p hp
    let Bx := (B side).val (ASDGeometry.endBoundaryPoint G side p hp)
      (ASDGeometry.endSpatialVector G side p hp X)
    nativeEndAdjointValue E side q (Dref.val T q (ASDGeometry.endVector G side p hp X)) v =
      mvfderiv Completion.ambientEndModel (nativeProductEndAdjointColumn E side T v) p X +
        WithLp.toLp 2 (fun i => ∑ j : Fin 2,
          Bx i j * nativeEndAdjointValue E side q (T q) v j) -
        nativeEndAdjointValue E side q (T q)
          (WithLp.toLp 2 (fun i => ∑ j : Fin 2, Bx i j * v j)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  dsimp only
  let q := ASDGeometry.endPoint G side p hp
  have hq : q.val ∈ actualEndOpen G side := ⟨p,rfl⟩
  obtain ⟨s,hs,hsv⟩ := exists_globalEndFrameConstant E side q hq v
  have hv : ASDReference.endCoefficient E side q (s q) = v := hsv.self_of_nhds
  have hsend := endSection_constant_germ E side p hp s v hsv
  have hDs : mvfderiv Completion.ambientEndModel (ASDReference.endSection E side s) p X = 0 := by
    have hd : mvfderiv Completion.ambientEndModel (ASDReference.endSection E side s) p =
        mvfderiv Completion.ambientEndModel (fun _ : UnitS3 × Completion.PositiveTime => v) p := by
      unfold mvfderiv
      rw [hsend.mfderiv_eq,hsend.eq_of_nhds]
      ext w
      rfl
    rw [hd,mvfderiv_const]
    rfl
  have hAs := hA side s hs p ht hp X
  rw [hDs,zero_add,hsend.self_of_nhds] at hAs
  have hTs := originalAdjointEnd_section_smooth E J T hT s hs
  have hcol := nativeProductEndAdjointColumn_eq_endSection_germ E side p hp T s v hsend
  have hDTs : mvfderiv Completion.ambientEndModel (nativeProductEndAdjointColumn E side T v) p X =
      mvfderiv Completion.ambientEndModel
        (ASDReference.endSection E side (fun x => AdjointFiber.toEnd _ (T x) (s x))) p X := by
    unfold mvfderiv
    rw [hcol.mfderiv_eq,hcol.eq_of_nhds]
    rfl
  have hATs := hA side (fun x => AdjointFiber.toEnd _ (T x) (s x)) hTs p ht hp X
  have hcolp : nativeEndAdjointValue E side q (T q) v =
      ASDReference.endSection E side (fun x => AdjointFiber.toEnd _ (T x) (s x)) p := by
    rw [← nativeProductEndAdjointColumn_apply E side T v p hp]
    exact hcol.self_of_nhds
  erw [← hDTs,← hcolp] at hATs
  have hD := Dref.property.2 T s hT hs q (ASDGeometry.endVector G side p hp X)
  dsimp only [derivativeAction] at hD
  have hDc := congrArg (endCoefficientLinear E side q) hD
  rw [map_sub] at hDc
  simp only [endCoefficientLinear_apply E side q hq] at hDc
  have hleft : nativeEndAdjointValue E side q
      (Dref.val T q (ASDGeometry.endVector G side p hp X)) v =
      ASDReference.endCoefficient E side q
        (AdjointFiber.toEnd _ (Dref.val T q (ASDGeometry.endVector G side p hp X)) (s q)) := by
    rw [← hv]
    exact nativeEndAdjointValue_action E side q hq _ (s q)
  have hright := nativeEndAdjointValue_action E side q hq (T q)
    (Aref.val.val s q (ASDGeometry.endVector G side p hp X))
  rw [hAs] at hright
  exact hleft.trans (hDc.trans (congrArg₂ (fun x y : SU2Model => x-y) hATs hright.symm))

include hA in
/-- The outward-time derivative has exactly zero reference connection
term, supplied by the original product-end law. -/
theorem nativeProductEndAdjointConnection_time
    (side : Bool) (T : Section E) (hT : SmoothSection E J T)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (ht : 1 < p.2.val) (v : SU2Model) :
    letI := G.ambientCharts; letI := G.ambientManifold
    let q := ASDGeometry.endPoint G side p hp
    nativeEndAdjointValue E side q
      (Dref.val T q (ASDGeometry.endVector G side p hp (0,1))) v =
      mvfderiv Completion.ambientEndModel (nativeProductEndAdjointColumn E side T v) p (0,1) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  dsimp only
  let q := ASDGeometry.endPoint G side p hp
  have hq : q.val ∈ actualEndOpen G side := ⟨p,rfl⟩
  have hc0 : ASDReference.endCoefficient E side q (0 : E.Fiber q) = 0 :=
    (endCoefficientLinear_apply E side q hq 0).symm.trans (map_zero _)
  have hv0 := nativeEndAdjointValue_action E side q hq (T q) (0 : E.Fiber q)
  rw [hc0,map_zero,hc0] at hv0
  have h := nativeProductEndAdjointConnection_column E J Aref Dref B hA
    side T hT p hp ht (0,1) v
  dsimp only at h
  have hb : ASDGeometry.endSpatialVector G side p hp
      ((0,1) : TangentSpace Completion.ambientEndModel p) = 0 := by
    exact map_zero _
  rw [hb,map_zero] at h
  have hz (w : SU2Model) : (WithLp.toLp 2 (fun i => ∑ j : Fin 2,
      (0 : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) i j * w j) : SU2Model) = 0 := by
    ext i
    simp
  rw [hz,hz,hv0,add_zero,sub_zero] at h
  exact h

#print axioms nativeProductEndAdjointConnection_column
#print axioms nativeProductEndAdjointConnection_time

end KnotHolonomy.ContractRevision20261020.NativeProductEndAdjointConnection
