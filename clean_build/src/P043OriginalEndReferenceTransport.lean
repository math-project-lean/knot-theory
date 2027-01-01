import P043OriginalFullEndLift

/-! Transport an actual retained native cylinder lift to arbitrary positive
end time. The reference lift is the literal P037 arrow after removing its
950 gauge; the application modules supply it from the preserved geometry.
The change of time is made on genuine product manifolds, before and after
the recovered original full lift. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.P043OriginalEndReferenceTransport
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryNativeEndChart BoundaryNativeEndFullChart BoundaryActualFullLift
open BoundaryActualNormalIsometry BoundaryFullNativeCover BoundaryNativeRotationDomain
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.ContractRevision20261117.SourceForward0306.P037BandMaps
open KnotHolonomy.P002I02 KnotHolonomy.P043OriginalFullEndLift

universe u v w w'
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega)
  {Y : Type v} [TopologicalSpace Y]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w'} [TopologicalSpace H] [ChartedSpace H Y]
  (I : ModelWithCorners ℝ E H) (pi : Y → UnitS3) (side : Bool)
local notation "J" => I.prod 𝓘(ℝ,ℝ)

/-- Geometric readbacks of a true local native chart. This is instantiated
by an existing P037 SOURCE arrow, rather than accepted as a final premise. -/
structure ReferenceLift (s : Completion.Surface d) where
  chart : PartialDiffeomorph J 𝓘(ℝ,Model 4) (Y × ℝ) (Model 4) ∞
  maps : MapsTo chart chart.source ((originalNativeAtlas S).domain (.inl s))
  positive : ∀ p ∈ chart.source, 0 < p.2
  physical : ∀ p (hp : p ∈ chart.source),
    uniformizingMap S.completion n (S.atlas.charts s).chart (chart p) =
      openEndMap (d := d) side (pi p.1, ⟨p.2,positive p hp⟩)

variable {S I pi side} {s : Completion.Surface d}
  (L : ReferenceLift S I pi side s)

theorem reference_axis_zero (y : Y) (r : Completion.PositiveTime) (c : Circle)
    (hp : (y,r.val) ∈ L.chart.source) (hy : pi y = endKnot (K := K) side c) :
    normalProjection (L.chart (y,r.val)) = 0 := by
  by_contra hzero
  have hoff := (originalOffAxis_iff_normalProjection_ne_zero S.bundle (S.atlas.charts s)).2
    ⟨L.maps hp,hzero⟩
  apply hoff.2
  rw [L.physical _ hp]
  refine ⟨BoundaryConnectionRestriction.endSurfacePoint (d := d) side r c, ?_⟩
  rw [BoundaryConnectionRestriction.surfaceMap_endSurfacePoint]
  apply congrArg (openEndMap (d := d) side)
  exact Prod.ext hy.symm (Subtype.ext rfl)

theorem reference_axis_target (y : Y) (r : Completion.PositiveTime) (c : Circle)
    (hp : (y,r.val) ∈ L.chart.source) (hy : pi y = endKnot (K := K) side c) :
    fullEndTubePoint (d := d) side ((c,(0:KnotHolonomy.Family.KnotNormalTwoFrame.E2)),r) ∈ (S.atlas.charts s).chart.chart.target := by
  have ht := (S.atlas.charts s).chart.chart.map_source (L.maps hp)
  change uniformizingMap S.completion n (S.atlas.charts s).chart (L.chart (y,r.val)) ∈ _ at ht
  rw [L.physical _ hp] at ht
  simpa only [fullEndTubePoint, KnotHolonomy.Family.KnotTubeMap.tubeMap_zero, hy] using ht

variable (hS : S.GeometryConditions)

/-- The same given original normal chart, selected at the reference axis. -/
def referenceFullLift (y : Y) (r : Completion.PositiveTime) (hr : 1 < r.val) (c : Circle)
    (hp : (y,r.val) ∈ L.chart.source) (hy : pi y = endKnot (K := K) side c) :=
  atOriginalChart S hS s side r hr c (reference_axis_target L y r c hp hy)

theorem referenceFullLift_axis (y : Y) (r : Completion.PositiveTime) (hr : 1 < r.val)
    (c : Circle) (hp : (y,r.val) ∈ L.chart.source)
    (hy : pi y = endKnot (K := K) side c) :
    (referenceFullLift L hS y r hr c hp hy).chart (axisBasePoint (c,r)) = L.chart (y,r.val) := by
  apply axis_coordinate_eq
  · exact L.maps hp
  · exact reference_axis_zero L y r c hp hy
  · rw [L.physical _ hp]
    simp only [fullEndTubePoint, axisBasePoint, KnotHolonomy.Family.KnotTubeMap.tubeMap_zero, hy]

section AnyFullLift
variable {b : normalBase}
  (F : FullLift S.completion (S.atlas.charts s).chart side n b)

def toTube : PartialDiffeomorph J fullEndModel (Y × ℝ) fullEndSource ∞ :=
  L.chart.trans F.chart.symm

theorem toTube_physical_tuple (p : Y × ℝ) (hp : p ∈ (toTube L F).source) :
    (tubeMap (endKnot (K := K) side) (fullNativeCover n (toTube L F p)).1,
      (toTube L F p).2) = (pi p.1, ⟨p.2,L.positive p hp.1⟩) := by
  have hF := F.physical_square (toTube L F p) (F.chart.map_target hp.2)
  have hi : F.chart (F.chart.symm (L.chart p))=L.chart p := F.chart.right_inv hp.2
  change uniformizingMap S.completion n (S.atlas.charts s).chart
      (F.chart (F.chart.symm (L.chart p))) = _ at hF
  rw [hi] at hF
  apply (openEndMap_isOpenEmbedding S.completion side).injective
  exact hF.symm.trans (L.physical p hp.1)

theorem toTube_time (p : Y × ℝ) (hp : p ∈ (toTube L F).source) :
    (toTube L F p).2.val = p.2 :=
  congrArg (fun q : UnitS3 × Completion.PositiveTime => q.2.val)
    (toTube_physical_tuple L F p hp)

theorem toTube_boundary (p : Y × ℝ) (hp : p ∈ (toTube L F).source) :
    tubeMap (endKnot (K := K) side) (fullNativeCover n (toTube L F p)).1 = pi p.1 :=
  congrArg Prod.fst (toTube_physical_tuple L F p hp)

variable {s' : Completion.Surface d} {b' : normalBase}
  (F' : FullLift S.completion (S.atlas.charts s').chart side n b')

def translateReference (a : ℝ) :
    PartialDiffeomorph J 𝓘(ℝ,Model 4) (Y × ℝ) (Model 4) ∞ :=
  (productTranslate I (-a)).trans
    ((toTube L F).trans ((P043OriginalFullEndLift.shift a).trans F'.chart))

theorem translateReference_maps (a : ℝ) :
    MapsTo (translateReference L F F' a) (translateReference L F F' a).source
      ((originalNativeAtlas S).domain (.inl s')) := by
  intro p hp
  exact F'.target_uniform (F'.chart.map_source hp.2.2.2)

theorem translateReference_time (a : ℝ) (p : Y × ℝ)
    (hp : p ∈ (translateReference L F F' a).source) :
    (P043OriginalFullEndLift.shift a (toTube L F (productTranslate I (-a) p))).2.val = p.2 := by
  have htime := toTube_time L F (productTranslate I (-a) p) hp.2.1
  have hpos : 0<a+(toTube L F (productTranslate I (-a) p)).2.val :=
    (shift_source_iff a _).1 hp.2.2.1
  rw [shift_value a (toTube L F (productTranslate I (-a) p)) hpos]
  change a + (toTube L F (productTranslate I (-a) p)).2.val = p.2
  rw [htime]
  change a + (-a + p.2) = p.2
  ring

theorem translateReference_positive (a : ℝ) (p : Y × ℝ)
    (hp : p ∈ (translateReference L F F' a).source) : 0 < p.2 := by
  have h := (P043OriginalFullEndLift.shift a (toTube L F (productTranslate I (-a) p))).2.property
  rw [translateReference_time L F F' a p hp] at h
  exact h

theorem translateReference_deep (a : ℝ) (p : Y × ℝ)
    (hp : p ∈ (translateReference L F F' a).source) : 1 < p.2 := by
  have h := F'.source_time
    (P043OriginalFullEndLift.shift a (toTube L F (productTranslate I (-a) p))) hp.2.2.2
  rw [translateReference_time L F F' a p hp] at h
  exact h

theorem translateReference_physical (a : ℝ) (p : Y × ℝ)
    (hp : p ∈ (translateReference L F F' a).source) :
    uniformizingMap S.completion n (S.atlas.charts s').chart
        (translateReference L F F' a p) =
      openEndMap (d := d) side
        (pi p.1, ⟨p.2,translateReference_positive L F F' a p hp⟩) := by
  have hF := F'.physical_square
    (P043OriginalFullEndLift.shift a (toTube L F (productTranslate I (-a) p))) hp.2.2.2
  change uniformizingMap S.completion n (S.atlas.charts s').chart
    (translateReference L F F' a p) = _ at hF
  rw [hF]
  apply congrArg (openEndMap (d := d) side)
  apply Prod.ext
  · have hpos : 0<a+(toTube L F (productTranslate I (-a) p)).2.val :=
      (shift_source_iff a _).1 hp.2.2.1
    change tubeMap (endKnot (K:=K) side)
      (fullNativeCover n (P043OriginalFullEndLift.shift a
        (toTube L F (productTranslate I (-a) p)))).1=pi p.1
    rw [shift_value a (toTube L F (productTranslate I (-a) p)) hpos]
    exact toTube_boundary L F (productTranslate I (-a) p) hp.2.1
  · exact Subtype.ext (translateReference_time L F F' a p hp)

def translated (a : ℝ) : ReferenceLift S I pi side s' where
  chart := translateReference L F F' a
  maps := translateReference_maps L F F' a
  positive := translateReference_positive L F F' a
  physical := translateReference_physical L F F' a
end AnyFullLift

def atTime (y : Y) (r : Completion.PositiveTime) (hr : 1 < r.val) (c : Circle)
    (hp : (y,r.val) ∈ L.chart.source) (hy : pi y = endKnot (K := K) side c)
    (t : Completion.PositiveTime) (ht : 1 < t.val) :
    ReferenceLift S I pi side
      (BoundaryConnectionRestriction.endSurfacePoint (d := d) side t c) :=
  translated L (referenceFullLift L hS y r hr c hp hy)
    (actualFullLift S hS side t ht c) (t.val-r.val)

/-- Every requested point of the full positive end ray lies in its
constructed actual local lift, including the branch axis. -/
theorem atTime_center (y : Y) (r : Completion.PositiveTime) (hr : 1 < r.val) (c : Circle)
    (hp : (y,r.val) ∈ L.chart.source) (hy : pi y = endKnot (K := K) side c)
    (t : Completion.PositiveTime) (ht : 1 < t.val) :
    (y,t.val) ∈ (atTime L hS y r hr c hp hy t ht).chart.source := by
  let F := referenceFullLift L hS y r hr c hp hy
  let F' := actualFullLift S hS side t ht c
  let a := t.val-r.val
  have hshift : productTranslate I (-a) (y,t.val) = (y,r.val) := by
    apply Prod.ext
    · rfl
    · change -(t.val-r.val)+t.val=r.val
      ring
  have haxis : F.chart (axisBasePoint (c,r)) = L.chart (y,r.val) :=
    referenceFullLift_axis L hS y r hr c hp hy
  have htarget : L.chart (y,r.val) ∈ F.chart.target := by
    rw [← haxis]
    exact F.chart.map_source F.axis_mem
  have htube : toTube L F (y,r.val) = axisBasePoint (c,r) := by
    change F.chart.symm (L.chart (y,r.val)) = _
    rw [← haxis]
    exact F.chart.left_inv F.axis_mem
  have htime : a+r.val=t.val := by dsimp [a]; ring
  have hpos : 0<a+r.val := by rw [htime]; exact t.property
  have hnew := shift_axis a c r t htime
  change (y,t.val) ∈ (translateReference L F F' a).source
  refine ⟨mem_univ _, ?_⟩
  change productTranslate I (-a) (y,t.val)∈
    ((toTube L F).trans ((P043OriginalFullEndLift.shift a).trans F'.chart)).source
  rw [hshift]
  refine ⟨⟨hp,htarget⟩, ?_, ?_⟩
  · change toTube L F (y,r.val)∈(P043OriginalFullEndLift.shift a).source
    rw [htube]
    exact (shift_source_iff a _).2 hpos
  · change P043OriginalFullEndLift.shift a (toTube L F (y,r.val))∈F'.chart.source
    rw [htube,hnew]
    exact F'.axis_mem

theorem atTime_deep (y : Y) (r : Completion.PositiveTime) (hr : 1 < r.val)
    (c : Circle) (hp : (y,r.val) ∈ L.chart.source)
    (hy : pi y = endKnot (K := K) side c)
    (t : Completion.PositiveTime) (ht : 1 < t.val) (q : Y×ℝ)
    (hq : q∈(atTime L hS y r hr c hp hy t ht).chart.source) : 1<q.2 :=
  translateReference_deep L (referenceFullLift L hS y r hr c hp hy)
    (actualFullLift S hS side t ht c) (t.val-r.val) q hq

#print axioms reference_axis_zero
#print axioms referenceFullLift
#print axioms translateReference_physical
#print axioms translated
#print axioms atTime_center
end KnotHolonomy.P043OriginalEndReferenceTransport
