import KnotHolonomy.Unknotting.DiagramEquivalence.TripleDiskIsolation
import KnotHolonomy.Unknotting.DiagramEquivalence.TripleHeightOrder
import KnotHolonomy.Unknotting.DiagramEquivalence.ReidemeisterModelSeparation
import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramMotionTransport
import KnotHolonomy.Unknotting.DiagramEquivalence.SpatialMotionTransport
import KnotHolonomy.Unknotting.DiagramEquivalence.ExteriorHeightOrder
import KnotHolonomy.Unknotting.DiagramEquivalence.GenericEmbeddedPlanarMovie

/-!
# Concrete RIII attachment from actual supplied relative freezing

This intermediate module uses actual source and compact plane motions with
explicit fixing and freezing properties. It constructs the fixed planar
attachment and derives its labels from actual spatial embeddings. Existence
of RawFreezing is NOT proved here and remains a separate actual geometry obligation.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.TripleFrozenAttachment
open CommonTripleCoordinates TripleNormalizedMotion TripleBufferedMotion
  PlanarMovieJets GenericPlanarMovie PlanarMovieSeparation PlanarMovieFiniteness
  UniformCutoffMotions Reidemeister ReidemeisterModelSeparation

/-- The actual smooth plateau time, traversing the whole normalized event. -/
def quarterTime (l : ℝ) : ℝ := -(1/4)+(1/2)*Real.smoothTransition l

theorem quarterTime_contDiff : ContDiff ℝ ∞ quarterTime := by
  unfold quarterTime
  fun_prop

@[simp] theorem quarterTime_zero : quarterTime 0 = beforeTime := by norm_num [quarterTime,beforeTime]
@[simp] theorem quarterTime_one : quarterTime 1 = afterTime := by norm_num [quarterTime,afterTime]

theorem quarterTime_mem (l : ℝ) : quarterTime l ∈ cutoffInterval := by
  have h0 := Real.smoothTransition.nonneg l
  have h1 := Real.smoothTransition.le_one l
  constructor <;> dsimp [quarterTime] <;> linarith

variable {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} {D : CoordinateData H a x (basePoint H a x) U}
    {δ : ℝ}

/-- The compact whole source box fixed by the actual source tracking motion. -/
def sourceBox (B : BufferedData D δ) : Set Circle :=
  ⋃ i, (B.core.arcs i).chart '' Icc (-8 : ℝ) 8

/-- The full changing local source core. -/
def localCore (B : BufferedData D δ) : Set Circle :=
  {z | ∃ (i : Fin 3) (s : ℝ), |s| < 3/2 ∧ z = (B.core.arcs i).chart s}

def selectedExterior (B : BufferedData D δ) : Set Circle := (localCore B)ᶜ

/-- Actual motion data only: no attachment, over label, Diagram, or free
relation is among these fields. The source and plane maps are genuine. -/
structure RawFreezing (B : BufferedData D δ) where
  source : ℝ → DiagramMotionTransport.SourceChange
  source_smooth : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞
    (fun q : ℝ × Circle => source q.1 q.2)
  source_zero : ∀ z, source 0 z = z
  source_fixed : ∀ l z, z ∈ sourceBox B → source l z = z
  motion : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane
  support : Set Plane
  support_compact : IsCompact support
  fixed_off_support : ∀ t z, z ∉ support → motion (t,z) = z
  closed_disk_fixed : ∀ t z, z ∈ B.core.chart '' closedEuclideanDisk 5 → motion (t,z) = z
  exterior_frozen : ∀ t : unitInterval, ∀ z ∈ selectedExterior B,
    (motion.timeSlice t).symm
      (TripleDiskIsolation.normalizedCurve B (quarterTime (t : ℝ)) (source (t : ℝ) z)) =
        TripleDiskIsolation.normalizedCurve B beforeTime z

/-- The actual inverse-plane-frozen source-reparametrized curve. -/
def frozenCurve (B : BufferedData D δ) (R : RawFreezing B) (t : unitInterval) (z : Circle) : Plane :=
  (R.motion.timeSlice t).symm
    (TripleDiskIsolation.normalizedCurve B (quarterTime (t : ℝ)) (R.source (t : ℝ) z))

theorem core_mem_sourceBox (B : BufferedData D δ) {z : Circle} (hz : z ∈ localCore B) :
    z ∈ sourceBox B := by
  obtain ⟨i,s,hs,rfl⟩ := hz
  exact mem_iUnion.mpr ⟨i,mem_image_of_mem _ (abs_le.mp (by linarith : |s| ≤ 8))⟩

theorem core_covered (B : BufferedData D δ) {z : Circle} (hz : z ∈ localCore B) :
    covered B.core.arcs z := by
  obtain ⟨i,s,hs,hz⟩ := hz
  exact ⟨i,s,abs_lt.mp (by linarith : |s| < 10),hz.symm⟩

theorem arc_mem_selectedExterior (B : BufferedData D δ) (i : Fin 3) (s : ℝ)
    (hs : |s| < 10) (hcore : 3/2 ≤ |s|) :
    (B.core.arcs i).chart s ∈ selectedExterior B := by
  rintro ⟨j,u,hu,he⟩
  have hsi : s ∈ (B.core.arcs i).chart.source := by rw [(B.core.arcs i).source_eq]; exact abs_lt.mp hs
  have huj : u ∈ (B.core.arcs j).chart.source := by
    rw [(B.core.arcs j).source_eq]; exact abs_lt.mp (by linarith : |u| < 10)
  by_cases hij : i=j
  · subst j
    have hsu : s=u := (B.core.arcs i).chart.injOn hsi huj he
    rw [hsu] at hcore
    linarith
  · exact Set.disjoint_left.mp (B.core.arcs_disjoint i j hij)
      ((B.core.arcs i).chart.map_source hsi) (he ▸ (B.core.arcs j).chart.map_source huj)

theorem RawFreezing.inverse_fixed (B : BufferedData D δ) (R : RawFreezing B)
    (t : unitInterval) (z : Plane) (hz : z ∈ B.core.chart '' closedEuclideanDisk 5) :
    (R.motion.timeSlice t).symm z = z := by
  apply (R.motion.timeSlice t).injective
  change R.motion.timeSlice t ((R.motion.timeSlice t).symm z) = R.motion.timeSlice t z
  rw [(R.motion.timeSlice t).apply_symm_apply]
  exact (R.closed_disk_fixed t z hz).symm

theorem modelCore_mem_modelDisk (τ : ℝ) (ht : τ ∈ cutoffInterval) (i : Fin 3) (s : ℝ)
    (hs : |s| ≤ 3/2) : riiiTemplate τ i s ∈ modelDisk := by
  have hh := riii_core_mem_open_three τ i s (abs_le.mpr ht) hs
  change sqNorm (riiiTemplate τ i s) < (3 : ℝ)^2 at hh
  norm_num at hh
  change sqNorm (riiiTemplate τ i s) < 25
  linarith

theorem modelDisk_subset_closed_five : modelDisk ⊆ closedEuclideanDisk 5 := by
  intro z hz
  change sqNorm z < 25 at hz
  change sqNorm z ≤ (5 : ℝ)^2
  nlinarith

theorem frozenCurve_core (B : BufferedData D δ) (R : RawFreezing B) (t : unitInterval)
    (i : Fin 3) (s : ℝ) (hs : |s| ≤ 3/2) :
    frozenCurve B R t ((B.core.arcs i).chart s) = B.core.chart (riiiTemplate (quarterTime (t : ℝ)) i s) := by
  have hbox : (B.core.arcs i).chart s ∈ sourceBox B :=
    mem_iUnion.mpr ⟨i,mem_image_of_mem _ (abs_le.mp (by linarith : |s| ≤ 8))⟩
  unfold frozenCurve TripleDiskIsolation.normalizedCurve
  rw [R.source_fixed _ _ hbox,B.core.literal_identity _ (quarterTime_mem _) i s (by linarith)]
  exact RawFreezing.inverse_fixed B R t _
    (mem_image_of_mem _ (modelDisk_subset_closed_five (modelCore_mem_modelDisk _ (quarterTime_mem _) i s hs)))

theorem frozenCurve_literal (B : BufferedData D δ) (R : RawFreezing B) (t : unitInterval)
    (i : Fin 3) (s : ℝ) (hs : |s| < 10) :
    frozenCurve B R t ((B.core.arcs i).chart s) = B.core.chart (riiiTemplate (quarterTime (t : ℝ)) i s) := by
  by_cases hc : |s| ≤ 3/2
  · exact frozenCurve_core B R t i s hc
  · have hcollar : 3/2 ≤ |s| := (lt_of_not_ge hc).le
    rw [show frozenCurve B R t ((B.core.arcs i).chart s) =
      TripleDiskIsolation.normalizedCurve B beforeTime ((B.core.arcs i).chart s) from
        R.exterior_frozen t _ (arc_mem_selectedExterior B i s hs hcollar)]
    unfold TripleDiskIsolation.normalizedCurve
    rw [B.core.literal_identity beforeTime (by norm_num [beforeTime,cutoffInterval]) i s hs]
    rw [TripleBufferedMotion.template_static beforeTime i s hcollar,
      TripleBufferedMotion.template_static (quarterTime (t : ℝ)) i s hcollar]

@[simp] theorem frozenCurve_zero (B : BufferedData D δ) (R : RawFreezing B) (z : Circle) :
    frozenCurve B R 0 z = TripleDiskIsolation.normalizedCurve B beforeTime z := by
  unfold frozenCurve
  rw [show (0 : unitInterval).val = (0 : ℝ) from rfl,R.source_zero,quarterTime_zero]
  change R.motion.symm (0,TripleDiskIsolation.normalizedCurve B beforeTime z) = _
  exact R.motion.symm.apply_zero _

/-- Outside the local changing core the actual frozen curve is constant. -/
theorem frozenCurve_exterior (B : BufferedData D δ) (R : RawFreezing B)
    (t : unitInterval) (z : Circle) (hz : z ∈ selectedExterior B) :
    frozenCurve B R t z = frozenCurve B R 0 z := by
  rw [frozenCurve_zero]
  exact R.exterior_frozen t z hz





/-- Actual frozen changes occur only in the physical generator disk. -/
theorem frozenCurve_change_in_disk (B : BufferedData D δ) (R : RawFreezing B)
    (t : unitInterval) (z : Circle) (hne : frozenCurve B R 0 z ≠ frozenCurve B R t z) :
    frozenCurve B R 0 z ∈ B.core.chart '' modelDisk ∧
      frozenCurve B R t z ∈ B.core.chart '' modelDisk := by
  have hz : z ∈ localCore B := by
    by_contra hn
    exact hne (frozenCurve_exterior B R t z hn).symm
  obtain ⟨i,s,hs,rfl⟩ := hz
  rw [frozenCurve_core B R 0 i s hs.le,frozenCurve_core B R t i s hs.le]
  exact ⟨mem_image_of_mem _ (modelCore_mem_modelDisk _ (quarterTime_mem _) i s hs.le),
    mem_image_of_mem _ (modelCore_mem_modelDisk _ (quarterTime_mem _) i s hs.le)⟩

/-- Any exterior planar value has both its source and every equal-value
partner outside the actual changing core. -/
theorem frozenCurve_outside_disk (B : BufferedData D δ) (R : RawFreezing B)
    (t : unitInterval) (z : Circle) (hz : frozenCurve B R t z ∉ B.core.chart '' modelDisk) :
    z ∈ selectedExterior B := by
  rintro ⟨i,s,hs,rfl⟩
  apply hz
  rw [frozenCurve_core B R t i s hs.le]
  exact mem_image_of_mem _ (modelCore_mem_modelDisk _ (quarterTime_mem _) i s hs.le)

private theorem frozenCurve_capture_of_freezing (B : BufferedData D δ) (R : RawFreezing B)
    (hcapture : ∀ τ ∈ cutoffInterval, ∀ z : Circle,
      TripleDiskIsolation.normalizedCurve B τ z ∈ B.core.chart '' TripleDiskIsolation.disk8 →
      ∃ (i : Fin 3) (s : ℝ), |s| < 8 ∧ z = (B.core.arcs i).chart s ∧
        TripleDiskIsolation.normalizedCurve B τ z = B.core.chart (riiiTemplate τ i s))
    (t : unitInterval) (z : Circle)
    (hz : frozenCurve B R t z ∈ B.core.chart '' modelDisk) : covered B.core.arcs z := by
  obtain ⟨q,hq,hqz⟩ := hz
  have hfix : R.motion.timeSlice t (B.core.chart q) = B.core.chart q :=
    R.closed_disk_fixed t _ (mem_image_of_mem _ (modelDisk_subset_closed_five hq))
  have hn : TripleDiskIsolation.normalizedCurve B (quarterTime (t : ℝ)) (R.source (t : ℝ) z) =
      B.core.chart q := by
    calc
      _ = R.motion.timeSlice t (frozenCurve B R t z) :=
        ((R.motion.timeSlice t).apply_symm_apply _).symm
      _ = R.motion.timeSlice t (B.core.chart q) := congrArg (R.motion.timeSlice t) hqz.symm
      _ = B.core.chart q := hfix
  obtain ⟨i,s,hs,hsource,_⟩ := hcapture _ (quarterTime_mem _) _
    ⟨q,TripleDiskIsolation.modelDisk_subset_disk8 hq,hn.symm⟩
  have hbox : R.source (t : ℝ) z ∈ sourceBox B := by
    rw [hsource]
    exact mem_iUnion.mpr ⟨i,mem_image_of_mem _ (abs_le.mp hs.le)⟩
  have hσ : R.source (t : ℝ) z = z :=
    (R.source (t : ℝ)).injective (R.source_fixed (t : ℝ) _ hbox)
  exact ⟨i,s,abs_lt.mp (by linarith : |s| < 10),(hσ.symm.trans hsource).symm⟩

/-- The actual source-pulled height of the frozen spatial movie. -/
def frozenHeight (B : BufferedData D δ) (R : RawFreezing B) (t : unitInterval) (z : Circle) : ℝ :=
  perturb H a (x.1+δ*quarterTime (t : ℝ))
    (B.core.sourceMotion (quarterTime (t : ℝ)) (R.source (t : ℝ) z)) 2

/-- The actual spatial frozen movie, through genuine source and target
changes. Every slice remains an embedding even at the critical projection. -/
def frozenSpace (B : BufferedData D δ) (R : RawFreezing B) (q : unitInterval × Circle) : Space :=
  SpatialMotionTransport.transport (perturb H a (x.1+δ*quarterTime (q.1 : ℝ)))
    ((R.source (q.1 : ℝ)).trans (B.core.sourceMotion (quarterTime (q.1 : ℝ))))
    ((B.core.planeMotion (quarterTime (q.1 : ℝ))).trans (R.motion.timeSlice q.1).symm) q.2

@[simp] theorem frozenSpace_projection (B : BufferedData D δ) (R : RawFreezing B)
    (t : unitInterval) (z : Circle) : PlanarLift.projection (frozenSpace B R (t,z)) = frozenCurve B R t z := by
  rw [frozenSpace,SpatialMotionTransport.transport_projection]
  rfl

@[simp] theorem frozenSpace_height (B : BufferedData D δ) (R : RawFreezing B)
    (t : unitInterval) (z : Circle) : frozenSpace B R (t,z) 2 = frozenHeight B R t z := rfl

theorem frozenSpace_isSmoothEmbedding (B : BufferedData D δ) (R : RawFreezing B)
    (t : unitInterval)
    (hemb : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (perturb H a (x.1+δ*quarterTime (t : ℝ)))) :
    IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun z => frozenSpace B R (t,z)) := by
  unfold frozenSpace
  exact SpatialMotionTransport.transport_isSmoothEmbedding hemb
    ((R.source (t : ℝ)).trans (B.core.sourceMotion (quarterTime (t : ℝ))))
    ((B.core.planeMotion (quarterTime (t : ℝ))).trans (R.motion.timeSlice t).symm)

/-- Actual smooth original, normalized, and source movies yield the continuous
spatial movie needed for height order through the critical time. -/
theorem frozenSpace_continuous
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (B : BufferedData D δ) (R : RawFreezing B) : Continuous (frozenSpace B R) := by
  have ht : ContDiff ℝ ∞ (fun l : ℝ => x.1+δ*quarterTime l) :=
    contDiff_const.add (contDiff_const.mul quarterTime_contDiff)
  have hρ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞
      (fun q : ℝ × Circle => B.core.sourceMotion (quarterTime q.1) (R.source q.1 q.2)) :=
    B.core.sourceMotion_smooth.comp
      ((quarterTime_contDiff.contMDiff.comp contMDiff_fst).prodMk R.source_smooth)
  have hg : Continuous (fun q : unitInterval × Circle => perturb H a (x.1+δ*quarterTime (q.1 : ℝ))
      (B.core.sourceMotion (quarterTime (q.1 : ℝ)) (R.source (q.1 : ℝ) q.2))) :=
    (GenericEmbeddedPlanarMovie.spatialFamily_contMDiff hH a).continuous.comp
      ((ht.continuous.comp continuous_subtype_val).comp continuous_fst |>.prodMk
        (hρ.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
  have hp : Continuous (fun q : unitInterval × Circle => TripleDiskIsolation.normalizedCurve B
      (quarterTime (q.1 : ℝ)) (R.source (q.1 : ℝ) q.2)) :=
    B.core.planeMotion_smooth.continuous.comp
      (((quarterTime_contDiff.continuous.comp continuous_subtype_val).comp continuous_fst).prodMk
        (PlanarLift.projection.continuous.comp hg))
  have hf : Continuous (fun q : unitInterval × Circle => frozenCurve B R q.1 q.2) :=
    R.motion.symm.contMDiff.continuous.comp (continuous_fst.prodMk hp)
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun q : unitInterval × Circle => frozenSpace B R q 0)
    have he : (fun q : unitInterval × Circle => frozenSpace B R q 0) =
        (fun q : unitInterval × Circle => frozenCurve B R q.1 q.2 0) := by
      funext q
      simpa [PlanarLift.projection] using! congrArg (fun p : Plane => p 0) (frozenSpace_projection B R q.1 q.2)
    rw [he]
    exact (continuous_apply 0).comp hf
  · change Continuous (fun q : unitInterval × Circle => frozenSpace B R q 1)
    have he : (fun q : unitInterval × Circle => frozenSpace B R q 1) =
        (fun q : unitInterval × Circle => frozenCurve B R q.1 q.2 1) := by
      funext q
      simpa [PlanarLift.projection] using! congrArg (fun p : Plane => p 1) (frozenSpace_projection B R q.1 q.2)
    rw [he]
    exact (continuous_apply 1).comp hf
  · change Continuous (fun q : unitInterval × Circle => frozenHeight B R q.1 q.2)
    exact (continuous_apply 2).comp hg

/-- Actual uniform branch rank and actual compatible height determine every
local template crossing label of an actual frozen endpoint Diagram. -/
theorem local_over_of_freezing (B : BufferedData D δ) (R : RawFreezing B)
    (rank : Equiv.Perm (Fin 3)) (t : unitInterval) (Q : Diagram)
    (hQ : ∀ z, Q.curve z = frozenCurve B R t z)
    (hhQ : CompatibleHeight Q (frozenHeight B R t))
    (hrank : ∀ i j : Fin 3, i ≠ j → ∀ s ∈ Icc (-10 : ℝ) 10, ∀ u ∈ Icc (-10 : ℝ) 10,
      perturb H a (x.1+δ*quarterTime (t : ℝ))
        (B.core.sourceMotion (quarterTime (t : ℝ)) ((B.core.arcs i).chart s)) 2 >
        perturb H a (x.1+δ*quarterTime (t : ℝ))
          (B.core.sourceMotion (quarterTime (t : ℝ)) ((B.core.arcs j).chart u)) 2 ↔ rank j < rank i)
    (i j : Fin 3) (s u : ℝ) (hs : s ∈ Ioo (-10 : ℝ) 10) (hu : u ∈ Ioo (-10 : ℝ) 10)
    (c : OrderedDouble Q.curve) (hc : c.val = ((B.core.arcs i).chart s,(B.core.arcs j).chart u)) :
    Q.over c = riiiOver rank i s j u := by
  have hn : (i,s) ≠ (j,u) := by
    intro he
    have hi : i=j := congrArg Prod.fst he
    have hsu : s=u := congrArg Prod.snd he
    apply c.property.1
    simp only [hc,hi,hsu]
  have he : riiiTemplate (quarterTime (t : ℝ)) i s = riiiTemplate (quarterTime (t : ℝ)) j u := by
    apply B.core.chart.injective
    change B.core.chart (riiiTemplate (quarterTime (t : ℝ)) i s) =
      B.core.chart (riiiTemplate (quarterTime (t : ℝ)) j u)
    rw [← frozenCurve_literal B R t i s (abs_lt.mpr hs),
      ← frozenCurve_literal B R t j u (abs_lt.mpr hu),← hQ,← hQ]
    simpa only [hc] using c.property.2
  obtain ⟨hij,hsq,huq⟩ := riii_collision_capture _ i j s u (abs_le.mpr (quarterTime_mem _)) hn he
  have hbox (k : Fin 3) (v : ℝ) (hv : |v| ≤ 1/4) : (B.core.arcs k).chart v ∈ sourceBox B :=
    mem_iUnion.mpr ⟨k,mem_image_of_mem _ (abs_le.mp (by linarith : |v| ≤ 8))⟩
  apply Bool.eq_iff_iff.mpr
  rw [← hhQ.order c]

  rw [hc]
  unfold frozenHeight
  rw [R.source_fixed _ _ (hbox i s hsq),R.source_fixed _ _ (hbox j u huq)]
  simpa only [riiiOver,decide_eq_true_eq] using
    hrank i j hij s ⟨hs.1.le,hs.2.le⟩ u ⟨hu.1.le,hu.2.le⟩




/-- Genuine endpoint Diagram transport through the two actual source/plane
changes. Only the endpoint original projection is required to be regular. -/
def frozenDiagram (B : BufferedData D δ) (R : RawFreezing B) (t : unitInterval) (Q : Diagram) : Diagram :=
  DiagramMotionTransport.transport
    (DiagramMotionTransport.transport Q (B.core.sourceMotion (quarterTime (t : ℝ)))
      (B.core.planeMotion (quarterTime (t : ℝ))))
    (R.source (t : ℝ)) (R.motion.timeSlice t).symm

theorem frozenDiagram_curve_of_freezing (B : BufferedData D δ) (R : RawFreezing B)
    (t : unitInterval) (Q : Diagram)
    (hQ : ∀ z, Q.curve z = planeFamily H a (x.1+δ*quarterTime (t : ℝ)) z) :
    ∀ z, (frozenDiagram B R t Q).curve z = frozenCurve B R t z := by
  intro z
  change (R.motion.timeSlice t).symm (B.core.planeMotion (quarterTime (t : ℝ))
    (Q.curve (B.core.sourceMotion (quarterTime (t : ℝ)) (R.source (t : ℝ) z)))) = _
  rw [hQ]
  rfl

theorem frozenDiagram_height_of_freezing (B : BufferedData D δ) (R : RawFreezing B)
    (t : unitInterval) (Q : Diagram)
    (hhQ : CompatibleHeight Q (fun z => perturb H a (x.1+δ*quarterTime (t : ℝ)) z 2)) :
    CompatibleHeight (frozenDiagram B R t Q) (frozenHeight B R t) :=
  DiagramMotionTransport.compatible_transport _ _
    (DiagramMotionTransport.compatible_transport Q _ hhQ _ _) _ _

private theorem freeEquiv_normalizedDiagram (B : BufferedData D δ) (τ : ℝ) (Q : Diagram) :
    FreeEquiv Q (DiagramMotionTransport.transport Q (B.core.sourceMotion τ) (B.core.planeMotion τ)) := by
  obtain ⟨Ψ,hfix,hfinal⟩ := B.core.planeMotion_endpoint τ
  exact DiagramMotionTransport.freeEquiv_transport Q _ _ Ψ B.core.planeSupport
    B.core.planeSupport_compact hfix hfinal

theorem freeEquiv_frozenDiagram_zero_of_freezing (B : BufferedData D δ) (R : RawFreezing B)
    (Q : Diagram) : FreeEquiv Q (frozenDiagram B R 0 Q) := by
  let N := DiagramMotionTransport.transport Q (B.core.sourceMotion (quarterTime (0 : ℝ)))
    (B.core.planeMotion (quarterTime (0 : ℝ)))
  apply (freeEquiv_normalizedDiagram B (quarterTime (0 : ℝ)) Q).trans
  apply (N.freeEquiv_reparam (R.source 0)).trans
  exact DiagramMotionTransport.freeEquiv_mapPlane_of_endpoint _ _
    (TauCeti.Diffeotopy.refl 𝓘(ℝ, Plane) ∞ Plane) ∅ isCompact_empty
    (by intro t z hz; rfl) (fun z => (R.motion.symm.apply_zero z).symm)

theorem freeEquiv_frozenDiagram_one_of_freezing (B : BufferedData D δ) (R : RawFreezing B)
    (Q : Diagram) : FreeEquiv Q (frozenDiagram B R 1 Q) := by
  let N := DiagramMotionTransport.transport Q (B.core.sourceMotion (quarterTime (1 : ℝ)))
    (B.core.planeMotion (quarterTime (1 : ℝ)))
  exact (freeEquiv_normalizedDiagram B (quarterTime (1 : ℝ)) Q).trans
    ((N.freeEquiv_reparam (R.source 1)).trans
      (DiagramMotionTransport.freeEquiv_mapPlane_inverse _ R.motion R.support
        R.support_compact R.fixed_off_support))

/-- CONDITIONAL actual RIII assembly. The actual generic movie derives the
isolation and height rank. Given genuine raw fixing/freezing motions, the
endpoint transports construct every LocalTangleReplacement field and the
independent RIII generator. Existence of RawFreezing is NOT proved here. -/
theorem exists_attachment_of_freezing {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodSeparated H a) (x : AngleConfig 3)
    (hx : x ∈ domain 3) (hz : test tripleTest H (a,x) = 0)
    (hemb : ∀ t ∈ Icc (0 : ℝ) 1, IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (perturb H a t))
    {U : Set PlanarMovieJets.Plane} (D : CoordinateData H a x (basePoint H a x) U) :
    ∃ rank : Equiv.Perm (Fin 3), ∃ ε : ℝ, 0 < ε ∧ ∀ δ, 0 < δ → δ < ε →
      ∀ B : BufferedData D δ, ∀ R : RawFreezing B, ∀ Qb Qa : Diagram,
        (∀ z, Qb.curve z = planeFamily H a (x.1+δ*beforeTime) z) →
        CompatibleHeight Qb (fun z => perturb H a (x.1+δ*beforeTime) z 2) →
        (∀ z, Qa.curve z = planeFamily H a (x.1+δ*afterTime) z) →
        CompatibleHeight Qa (fun z => perturb H a (x.1+δ*afterTime) z 2) →
        ∃ Db Da : Diagram,
          (∀ z, Db.curve z = frozenCurve B R 0 z) ∧
          (∀ z, Da.curve z = frozenCurve B R 1 z) ∧
          CompatibleHeight Db (frozenHeight B R 0) ∧
          CompatibleHeight Da (frozenHeight B R 1) ∧
          FreeEquiv Qb Db ∧ FreeEquiv Qa Da ∧
          Nonempty (LocalTangleReplacement 3 (riiiTemplate beforeTime) (riiiTemplate afterTime)
            (riiiOver rank) Db Da) ∧ FreeEquiv Qb Qa := by
  obtain ⟨ri,hri,hcapture⟩ := TripleDiskIsolation.exists_disk8_capture hH hg x hx hz D
  obtain ⟨rank,_,rh,hrh,hheight⟩ := TripleHeightOrder.exists_normalized_branch_height_rank
    hH x hx hz (hemb x.1 ⟨hx.1.1.le,hx.1.2.le⟩) D
  refine ⟨rank,min ri (min rh (min x.1 (1-x.1))),
    lt_min hri (lt_min hrh (lt_min hx.1.1 (by linarith [hx.1.2]))),?_⟩
  intro δ hδ hsmall B R Qb Qa hQb hhQb hQa hhQa
  have hδi : δ < ri := hsmall.trans_le (min_le_left _ _)
  have hδh : δ < rh := hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδx : δ < x.1 := hsmall.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ1 : δ < 1-x.1 := hsmall.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have htime (l : ℝ) : x.1+δ*quarterTime l ∈ Icc (0 : ℝ) 1 := by
    have hb : |δ*quarterTime l| ≤ δ/4 := by
      rw [abs_mul,abs_of_pos hδ]
      exact (mul_le_mul_of_nonneg_left (abs_le.mpr (quarterTime_mem l)) hδ.le).trans (by ring_nf; rfl)
    constructor <;> linarith [(abs_le.mp hb).1,(abs_le.mp hb).2]
  let Db := frozenDiagram B R 0 Qb
  let Da := frozenDiagram B R 1 Qa
  have hDb : ∀ z, Db.curve z = frozenCurve B R 0 z :=
    frozenDiagram_curve_of_freezing B R 0 Qb (by simpa using hQb)
  have hDa : ∀ z, Da.curve z = frozenCurve B R 1 z :=
    frozenDiagram_curve_of_freezing B R 1 Qa (by simpa using hQa)
  have hhDb : CompatibleHeight Db (frozenHeight B R 0) :=
    frozenDiagram_height_of_freezing B R 0 Qb (by simpa using hhQb)
  have hhDa : CompatibleHeight Da (frozenHeight B R 1) :=
    frozenDiagram_height_of_freezing B R 1 Qa (by simpa using hhQa)
  have hfb : FreeEquiv Qb Db := freeEquiv_frozenDiagram_zero_of_freezing B R Qb
  have hfa : FreeEquiv Qa Da := freeEquiv_frozenDiagram_one_of_freezing B R Qa
  have hcont : Continuous (frozenSpace B R) := frozenSpace_continuous hH B R
  have hinj (t : unitInterval) : Injective (fun z => frozenSpace B R (t,z)) :=
    (frozenSpace_isSmoothEmbedding B R t (hemb _ (htime _))).isEmbedding.injective
  have hpDb : ∀ z, Db.curve z = PlanarLift.projection (frozenSpace B R (0,z)) :=
    fun z => (hDb z).trans (frozenSpace_projection B R 0 z).symm
  have hpDa : ∀ z, Da.curve z = PlanarLift.projection (frozenSpace B R (1,z)) :=
    fun z => (hDa z).trans (frozenSpace_projection B R 1 z).symm
  have W : LocalTangleReplacement 3 (riiiTemplate beforeTime) (riiiTemplate afterTime)
      (riiiOver rank) Db Da := by
    refine {
      planeChart := B.core.chart
      arcs := B.core.arcs
      disjoint_arcs := B.core.arcs_disjoint
      before_eq := ?_
      after_eq := ?_
      no_other_strands := ?_
      exterior_eq := ?_
      change_in_disk := ?_
      exterior_over := ?_
      before_over := ?_
      after_over := ?_ }
    · intro i s hs
      rw [hDb,frozenCurve_literal B R 0 i s (abs_lt.mpr hs)]
      simp
    · intro i s hs
      rw [hDa,frozenCurve_literal B R 1 i s (abs_lt.mpr hs)]
      simp
    · intro z hz
      rcases hz with hb | ha
      · exact frozenCurve_capture_of_freezing B R (hcapture δ hδ hδi B) 0 z (by simpa only [hDb] using hb)
      · exact frozenCurve_capture_of_freezing B R (hcapture δ hδ hδi B) 1 z (by simpa only [hDa] using ha)
    · intro z hz
      rw [hDa,hDb]
      exact frozenCurve_exterior B R 1 z (fun hc => hz (core_covered B hc))
    · intro z hn
      rw [hDb,hDa] at hn ⊢
      exact frozenCurve_change_in_disk B R 1 z hn
    · intro c d hpair hout
      have hxC := frozenCurve_outside_disk B R 0 c.val.1 (by simpa only [hDb] using hout)
      have hyC : c.val.2 ∈ selectedExterior B := by
        apply frozenCurve_outside_disk B R 0 c.val.2
        rw [← hDb c.val.2,← c.property.2]
        exact hout
      exact ExteriorHeightOrder.over_eq_of_frozen_projection_on_unitInterval (frozenSpace B R) hcont hinj
        Db Da hpDb hpDa hhDb hhDa (selectedExterior B)
        (fun t z hz => by simpa only [frozenSpace_projection] using frozenCurve_exterior B R t z hz)
        c d hpair hxC hyC
    · intro i j s u hs hu c hc
      exact local_over_of_freezing B R rank 0 Db hDb hhDb
        (hheight δ hδ hδh B.core _ (quarterTime_mem _)) i j s u hs hu c hc
    · intro i j s u hs hu c hc
      exact local_over_of_freezing B R rank 1 Da hDa hhDa
        (hheight δ hδ hδh B.core _ (quarterTime_mem _)) i j s u hs hu c hc
  have hri : FreeEquiv Db Da := FreeStep.freeEquiv (FreeStep.riii ⟨rank,⟨W⟩⟩)
  exact ⟨Db,Da,hDb,hDa,hhDb,hhDa,hfb,hfa,⟨W⟩,hfb.trans (hri.trans hfa.symm)⟩






/-- Direct CONDITIONAL free-equivalence interface. The genuine RawFreezing
motion must still be constructed separately for an actual generic RIII event. -/
theorem exists_freeEquiv_of_freezing {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodSeparated H a) (x : AngleConfig 3)
    (hx : x ∈ domain 3) (hz : test tripleTest H (a,x) = 0)
    (hemb : ∀ t ∈ Icc (0 : ℝ) 1, IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (perturb H a t))
    {U : Set PlanarMovieJets.Plane} (D : CoordinateData H a x (basePoint H a x) U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ, 0 < δ → δ < ε →
      ∀ B : BufferedData D δ, ∀ _R : RawFreezing B, ∀ Qb Qa : Diagram,
        (∀ z, Qb.curve z = planeFamily H a (x.1+δ*beforeTime) z) →
        CompatibleHeight Qb (fun z => perturb H a (x.1+δ*beforeTime) z 2) →
        (∀ z, Qa.curve z = planeFamily H a (x.1+δ*afterTime) z) →
        CompatibleHeight Qa (fun z => perturb H a (x.1+δ*afterTime) z 2) → FreeEquiv Qb Qa := by
  obtain ⟨rank,ε,hε,hattach⟩ := exists_attachment_of_freezing hH hg x hx hz hemb D
  refine ⟨ε,hε,?_⟩
  intro δ hδ hsmall B R Qb Qa hQb hhQb hQa hhQa
  obtain ⟨Db,Da,_,_,_,_,_,_,_,hfree⟩ := hattach δ hδ hsmall B R Qb Qa hQb hhQb hQa hhQa
  exact hfree

end KnotHolonomy.Unknotting.DiagramEquivalence.TripleFrozenAttachment

