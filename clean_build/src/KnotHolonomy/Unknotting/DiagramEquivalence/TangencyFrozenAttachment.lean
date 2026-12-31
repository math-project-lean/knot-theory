import KnotHolonomy.Unknotting.DiagramEquivalence.TangencyDiskIsolation
import KnotHolonomy.Unknotting.DiagramEquivalence.TangencyHeightOrder
import KnotHolonomy.Unknotting.DiagramEquivalence.ReidemeisterModelSeparation
import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramMotionTransport
import KnotHolonomy.Unknotting.DiagramEquivalence.SpatialMotionTransport
import KnotHolonomy.Unknotting.DiagramEquivalence.ExteriorHeightOrder
import KnotHolonomy.Unknotting.DiagramEquivalence.GenericEmbeddedPlanarMovie

/-!
# Concrete RII attachment from actual supplied relative freezing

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

namespace KnotHolonomy.Unknotting.DiagramEquivalence.TangencyFrozenAttachment
open CommonTangencyCoordinates TangencyNormalizedMotion TangencyBranchNormalForm TangencyMoveLocalization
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

variable {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)}
    {C : Coordinates R x.2} {d : ℝ}

/-- The SAME actual normalized source and arc identities give precisely the
physical branch height with its signed quadratic time. -/
@[simp] theorem normalized_branchHeight (N : NormalizedData R C d) (τ : ℝ) (i : Fin 2) (s : ℝ) :
    perturb H a (x.1+R.scale*d^2*τ) (N.sourceMotion τ ((N.arcs i).chart s)) 2 =
      TangencyHeightOrder.branchHeight R C i (d,τ,s) := by
  rw [N.sourceMotion_eq,N.arcs_formula]
  rfl

/-- The compact whole source box fixed by the actual source tracking motion. -/
def sourceBox (N : NormalizedData R C d) : Set Circle :=
  ⋃ i, (N.arcs i).chart '' Icc (-8 : ℝ) 8

/-- The full changing local source core. -/
def localCore (N : NormalizedData R C d) : Set Circle :=
  {z | ∃ (i : Fin 2) (s : ℝ), |s| < 3/2 ∧ z = (N.arcs i).chart s}

def selectedExterior (N : NormalizedData R C d) : Set Circle := (localCore N)ᶜ

/-- Actual motion data only: no attachment, over label, Diagram, or free
relation is among these fields. The source and plane maps are genuine. -/
structure RawFreezing (N : NormalizedData R C d) where
  source : ℝ → DiagramMotionTransport.SourceChange
  source_smooth : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞
    (fun q : ℝ × Circle => source q.1 q.2)
  source_zero : ∀ z, source 0 z = z
  source_fixed : ∀ l z, z ∈ sourceBox N → source l z = z
  motion : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane
  support : Set Plane
  support_compact : IsCompact support
  fixed_off_support : ∀ t z, z ∉ support → motion (t,z) = z
  closed_disk_fixed : ∀ t z, z ∈ N.chart '' closedEuclideanDisk 5 → motion (t,z) = z
  exterior_frozen : ∀ t : unitInterval, ∀ z ∈ selectedExterior N,
    (motion.timeSlice t).symm
      (TangencyDiskIsolation.normalizedCurve N (quarterTime (t : ℝ)) (source (t : ℝ) z)) =
        TangencyDiskIsolation.normalizedCurve N beforeTime z

/-- The actual inverse-plane-frozen source-reparametrized curve. -/
def frozenCurve (N : NormalizedData R C d) (F : RawFreezing N) (t : unitInterval) (z : Circle) : Plane :=
  (F.motion.timeSlice t).symm
    (TangencyDiskIsolation.normalizedCurve N (quarterTime (t : ℝ)) (F.source (t : ℝ) z))

theorem core_mem_sourceBox (N : NormalizedData R C d) {z : Circle} (hz : z ∈ localCore N) :
    z ∈ sourceBox N := by
  obtain ⟨i,s,hs,rfl⟩ := hz
  exact mem_iUnion.mpr ⟨i,mem_image_of_mem _ (abs_le.mp (by linarith : |s| ≤ 8))⟩

theorem core_covered (N : NormalizedData R C d) {z : Circle} (hz : z ∈ localCore N) :
    covered N.arcs z := by
  obtain ⟨i,s,hs,hz⟩ := hz
  exact ⟨i,s,abs_lt.mp (by linarith : |s| < 10),hz.symm⟩

theorem arc_mem_selectedExterior (N : NormalizedData R C d) (i : Fin 2) (s : ℝ)
    (hs : |s| < 10) (hcore : 3/2 ≤ |s|) :
    (N.arcs i).chart s ∈ selectedExterior N := by
  rintro ⟨j,u,hu,he⟩
  have hsi : s ∈ (N.arcs i).chart.source := by rw [(N.arcs i).source_eq]; exact abs_lt.mp hs
  have huj : u ∈ (N.arcs j).chart.source := by
    rw [(N.arcs j).source_eq]; exact abs_lt.mp (by linarith : |u| < 10)
  by_cases hij : i=j
  · subst j
    have hsu : s=u := (N.arcs i).chart.injOn hsi huj he
    rw [hsu] at hcore
    linarith
  · exact Set.disjoint_left.mp (N.arcs_disjoint i j hij)
      ((N.arcs i).chart.map_source hsi) (he ▸ (N.arcs j).chart.map_source huj)

theorem RawFreezing.inverse_fixed (N : NormalizedData R C d) (F : RawFreezing N)
    (t : unitInterval) (z : Plane) (hz : z ∈ N.chart '' closedEuclideanDisk 5) :
    (F.motion.timeSlice t).symm z = z := by
  apply (F.motion.timeSlice t).injective
  change F.motion.timeSlice t ((F.motion.timeSlice t).symm z) = F.motion.timeSlice t z
  rw [(F.motion.timeSlice t).apply_symm_apply]
  exact (F.closed_disk_fixed t z hz).symm

theorem modelCore_mem_modelDisk (τ : ℝ) (ht : τ ∈ cutoffInterval) (i : Fin 2) (s : ℝ)
    (hs : |s| ≤ 3/2) : riiTemplate τ i s ∈ modelDisk := by
  have hh := rii_core_mem_open_three τ i s (abs_le.mpr ht) hs
  change sqNorm (riiTemplate τ i s) < (3 : ℝ)^2 at hh
  norm_num at hh
  change sqNorm (riiTemplate τ i s) < 25
  linarith

theorem modelDisk_subset_closed_five : modelDisk ⊆ closedEuclideanDisk 5 := by
  intro z hz
  change sqNorm z < 25 at hz
  change sqNorm z ≤ (5 : ℝ)^2
  nlinarith

theorem frozenCurve_core (N : NormalizedData R C d) (F : RawFreezing N) (t : unitInterval)
    (i : Fin 2) (s : ℝ) (hs : |s| ≤ 3/2) :
    frozenCurve N F t ((N.arcs i).chart s) = N.chart (riiTemplate (quarterTime (t : ℝ)) i s) := by
  have hbox : (N.arcs i).chart s ∈ sourceBox N :=
    mem_iUnion.mpr ⟨i,mem_image_of_mem _ (abs_le.mp (by linarith : |s| ≤ 8))⟩
  unfold frozenCurve TangencyDiskIsolation.normalizedCurve
  rw [F.source_fixed _ _ hbox,N.literal_identity _ (quarterTime_mem _) i s (by linarith)]
  exact RawFreezing.inverse_fixed N F t _
    (mem_image_of_mem _ (modelDisk_subset_closed_five (modelCore_mem_modelDisk _ (quarterTime_mem _) i s hs)))

theorem frozenCurve_literal (N : NormalizedData R C d) (F : RawFreezing N) (t : unitInterval)
    (i : Fin 2) (s : ℝ) (hs : |s| < 10) :
    frozenCurve N F t ((N.arcs i).chart s) = N.chart (riiTemplate (quarterTime (t : ℝ)) i s) := by
  by_cases hc : |s| ≤ 3/2
  · exact frozenCurve_core N F t i s hc
  · have hcollar : 3/2 ≤ |s| := (lt_of_not_ge hc).le
    rw [show frozenCurve N F t ((N.arcs i).chart s) =
      TangencyDiskIsolation.normalizedCurve N beforeTime ((N.arcs i).chart s) from
        F.exterior_frozen t _ (arc_mem_selectedExterior N i s hs hcollar)]
    unfold TangencyDiskIsolation.normalizedCurve
    rw [N.literal_identity beforeTime (by norm_num [beforeTime,cutoffInterval]) i s hs.le]
    rw [TangencyNormalizedMotion.template_static beforeTime i s hcollar,
      TangencyNormalizedMotion.template_static (quarterTime (t : ℝ)) i s hcollar]

@[simp] theorem frozenCurve_zero (N : NormalizedData R C d) (F : RawFreezing N) (z : Circle) :
    frozenCurve N F 0 z = TangencyDiskIsolation.normalizedCurve N beforeTime z := by
  unfold frozenCurve
  rw [show (0 : unitInterval).val = (0 : ℝ) from rfl,F.source_zero,quarterTime_zero]
  change F.motion.symm (0,TangencyDiskIsolation.normalizedCurve N beforeTime z) = _
  exact F.motion.symm.apply_zero _

/-- Outside the local changing core the actual frozen curve is constant. -/
theorem frozenCurve_exterior (N : NormalizedData R C d) (F : RawFreezing N)
    (t : unitInterval) (z : Circle) (hz : z ∈ selectedExterior N) :
    frozenCurve N F t z = frozenCurve N F 0 z := by
  rw [frozenCurve_zero]
  exact F.exterior_frozen t z hz





/-- Actual frozen changes occur only in the physical generator disk. -/
theorem frozenCurve_change_in_disk (N : NormalizedData R C d) (F : RawFreezing N)
    (t : unitInterval) (z : Circle) (hne : frozenCurve N F 0 z ≠ frozenCurve N F t z) :
    frozenCurve N F 0 z ∈ N.chart '' modelDisk ∧
      frozenCurve N F t z ∈ N.chart '' modelDisk := by
  have hz : z ∈ localCore N := by
    by_contra hn
    exact hne (frozenCurve_exterior N F t z hn).symm
  obtain ⟨i,s,hs,rfl⟩ := hz
  rw [frozenCurve_core N F 0 i s hs.le,frozenCurve_core N F t i s hs.le]
  exact ⟨mem_image_of_mem _ (modelCore_mem_modelDisk _ (quarterTime_mem _) i s hs.le),
    mem_image_of_mem _ (modelCore_mem_modelDisk _ (quarterTime_mem _) i s hs.le)⟩

/-- Any exterior planar value has both its source and every equal-value
partner outside the actual changing core. -/
theorem frozenCurve_outside_disk (N : NormalizedData R C d) (F : RawFreezing N)
    (t : unitInterval) (z : Circle) (hz : frozenCurve N F t z ∉ N.chart '' modelDisk) :
    z ∈ selectedExterior N := by
  rintro ⟨i,s,hs,rfl⟩
  apply hz
  rw [frozenCurve_core N F t i s hs.le]
  exact mem_image_of_mem _ (modelCore_mem_modelDisk _ (quarterTime_mem _) i s hs.le)

private theorem frozenCurve_capture_of_freezing (N : NormalizedData R C d) (F : RawFreezing N)
    (hcapture : ∀ τ ∈ cutoffInterval, ∀ z : Circle,
      TangencyDiskIsolation.normalizedCurve N τ z ∈ N.chart '' TangencyDiskIsolation.disk8 →
      ∃ (i : Fin 2) (s : ℝ), |s| < 8 ∧ z = (N.arcs i).chart s ∧
        TangencyDiskIsolation.normalizedCurve N τ z = N.chart (riiTemplate τ i s))
    (t : unitInterval) (z : Circle)
    (hz : frozenCurve N F t z ∈ N.chart '' modelDisk) : covered N.arcs z := by
  obtain ⟨q,hq,hqz⟩ := hz
  have hfix : F.motion.timeSlice t (N.chart q) = N.chart q :=
    F.closed_disk_fixed t _ (mem_image_of_mem _ (modelDisk_subset_closed_five hq))
  have hn : TangencyDiskIsolation.normalizedCurve N (quarterTime (t : ℝ)) (F.source (t : ℝ) z) =
      N.chart q := by
    calc
      _ = F.motion.timeSlice t (frozenCurve N F t z) :=
        ((F.motion.timeSlice t).apply_symm_apply _).symm
      _ = F.motion.timeSlice t (N.chart q) := congrArg (F.motion.timeSlice t) hqz.symm
      _ = N.chart q := hfix
  obtain ⟨i,s,hs,hsource,_⟩ := hcapture _ (quarterTime_mem _) _
    ⟨q,TangencyDiskIsolation.modelDisk_subset_disk8 hq,hn.symm⟩
  have hbox : F.source (t : ℝ) z ∈ sourceBox N := by
    rw [hsource]
    exact mem_iUnion.mpr ⟨i,mem_image_of_mem _ (abs_le.mp hs.le)⟩
  have hσ : F.source (t : ℝ) z = z :=
    (F.source (t : ℝ)).injective (F.source_fixed (t : ℝ) _ hbox)
  exact ⟨i,s,abs_lt.mp (by linarith : |s| < 10),(hσ.symm.trans hsource).symm⟩

/-- The actual source-pulled height of the frozen spatial movie. -/
def frozenHeight (N : NormalizedData R C d) (F : RawFreezing N) (t : unitInterval) (z : Circle) : ℝ :=
  perturb H a (x.1+R.scale*d^2*quarterTime (t : ℝ))
    (N.sourceMotion (quarterTime (t : ℝ)) (F.source (t : ℝ) z)) 2

/-- The actual spatial frozen movie, through genuine source and target
changes. Every slice remains an embedding even at the critical projection. -/
def frozenSpace (N : NormalizedData R C d) (F : RawFreezing N) (q : unitInterval × Circle) : Space :=
  SpatialMotionTransport.transport (perturb H a (x.1+R.scale*d^2*quarterTime (q.1 : ℝ)))
    ((F.source (q.1 : ℝ)).trans (N.sourceMotion (quarterTime (q.1 : ℝ))))
    ((N.planeMotion (quarterTime (q.1 : ℝ))).trans (F.motion.timeSlice q.1).symm) q.2

@[simp] theorem frozenSpace_projection (N : NormalizedData R C d) (F : RawFreezing N)
    (t : unitInterval) (z : Circle) : PlanarLift.projection (frozenSpace N F (t,z)) = frozenCurve N F t z := by
  rw [frozenSpace,SpatialMotionTransport.transport_projection]
  rfl

@[simp] theorem frozenSpace_height (N : NormalizedData R C d) (F : RawFreezing N)
    (t : unitInterval) (z : Circle) : frozenSpace N F (t,z) 2 = frozenHeight N F t z := rfl

theorem frozenSpace_isSmoothEmbedding (N : NormalizedData R C d) (F : RawFreezing N)
    (t : unitInterval)
    (hemb : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (perturb H a (x.1+R.scale*d^2*quarterTime (t : ℝ)))) :
    IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun z => frozenSpace N F (t,z)) := by
  unfold frozenSpace
  exact SpatialMotionTransport.transport_isSmoothEmbedding hemb
    ((F.source (t : ℝ)).trans (N.sourceMotion (quarterTime (t : ℝ))))
    ((N.planeMotion (quarterTime (t : ℝ))).trans (F.motion.timeSlice t).symm)

/-- Actual smooth original, normalized, and source movies yield the continuous
spatial movie needed for height order through the critical time. -/
theorem frozenSpace_continuous
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (N : NormalizedData R C d) (F : RawFreezing N) : Continuous (frozenSpace N F) := by
  have ht : ContDiff ℝ ∞ (fun l : ℝ => x.1+R.scale*d^2*quarterTime l) :=
    contDiff_const.add (contDiff_const.mul quarterTime_contDiff)
  have hρ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞
      (fun q : ℝ × Circle => N.sourceMotion (quarterTime q.1) (F.source q.1 q.2)) :=
    N.sourceMotion_smooth.comp
      ((quarterTime_contDiff.contMDiff.comp contMDiff_fst).prodMk F.source_smooth)
  have hg : Continuous (fun q : unitInterval × Circle => perturb H a (x.1+R.scale*d^2*quarterTime (q.1 : ℝ))
      (N.sourceMotion (quarterTime (q.1 : ℝ)) (F.source (q.1 : ℝ) q.2))) :=
    (GenericEmbeddedPlanarMovie.spatialFamily_contMDiff hH a).continuous.comp
      ((ht.continuous.comp continuous_subtype_val).comp continuous_fst |>.prodMk
        (hρ.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
  have hp : Continuous (fun q : unitInterval × Circle => TangencyDiskIsolation.normalizedCurve N
      (quarterTime (q.1 : ℝ)) (F.source (q.1 : ℝ) q.2)) :=
    N.planeMotion_smooth.continuous.comp
      (((quarterTime_contDiff.continuous.comp continuous_subtype_val).comp continuous_fst).prodMk
        (PlanarLift.projection.continuous.comp hg))
  have hf : Continuous (fun q : unitInterval × Circle => frozenCurve N F q.1 q.2) :=
    F.motion.symm.contMDiff.continuous.comp (continuous_fst.prodMk hp)
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun q : unitInterval × Circle => frozenSpace N F q 0)
    have he : (fun q : unitInterval × Circle => frozenSpace N F q 0) =
        (fun q : unitInterval × Circle => frozenCurve N F q.1 q.2 0) := by
      funext q
      simpa [PlanarLift.projection] using! congrArg (fun p : Plane => p 0) (frozenSpace_projection N F q.1 q.2)
    rw [he]
    exact (continuous_apply 0).comp hf
  · change Continuous (fun q : unitInterval × Circle => frozenSpace N F q 1)
    have he : (fun q : unitInterval × Circle => frozenSpace N F q 1) =
        (fun q : unitInterval × Circle => frozenCurve N F q.1 q.2 1) := by
      funext q
      simpa [PlanarLift.projection] using! congrArg (fun p : Plane => p 1) (frozenSpace_projection N F q.1 q.2)
    rw [he]
    exact (continuous_apply 1).comp hf
  · change Continuous (fun q : unitInterval × Circle => frozenHeight N F q.1 q.2)
    exact (continuous_apply 2).comp hg

/-- Actual uniform branch rank and actual compatible height determine every
local template crossing label of an actual frozen endpoint Diagram. -/
theorem local_over_of_freezing (N : NormalizedData R C d) (F : RawFreezing N)
    (rank : Equiv.Perm (Fin 2)) (t : unitInterval) (Q : Diagram)
    (hQ : ∀ z, Q.curve z = frozenCurve N F t z)
    (hhQ : CompatibleHeight Q (frozenHeight N F t))
    (hrank : ∀ i j : Fin 2, i ≠ j → ∀ s ∈ Icc (-10 : ℝ) 10, ∀ u ∈ Icc (-10 : ℝ) 10,
      perturb H a (x.1+R.scale*d^2*quarterTime (t : ℝ))
        (N.sourceMotion (quarterTime (t : ℝ)) ((N.arcs i).chart s)) 2 >
        perturb H a (x.1+R.scale*d^2*quarterTime (t : ℝ))
          (N.sourceMotion (quarterTime (t : ℝ)) ((N.arcs j).chart u)) 2 ↔ rank j < rank i)
    (i j : Fin 2) (s u : ℝ) (hs : s ∈ Ioo (-10 : ℝ) 10) (hu : u ∈ Ioo (-10 : ℝ) 10)
    (c : OrderedDouble Q.curve) (hc : c.val = ((N.arcs i).chart s,(N.arcs j).chart u)) :
    Q.over c = riiOver (decide (rank 1 < rank 0)) i s j u := by
  have hn : (i,s) ≠ (j,u) := by
    intro he
    have hi : i=j := congrArg Prod.fst he
    have hsu : s=u := congrArg Prod.snd he
    apply c.property.1
    simp only [hc,hi,hsu]
  have he : riiTemplate (quarterTime (t : ℝ)) i s = riiTemplate (quarterTime (t : ℝ)) j u := by
    apply N.chart.injective
    change N.chart (riiTemplate (quarterTime (t : ℝ)) i s) =
      N.chart (riiTemplate (quarterTime (t : ℝ)) j u)
    rw [← frozenCurve_literal N F t i s (abs_lt.mpr hs),
      ← frozenCurve_literal N F t j u (abs_lt.mpr hu),← hQ,← hQ]
    simpa only [hc] using c.property.2
  obtain ⟨hij,hsq,huq⟩ := rii_collision_capture _ i j s u (abs_le.mpr (quarterTime_mem _)) hn he
  have hbox (k : Fin 2) (v : ℝ) (hv : |v| ≤ 1/2) : (N.arcs k).chart v ∈ sourceBox N :=
    mem_iUnion.mpr ⟨k,mem_image_of_mem _ (abs_le.mp (by linarith : |v| ≤ 8))⟩
  apply Bool.eq_iff_iff.mpr
  rw [← hhQ.order c]

  rw [hc]
  unfold frozenHeight
  rw [F.source_fixed _ _ (hbox i s hsq),F.source_fixed _ _ (hbox j u huq)]
  rw [TangencyHeightOrder.riiOver_rank rank i j hij s u]
  simpa only [decide_eq_true_eq] using
    hrank i j hij s ⟨hs.1.le,hs.2.le⟩ u ⟨hu.1.le,hu.2.le⟩




/-- Genuine endpoint Diagram transport through the two actual source/plane
changes. Only the endpoint original projection is required to be regular. -/
def frozenDiagram (N : NormalizedData R C d) (F : RawFreezing N) (t : unitInterval) (Q : Diagram) : Diagram :=
  DiagramMotionTransport.transport
    (DiagramMotionTransport.transport Q (N.sourceMotion (quarterTime (t : ℝ)))
      (N.planeMotion (quarterTime (t : ℝ))))
    (F.source (t : ℝ)) (F.motion.timeSlice t).symm

theorem frozenDiagram_curve_of_freezing (N : NormalizedData R C d) (F : RawFreezing N)
    (t : unitInterval) (Q : Diagram)
    (hQ : ∀ z, Q.curve z = planeFamily H a (x.1+R.scale*d^2*quarterTime (t : ℝ)) z) :
    ∀ z, (frozenDiagram N F t Q).curve z = frozenCurve N F t z := by
  intro z
  change (F.motion.timeSlice t).symm (N.planeMotion (quarterTime (t : ℝ))
    (Q.curve (N.sourceMotion (quarterTime (t : ℝ)) (F.source (t : ℝ) z)))) = _
  rw [hQ]
  rfl

theorem frozenDiagram_height_of_freezing (N : NormalizedData R C d) (F : RawFreezing N)
    (t : unitInterval) (Q : Diagram)
    (hhQ : CompatibleHeight Q (fun z => perturb H a (x.1+R.scale*d^2*quarterTime (t : ℝ)) z 2)) :
    CompatibleHeight (frozenDiagram N F t Q) (frozenHeight N F t) :=
  DiagramMotionTransport.compatible_transport _ _
    (DiagramMotionTransport.compatible_transport Q _ hhQ _ _) _ _

private theorem freeEquiv_normalizedDiagram (N : NormalizedData R C d) (τ : ℝ) (Q : Diagram) :
    FreeEquiv Q (DiagramMotionTransport.transport Q (N.sourceMotion τ) (N.planeMotion τ)) := by
  obtain ⟨Ψ,hfix,hfinal⟩ := N.planeMotion_endpoint τ
  exact DiagramMotionTransport.freeEquiv_transport Q _ _ Ψ N.planeSupport
    N.planeSupport_compact hfix hfinal

theorem freeEquiv_frozenDiagram_zero_of_freezing (N : NormalizedData R C d) (F : RawFreezing N)
    (Q : Diagram) : FreeEquiv Q (frozenDiagram N F 0 Q) := by
  let T := DiagramMotionTransport.transport Q (N.sourceMotion (quarterTime (0 : ℝ)))
    (N.planeMotion (quarterTime (0 : ℝ)))
  apply (freeEquiv_normalizedDiagram N (quarterTime (0 : ℝ)) Q).trans
  apply (T.freeEquiv_reparam (F.source 0)).trans
  exact DiagramMotionTransport.freeEquiv_mapPlane_of_endpoint _ _
    (TauCeti.Diffeotopy.refl 𝓘(ℝ, Plane) ∞ Plane) ∅ isCompact_empty
    (by intro t z hz; rfl) (fun z => (F.motion.symm.apply_zero z).symm)

theorem freeEquiv_frozenDiagram_one_of_freezing (N : NormalizedData R C d) (F : RawFreezing N)
    (Q : Diagram) : FreeEquiv Q (frozenDiagram N F 1 Q) := by
  let T := DiagramMotionTransport.transport Q (N.sourceMotion (quarterTime (1 : ℝ)))
    (N.planeMotion (quarterTime (1 : ℝ)))
  exact (freeEquiv_normalizedDiagram N (quarterTime (1 : ℝ)) Q).trans
    ((T.freeEquiv_reparam (F.source 1)).trans
      (DiagramMotionTransport.freeEquiv_mapPlane_inverse _ F.motion F.support
        F.support_compact F.fixed_off_support))

/-- CONDITIONAL actual RII assembly. The actual generic movie derives the
isolation and height rank. Given genuine raw fixing/freezing motions, the
endpoint transports construct every LocalTangleReplacement field and the
independent RII generator. Existence of RawFreezing is NOT proved here. -/
theorem exists_attachment_of_freezing {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodSeparated H a) (x : AngleConfig 2)
    (hx : x ∈ domain 2) (hz : test riiTest H (a,x) = 0)
    (hemb : ∀ t ∈ Icc (0 : ℝ) 1, IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (perturb H a t))
    (R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1))
    (C : Coordinates R x.2) :
    ∃ rank : Equiv.Perm (Fin 2), ∃ ε : ℝ, 0 < ε ∧ ∀ d, 0 < d → d < ε →
      ∀ N : NormalizedData R C d, ∀ F : RawFreezing N, ∀ Qb Qa : Diagram,
        (∀ z, Qb.curve z = planeFamily H a (x.1+R.scale*d^2*beforeTime) z) →
        CompatibleHeight Qb (fun z => perturb H a (x.1+R.scale*d^2*beforeTime) z 2) →
        (∀ z, Qa.curve z = planeFamily H a (x.1+R.scale*d^2*afterTime) z) →
        CompatibleHeight Qa (fun z => perturb H a (x.1+R.scale*d^2*afterTime) z 2) →
        ∃ Db Da : Diagram,
          (∀ z, Db.curve z = frozenCurve N F 0 z) ∧
          (∀ z, Da.curve z = frozenCurve N F 1 z) ∧
          CompatibleHeight Db (frozenHeight N F 0) ∧
          CompatibleHeight Da (frozenHeight N F 1) ∧
          FreeEquiv Qb Db ∧ FreeEquiv Qa Da ∧
          Nonempty (LocalTangleReplacement 2 (riiTemplate beforeTime) (riiTemplate afterTime)
            (riiOver (decide (rank 1 < rank 0))) Db Da) ∧ FreeEquiv Qb Qa := by
  obtain ⟨ri,hri,hcapture⟩ := TangencyDiskIsolation.exists_disk8_capture hH hg x hx hz R C
  obtain ⟨rank,_,rh,hrh,hheight⟩ := TangencyHeightOrder.exists_physical_branch_height_rank
    hH x hx hz (hemb x.1 ⟨hx.1.1.le,hx.1.2.le⟩) R C
  have hm : 0 < min x.1 (1-x.1) := lt_min hx.1.1 (by linarith [hx.1.2])
  have hcoeff : 0 < |R.scale|+1 := by positivity
  refine ⟨rank,min ri (min rh (min 1 (min x.1 (1-x.1)/(|R.scale|+1)))),
    lt_min hri (lt_min hrh (lt_min (by norm_num) (div_pos hm hcoeff))),?_⟩
  intro d hd hsmall N F Qb Qa hQb hhQb hQa hhQa
  have hdi : d < ri := hsmall.trans_le (min_le_left _ _)
  have hdh : |d| < rh := by
    rw [abs_of_pos hd]
    exact hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hd1 : d < 1 := hsmall.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hdcoeff : d*(|R.scale|+1) < min x.1 (1-x.1) := (lt_div_iff₀ hcoeff).mp
    (hsmall.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hd2 : d^2 ≤ d := by nlinarith
  have htime (l : ℝ) : x.1+R.scale*d^2*quarterTime l ∈ Icc (0 : ℝ) 1 := by
    have hb : |R.scale*d^2*quarterTime l| ≤ |R.scale| * d^2/4 := by
      calc |R.scale*d^2*quarterTime l| = |R.scale| * d^2*|quarterTime l| := by
             simp only [abs_mul,abs_pow,sq_abs]
           _ ≤ |R.scale| * d^2*(1/4) :=
             mul_le_mul_of_nonneg_left (abs_le.mpr (quarterTime_mem l)) (by positivity)
           _ = |R.scale| * d^2/4 := by ring
    have htSmall : |R.scale*d^2*quarterTime l| < min x.1 (1-x.1) := hb.trans_lt (by
      have hh := mul_le_mul_of_nonneg_left hd2 (abs_nonneg R.scale)
      nlinarith [abs_nonneg R.scale])
    have ht0 := htSmall.trans_le (min_le_left _ _)
    have ht1 := htSmall.trans_le (min_le_right _ _)
    constructor <;> linarith [(abs_lt.mp ht0).1,(abs_lt.mp ht1).2]
  have hNheight (τ : ℝ) (hτ : τ ∈ cutoffInterval) : ∀ i j : Fin 2, i ≠ j →
      ∀ s ∈ Icc (-10 : ℝ) 10, ∀ u ∈ Icc (-10 : ℝ) 10,
        perturb H a (x.1+R.scale*d^2*τ) (N.sourceMotion τ ((N.arcs i).chart s)) 2 >
          perturb H a (x.1+R.scale*d^2*τ) (N.sourceMotion τ ((N.arcs j).chart u)) 2 ↔ rank j < rank i := by
    intro i j hij s hs u hu
    rw [normalized_branchHeight,normalized_branchHeight]
    exact hheight d hdh τ hτ i j hij s hs u hu
  let Db := frozenDiagram N F 0 Qb
  let Da := frozenDiagram N F 1 Qa
  have hDb : ∀ z, Db.curve z = frozenCurve N F 0 z :=
    frozenDiagram_curve_of_freezing N F 0 Qb (by simpa using hQb)
  have hDa : ∀ z, Da.curve z = frozenCurve N F 1 z :=
    frozenDiagram_curve_of_freezing N F 1 Qa (by simpa using hQa)
  have hhDb : CompatibleHeight Db (frozenHeight N F 0) :=
    frozenDiagram_height_of_freezing N F 0 Qb (by simpa using hhQb)
  have hhDa : CompatibleHeight Da (frozenHeight N F 1) :=
    frozenDiagram_height_of_freezing N F 1 Qa (by simpa using hhQa)
  have hfb : FreeEquiv Qb Db := freeEquiv_frozenDiagram_zero_of_freezing N F Qb
  have hfa : FreeEquiv Qa Da := freeEquiv_frozenDiagram_one_of_freezing N F Qa
  have hcont : Continuous (frozenSpace N F) := frozenSpace_continuous hH N F
  have hinj (t : unitInterval) : Injective (fun z => frozenSpace N F (t,z)) :=
    (frozenSpace_isSmoothEmbedding N F t (hemb _ (htime _))).isEmbedding.injective
  have hpDb : ∀ z, Db.curve z = PlanarLift.projection (frozenSpace N F (0,z)) :=
    fun z => (hDb z).trans (frozenSpace_projection N F 0 z).symm
  have hpDa : ∀ z, Da.curve z = PlanarLift.projection (frozenSpace N F (1,z)) :=
    fun z => (hDa z).trans (frozenSpace_projection N F 1 z).symm
  have W : LocalTangleReplacement 2 (riiTemplate beforeTime) (riiTemplate afterTime)
      (riiOver (decide (rank 1 < rank 0))) Db Da := by
    refine {
      planeChart := N.chart
      arcs := N.arcs
      disjoint_arcs := N.arcs_disjoint
      before_eq := ?_
      after_eq := ?_
      no_other_strands := ?_
      exterior_eq := ?_
      change_in_disk := ?_
      exterior_over := ?_
      before_over := ?_
      after_over := ?_ }
    · intro i s hs
      rw [hDb,frozenCurve_literal N F 0 i s (abs_lt.mpr hs)]
      simp
    · intro i s hs
      rw [hDa,frozenCurve_literal N F 1 i s (abs_lt.mpr hs)]
      simp
    · intro z hz
      rcases hz with hb | ha
      · exact frozenCurve_capture_of_freezing N F (hcapture d hd hdi N) 0 z (by simpa only [hDb] using hb)
      · exact frozenCurve_capture_of_freezing N F (hcapture d hd hdi N) 1 z (by simpa only [hDa] using ha)
    · intro z hz
      rw [hDa,hDb]
      exact frozenCurve_exterior N F 1 z (fun hc => hz (core_covered N hc))
    · intro z hn
      rw [hDb,hDa] at hn ⊢
      exact frozenCurve_change_in_disk N F 1 z hn
    · intro c d hpair hout
      have hxC := frozenCurve_outside_disk N F 0 c.val.1 (by simpa only [hDb] using hout)
      have hyC : c.val.2 ∈ selectedExterior N := by
        apply frozenCurve_outside_disk N F 0 c.val.2
        rw [← hDb c.val.2,← c.property.2]
        exact hout
      exact ExteriorHeightOrder.over_eq_of_frozen_projection_on_unitInterval (frozenSpace N F) hcont hinj
        Db Da hpDb hpDa hhDb hhDa (selectedExterior N)
        (fun t z hz => by simpa only [frozenSpace_projection] using frozenCurve_exterior N F t z hz)
        c d hpair hxC hyC
    · intro i j s u hs hu c hc
      exact local_over_of_freezing N F rank 0 Db hDb hhDb
        (hNheight _ (quarterTime_mem _)) i j s u hs hu c hc
    · intro i j s u hs hu c hc
      exact local_over_of_freezing N F rank 1 Da hDa hhDa
        (hNheight _ (quarterTime_mem _)) i j s u hs hu c hc
  have hri : FreeEquiv Db Da := FreeStep.freeEquiv (FreeStep.rii ⟨decide (rank 1 < rank 0),⟨W⟩⟩)
  exact ⟨Db,Da,hDb,hDa,hhDb,hhDa,hfb,hfa,⟨W⟩,hfb.trans (hri.trans hfa.symm)⟩






/-- Direct CONDITIONAL free-equivalence interface. The genuine RawFreezing
motion must still be constructed separately for an actual generic RII event. -/
theorem exists_freeEquiv_of_freezing {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodSeparated H a) (x : AngleConfig 2)
    (hx : x ∈ domain 2) (hz : test riiTest H (a,x) = 0)
    (hemb : ∀ t ∈ Icc (0 : ℝ) 1, IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (perturb H a t))
    (R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1))
    (C : Coordinates R x.2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d, 0 < d → d < ε →
      ∀ N : NormalizedData R C d, ∀ _R : RawFreezing N, ∀ Qb Qa : Diagram,
        (∀ z, Qb.curve z = planeFamily H a (x.1+R.scale*d^2*beforeTime) z) →
        CompatibleHeight Qb (fun z => perturb H a (x.1+R.scale*d^2*beforeTime) z 2) →
        (∀ z, Qa.curve z = planeFamily H a (x.1+R.scale*d^2*afterTime) z) →
        CompatibleHeight Qa (fun z => perturb H a (x.1+R.scale*d^2*afterTime) z 2) → FreeEquiv Qb Qa := by
  obtain ⟨rank,ε,hε,hattach⟩ := exists_attachment_of_freezing hH hg x hx hz hemb R C
  refine ⟨ε,hε,?_⟩
  intro d hd hsmall N F Qb Qa hQb hhQb hQa hhQa
  obtain ⟨Db,Da,_,_,_,_,_,_,_,hfree⟩ := hattach d hd hsmall N F Qb Qa hQb hhQb hQa hhQa
  exact hfree

end KnotHolonomy.Unknotting.DiagramEquivalence.TangencyFrozenAttachment





