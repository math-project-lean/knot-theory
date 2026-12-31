import KnotHolonomy.Unknotting.DiagramEquivalence.TripleExteriorNodes
import KnotHolonomy.Unknotting.DiagramEquivalence.TripleFrozenAttachment
import KnotHolonomy.Unknotting.DiagramEquivalence.RelativeStationaryFreezing

/-!
# Actual relative freezing for a generic triple event

The actual exterior node motion and actual shrinking disk isolation imply
zero selected velocity on an open neighborhood of the entire protected disk.
The genuine compact ambient flow therefore constructs RawFreezing; it is not
an input to the generic existence theorem below.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.TripleFreezingExistence
open CommonTripleCoordinates TripleNormalizedMotion TripleBufferedMotion
  PlanarMovieJets GenericPlanarMovie PlanarMovieSeparation PlanarMovieFiniteness
  UniformCutoffMotions Reidemeister ReidemeisterModelSeparation TripleExteriorNodes
  ExteriorFreezingAssembly PlaneGraphIsotopy

variable {H : Homotopy} {a : Param} {x : AngleConfig 3}
  {U : Set PlanarMovieJets.Plane} {D : CoordinateData H a x (basePoint H a x) U}
  {δ : ℝ}

/-- The open overlap uses the SAME physical chart as the generator disk. -/
def stationaryOverlap (B : BufferedData D δ) : Set (ℝ × Plane) :=
  univ ×ˢ (B.core.chart '' openEuclideanDisk 6)

theorem stationaryOverlap_isOpen (B : BufferedData D δ) : IsOpen (stationaryOverlap B) :=
  isOpen_univ.prod (B.core.chart.toHomeomorph.isOpenMap _
    (isOpen_lt sqNorm_continuous continuous_const))

theorem protectedDisk_isClosed (B : BufferedData D δ) :
    IsClosed (B.core.chart '' closedEuclideanDisk 5) :=
  B.core.chart.toHomeomorph.isClosedMap _ (isClosed_le sqNorm_continuous continuous_const)

/-- Every selected trajectory meeting the radius-six overlap is a genuinely
stationary collar trajectory, even after the actual supported source motion. -/
theorem selected_velocity_eq_zero
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {T : CoarseTracking D} (B : BufferedData D δ) (N : NodeMotion T B)
    (hcapture : ∀ τ ∈ cutoffInterval, ∀ z : Circle,
      TripleDiskIsolation.normalizedCurve B τ z ∈ B.core.chart '' TripleDiskIsolation.disk8 →
      ∃ (i : Fin 3) (s : ℝ), |s| < 8 ∧ z = (B.core.arcs i).chart s ∧
        TripleDiskIsolation.normalizedCurve B τ z = B.core.chart (riiiTemplate τ i s))
    (l : ℝ) (z : Circle) (hz : z ∈ selectedExterior B)
    (hW : circleTrack (sourceFamily (stationaryCurve B) N.sourceMotion) (l,z) ∈
      stationaryOverlap B) :
    circleFamilyVelocity (sourceFamily (stationaryCurve B) N.sourceMotion) (l,z) = 0 := by
  obtain ⟨q,hq,hqeq⟩ := hW.2
  have hq8 : q ∈ TripleDiskIsolation.disk8 := by
    change sqNorm q < (6 : ℝ)^2 at hq
    change q 0^2 + q 1^2 < 64
    dsimp [sqNorm] at hq
    nlinarith
  have hin : TripleDiskIsolation.normalizedCurve B (quarterTime l) (N.sourceMotion l z) ∈
      B.core.chart '' TripleDiskIsolation.disk8 := ⟨q,hq8,hqeq⟩
  obtain ⟨i,s,hs,hzs,_⟩ := hcapture _ (quarterTime_mem l) _ hin
  have hybox : N.sourceMotion l z ∈ closedSourceBox B := by
    rw [hzs]
    exact mem_iUnion.mpr ⟨i,mem_image_of_mem _ (abs_le.mp hs.le)⟩
  have he : N.sourceMotion l z = z :=
    (N.sourceMotion l).injective (N.source_fixed l _ (N.sourceBox_subset hybox))
  have hzbox : z ∈ closedSourceBox B := he ▸ hybox
  have hza : z = (B.core.arcs i).chart s := he.symm.trans hzs
  have hstatic : 3/2 ≤ |s| := le_of_not_gt (fun hc => hz ⟨i,s,hc,hza⟩)
  have hfun : (fun t : ℝ => sourceFamily (stationaryCurve B) N.sourceMotion (t,z)) =
      (fun _ : ℝ => B.core.chart (riiiTemplate 0 i s)) := by
    funext t
    change TripleDiskIsolation.normalizedCurve B (quarterTime t) (N.sourceMotion t z) = _
    rw [N.source_fixed t z (N.sourceBox_subset hzbox),hza]
    unfold TripleDiskIsolation.normalizedCurve
    rw [B.core.literal_identity _ (quarterTime_mem t) i s (by linarith),template_static _ i s hstatic]
  have hv := hasDerivAt_circleFamilyVelocity
    (sourceFamily_contMDiff (stationaryCurve_smooth hH B) N.source_smooth) l z
  rw [hfun] at hv
  exact hv.unique (hasDerivAt_const l _)

/-- The previously constructed actual node geometry and disk capture give an
actual compact plane motion fixing the WHOLE generator disk. -/
theorem exists_rawFreezing_of_nodes
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {T : CoarseTracking D} (B : BufferedData D δ) (N : NodeMotion T B)
    (hregular : ∀ l z, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ,Plane)
      (fun w => stationaryCurve B (l,w)) z)
    (hcapture : ∀ τ ∈ cutoffInterval, ∀ z : Circle,
      TripleDiskIsolation.normalizedCurve B τ z ∈ B.core.chart '' TripleDiskIsolation.disk8 →
      ∃ (i : Fin 3) (s : ℝ), |s| < 8 ∧ z = (B.core.arcs i).chart s ∧
        TripleDiskIsolation.normalizedCurve B τ z = B.core.chart (riiiTemplate τ i s)) :
    Nonempty (TripleFrozenAttachment.RawFreezing B) := by
  have hcover : ∀ t z, z ∈ selectedExterior B →
      stationaryCurve B (t,N.sourceMotion t z) ∈ B.core.chart '' closedEuclideanDisk 5 →
      circleTrack (sourceFamily (stationaryCurve B) N.sourceMotion) (t,z) ∈ stationaryOverlap B := by
    intro t z _ hz
    refine ⟨mem_univ _,?_⟩
    exact image_mono closed_five_subset_open_six hz
  obtain ⟨Φ,K,hK,hfixed,hcore,hfrozen,_⟩ :=
    RelativeStationaryFreezing.exists_stationary_tracked_exterior_freezing
      (stationaryCurve B) N.sourceMotion (exteriorNode T δ) (fun c => c.swap)
      (stationaryCurve_smooth hH B) N.source_smooth N.node_injective
      (fun t c => (N.node_double t c).2) (N.normalized_transverse hH) N.source_track
      (selectedExterior B) (selectedExterior_isCompact B)
      (fun t z _ => hregular t (N.sourceMotion t z)) (fun t z w hz => N.complete t z hz w)
      (B.core.chart '' closedEuclideanDisk 5) (protectedDisk_isClosed B)
      (stationaryOverlap B) (stationaryOverlap_isOpen B) hcover
      (selected_velocity_eq_zero hH B N hcapture)
      (closedSourceBox B) (fun t z hz => N.source_fixed t z (N.sourceBox_subset hz))
      N.source_zero (fun _ ht z => stationaryCurve_left B ht z)
      (fun _ ht z => stationaryCurve_right B ht z) N.source_left N.source_right
  refine ⟨{
    source := N.sourceMotion
    source_smooth := N.source_smooth
    source_zero := N.source_zero
    source_fixed := fun t z hz => N.source_fixed t z (N.sourceBox_subset hz)
    motion := Φ
    support := K
    support_compact := hK
    fixed_off_support := hfixed
    closed_disk_fixed := hcore
    exterior_frozen := ?_ }⟩
  intro t z hz
  have hclock : quarterTime = TripleFrozenAttachment.quarterTime := by rfl
  simpa only [stationaryCurve,hclock,TripleFrozenAttachment.quarterTime_zero] using hfrozen t z hz

/-- Actual generic triple data construct the relative freezing at every
sufficiently small scale, for EVERY buffered normalization of the SAME data.
No raw motion, node tracking, fibre capture, or attachment is assumed. -/
theorem generic_exists_rawFreezing
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (hg : GoodSeparated H a) (x : AngleConfig 3)
    (hx : x ∈ domain 3) (hz : test tripleTest H (a,x) = 0)
    {U : Set PlanarMovieJets.Plane} (D : CoordinateData H a x (basePoint H a x) U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ, 0 < δ → δ < ε → ∀ B : BufferedData D δ,
      Nonempty (TripleFrozenAttachment.RawFreezing B) := by
  obtain ⟨T,εn,hεn,hn⟩ := generic_supported_exterior_nodes_regular hH hg x hx hz D
  obtain ⟨εd,hεd,hd⟩ := TripleDiskIsolation.exists_disk8_capture hH hg x hx hz D
  refine ⟨min εn εd,lt_min hεn hεd,?_⟩
  intro δ hδ hsmall B
  obtain ⟨N,hreg⟩ := hn δ hδ (lt_of_lt_of_le hsmall (min_le_left _ _)) B
  exact exists_rawFreezing_of_nodes hH B N hreg
    (hd δ hδ (lt_of_lt_of_le hsmall (min_le_right _ _)) B)

/-- Actual original endpoint Diagrams across a small generic RIII event are
freely equivalent. The raw motion required by the attachment is constructed. -/
theorem exists_scaled_freeEquiv
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (hg : GoodSeparated H a) (x : AngleConfig 3)
    (hx : x ∈ domain 3) (hz : test tripleTest H (a,x) = 0)
    (hemb : ∀ t ∈ Icc (0 : ℝ) 1, IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (perturb H a t))
    {U : Set PlanarMovieJets.Plane} (D : CoordinateData H a x (basePoint H a x) U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ, 0 < δ → δ < ε → ∀ _B : BufferedData D δ,
      ∀ Qb Qa : Diagram,
      (∀ z, Qb.curve z = planeFamily H a (x.1+δ*beforeTime) z) →
      CompatibleHeight Qb (fun z => perturb H a (x.1+δ*beforeTime) z 2) →
      (∀ z, Qa.curve z = planeFamily H a (x.1+δ*afterTime) z) →
      CompatibleHeight Qa (fun z => perturb H a (x.1+δ*afterTime) z 2) → FreeEquiv Qb Qa := by
  obtain ⟨εf,hεf,hf⟩ := generic_exists_rawFreezing hH hg x hx hz D
  obtain ⟨εa,hεa,ha⟩ := TripleFrozenAttachment.exists_freeEquiv_of_freezing hH hg x hx hz hemb D
  refine ⟨min εf εa,lt_min hεf hεa,?_⟩
  intro δ hδ hsmall B Qb Qa hQb hhQb hQa hhQa
  obtain ⟨R⟩ := hf δ hδ (lt_of_lt_of_le hsmall (min_le_left _ _)) B
  exact ha δ hδ (lt_of_lt_of_le hsmall (min_le_right _ _)) B R Qb Qa hQb hhQb hQa hhQa

end KnotHolonomy.Unknotting.DiagramEquivalence.TripleFreezingExistence


