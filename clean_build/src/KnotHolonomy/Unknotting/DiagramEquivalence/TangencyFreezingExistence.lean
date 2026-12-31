import KnotHolonomy.Unknotting.DiagramEquivalence.TangencyDiskIsolation
import KnotHolonomy.Unknotting.DiagramEquivalence.TangencyFrozenAttachment
import KnotHolonomy.Unknotting.DiagramEquivalence.TangencySupportedNodes
import KnotHolonomy.Unknotting.DiagramEquivalence.RelativeStationaryFreezing
import KnotHolonomy.Unknotting.DiagramEquivalence.ReidemeisterModelSeparation

/-!
# Actual RII freezing existence from supported nodes and disk capture

The protected closed disk has an actual open stationary overlap neighborhood.
Disk capture and actual source fixation derive zero selected velocity there;
the actual relative flow then constructs the exterior freezing motion.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.TangencyFreezingExistence
open PlanarMovieJets GenericPlanarMovie PlanarMovieSeparation PlanarMovieFiniteness
open TangencyBranchNormalForm TangencyMoveLocalization CommonTangencyCoordinates
open TangencyNormalizedMotion UniformCutoffMotions ReidemeisterModelSeparation
open ExteriorFreezingAssembly PlaneGraphIsotopy

variable {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)}
    {C : Coordinates R x.2} {d : ℝ}

/-- The actual full changing source core. -/
def changingCore (N : NormalizedData R C d) : Set Circle :=
  {z | ∃ (i : Fin 2) (s : ℝ), |s| < 3/2 ∧ z = (N.arcs i).chart s}

def selectedSet (N : NormalizedData R C d) : Set Circle := (changingCore N)ᶜ

def sourceBoxSet (N : NormalizedData R C d) : Set Circle :=
  ⋃ i, (N.arcs i).chart '' Icc (-8 : ℝ) 8

def protectedDisk (N : NormalizedData R C d) : Set Plane := N.chart '' closedEuclideanDisk 5

def stationaryRegion (N : NormalizedData R C d) : Set (ℝ × Plane) :=
  univ ×ˢ (N.chart '' openEuclideanDisk 6)

theorem changingCore_isOpen (N : NormalizedData R C d) : IsOpen (changingCore N) := by
  have he : changingCore N = ⋃ i, (N.arcs i).chart '' Ioo (-(3/2) : ℝ) (3/2) := by
    ext z
    constructor
    · rintro ⟨i,s,hs,rfl⟩
      exact mem_iUnion.mpr ⟨i,mem_image_of_mem _ (abs_lt.mp hs)⟩
    · intro hz
      obtain ⟨i,s,hs,he⟩ := (show ∃ i, z ∈ (N.arcs i).chart '' Ioo (-(3/2) : ℝ) (3/2) from mem_iUnion.mp hz)
      exact ⟨i,s,abs_lt.mpr hs,he.symm⟩
  rw [he]
  apply isOpen_iUnion
  intro i
  apply (N.arcs i).chart.isOpen_image_of_subset_source isOpen_Ioo
  intro s hs
  rw [(N.arcs i).source_eq]
  constructor <;> linarith [hs.1,hs.2]

theorem selectedSet_isCompact (N : NormalizedData R C d) : IsCompact (selectedSet N) :=
  (changingCore_isOpen N).isClosed_compl.isCompact

theorem protectedDisk_isClosed (N : NormalizedData R C d) : IsClosed (protectedDisk N) :=
  N.chart.toHomeomorph.isClosedMap _ (isClosed_le sqNorm_continuous continuous_const)

theorem stationaryRegion_isOpen (N : NormalizedData R C d) : IsOpen (stationaryRegion N) :=
  isOpen_univ.prod (N.chart.toHomeomorph.isOpenMap _ (isOpen_lt sqNorm_continuous continuous_const))

theorem protectedDisk_mem_stationaryRegion (N : NormalizedData R C d) (t : ℝ) {z : Plane}
    (hz : z ∈ protectedDisk N) : (t,z) ∈ stationaryRegion N :=
  ⟨mem_univ _,image_mono closed_five_subset_open_six hz⟩

theorem open_six_subset_disk8 : openEuclideanDisk 6 ⊆ TangencyDiskIsolation.disk8 := by
  intro q hq
  change sqNorm q < (6 : ℝ)^2 at hq
  change sqNorm q < 64
  norm_num at hq
  linarith

/-- Actual node fixation and complete disk capture force zero velocity in the
open overlap neighborhood; no zero-overlap field certificate is assumed. -/
theorem tracked_velocity_zero_on_region (N : NormalizedData R C d)
    (F : ℝ × Circle → Plane)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (θ : ℝ → ℝ) (hθ : ∀ t, θ t ∈ cutoffInterval)
    (hFvalue : ∀ t z, F (t,z) = TangencyDiskIsolation.normalizedCurve N (θ t) z)
    (σ : ℝ → ExteriorFreezingAssembly.CircleDiffeomorphism)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞ (fun p : ℝ × Circle => σ p.1 p.2))
    (hfix : ∀ t z, z ∈ sourceBoxSet N → σ t z = z)
    (hcapture : ∀ τ ∈ cutoffInterval, ∀ z : Circle,
      TangencyDiskIsolation.normalizedCurve N τ z ∈ N.chart '' TangencyDiskIsolation.disk8 →
      ∃ (i : Fin 2) (s : ℝ), |s| < 8 ∧ z = (N.arcs i).chart s ∧
        TangencyDiskIsolation.normalizedCurve N τ z = N.chart (Reidemeister.riiTemplate τ i s)) :
    ∀ t z, z ∈ selectedSet N → circleTrack (sourceFamily F σ) (t,z) ∈ stationaryRegion N →
      circleFamilyVelocity (sourceFamily F σ) (t,z) = 0 := by
  intro t z hz hW
  have hsmall : TangencyDiskIsolation.normalizedCurve N (θ t) (σ t z) ∈
      N.chart '' TangencyDiskIsolation.disk8 := by
    rw [← hFvalue]
    exact image_mono open_six_subset_disk8 hW.2
  obtain ⟨i,s,hs,hsource,_⟩ := hcapture (θ t) (hθ t) (σ t z) hsmall
  have hbox : (N.arcs i).chart s ∈ sourceBoxSet N :=
    mem_iUnion.mpr ⟨i,mem_image_of_mem _ (abs_le.mp hs.le)⟩
  have hzarc : z = (N.arcs i).chart s :=
    (σ t).injective (hsource.trans (hfix t _ hbox).symm)
  have hcollar : 3/2 ≤ |s| := by
    by_contra hn
    exact hz ⟨i,s,lt_of_not_ge hn,hzarc⟩
  have hconstant : ∀ u, sourceFamily F σ (u,z) = N.chart (Reidemeister.riiTemplate 0 i s) := by
    intro u
    unfold sourceFamily
    rw [hzarc,hfix u _ hbox,hFvalue]
    unfold TangencyDiskIsolation.normalizedCurve
    rw [N.literal_identity _ (hθ u) i s (by linarith),template_static _ i s hcollar]
  have hd := hasDerivAt_circleFamilyVelocity (sourceFamily_contMDiff hF hσ) t z
  have heq : (fun u => sourceFamily F σ (u,z)) = fun _ => N.chart (Reidemeister.riiTemplate 0 i s) :=
    funext hconstant
  rw [heq] at hd
  exact hd.unique (hasDerivAt_const t _)



/-- Actual tracked exterior data and disk capture construct a compact actual
plane motion fixing the ENTIRE protected closed disk. The stationary-overlap
condition required by the flow is proved above, not supplied by the caller. -/
theorem exists_motion_from_actual_tracking {ι : Type*} (N : NormalizedData R C d)
    (F : ℝ × Circle → Plane)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (θ : ℝ → ℝ) (hθ : ∀ t, θ t ∈ cutoffInterval)
    (hFvalue : ∀ t z, F (t,z) = TangencyDiskIsolation.normalizedCurve N (θ t) z)
    (σ : ℝ → ExteriorFreezingAssembly.CircleDiffeomorphism)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞ (fun p : ℝ × Circle => σ p.1 p.2))
    (p : ℝ → ι → Circle) (partner : ι → ι)
    (hpinj : ∀ t, Injective (p t))
    (hpair : ∀ t i, F (t,p t i) = F (t,p t (partner i)))
    (htrans : ∀ t i, LinearIndependent ℝ
      ![angularTangent (fun z => F (t,z)) (p t i),angularTangent (fun z => F (t,z)) (p t (partner i))])
    (htrack : ∀ t i, σ t (p 0 i) = p t i)
    (hreg : ∀ t z, z ∈ selectedSet N →
      IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) (fun y => F (t,y)) (σ t z))
    (hcomplete : ∀ t z y, z ∈ selectedSet N → σ t z ≠ y → F (t,σ t z) = F (t,y) →
      ∃ i, σ t z = p t i ∧ y = p t (partner i))
    (hfix : ∀ t z, z ∈ sourceBoxSet N → σ t z = z)
    (hzero : ∀ z, σ 0 z = z)
    (hFleft : ∀ t, t ≤ 0 → ∀ z, F (t,z) = F (0,z))
    (hFright : ∀ t, 1 ≤ t → ∀ z, F (t,z) = F (1,z))
    (hσleft : ∀ t, t ≤ 0 → σ t = σ 0)
    (hσright : ∀ t, 1 ≤ t → σ t = σ 1)
    (hcapture : ∀ τ ∈ cutoffInterval, ∀ z : Circle,
      TangencyDiskIsolation.normalizedCurve N τ z ∈ N.chart '' TangencyDiskIsolation.disk8 →
      ∃ (i : Fin 2) (s : ℝ), |s| < 8 ∧ z = (N.arcs i).chart s ∧
        TangencyDiskIsolation.normalizedCurve N τ z = N.chart (Reidemeister.riiTemplate τ i s)) :
    ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane, ∃ K : Set Plane,
      IsCompact K ∧ (∀ t : unitInterval, ∀ z, z ∉ K → Φ (t,z) = z) ∧
      (∀ t : unitInterval, ∀ z ∈ protectedDisk N, Φ (t,z) = z) ∧
      ∀ t : unitInterval, ∀ z ∈ selectedSet N,
        (Φ.timeSlice t).symm (F ((t : ℝ),σ (t : ℝ) z)) = F (0,z) := by
  obtain ⟨Φ,K,hK,hfixed,hprotected,hfreeze,_⟩ :=
    RelativeStationaryFreezing.exists_stationary_tracked_exterior_freezing F σ p partner
      hF hσ hpinj hpair htrans htrack (selectedSet N) (selectedSet_isCompact N) hreg hcomplete
      (protectedDisk N) (protectedDisk_isClosed N) (stationaryRegion N) (stationaryRegion_isOpen N)
      (fun t z _ hz => protectedDisk_mem_stationaryRegion N t hz)
      (tracked_velocity_zero_on_region N F hF θ hθ hFvalue σ hσ hfix hcapture)
      (sourceBoxSet N) hfix hzero hFleft hFright hσleft hσright
  exact ⟨Φ,K,hK,hfixed,hprotected,hfreeze⟩



/-- Joint smoothness of the actual normalized movie, through the critical
RII time, uses the genuine smooth families in the SAME constructed package. -/
theorem normalizedCurve_contMDiff
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (N : NormalizedData R C d) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞
      (fun p : ℝ × Circle => TangencyDiskIsolation.normalizedCurve N p.1 p.2) := by
  have hb : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞
      (fun p : ℝ × Circle => planeFamily H a (x.1+R.scale*d^2*p.1) (N.sourceMotion p.1 p.2)) :=
    (planeFamily_contMDiff hH a).comp
      (((show ContDiff ℝ ∞ (fun t : ℝ => x.1+R.scale*d^2*t) from by fun_prop).contMDiff.comp contMDiff_fst).prodMk
        N.sourceMotion_smooth)
  exact N.planeMotion_smooth.contMDiff.comp
    ((contMDiff_prod_module_iff (fun p : ℝ × Circle =>
      (p.1,planeFamily H a (x.1+R.scale*d^2*p.1) (N.sourceMotion p.1 p.2)))).mpr ⟨contMDiff_fst,hb⟩)

/-- A genuine smooth clock gives the actual smooth plateau normalized family. -/
theorem plateauCurve_contMDiff
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (N : NormalizedData R C d) (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞
      (fun p : ℝ × Circle => TangencyDiskIsolation.normalizedCurve N (θ p.1) p.2) :=
  (normalizedCurve_contMDiff hH N).comp ((hθ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)



/-- The exact actual plateau curve used by the freezing record. -/
def plateauCurve (N : NormalizedData R C d) (p : ℝ × Circle) : Plane :=
  TangencyDiskIsolation.normalizedCurve N (TangencyFrozenAttachment.quarterTime p.1) p.2

theorem plateauCurve_left (N : NormalizedData R C d) (t : ℝ) (ht : t ≤ 0) (z : Circle) :
    plateauCurve N (t,z) = plateauCurve N (0,z) := by
  unfold plateauCurve TangencyFrozenAttachment.quarterTime
  rw [Real.smoothTransition.zero_of_nonpos ht,Real.smoothTransition.zero]

theorem plateauCurve_right (N : NormalizedData R C d) (t : ℝ) (ht : 1 ≤ t) (z : Circle) :
    plateauCurve N (t,z) = plateauCurve N (1,z) := by
  unfold plateauCurve TangencyFrozenAttachment.quarterTime
  rw [Real.smoothTransition.one_of_one_le ht,Real.smoothTransition.one]

/-- The actual relative-flow construction fills the precise RawFreezing
record, once actual supported node geometry is supplied. It does not assume
RawFreezing or the zero-overlap velocity requirement. -/
theorem rawFreezing_from_actual_tracking {ι : Type*}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (N : NormalizedData R C d)
    (σ : ℝ → ExteriorFreezingAssembly.CircleDiffeomorphism)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞ (fun p : ℝ × Circle => σ p.1 p.2))
    (p : ℝ → ι → Circle) (partner : ι → ι)
    (hpinj : ∀ t, Injective (p t))
    (hpair : ∀ t i, plateauCurve N (t,p t i) = plateauCurve N (t,p t (partner i)))
    (htrans : ∀ t i, LinearIndependent ℝ
      ![angularTangent (fun z => plateauCurve N (t,z)) (p t i),
        angularTangent (fun z => plateauCurve N (t,z)) (p t (partner i))])
    (htrack : ∀ t i, σ t (p 0 i) = p t i)
    (hreg : ∀ t z, z ∈ selectedSet N →
      IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) (fun y => plateauCurve N (t,y)) (σ t z))
    (hcomplete : ∀ t z y, z ∈ selectedSet N → σ t z ≠ y →
      plateauCurve N (t,σ t z) = plateauCurve N (t,y) →
      ∃ i, σ t z = p t i ∧ y = p t (partner i))
    (hfix : ∀ t z, z ∈ sourceBoxSet N → σ t z = z)
    (hzero : ∀ z, σ 0 z = z)
    (hσleft : ∀ t, t ≤ 0 → σ t = σ 0)
    (hσright : ∀ t, 1 ≤ t → σ t = σ 1)
    (hcapture : ∀ τ ∈ cutoffInterval, ∀ z : Circle,
      TangencyDiskIsolation.normalizedCurve N τ z ∈ N.chart '' TangencyDiskIsolation.disk8 →
      ∃ (i : Fin 2) (s : ℝ), |s| < 8 ∧ z = (N.arcs i).chart s ∧
        TangencyDiskIsolation.normalizedCurve N τ z = N.chart (Reidemeister.riiTemplate τ i s)) :
    Nonempty (TangencyFrozenAttachment.RawFreezing N) := by
  obtain ⟨Φ,K,hK,hfixed,hprotected,hfreeze⟩ := exists_motion_from_actual_tracking N
    (plateauCurve N)
    (plateauCurve_contMDiff hH N TangencyFrozenAttachment.quarterTime TangencyFrozenAttachment.quarterTime_contDiff)
    TangencyFrozenAttachment.quarterTime TangencyFrozenAttachment.quarterTime_mem (fun t z => rfl)
    σ hσ p partner hpinj hpair htrans htrack hreg hcomplete hfix hzero
    (plateauCurve_left N) (plateauCurve_right N) hσleft hσright hcapture
  refine ⟨{
    source := σ, source_smooth := hσ, source_zero := hzero, source_fixed := hfix,
    motion := Φ, support := K, support_compact := hK, fixed_off_support := hfixed,
    closed_disk_fixed := hprotected, exterior_frozen := ?_ }⟩
  intro t z hz
  simpa only [plateauCurve,TangencyFrozenAttachment.quarterTime_zero] using hfreeze t z hz



/-- Actual supported nodes and actual disk isolation construct RawFreezing
for ANY same normalized witness at every sufficiently small positive scale. -/
theorem exists_raw_freezing
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (hg : GoodSeparated H a) (x : AngleConfig 2)
    (hx : x ∈ domain 2) (hz : test riiTest H (a,x) = 0)
    (R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1))
    (C : Coordinates R x.2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d, 0 < d → d < ε → ∀ N : NormalizedData R C d,
      Nonempty (TangencyFrozenAttachment.RawFreezing N) := by
  obtain ⟨T,εs,hεs,hsupported⟩ :=
    TangencySupportedNodes.generic_supported_exterior_nodes_regular hH hg x hx hz C
  obtain ⟨εd,hεd,hdisk⟩ := TangencyDiskIsolation.exists_disk8_capture hH hg x hx hz R C
  refine ⟨min εs εd,lt_min hεs hεd,?_⟩
  intro d hd hsmall N
  obtain ⟨M,hregular⟩ := hsupported d hd (hsmall.trans_le (min_le_left _ _)) N
  exact rawFreezing_from_actual_tracking hH N M.sourceMotion M.source_smooth
    (TangencySupportedNodes.exteriorNode T d) (fun c => c.swap)
    M.node_injective (fun ℓ c => (M.node_double ℓ c).2) (M.normalized_transverse hH)
    M.source_track (fun ℓ z _ => hregular ℓ (M.sourceMotion ℓ z))
    (fun ℓ z y hz hn he => M.complete ℓ z hz y hn he)
    (fun ℓ z hz => M.source_fixed ℓ z (M.sourceBox_subset hz))
    M.source_zero M.source_left M.source_right
    (hdisk d hd (hsmall.trans_le (min_le_right _ _)) N)

/-- An actual event constructs the SAME R/C and supplies normalized movies AND
actual RawFreezing for ANY such movie at every sufficiently small scale. -/
theorem generic_rii_freezing
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (hg : GoodSeparated H a) (x : AngleConfig 2)
    (hx : x ∈ domain 2) (hz : test riiTest H (a,x) = 0) :
    ∃ (R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)) (C : Coordinates R x.2),
      ∃ ε : ℝ, 0 < ε ∧ ∀ d, 0 < d → d < ε →
        Nonempty (NormalizedData R C d) ∧ ∀ N : NormalizedData R C d,
          Nonempty (TangencyFrozenAttachment.RawFreezing N) := by
  obtain ⟨R,C,_,_⟩ := generic_rii_common_coordinates hH hg.base x hx hz
  obtain ⟨εf,hεf,hfreezing⟩ := exists_raw_freezing hH hg x hx hz R C
  obtain ⟨εn,hεn,hnormalized⟩ := TangencyNormalizedMotion.exists_all_small_scales R C
  refine ⟨R,C,min εf εn,lt_min hεf hεn,?_⟩
  intro d hd hsmall
  exact ⟨hnormalized d hd (hsmall.trans_le (min_le_right _ _)),
    hfreezing d hd (hsmall.trans_le (min_le_left _ _))⟩

end KnotHolonomy.Unknotting.DiagramEquivalence.TangencyFreezingExistence
