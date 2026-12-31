import KnotHolonomy.Family.DoubleTwistSeifertSeams
import KnotHolonomy.Geometry.RegularArcClock
import KnotHolonomy.Geometry.FiniteRegularArcCircle
import KnotHolonomy.Family.DoubleTwistSeifertCoverage

/-!
# Actual Seifert piece images and eventual smooth Circle assembly

The piece images are literal images of the proved actual old arcs and caps.
Their labels come from the actual source reconnect permutation, and geometric
incidence proves distinct labeled piece images disjoint. The current section
does not equate a permutation orbit with a smooth Circle or a filling disk.
-/

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff
set_option maxHeartbeats 900000

namespace KnotHolonomy.Family.DoubleTwistSeifertCircles
open SmoothTwistBox DoubleTwistLayout DoubleTwistCurve DoubleTwistEmbedding
open DoubleTwistCrossingIndex DoubleTwistSeifertPermutation DoubleTwistSeifertSourcePieces
open DoubleTwistSeifertSeams
open KnotHolonomy.Geometry OrientedCrossingSmoothing OrientedSmoothingClockOrder
open KnotHolonomy.Unknotting.DiagramEquivalence

/-- A cap belongs to the actual cycle of its incoming old source predecessor. -/
theorem cap_outgoing_cycleLabel (m : ℕ) (hm : 0 < m) (e : CrossingDart m) :
    actualCycleLabel m hm (crossingSwap m e) = actualCycleLabel m hm ((sourceSuccessor m).symm e) := by
  have h := actualCycleLabel_successor m hm ((sourceSuccessor m).symm e)
  simpa only [seifertSuccessor, Equiv.trans_apply, Equiv.apply_symm_apply] using h

/-- Actual cap/old incidence preserves the actual reconnect-cycle label. -/
theorem old_cap_collision_cycleLabel (m : ℕ) (hm : 0 < m) (d e : CrossingDart m) (t u : ℝ)
    (ht : t ∈ Icc 0 1) (hu : u ∈ Icc (-portalTime m e.1) (portalTime m e.1))
    (heq : capArc m e u = oldArc m d t) :
    actualCycleLabel m hm d = actualCycleLabel m hm ((sourceSuccessor m).symm e) := by
  rcases (capArc_oldArc_collision_iff m e d u t hu ht).mp heq with h | h
  · rw [h.2.1]
  · rw [h.2.1]
    exact cap_outgoing_cycleLabel m hm e

/-- Literal images of old unit arcs assigned to an actual reconnect cycle. -/
def oldPieceImage (m : ℕ) (hm : 0 < m) (c : CycleIndex m) : Set Plane :=
  {z | ∃ d : CrossingDart m, ∃ t : ℝ,
    actualCycleLabel m hm d = c ∧ t ∈ Icc 0 1 ∧ oldArc m d t = z}

/-- Literal compact cap images assigned through the actual source predecessor. -/
def capPieceImage (m : ℕ) (hm : 0 < m) (c : CycleIndex m) : Set Plane :=
  {z | ∃ e : CrossingDart m, ∃ t : ℝ,
    actualCycleLabel m hm ((sourceSuccessor m).symm e) = c ∧
      t ∈ Icc (-portalTime m e.1) (portalTime m e.1) ∧ capArc m e t = z}

/-- The actual finite piece union. Smooth Circle parametrization is a separate construction. -/
def pieceImage (m : ℕ) (hm : 0 < m) (c : CycleIndex m) : Set Plane :=
  oldPieceImage m hm c ∪ capPieceImage m hm c

/-- Geometric separation follows from literal piece incidence, not orbit counting. -/
theorem pieceImage_disjoint (m : ℕ) (hm : 0 < m) (c r : CycleIndex m) (hcr : c ≠ r) :
    Disjoint (pieceImage m hm c) (pieceImage m hm r) := by
  apply Set.disjoint_left.mpr
  intro z hz hr
  rcases hz with hz | hz <;> rcases hr with hr | hr
  · rcases hz with ⟨d, t, hd, ht, hv⟩
    rcases hr with ⟨e, u, he, hu, hw⟩
    have hp : (d, t) = (e, u) := oldArcs_union_injOn m ht hu (hv.trans hw.symm)
    have hde : d = e := congrArg (fun p : CrossingDart m × ℝ => p.1) hp
    subst e
    exact hcr (hd.symm.trans he)
  · rcases hz with ⟨d, t, hd, ht, hv⟩
    rcases hr with ⟨e, u, he, hu, hw⟩
    have hl := old_cap_collision_cycleLabel m hm d e t u ht hu (hw.trans hv.symm)
    exact hcr (hd.symm.trans (hl.trans he))
  · rcases hz with ⟨e, u, he, hu, hw⟩
    rcases hr with ⟨d, t, hd, ht, hv⟩
    have hl := old_cap_collision_cycleLabel m hm d e t u ht hu (hw.trans hv.symm)
    exact hcr (he.symm.trans (hl.symm.trans hd))
  · rcases hz with ⟨d, t, hd, ht, hv⟩
    rcases hr with ⟨e, u, he, hu, hw⟩
    have hp : (d, t) = (e, u) := @capArcs_union_injOn m (d, t) ht (e, u) hu (hv.trans hw.symm)
    have hde : d = e := congrArg (fun p : CrossingDart m × ℝ => p.1) hp
    subst e
    exact hcr (hd.symm.trans he)

theorem pieceImage_nonempty (m : ℕ) (hm : 0 < m) (c : CycleIndex m) : (pieceImage m hm c).Nonempty := by
  obtain ⟨d, hd⟩ := actualCycleLabel_surjective m hm c
  exact ⟨oldArc m d 0, Or.inl ⟨d, 0, hd, by norm_num, rfl⟩⟩

/-- Distinct actual labels specify distinct geometric piece unions. -/
theorem pieceImage_injective (m : ℕ) (hm : 0 < m) : Injective (pieceImage m hm) := by
  intro c r h
  by_contra hcr
  obtain ⟨z, hz⟩ := pieceImage_nonempty m hm c
  have hr : z ∈ pieceImage m hm r := h ▸ hz
  exact Set.disjoint_left.mp (pieceImage_disjoint m hm c r hcr) hz hr


/-- Literal actual cap derivative, retaining the actual transverse parameter direction. -/
theorem capArc_hasDerivAt (m : ℕ) (e : CrossingDart m) (t : ℝ) :
    HasDerivAt (capArc m e)
      (capSourceDirection m e.1 • actualCapVelocity m e.1 (capForIncoming m e.1 e.2)
        (capSourceDirection m e.1 * t)) t :=
  orientedActualCap_hasDerivAt m e.1 _ t

theorem capArc_deriv_y (m : ℕ) (e : CrossingDart m) (t : ℝ) :
    deriv (capArc m e) t 1 = capSourceDirection m e.1 := by
  rw [(capArc_hasDerivAt m e t).deriv]
  simp [actualCapVelocity]

/-- Every cap is actually regular at every real parameter, before Euclidean lifting. -/
theorem capArc_deriv_ne_zero (m : ℕ) (e : CrossingDart m) (t : ℝ) : deriv (capArc m e) t ≠ 0 := by
  intro hzero
  have h := congrFun hzero 1
  rw [capArc_deriv_y] at h
  exact capSourceDirection_ne_zero m e.1 h
open KnotHolonomy.Geometry.RegularArcClock

abbrev EuclideanPlane := EuclideanSpace ℝ (Fin 2)

def oldEuclideanArc (m : ℕ) (d : CrossingDart m) : ℝ → EuclideanPlane := rawArcLift (oldArc m d)
def capEuclideanArc (m : ℕ) (e : CrossingDart m) : ℝ → EuclideanPlane := rawArcLift (capArc m e)

theorem oldEuclideanArc_smooth (m : ℕ) (d : CrossingDart m) : ContDiff ℝ ∞ (oldEuclideanArc m d) :=
  rawArcLift_smooth _ (oldArc_smooth m d)
theorem capEuclideanArc_smooth (m : ℕ) (e : CrossingDart m) : ContDiff ℝ ∞ (capEuclideanArc m e) :=
  rawArcLift_smooth _ (capArc_smooth m e)

theorem oldEuclideanArc_regular (m : ℕ) (d : CrossingDart m) :
    ∀ t ∈ Icc (0 : ℝ) 1, deriv (oldEuclideanArc m d) t ≠ 0 := by
  intro t _
  exact rawArcLift_deriv_ne_zero _ (oldArc_smooth m d) t (oldArc_deriv_ne_zero m d t)
theorem capEuclideanArc_regular (m : ℕ) (e : CrossingDart m) :
    ∀ t ∈ Icc (-portalTime m e.1) (portalTime m e.1), deriv (capEuclideanArc m e) t ≠ 0 := by
  intro t _
  exact rawArcLift_deriv_ne_zero _ (capArc_smooth m e) t (capArc_deriv_ne_zero m e t)

def oldArcClock (m : ℕ) (d : CrossingDart m) : ℝ ≃ₘ[ℝ] ℝ :=
  arcClock (oldEuclideanArc m d) (oldEuclideanArc_smooth m d) 0 1 (oldEuclideanArc_regular m d)
def capArcClock (m : ℕ) (e : CrossingDart m) : ℝ ≃ₘ[ℝ] ℝ :=
  arcClock (capEuclideanArc m e) (capEuclideanArc_smooth m e)
    (-portalTime m e.1) (portalTime m e.1) (capEuclideanArc_regular m e)

def oldArcLength (m : ℕ) (d : CrossingDart m) : ℝ := oldArcClock m d 1
def capArcLength (m : ℕ) (e : CrossingDart m) : ℝ := capArcClock m e (portalTime m e.1)

theorem oldArcLength_pos (m : ℕ) (d : CrossingDart m) : 0 < oldArcLength m d := by
  have hh := arcClock_strictMono (oldEuclideanArc m d) (oldEuclideanArc_smooth m d) 0 1
    (oldEuclideanArc_regular m d) (show (0 : ℝ) < 1 by norm_num)
  simpa [oldArcClock, oldArcLength] using hh
theorem capArcLength_pos (m : ℕ) (e : CrossingDart m) : 0 < capArcLength m e := by
  have hh := arcClock_strictMono (capEuclideanArc m e) (capEuclideanArc_smooth m e)
    (-portalTime m e.1) (portalTime m e.1) (capEuclideanArc_regular m e)
    (show -portalTime m e.1 < portalTime m e.1 by linarith [portalTime_pos m e.1])
  simpa [capArcClock, capArcLength] using hh

def normalizedOldArc (m : ℕ) (d : CrossingDart m) : ℝ → EuclideanPlane :=
  normalizedArc (oldEuclideanArc m d) (oldEuclideanArc_smooth m d) 0 1 (oldEuclideanArc_regular m d)
def normalizedCapArc (m : ℕ) (e : CrossingDart m) : ℝ → EuclideanPlane :=
  normalizedArc (capEuclideanArc m e) (capEuclideanArc_smooth m e)
    (-portalTime m e.1) (portalTime m e.1) (capEuclideanArc_regular m e)

theorem normalizedOldArc_smooth (m : ℕ) (d : CrossingDart m) : ContDiff ℝ ∞ (normalizedOldArc m d) :=
  normalizedArc_smooth _ _ _ _ _
theorem normalizedCapArc_smooth (m : ℕ) (e : CrossingDart m) : ContDiff ℝ ∞ (normalizedCapArc m e) :=
  normalizedArc_smooth _ _ _ _ _

@[simp] theorem oldArcClock_base (m : ℕ) (d : CrossingDart m) : oldArcClock m d 0 = 0 :=
  arcClock_base _ _ _ _ _
@[simp] theorem capArcClock_base (m : ℕ) (e : CrossingDart m) : capArcClock m e (-portalTime m e.1) = 0 :=
  arcClock_base _ _ _ _ _

@[simp] theorem normalizedOldArc_clock (m : ℕ) (d : CrossingDart m) (t : ℝ) :
    normalizedOldArc m d (oldArcClock m d t) = oldEuclideanArc m d t :=
  normalizedArc_clock _ _ _ _ _ _
@[simp] theorem normalizedCapArc_clock (m : ℕ) (e : CrossingDart m) (t : ℝ) :
    normalizedCapArc m e (capArcClock m e t) = capEuclideanArc m e t :=
  normalizedArc_clock _ _ _ _ _ _


theorem oldArcClock_strictMono (m : ℕ) (d : CrossingDart m) : StrictMono (oldArcClock m d : ℝ → ℝ) :=
  arcClock_strictMono _ _ _ _ _
theorem capArcClock_strictMono (m : ℕ) (e : CrossingDart m) : StrictMono (capArcClock m e : ℝ → ℝ) :=
  arcClock_strictMono _ _ _ _ _

theorem oldArcClock_symm_mem (m : ℕ) (d : CrossingDart m) (s : ℝ) (hs : s ∈ Icc 0 (oldArcLength m d)) :
    (oldArcClock m d).symm s ∈ Icc 0 1 := by
  have hm := oldArcClock_strictMono m d
  constructor
  · apply hm.le_iff_le.mp
    simpa only [oldArcClock_base, Diffeomorph.apply_symm_apply] using hs.1
  · apply hm.le_iff_le.mp
    simpa only [oldArcLength, Diffeomorph.apply_symm_apply] using hs.2

theorem capArcClock_symm_mem (m : ℕ) (e : CrossingDart m) (s : ℝ) (hs : s ∈ Icc 0 (capArcLength m e)) :
    (capArcClock m e).symm s ∈ Icc (-portalTime m e.1) (portalTime m e.1) := by
  have hm := capArcClock_strictMono m e
  constructor
  · apply hm.le_iff_le.mp
    simpa only [capArcClock_base, Diffeomorph.apply_symm_apply] using hs.1
  · apply hm.le_iff_le.mp
    simpa only [capArcLength, Diffeomorph.apply_symm_apply] using hs.2

@[simp] theorem oldArcClock_symm_zero (m : ℕ) (d : CrossingDart m) : (oldArcClock m d).symm 0 = 0 := by
  calc (oldArcClock m d).symm 0 = (oldArcClock m d).symm (oldArcClock m d 0) :=
         congrArg (fun s => (oldArcClock m d).symm s) (oldArcClock_base m d).symm
       _ = 0 := (oldArcClock m d).symm_apply_apply 0
@[simp] theorem oldArcClock_symm_length (m : ℕ) (d : CrossingDart m) :
    (oldArcClock m d).symm (oldArcLength m d) = 1 := (oldArcClock m d).symm_apply_apply 1
@[simp] theorem capArcClock_symm_zero (m : ℕ) (e : CrossingDart m) :
    (capArcClock m e).symm 0 = -portalTime m e.1 := by
  rw [← capArcClock_base m e]
  exact (capArcClock m e).symm_apply_apply _
@[simp] theorem capArcClock_symm_length (m : ℕ) (e : CrossingDart m) :
    (capArcClock m e).symm (capArcLength m e) = portalTime m e.1 := (capArcClock m e).symm_apply_apply _



/-- The actual Euclidean lift preserves the full incoming literal source seam. -/
theorem capEuclideanArc_eventually_left (m : ℕ) (e : CrossingDart m) :
    capEuclideanArc m e =ᶠ[𝓝 (-portalTime m e.1)]
      (fun t => oldEuclideanArc m (leftOldDart m e) (leftSeamParameter m e t)) := by
  filter_upwards [capArc_eventually_leftSeam m e] with t ht
  exact congrArg (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2)).symm ht

/-- The actual Euclidean lift preserves the full paired outgoing literal source seam. -/
theorem capEuclideanArc_eventually_right (m : ℕ) (e : CrossingDart m) :
    capEuclideanArc m e =ᶠ[𝓝 (portalTime m e.1)]
      (fun t => oldEuclideanArc m (rightOldDart m e) (rightSeamParameter m e t)) := by
  filter_upwards [capArc_eventually_rightSeam m e] with t ht
  exact congrArg (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2)).symm ht

/-- Incoming arclength seam derived from the actual source change and actual positive derivative. -/
theorem exists_normalized_left_seam (m : ℕ) (e : CrossingDart m) :
    ∃ U : Set ℝ, IsOpen U ∧ -portalTime m e.1 ∈ U ∧ ∀ t ∈ U,
      normalizedCapArc m e (capArcClock m e t) =
        normalizedOldArc m (leftOldDart m e) (capArcClock m e t + oldArcLength m (leftOldDart m e)) := by
  have hT := portalTime_pos m e.1
  have ht₀ : -portalTime m e.1 ∈ Icc (-portalTime m e.1) (portalTime m e.1) :=
    ⟨le_rfl, by linarith⟩
  have hr₀ : leftSeamParameter m e (-portalTime m e.1) ∈ Icc (0 : ℝ) 1 := by simp
  have hpos : 0 < deriv (leftSeamParameter m e) (-portalTime m e.1) := by
    apply leftSeamParameter_deriv_pos
    change -(2 * portalTime m e.1) < -portalTime m e.1 ∧ -portalTime m e.1 < 2 * portalTime m e.1
    constructor <;> linarith
  obtain ⟨U, hU, htU, hEq⟩ := exists_normalizedArc_seam_neighborhood
    (oldEuclideanArc m (leftOldDart m e)) (capEuclideanArc m e)
    (oldEuclideanArc_smooth m _) (capEuclideanArc_smooth m e)
    0 1 (-portalTime m e.1) (portalTime m e.1)
    (oldEuclideanArc_regular m _) (capEuclideanArc_regular m e)
    (leftSeamParameter m e) (leftSeamParameter_smooth m e) (-portalTime m e.1)
    ht₀ hr₀ hpos (capEuclideanArc_eventually_left m e)
  refine ⟨U, hU, htU, ?_⟩
  intro t ht
  have hk := hEq t ht
  change normalizedCapArc m e (capArcClock m e t) = normalizedOldArc m (leftOldDart m e)
    (capArcClock m e t - capArcClock m e (-portalTime m e.1) +
      oldArcClock m (leftOldDart m e) (leftSeamParameter m e (-portalTime m e.1))) at hk
  simpa only [capArcClock_base, sub_zero, leftSeamParameter_endpoint, oldArcLength] using hk

/-- Outgoing arclength seam derived from the actual paired source change. -/
theorem exists_normalized_right_seam (m : ℕ) (e : CrossingDart m) :
    ∃ U : Set ℝ, IsOpen U ∧ portalTime m e.1 ∈ U ∧ ∀ t ∈ U,
      normalizedCapArc m e (capArcClock m e t) =
        normalizedOldArc m (rightOldDart m e) (capArcClock m e t - capArcLength m e) := by
  have hT := portalTime_pos m e.1
  have ht₀ : portalTime m e.1 ∈ Icc (-portalTime m e.1) (portalTime m e.1) :=
    ⟨by linarith, le_rfl⟩
  have hr₀ : rightSeamParameter m e (portalTime m e.1) ∈ Icc (0 : ℝ) 1 := by simp
  have hpos : 0 < deriv (rightSeamParameter m e) (portalTime m e.1) := by
    apply rightSeamParameter_deriv_pos
    change -(2 * portalTime m e.1) < portalTime m e.1 ∧ portalTime m e.1 < 2 * portalTime m e.1
    constructor <;> linarith
  obtain ⟨U, hU, htU, hEq⟩ := exists_normalizedArc_seam_neighborhood
    (oldEuclideanArc m (rightOldDart m e)) (capEuclideanArc m e)
    (oldEuclideanArc_smooth m _) (capEuclideanArc_smooth m e)
    0 1 (-portalTime m e.1) (portalTime m e.1)
    (oldEuclideanArc_regular m _) (capEuclideanArc_regular m e)
    (rightSeamParameter m e) (rightSeamParameter_smooth m e) (portalTime m e.1)
    ht₀ hr₀ hpos (capEuclideanArc_eventually_right m e)
  refine ⟨U, hU, htU, ?_⟩
  intro t ht
  have hk := hEq t ht
  change normalizedCapArc m e (capArcClock m e t) = normalizedOldArc m (rightOldDart m e)
    (capArcClock m e t - capArcClock m e (portalTime m e.1) +
      oldArcClock m (rightOldDart m e) (rightSeamParameter m e (portalTime m e.1))) at hk
  simpa only [rightSeamParameter_endpoint, oldArcClock_base, add_zero, capArcLength] using hk

/-- Exact translated incoming germ in true arclength coordinates. -/
theorem normalized_old_cap_seam (m : ℕ) (e : CrossingDart m) :
    (fun δ => normalizedOldArc m (leftOldDart m e) (oldArcLength m (leftOldDart m e) + δ)) =ᶠ[𝓝 0]
      normalizedCapArc m e := by
  obtain ⟨U, hU, htU, hEq⟩ := exists_normalized_left_seam m e
  have htarget : (capArcClock m e).symm 0 ∈ U := by simpa only [capArcClock_symm_zero] using htU
  have hInv : ∀ᶠ δ in 𝓝 (0 : ℝ), (capArcClock m e).symm δ ∈ U :=
    (capArcClock m e).symm.toHomeomorph.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds htarget)
  filter_upwards [hInv] with δ hδ
  have hk := hEq ((capArcClock m e).symm δ) hδ
  rw [Diffeomorph.apply_symm_apply] at hk
  simpa only [add_comm] using hk.symm

/-- Exact translated outgoing germ in true arclength coordinates. -/
theorem normalized_cap_old_seam (m : ℕ) (e : CrossingDart m) :
    (fun δ => normalizedCapArc m e (capArcLength m e + δ)) =ᶠ[𝓝 0]
      normalizedOldArc m (rightOldDart m e) := by
  obtain ⟨U, hU, htU, hEq⟩ := exists_normalized_right_seam m e
  have htarget : (capArcClock m e).symm (capArcLength m e + 0) ∈ U := by
    simpa only [add_zero, capArcClock_symm_length] using htU
  have hcont : Continuous (fun δ : ℝ => (capArcClock m e).symm (capArcLength m e + δ)) :=
    (capArcClock m e).symm.toHomeomorph.continuous.comp (continuous_const.add continuous_id)
  have hInv : ∀ᶠ δ in 𝓝 (0 : ℝ), (capArcClock m e).symm (capArcLength m e + δ) ∈ U :=
    hcont.continuousAt.preimage_mem_nhds (hU.mem_nhds htarget)
  filter_upwards [hInv] with δ hδ
  have hk := hEq ((capArcClock m e).symm (capArcLength m e + δ)) hδ
  simpa only [Diffeomorph.apply_symm_apply, add_sub_cancel_left] using hk

/-- Literal inverse-coordinate evaluation of the actual normalized old arc. -/
theorem normalizedOldArc_coordinates (m : ℕ) (d : CrossingDart m) (s : ℝ) :
    EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2) (normalizedOldArc m d s) =
      oldArc m d ((oldArcClock m d).symm s) :=
  (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2)).apply_symm_apply _

theorem normalizedCapArc_coordinates (m : ℕ) (e : CrossingDart m) (s : ℝ) :
    EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2) (normalizedCapArc m e s) =
      capArc m e ((capArcClock m e).symm s) :=
  (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2)).apply_symm_apply _

/-- Normalized old pieces retain the proved actual global piece separation. -/
theorem normalizedOldArcs_union_injOn (m : ℕ) :
    InjOn (fun p : CrossingDart m × ℝ => normalizedOldArc m p.1 p.2)
      {p | p.2 ∈ Icc 0 (oldArcLength m p.1)} := by
  rintro ⟨d, s⟩ hs ⟨e, t⟩ ht heq
  have hv := congrArg (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2)) heq
  rw [normalizedOldArc_coordinates, normalizedOldArc_coordinates] at hv
  have hp : (d, (oldArcClock m d).symm s) = (e, (oldArcClock m e).symm t) :=
    @oldArcs_union_injOn m (d, (oldArcClock m d).symm s) (oldArcClock_symm_mem m d s hs)
      (e, (oldArcClock m e).symm t) (oldArcClock_symm_mem m e t ht) hv
  have hde : d = e := congrArg (fun p : CrossingDart m × ℝ => p.1) hp
  subst e
  have hst := congrArg (fun p : CrossingDart m × ℝ => p.2) hp
  exact Prod.ext rfl ((oldArcClock m d).symm.injective hst)

/-- Normalized compact caps retain the actual two-sheet and physical-crossing separation. -/
theorem normalizedCapArcs_union_injOn (m : ℕ) :
    InjOn (fun p : CrossingDart m × ℝ => normalizedCapArc m p.1 p.2)
      {p | p.2 ∈ Icc 0 (capArcLength m p.1)} := by
  rintro ⟨d, s⟩ hs ⟨e, t⟩ ht heq
  have hv := congrArg (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2)) heq
  rw [normalizedCapArc_coordinates, normalizedCapArc_coordinates] at hv
  have hp : (d, (capArcClock m d).symm s) = (e, (capArcClock m e).symm t) :=
    @capArcs_union_injOn m (d, (capArcClock m d).symm s) (capArcClock_symm_mem m d s hs)
      (e, (capArcClock m e).symm t) (capArcClock_symm_mem m e t ht) hv
  have hde : d = e := congrArg (fun p : CrossingDart m × ℝ => p.1) hp
  subst e
  have hst := congrArg (fun p : CrossingDart m × ℝ => p.2) hp
  exact Prod.ext rfl ((capArcClock m d).symm.injective hst)

/-- Exact actual normalized cap/old incidence in true arclength coordinates. -/
theorem normalizedCapOld_collision_iff (m : ℕ) (e d : CrossingDart m) (s t : ℝ)
    (hs : s ∈ Icc 0 (capArcLength m e)) (ht : t ∈ Icc 0 (oldArcLength m d)) :
    normalizedCapArc m e s = normalizedOldArc m d t ↔
      (s = 0 ∧ d = (sourceSuccessor m).symm e ∧ t = oldArcLength m d) ∨
      (s = capArcLength m e ∧ d = crossingSwap m e ∧ t = 0) := by
  constructor
  · intro heq
    have hv := congrArg (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2)) heq
    rw [normalizedCapArc_coordinates, normalizedOldArc_coordinates] at hv
    rcases (capArc_oldArc_collision_iff m e d ((capArcClock m e).symm s) ((oldArcClock m d).symm t)
      (capArcClock_symm_mem m e s hs) (oldArcClock_symm_mem m d t ht)).mp hv with h | h
    · have hcap : s = 0 := by
        calc s = capArcClock m e ((capArcClock m e).symm s) := (capArcClock m e).apply_symm_apply s |>.symm
             _ = 0 := by rw [h.1, capArcClock_base]
      have hold : t = oldArcLength m d := by
        calc t = oldArcClock m d ((oldArcClock m d).symm t) := (oldArcClock m d).apply_symm_apply t |>.symm
             _ = _ := by rw [h.2.2]; rfl
      exact Or.inl ⟨hcap, h.2.1, hold⟩
    · have hcap : s = capArcLength m e := by
        calc s = capArcClock m e ((capArcClock m e).symm s) := (capArcClock m e).apply_symm_apply s |>.symm
             _ = _ := by rw [h.1]; rfl
      have hold : t = 0 := by
        calc t = oldArcClock m d ((oldArcClock m d).symm t) := (oldArcClock m d).apply_symm_apply t |>.symm
             _ = 0 := by rw [h.2.2, oldArcClock_base]
      exact Or.inr ⟨hcap, h.2.1, hold⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · apply (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2)).injective
      rw [normalizedCapArc_coordinates, normalizedOldArc_coordinates,
        capArcClock_symm_zero, oldArcClock_symm_length, capArc_left_endpoint,
        oldArc_right_endpoint, Equiv.apply_symm_apply]
    · apply (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2)).injective
      rw [normalizedCapArc_coordinates, normalizedOldArc_coordinates,
        capArcClock_symm_length, oldArcClock_symm_zero, capArc_right_endpoint, oldArc_left_endpoint]
      rfl

/-- True Euclidean unit speed throughout the complete compact old arclength interval. -/
theorem normalizedOldArc_unit_speed (m : ℕ) (d : CrossingDart m) (s : ℝ)
    (hs : s ∈ Icc 0 (oldArcLength m d)) : ‖deriv (normalizedOldArc m d) s‖ = 1 := by
  have hL : oldArcLength m d = ∫ u in (0 : ℝ)..1, arcSpeed (oldEuclideanArc m d) u :=
    arcClock_endpoint _ _ _ _ (by norm_num) _
  rw [hL] at hs
  exact normalizedArc_unit_speed_on_interval _ _ _ _ (by norm_num) _ s hs

/-- True Euclidean unit speed throughout the complete compact cap arclength interval. -/
theorem normalizedCapArc_unit_speed (m : ℕ) (e : CrossingDart m) (s : ℝ)
    (hs : s ∈ Icc 0 (capArcLength m e)) : ‖deriv (normalizedCapArc m e) s‖ = 1 := by
  have hL : capArcLength m e = ∫ u in (-portalTime m e.1)..(portalTime m e.1), arcSpeed (capEuclideanArc m e) u :=
    arcClock_endpoint _ _ _ _ (by linarith [portalTime_pos m e.1]) _
  rw [hL] at hs
  exact normalizedArc_unit_speed_on_interval _ _ _ _ (by linarith [portalTime_pos m e.1]) _ s hs

theorem normalizedOldArc_regular (m : ℕ) (d : CrossingDart m) (s : ℝ)
    (hs : s ∈ Icc 0 (oldArcLength m d)) : deriv (normalizedOldArc m d) s ≠ 0 := by
  intro hzero
  have hu := normalizedOldArc_unit_speed m d s hs
  rw [hzero, norm_zero] at hu
  exact zero_ne_one hu

theorem normalizedCapArc_regular (m : ℕ) (e : CrossingDart m) (s : ℝ)
    (hs : s ∈ Icc 0 (capArcLength m e)) : deriv (normalizedCapArc m e) s ≠ 0 := by
  intro hzero
  have hu := normalizedCapArc_unit_speed m e s hs
  rw [hzero, norm_zero] at hu
  exact zero_ne_one hu

/-- The literal ordinal encoding of an old/cap pair along the actual dart cycle. -/
def alternatingIndex (r : ℕ) (i : Fin (r * 2)) : Fin r × Fin 2 := finProdFinEquiv.symm i

private theorem rotate_val (n : ℕ) (i : Fin n) :
    (finRotate n i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [coe_finRotate]
    by_cases hi : i = Fin.last n
    · simp [hi]
    · have h := Fin.val_lt_last hi
      simp [hi, show i.val + 1 < n + 1 by omega]

/-- The old piece is followed by its cap in the literal positive finite clock order. -/
theorem paired_rotation_old (r : ℕ) (a : Fin r) :
    finProdFinEquiv (a, (1 : Fin 2)) = finRotate (r * 2) (finProdFinEquiv (a, (0 : Fin 2))) := by
  apply Fin.ext
  rw [rotate_val]
  change 1 + 2 * a.val = if 0 + 2 * a.val + 1 < r * 2 then 0 + 2 * a.val + 1 else 0
  have ha := a.isLt
  split_ifs <;> omega

/-- The cap is followed by the actual next dart's old piece, including the wrap. -/
theorem paired_rotation_cap (r : ℕ) (a : Fin r) :
    finProdFinEquiv (finRotate r a, (0 : Fin 2)) = finRotate (r * 2) (finProdFinEquiv (a, (1 : Fin 2))) := by
  apply Fin.ext
  rw [rotate_val]
  change 0 + 2 * (finRotate r a).val = if 1 + 2 * a.val + 1 < r * 2 then 1 + 2 * a.val + 1 else 0
  rw [rotate_val]
  have ha := a.isLt
  split_ifs <;> omega

/-- Literal actual arclength map at an alternating old/cap ordinal. -/
def alternatingArc (m r : ℕ) (f : Fin r → CrossingDart m) (i : Fin (r * 2)) : ℝ → EuclideanPlane :=
  if (alternatingIndex r i).2 = 0 then normalizedOldArc m (f (alternatingIndex r i).1)
  else normalizedCapArc m (sourceSuccessor m (f (alternatingIndex r i).1))

def alternatingLength (m r : ℕ) (f : Fin r → CrossingDart m) (i : Fin (r * 2)) : ℝ :=
  if (alternatingIndex r i).2 = 0 then oldArcLength m (f (alternatingIndex r i).1)
  else capArcLength m (sourceSuccessor m (f (alternatingIndex r i).1))

@[simp] theorem alternatingArc_old (m r : ℕ) (f : Fin r → CrossingDart m) (a : Fin r) :
    alternatingArc m r f (finProdFinEquiv (a, (0 : Fin 2))) = normalizedOldArc m (f a) := by
  simp [alternatingArc, alternatingIndex]

@[simp] theorem alternatingArc_cap (m r : ℕ) (f : Fin r → CrossingDart m) (a : Fin r) :
    alternatingArc m r f (finProdFinEquiv (a, (1 : Fin 2))) = normalizedCapArc m (sourceSuccessor m (f a)) := by
  simp [alternatingArc, alternatingIndex]

@[simp] theorem alternatingLength_old (m r : ℕ) (f : Fin r → CrossingDart m) (a : Fin r) :
    alternatingLength m r f (finProdFinEquiv (a, (0 : Fin 2))) = oldArcLength m (f a) := by
  simp [alternatingLength, alternatingIndex]

@[simp] theorem alternatingLength_cap (m r : ℕ) (f : Fin r → CrossingDart m) (a : Fin r) :
    alternatingLength m r f (finProdFinEquiv (a, (1 : Fin 2))) = capArcLength m (sourceSuccessor m (f a)) := by
  simp [alternatingLength, alternatingIndex]

theorem alternatingLength_pos (m r : ℕ) (f : Fin r → CrossingDart m) (i : Fin (r * 2)) :
    0 < alternatingLength m r f i := by
  unfold alternatingLength
  split_ifs
  · exact oldArcLength_pos m _
  · exact capArcLength_pos m _

theorem alternatingArc_smooth (m r : ℕ) (f : Fin r → CrossingDart m) (i : Fin (r * 2)) :
    ContDiff ℝ ∞ (alternatingArc m r f i) := by
  unfold alternatingArc
  split_ifs
  · exact normalizedOldArc_smooth m _
  · exact normalizedCapArc_smooth m _

theorem alternatingArc_regular (m r : ℕ) (f : Fin r → CrossingDart m) (i : Fin (r * 2)) (s : ℝ)
    (hs : s ∈ Icc 0 (alternatingLength m r f i)) : deriv (alternatingArc m r f i) s ≠ 0 := by
  by_cases hb : (alternatingIndex r i).2 = 0
  · simp only [alternatingLength, hb, ite_true] at hs
    simpa only [alternatingArc, hb, ite_true] using normalizedOldArc_regular m _ s hs
  · simp only [alternatingLength, hb, ite_false] at hs
    simpa only [alternatingArc, hb, ite_false] using normalizedCapArc_regular m _ s hs

/-- Every alternating germ is the derived actual arclength seam of the actual reconnect cycle. -/
theorem alternatingArc_seam (m r : ℕ) (f : Fin r → CrossingDart m)
    (hstep : ∀ a, seifertSuccessor m (f a) = f (finRotate r a)) (i : Fin (r * 2)) :
    (fun s => alternatingArc m r f i (alternatingLength m r f i + s)) =ᶠ[𝓝 0]
      alternatingArc m r f (finRotate (r * 2) i) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  fin_cases b
  · change (fun s => alternatingArc m r f (finProdFinEquiv (a, (0 : Fin 2)))
      (alternatingLength m r f (finProdFinEquiv (a, (0 : Fin 2))) + s)) =ᶠ[𝓝 0]
        alternatingArc m r f (finRotate (r * 2) (finProdFinEquiv (a, (0 : Fin 2))))
    rw [← paired_rotation_old r a]
    simp only [alternatingArc_old, alternatingLength_old, alternatingArc_cap]
    have hleft : leftOldDart m (sourceSuccessor m (f a)) = f a := (sourceSuccessor m).symm_apply_apply _
    simpa only [hleft] using normalized_old_cap_seam m (sourceSuccessor m (f a))
  · change (fun s => alternatingArc m r f (finProdFinEquiv (a, (1 : Fin 2)))
      (alternatingLength m r f (finProdFinEquiv (a, (1 : Fin 2))) + s)) =ᶠ[𝓝 0]
        alternatingArc m r f (finRotate (r * 2) (finProdFinEquiv (a, (1 : Fin 2))))
    rw [← paired_rotation_cap r a]
    simp only [alternatingArc_cap, alternatingLength_cap, alternatingArc_old]
    have hright : rightOldDart m (sourceSuccessor m (f a)) = f (finRotate r a) := hstep a
    simpa only [hright] using normalized_cap_old_seam m (sourceSuccessor m (f a))

/-- Exact finite incidence comes from the actual normalized geometric piece incidence. -/
theorem alternatingArc_incidence (m r : ℕ) (f : Fin r → CrossingDart m) (hinj : Injective f)
    (hstep : ∀ a, seifertSuccessor m (f a) = f (finRotate r a))
    (i j : Fin (r * 2)) (s t : ℝ) (hs : s ∈ Icc 0 (alternatingLength m r f i))
    (ht : t ∈ Icc 0 (alternatingLength m r f j)) (heq : alternatingArc m r f i s = alternatingArc m r f j t) :
    (i = j ∧ s = t) ∨
      (j = finRotate (r * 2) i ∧ s = alternatingLength m r f i ∧ t = 0) ∨
      (i = finRotate (r * 2) j ∧ s = 0 ∧ t = alternatingLength m r f j) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨c, d⟩, rfl⟩ := finProdFinEquiv.surjective j
  fin_cases b <;> fin_cases d
  all_goals norm_num only [alternatingArc, alternatingLength, alternatingIndex, Equiv.symm_apply_apply] at hs ht heq ⊢
  · have hp : (f a, s) = (f c, t) := @normalizedOldArcs_union_injOn m (f a, s) hs (f c, t) ht heq
    have hac : a = c := hinj (congrArg (fun p : CrossingDart m × ℝ => p.1) hp)
    subst c
    exact Or.inl ⟨rfl, congrArg (fun p : CrossingDart m × ℝ => p.2) hp⟩
  · rcases (normalizedCapOld_collision_iff m (sourceSuccessor m (f c)) (f a) t s ht hs).mp heq.symm with h | h
    · have hac : a = c := hinj (by simpa only [Equiv.symm_apply_apply] using h.2.1)
      subst c
      exact Or.inr (Or.inl ⟨paired_rotation_old r a, h.2.2, h.1⟩)
    · have hnext : crossingSwap m (sourceSuccessor m (f c)) = f (finRotate r c) := hstep c
      have hac : a = finRotate r c := hinj (h.2.1.trans hnext)
      subst a
      exact Or.inr (Or.inr ⟨paired_rotation_cap r c, h.2.2, h.1⟩)
  · rcases (normalizedCapOld_collision_iff m (sourceSuccessor m (f a)) (f c) s t hs ht).mp heq with h | h
    · have hca : c = a := hinj (by simpa only [Equiv.symm_apply_apply] using h.2.1)
      subst c
      exact Or.inr (Or.inr ⟨paired_rotation_old r a, h.1, h.2.2⟩)
    · have hnext : crossingSwap m (sourceSuccessor m (f a)) = f (finRotate r a) := hstep a
      have hca : c = finRotate r a := hinj (h.2.1.trans hnext)
      subst c
      exact Or.inr (Or.inl ⟨paired_rotation_cap r a, h.1, h.2.2⟩)
  · have hp : (sourceSuccessor m (f a), s) = (sourceSuccessor m (f c), t) :=
      @normalizedCapArcs_union_injOn m (sourceSuccessor m (f a), s) hs (sourceSuccessor m (f c), t) ht heq
    have hac : a = c := hinj ((sourceSuccessor m).injective (congrArg (fun p : CrossingDart m × ℝ => p.1) hp))
    subst c
    exact Or.inl ⟨rfl, congrArg (fun p : CrossingDart m × ℝ => p.2) hp⟩

/-- Concrete finite circle data assembled from the literal actual normalized pieces.
The actual family instantiations below prove every finite dart hypothesis. -/
def alternatingData (m r : ℕ) (hr : 2 ≤ r) (f : Fin r → CrossingDart m) (hinj : Injective f)
    (hstep : ∀ a, seifertSuccessor m (f a) = f (finRotate r a)) :
    FiniteRegularArcCircle.Data (r * 2) EuclideanPlane where
  two_le := by omega
  length := alternatingLength m r f
  length_pos := alternatingLength_pos m r f
  arc := alternatingArc m r f
  arc_smooth := alternatingArc_smooth m r f
  arc_regular := alternatingArc_regular m r f
  seam := alternatingArc_seam m r f hstep
  incidence := alternatingArc_incidence m r f hinj hstep

/-- The actual two-dart lens cycle, through the proved actual source-cycle bijection. -/
def smallCycleDart (m : ℕ) (hm : 0 < m) (p : Fin 2) (j : Fin (2 * m - 1)) (b : Fin 2) : CrossingDart m :=
  dartCycleEquiv m hm (Sum.inl ((p, j), b))

/-- The actual four-dart global cycle. -/
def globalCycleDart (m : ℕ) (hm : 0 < m) (a : Fin 4) : CrossingDart m :=
  dartCycleEquiv m hm (Sum.inr a)

theorem smallCycleDart_injective (m : ℕ) (hm : 0 < m) (p : Fin 2) (j : Fin (2 * m - 1)) :
    Injective (smallCycleDart m hm p j) := by
  intro a b h
  have he : Sum.inl ((p, j), a) = (Sum.inl ((p, j), b) : CycleDart m) := (dartCycleEquiv m hm).injective h
  have hp : ((p, j), a) = ((p, j), b) := Sum.inl.inj he
  exact congrArg (fun x : (Fin 2 × Fin (2 * m - 1)) × Fin 2 => x.2) hp

theorem globalCycleDart_injective (m : ℕ) (hm : 0 < m) : Injective (globalCycleDart m hm) := by
  intro a b h
  have he : (Sum.inr a : CycleDart m) = Sum.inr b := (dartCycleEquiv m hm).injective h
  exact Sum.inr.inj he

theorem smallCycleDart_step (m : ℕ) (hm : 0 < m) (p : Fin 2) (j : Fin (2 * m - 1)) (b : Fin 2) :
    seifertSuccessor m (smallCycleDart m hm p j b) = smallCycleDart m hm p j (finRotate 2 b) := by
  simpa [smallCycleDart, cycleSuccessor] using
    (dartCycleEquiv_conjugacy m hm (Sum.inl ((p, j), b))).symm

theorem globalCycleDart_step (m : ℕ) (hm : 0 < m) (a : Fin 4) :
    seifertSuccessor m (globalCycleDart m hm a) = globalCycleDart m hm (finRotate 4 a) := by
  simpa [globalCycleDart, cycleSuccessor] using
    (dartCycleEquiv_conjugacy m hm (Sum.inr a)).symm

@[simp] theorem smallCycleDart_label (m : ℕ) (hm : 0 < m) (p : Fin 2) (j : Fin (2 * m - 1)) (b : Fin 2) :
    actualCycleLabel m hm (smallCycleDart m hm p j b) = some (p, j) := by
  rw [smallCycleDart, dartCycleEquiv_apply, actualCycleLabel_map]
  rfl

@[simp] theorem globalCycleDart_label (m : ℕ) (hm : 0 < m) (a : Fin 4) :
    actualCycleLabel m hm (globalCycleDart m hm a) = none := by
  rw [globalCycleDart, dartCycleEquiv_apply, actualCycleLabel_map]
  rfl

/-- Four actual regular arclength pieces around each two-dart lens. -/
def smallCircleData (m : ℕ) (hm : 0 < m) (p : Fin 2) (j : Fin (2 * m - 1)) :
    FiniteRegularArcCircle.Data 4 EuclideanPlane :=
  alternatingData m 2 (by norm_num) (smallCycleDart m hm p j)
    (smallCycleDart_injective m hm p j) (smallCycleDart_step m hm p j)

/-- Eight actual regular arclength pieces around the four-dart global circle. -/
def globalCircleData (m : ℕ) (hm : 0 < m) : FiniteRegularArcCircle.Data 8 EuclideanPlane :=
  alternatingData m 4 (by norm_num) (globalCycleDart m hm)
    (globalCycleDart_injective m hm) (globalCycleDart_step m hm)

/-- The literal actual Euclidean plane Circle family, constructed by smooth arclength gluing. -/
def euclideanCircle (m : ℕ) (hm : 0 < m) : CycleIndex m → Circle → EuclideanPlane
  | none => (globalCircleData m hm).circleCurve
  | some (p, j) => (smallCircleData m hm p j).circleCurve

/-- Genuine native smooth embeddings of the actual assembled closed curves. -/
theorem euclideanCircle_isSmoothEmbedding (m : ℕ) (hm : 0 < m) (c : CycleIndex m) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, EuclideanPlane) ∞ (euclideanCircle m hm c) := by
  cases c with
  | none => exact (globalCircleData m hm).circleCurve_isSmoothEmbedding
  | some c => exact (smallCircleData m hm c.1 c.2).circleCurve_isSmoothEmbedding

/-- The actual source-cycle bijection has exactly its literal displayed label. -/
theorem cycleEquiv_label (m : ℕ) (hm : 0 < m) (x : CycleDart m) :
    actualCycleLabel m hm (dartCycleEquiv m hm x) = cycleIndex m x := by
  rw [dartCycleEquiv_apply, actualCycleLabel_map]

/-- Exhaustion of every dart in an actual small two-dart smoothing cycle. -/
theorem small_cycle_label_iff (m : ℕ) (hm : 0 < m) (p : Fin 2) (j : Fin (2 * m - 1)) (d : CrossingDart m) :
    actualCycleLabel m hm d = some (p, j) ↔ ∃ b : Fin 2, d = smallCycleDart m hm p j b := by
  constructor
  · intro h
    obtain ⟨x, rfl⟩ := (dartCycleEquiv m hm).surjective d
    rw [cycleEquiv_label] at h
    rcases x with ⟨⟨q, k⟩, b⟩ | a
    · change some (q, k) = some (p, j) at h
      have hp : (q, k) = (p, j) := Option.some.inj h
      cases hp
      exact ⟨b, rfl⟩
    · change (none : CycleIndex m) = some (p, j) at h
      cases h
  · rintro ⟨b, rfl⟩
    exact smallCycleDart_label m hm p j b

/-- Exhaustion of every dart in the actual global four-dart smoothing cycle. -/
theorem global_cycle_label_iff (m : ℕ) (hm : 0 < m) (d : CrossingDart m) :
    actualCycleLabel m hm d = none ↔ ∃ a : Fin 4, d = globalCycleDart m hm a := by
  constructor
  · intro h
    obtain ⟨x, rfl⟩ := (dartCycleEquiv m hm).surjective d
    rw [cycleEquiv_label] at h
    rcases x with ⟨⟨q, k⟩, b⟩ | a
    · change some (q, k) = (none : CycleIndex m) at h
      cases h
    · exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact globalCycleDart_label m hm a

/-- The canonical explicit Euclidean-coordinate diffeomorphism, without orientation claims. -/
def planeCoordinatesDiffeomorph : EuclideanPlane ≃ₘ[ℝ] Plane where
  toEquiv := (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2)).toEquiv
  contMDiff_toFun := (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2)).contDiff.contMDiff
  contMDiff_invFun := (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2)).symm.contDiff.contMDiff


@[simp] theorem planeCoordinatesDiffeomorph_apply (x : EuclideanPlane) :
    planeCoordinatesDiffeomorph x = EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2) x := rfl

/-- Genuine native target-model transport, proved through the literal periodic
curve's actual linear derivative rather than identifying different models. -/
theorem coordinate_data_circle_isSmoothEmbedding {n : ℕ} (D : FiniteRegularArcCircle.Data n EuclideanPlane) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Plane) ∞ (planeCoordinatesDiffeomorph ∘ D.circleCurve) := by
  let L := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2)
  let Γ : ℝ → Plane := L ∘ D.periodicCurve
  have hp : Periodic Γ D.period := fun t => congrArg L (D.periodicCurve_periodic t)
  have hs : ContDiff ℝ ∞ Γ := L.contDiff.comp D.periodicCurve_smooth
  have hd : ∀ t, HasDerivAt Γ (L (deriv D.periodicCurve t)) t := fun t =>
    L.hasFDerivAt.comp_hasDerivAt t ((D.periodicCurve_smooth.differentiable (by simp) t).hasDerivAt)
  have hreg : ∀ t, deriv Γ t ≠ 0 := by
    intro t
    rw [(hd t).deriv]
    exact fun h => D.periodicCurve_regular t (L.map_eq_zero_iff.mp h)
  have hinj : ∀ t u, Γ t = Γ u → ∃ k : ℤ, t = u + k • D.period := by
    intro t u h
    exact D.periodicCurve_injective_mod t u (L.injective h)
  have heq : planeCoordinatesDiffeomorph ∘ D.circleCurve = PeriodicCircleCurve.descend D.period_pos hp := by
    funext z
    obtain ⟨t, rfl⟩ := PeriodicCircleCurve.scaled_exp_surjective D.period_pos z
    rw [Function.comp_apply, planeCoordinatesDiffeomorph_apply, D.circleCurve_scaled_exp,
      PeriodicCircleCurve.descend_scaled_exp]
    rfl
  rw [heq]
  exact PeriodicCircleCurve.descend_isSmoothEmbedding D.period_pos hp hs hreg hinj
/-- The literal assembled actual smoothing circles in the same plane coordinates as the original diagram. -/
def actualSeifertCircle (m : ℕ) (hm : 0 < m) (c : CycleIndex m) : Circle → Plane :=
  planeCoordinatesDiffeomorph ∘ euclideanCircle m hm c

/-- Genuine native smooth embedding of each actual closed smoothing component. -/
theorem actualSeifertCircle_isSmoothEmbedding (m : ℕ) (hm : 0 < m) (c : CycleIndex m) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Plane) ∞ (actualSeifertCircle m hm c) := by
  cases c with
  | none => exact coordinate_data_circle_isSmoothEmbedding (globalCircleData m hm)
  | some c => exact coordinate_data_circle_isSmoothEmbedding (smallCircleData m hm c.1 c.2)

/-- The true old arclength interval realizes exactly its original compact piece image. -/
theorem normalizedOldArc_coordinate_image (m : ℕ) (d : CrossingDart m) :
    (fun s => EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2) (normalizedOldArc m d s)) '' Icc 0 (oldArcLength m d) =
      oldArc m d '' Icc 0 1 := by
  ext z
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨(oldArcClock m d).symm s, oldArcClock_symm_mem m d s hs, (normalizedOldArc_coordinates m d s).symm⟩
  · rintro ⟨t, ht, rfl⟩
    have hm := (oldArcClock_strictMono m d).monotone
    have hs : oldArcClock m d t ∈ Icc 0 (oldArcLength m d) := by
      constructor
      · simpa only [oldArcClock_base] using hm ht.1
      · exact hm ht.2
    refine ⟨oldArcClock m d t, hs, ?_⟩
    dsimp only
    rw [normalizedOldArc_coordinates, Diffeomorph.symm_apply_apply]

/-- The true cap arclength interval realizes exactly its original compact piece image. -/
theorem normalizedCapArc_coordinate_image (m : ℕ) (e : CrossingDart m) :
    (fun s => EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2) (normalizedCapArc m e s)) '' Icc 0 (capArcLength m e) =
      capArc m e '' Icc (-portalTime m e.1) (portalTime m e.1) := by
  ext z
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨(capArcClock m e).symm s, capArcClock_symm_mem m e s hs, (normalizedCapArc_coordinates m e s).symm⟩
  · rintro ⟨t, ht, rfl⟩
    have hm := (capArcClock_strictMono m e).monotone
    have hs : capArcClock m e t ∈ Icc 0 (capArcLength m e) := by
      constructor
      · simpa only [capArcClock_base] using hm ht.1
      · exact hm ht.2
    refine ⟨capArcClock m e t, hs, ?_⟩
    dsimp only
    rw [normalizedCapArc_coordinates, Diffeomorph.symm_apply_apply]

/-- Coordinate range of a genuinely constructed finite Circle is its literal coordinate piece union. -/
theorem coordinate_data_circle_range {n : ℕ} (D : FiniteRegularArcCircle.Data n EuclideanPlane) :
    range (planeCoordinatesDiffeomorph ∘ D.circleCurve) =
      ⋃ i : Fin n, (planeCoordinatesDiffeomorph ∘ D.arc i) '' Icc 0 (D.length i) := by
  rw [Set.range_comp, D.circleCurve_range, Set.image_iUnion]
  simp only [Set.image_image, Function.comp_def]

/-- The actual finite arclength assembly realizes exactly the labeled geometric piece image. -/
theorem alternatingData_coordinate_range (m : ℕ) (hm : 0 < m) (r : ℕ) (hr : 2 ≤ r)
    (f : Fin r → CrossingDart m) (hinj : Injective f)
    (hstep : ∀ a, seifertSuccessor m (f a) = f (finRotate r a)) (c : CycleIndex m)
    (hCover : ∀ d : CrossingDart m, actualCycleLabel m hm d = c ↔ ∃ a : Fin r, d = f a) :
    range (planeCoordinatesDiffeomorph ∘ (alternatingData m r hr f hinj hstep).circleCurve) = pieceImage m hm c := by
  rw [coordinate_data_circle_range]
  change (⋃ i : Fin (r * 2), (planeCoordinatesDiffeomorph ∘ alternatingArc m r f i) ''
    Icc 0 (alternatingLength m r f i)) = pieceImage m hm c
  ext z
  constructor
  · intro hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i
    have hlabel : actualCycleLabel m hm (f a) = c := (hCover (f a)).mpr ⟨a, rfl⟩
    fin_cases b
    · have h : z ∈ oldArc m (f a) '' Icc 0 1 := by
        rw [← normalizedOldArc_coordinate_image]
        simpa [alternatingArc, alternatingLength, alternatingIndex, Function.comp_def] using hi
      obtain ⟨t, ht, hv⟩ := h
      exact Or.inl ⟨f a, t, hlabel, ht, hv⟩
    · have h : z ∈ capArc m (sourceSuccessor m (f a)) ''
          Icc (-portalTime m (sourceSuccessor m (f a)).1) (portalTime m (sourceSuccessor m (f a)).1) := by
        rw [← normalizedCapArc_coordinate_image]
        simpa [alternatingArc, alternatingLength, alternatingIndex, Function.comp_def] using hi
      obtain ⟨t, ht, hv⟩ := h
      exact Or.inr ⟨sourceSuccessor m (f a), t, by simpa only [Equiv.symm_apply_apply] using hlabel, ht, hv⟩
  · intro hz
    rcases hz with hz | hz
    · rcases hz with ⟨d, t, hlabel, ht, hv⟩
      obtain ⟨a, rfl⟩ := (hCover d).mp hlabel
      have hi : z ∈ oldArc m (f a) '' Icc 0 1 := ⟨t, ht, hv⟩
      rw [← normalizedOldArc_coordinate_image] at hi
      apply Set.mem_iUnion.mpr
      refine ⟨finProdFinEquiv (a, (0 : Fin 2)), ?_⟩
      simpa [alternatingArc, alternatingLength, alternatingIndex, Function.comp_def] using hi
    · rcases hz with ⟨e, t, hlabel, ht, hv⟩
      obtain ⟨a, ha⟩ := (hCover ((sourceSuccessor m).symm e)).mp hlabel
      have he : e = sourceSuccessor m (f a) := by
        calc e = sourceSuccessor m ((sourceSuccessor m).symm e) := (sourceSuccessor m).apply_symm_apply e |>.symm
             _ = sourceSuccessor m (f a) := congrArg (sourceSuccessor m) ha
      subst e
      have hi : z ∈ capArc m (sourceSuccessor m (f a)) ''
          Icc (-portalTime m (sourceSuccessor m (f a)).1) (portalTime m (sourceSuccessor m (f a)).1) := ⟨t, ht, hv⟩
      rw [← normalizedCapArc_coordinate_image] at hi
      apply Set.mem_iUnion.mpr
      refine ⟨finProdFinEquiv (a, (1 : Fin 2)), ?_⟩
      simpa [alternatingArc, alternatingLength, alternatingIndex, Function.comp_def] using hi

/-- Exact actual global Circle image, tied to all the physical old/cap pieces of its actual cycle. -/
theorem actualSeifertCircle_range (m : ℕ) (hm : 0 < m) (c : CycleIndex m) :
    range (actualSeifertCircle m hm c) = pieceImage m hm c := by
  cases c with
  | none =>
    exact alternatingData_coordinate_range m hm 4 (by norm_num) (globalCycleDart m hm)
      (globalCycleDart_injective m hm) (globalCycleDart_step m hm) none (global_cycle_label_iff m hm)
  | some c =>
    exact alternatingData_coordinate_range m hm 2 (by norm_num) (smallCycleDart m hm c.1 c.2)
      (smallCycleDart_injective m hm c.1 c.2) (smallCycleDart_step m hm c.1 c.2)
      (some c) (small_cycle_label_iff m hm c.1 c.2)

/-- Pairwise image separation of the actual genuine smooth Circle family. -/
theorem actualSeifertCircle_images_disjoint (m : ℕ) (hm : 0 < m) (c r : CycleIndex m) (hcr : c ≠ r) :
    Disjoint (range (actualSeifertCircle m hm c)) (range (actualSeifertCircle m hm r)) := by
  rw [actualSeifertCircle_range, actualSeifertCircle_range]
  exact pieceImage_disjoint m hm c r hcr

/-- Joint injection of the actual disjoint family of native smooth embedded circles. -/
theorem actualSeifertCircles_union_injective (m : ℕ) (hm : 0 < m) :
    Injective (fun p : CycleIndex m × Circle => actualSeifertCircle m hm p.1 p.2) := by
  rintro ⟨c, x⟩ ⟨r, y⟩ h
  by_cases hcr : c = r
  · subst r
    exact Prod.ext rfl ((actualSeifertCircle_isSmoothEmbedding m hm c).2.injective h)
  · exact False.elim (Set.disjoint_left.mp (actualSeifertCircle_images_disjoint m hm c r hcr)
      ⟨x, h⟩ ⟨y, rfl⟩)

/-- Literal agreement of the total actual smoothing-circle image with the actual
original diagram image outside the proved physical crossing support. -/
theorem actualSeifertCircles_outside_support_iff (m : ℕ) (hm : 0 < m) (p : Plane)
    (hout : ∀ q : CrossingIndex m, p ∉ crossingRectangle m q) :
    (∃ c : CycleIndex m, ∃ z : Circle, actualSeifertCircle m hm c z = p) ↔
      p ∈ range (DoubleTwistProjection.projectedCurve m) := by
  constructor
  · rintro ⟨c, z, hz⟩
    have hp : p ∈ pieceImage m hm c := by
      rw [← actualSeifertCircle_range]
      exact ⟨z, hz⟩
    rcases hp with hp | hp
    · rcases hp with ⟨d, t, _, ht, hv⟩
      exact (DoubleTwistSeifertCoverage.outside_crossingRectangles_oldArc_image_iff m hm p hout).mp ⟨d, t, ht, hv⟩
    · rcases hp with ⟨e, t, _, ht, hv⟩
      have hmem : capArc m e t ∈ crossingRectangle m e.1 :=
        actualCap_mem_crossingRectangle m e.1 (capForIncoming m e.1 e.2)
          (capSourceDirection m e.1 * t) (capArc_window m e t ht)
      rw [hv] at hmem
      exact False.elim (hout e.1 hmem)
  · intro hp
    obtain ⟨d, t, ht, hv⟩ :=
      (DoubleTwistSeifertCoverage.outside_crossingRectangles_oldArc_image_iff m hm p hout).mpr hp
    have hc : p ∈ pieceImage m hm (actualCycleLabel m hm d) := Or.inl ⟨d, t, rfl, ht, hv⟩
    rw [← actualSeifertCircle_range] at hc
    obtain ⟨z, hz⟩ := hc
    exact ⟨actualCycleLabel m hm d, z, hz⟩

/-- The actual image map is injective because the genuine embedded circles are disjoint. -/
theorem actualSeifertCircle_image_injective (m : ℕ) (hm : 0 < m) :
    Injective (fun c : CycleIndex m => range (actualSeifertCircle m hm c)) := by
  intro c r h
  apply pieceImage_injective m hm
  simpa only [actualSeifertCircle_range] using h

/-- The finite collection of actual closed embedded circle images. -/
def actualCircleImages (m : ℕ) (hm : 0 < m) : Set (Set Plane) :=
  range (fun c : CycleIndex m => range (actualSeifertCircle m hm c))

theorem actualCircleImages_finite (m : ℕ) (hm : 0 < m) : (actualCircleImages m hm).Finite :=
  Set.finite_range _

/-- Count of the actual distinct native smooth Circle images, after genuine geometric construction. -/
theorem actualCircleImages_ncard (m : ℕ) (hm : 0 < m) : (actualCircleImages m hm).ncard = 4 * m - 1 := by
  rw [actualCircleImages, ← Set.image_univ, Set.ncard_image_of_injective _ (actualSeifertCircle_image_injective m hm)]
  simp [CycleIndex]
  omega

/-- The old-piece clock length is exactly its actual Euclidean arclength. -/
theorem oldArcLength_eq_integral (m : ℕ) (d : CrossingDart m) :
    oldArcLength m d = ∫ u in (0 : ℝ)..1, ‖deriv (oldEuclideanArc m d) u‖ :=
  arcClock_endpoint _ _ _ _ (by norm_num) _

/-- The cap-piece clock length is exactly its actual Euclidean arclength. -/
theorem capArcLength_eq_integral (m : ℕ) (e : CrossingDart m) :
    capArcLength m e = ∫ u in (-portalTime m e.1)..(portalTime m e.1), ‖deriv (capEuclideanArc m e) u‖ :=
  arcClock_endpoint _ _ _ _ (by linarith [portalTime_pos m e.1]) _
end KnotHolonomy.Family.DoubleTwistSeifertCircles












