import KnotHolonomy.Family.TwoBoxLeftBoxMotion
import KnotHolonomy.Geometry.SupportedNormalTubeRotation

/-!
# Actual right-box motion and the four-stage two-box schedule

The right box is shrunk axially, translated, and rotated by a positive
quarter-turn. The actual tube rotation is conjugated by P(x,y,z)=(z,x-3,y).
Its minus-time-angle convention and A=-pi*zeta/2 give a positive xy rotation.
All maps preserve z. Actual protected compact boxes and trajectories are
proved; the output connectors are still flow images of the old connectors.
-/
noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace KnotHolonomy.Family.TwoBoxRightBoxMotion
open SmoothTwistBox DoubleTwistLayout DoubleTwistCurve
open KnotHolonomy.Unknotting KnotHolonomy.Unknotting.DiagramEquivalence

abbrev R3 := SphereChart.R3

private def boxCutoff (lo hi p : R3) : ℝ :=
  TwoBoxLeftBoxMotion.intervalCutoff (lo 0) (hi 0) (p 0) *
    TwoBoxLeftBoxMotion.intervalCutoff (lo 1) (hi 1) (p 1) *
    TwoBoxLeftBoxMotion.intervalCutoff (lo 2) (hi 2) (p 2)

private def boxCarrier (lo hi : R3) : Set R3 :=
  Icc (fun j => lo j-1/4) (fun j => hi j+1/4)

private theorem boxCutoff_smooth (lo hi : R3) : ContDiff ℝ ∞ (boxCutoff lo hi) :=
  (((TwoBoxLeftBoxMotion.intervalCutoff_smooth _ _).comp (contDiff_apply ℝ ℝ (0:Fin 3))).mul
    ((TwoBoxLeftBoxMotion.intervalCutoff_smooth _ _).comp (contDiff_apply ℝ ℝ (1:Fin 3)))).mul
    ((TwoBoxLeftBoxMotion.intervalCutoff_smooth _ _).comp (contDiff_apply ℝ ℝ (2:Fin 3)))

private theorem boxCutoff_plateau {lo hi p : R3} (hp : p ∈ Icc lo hi) : boxCutoff lo hi p = 1 := by
  have h (j : Fin 3) : TwoBoxLeftBoxMotion.intervalCutoff (lo j) (hi j) (p j) = 1 :=
    TwoBoxLeftBoxMotion.intervalCutoff_eq_one ⟨hp.1 j,hp.2 j⟩
  rw [boxCutoff,h 0,h 1,h 2]
  norm_num

private theorem boxCutoff_zero_coordinate {lo hi p : R3} (j : Fin 3)
    (hp : p j ≤ lo j-1/4 ∨ hi j+1/4 ≤ p j) : boxCutoff lo hi p = 0 := by
  have hz : TwoBoxLeftBoxMotion.intervalCutoff (lo j) (hi j) (p j) = 0 := by
    rcases hp with h | h
    · exact TwoBoxLeftBoxMotion.intervalCutoff_zero_left h
    · exact TwoBoxLeftBoxMotion.intervalCutoff_zero_right h
  fin_cases j
  · change TwoBoxLeftBoxMotion.intervalCutoff (lo 0) (hi 0) (p 0)=0 at hz
    simp only [boxCutoff,hz,zero_mul]
  · change TwoBoxLeftBoxMotion.intervalCutoff (lo 1) (hi 1) (p 1)=0 at hz
    simp only [boxCutoff,hz,mul_zero,zero_mul]
  · change TwoBoxLeftBoxMotion.intervalCutoff (lo 2) (hi 2) (p 2)=0 at hz
    simp only [boxCutoff,hz,mul_zero]

private theorem boxCutoff_nonzero_mem {lo hi p : R3} (hp : boxCutoff lo hi p ≠ 0) :
    p ∈ boxCarrier lo hi := by
  constructor
  · intro j
    by_contra h
    exact hp (boxCutoff_zero_coordinate j (Or.inl (not_le.mp h).le))
  · intro j
    by_contra h
    exact hp (boxCutoff_zero_coordinate j (Or.inr (not_le.mp h).le))

private def cutField (lo hi : R3) (v : ℝ×R3→R3) (q : ℝ×R3) : R3 :=
  (boxCutoff lo hi q.2*deriv Real.smoothTransition q.1) • v q

private theorem cutField_smooth (lo hi : R3) {v : ℝ×R3→R3} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (cutField lo hi v) := by
  have hd : ContDiff ℝ ∞ (deriv Real.smoothTransition) :=
    (contDiff_infty_iff_deriv.mp Real.smoothTransition.contDiff).2
  exact (((boxCutoff_smooth lo hi).comp contDiff_snd).mul (hd.comp contDiff_fst)).smul hv

private theorem cutField_support_subset (lo hi : R3) (v : ℝ×R3→R3) :
    support (cutField lo hi v)⊆Icc (0:ℝ) 1 ×ˢ boxCarrier lo hi := by
  intro q hq
  have hn : cutField lo hi v q ≠ 0 := hq
  have hcut : boxCutoff lo hi q.2 ≠ 0 := fun h => hn (by simp only [cutField,h,zero_mul,zero_smul])
  have ht : q.1 ∈ Icc (0:ℝ) 1 := by
    constructor
    · by_contra h
      have hd := TwoBoxNumeratorCaps.transition_deriv_zero_of_nonpos (not_le.mp h).le
      exact hn (by simp only [cutField,hd,mul_zero,zero_smul])
    · by_contra h
      have hd := TwoBoxNumeratorCaps.transition_deriv_zero_of_one_le (not_le.mp h).le
      exact hn (by simp only [cutField,hd,mul_zero,zero_smul])
  exact ⟨ht,boxCutoff_nonzero_mem hcut⟩

private theorem cutField_compact (lo hi : R3) (v : ℝ×R3→R3) : HasCompactSupport (cutField lo hi v) :=
  HasCompactSupport.of_support_subset_isCompact
    (show IsCompact (Icc (0:ℝ) 1 ×ˢ boxCarrier lo hi) from isCompact_Icc.prod isCompact_Icc)
    (cutField_support_subset lo hi v)
private theorem flow_z_of_field {Z : ℝ×R3→R3} (hZ : ContDiff ℝ ∞ Z)
    (hc : HasCompactSupport Z) (hz : ∀q,Z q 2=0) (t : ℝ) (p : R3) :
    normedTimeDependentFlow Z hZ hc t p 2=p 2 := by
  have hd : ∀s,HasDerivAt (fun u=>normedTimeDependentFlow Z hZ hc u p 2) 0 s := by
    intro s
    simpa only [hz] using hasDerivAt_pi.mp (normedTimeDependentFlow_hasDerivAt Z hZ hc p s) 2
  have h := is_const_of_deriv_eq_zero (fun s=>(hd s).differentiableAt) (fun s=>(hd s).deriv) t 0
  simpa only [normedTimeDependentFlow_zero] using h

/-- Literal original L center. -/
def oldCenterX (m : ℕ) : ℝ := 3*width m/2+4

/-- Actual scalar coordinate plateaux for the axial-shrink stage. -/
def shrinkLower (m : ℕ) : R3 := ![width m+15/4,-13/4,-5/4]
def shrinkUpper (m : ℕ) : R3 := ![2*width m+17/4,-3/4,5/4]
def shrinkBox (m : ℕ) : Set R3 := Icc (shrinkLower m) (shrinkUpper m)

theorem shrinkBox_eq_rightFatBox (m : ℕ) : shrinkBox m=TwoBoxLeftBoxMotion.rightFatBox m := by
  ext p
  constructor
  · intro h
    exact ⟨⟨h.1 0,h.2 0⟩,⟨h.1 1,h.2 1⟩,⟨h.1 2,h.2 2⟩⟩
  · rintro ⟨hx,hy,hz⟩
    constructor
    · intro j; fin_cases j
      · exact hx.1
      · exact hy.1
      · exact hz.1
    · intro j; fin_cases j
      · exact hx.2
      · exact hy.2
      · exact hz.2

def shrinkVelocity (m : ℕ) (q : ℝ×R3) : R3 :=
  ![TwoBoxLeftBoxMotion.leftRate m/TwoBoxLeftBoxMotion.leftScale m q.1*(q.2 0-oldCenterX m),0,0]
def shrinkField (m : ℕ) : ℝ×R3→R3 := cutField (shrinkLower m) (shrinkUpper m) (shrinkVelocity m)

theorem shrinkVelocity_smooth (m : ℕ) : ContDiff ℝ ∞ (shrinkVelocity m) := by
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · exact (contDiff_const.div ((TwoBoxLeftBoxMotion.leftScale_smooth m).comp contDiff_fst)
      (fun q=>(TwoBoxLeftBoxMotion.leftScale_pos m q.1).ne')).mul
      (((contDiff_apply ℝ ℝ (0:Fin 3)).comp contDiff_snd).sub contDiff_const)
  · exact contDiff_const
  · exact contDiff_const

theorem shrinkField_smooth (m : ℕ) : ContDiff ℝ ∞ (shrinkField m) :=
  cutField_smooth _ _ (shrinkVelocity_smooth m)
theorem shrinkField_compact (m : ℕ) : HasCompactSupport (shrinkField m) := cutField_compact _ _ _

@[simp] theorem shrinkField_z (m : ℕ) (q : ℝ×R3) : shrinkField m q 2=0 := by
  simp [shrinkField,cutField,shrinkVelocity]

def shrinkTrajectory (m : ℕ) (p : R3) (t : ℝ) : R3 :=
  ![oldCenterX m+TwoBoxLeftBoxMotion.leftScale m t*(p 0-oldCenterX m),p 1,p 2]

theorem shrinkTrajectory_zero (m : ℕ) (p : R3) : shrinkTrajectory m p 0=p := by
  ext j
  fin_cases j <;> simp [shrinkTrajectory]

theorem shrinkTrajectory_track (m : ℕ) {p : R3} (hp : p∈shrinkBox m) (t : ℝ) :
    shrinkTrajectory m p t∈shrinkBox m := by
  have ha := (TwoBoxLeftBoxMotion.leftScale_pos m t).le
  have hb := sub_nonneg.mpr (TwoBoxLeftBoxMotion.leftScale_bounds m t).2
  have hw := width_ge_two m
  have h0 := hp.1 0
  have h1 := hp.2 0
  change width m+15/4≤p 0 at h0
  change p 0≤2*width m+17/4 at h1
  have ha0 := mul_nonneg ha (sub_nonneg.mpr h0)
  have ha1 := mul_nonneg ha (sub_nonneg.mpr h1)
  have hb0 := mul_nonneg hb (show 0≤oldCenterX m-(width m+15/4) by dsimp [oldCenterX]; linarith)
  have hb1 := mul_nonneg hb (show 0≤2*width m+17/4-oldCenterX m by dsimp [oldCenterX]; linarith)
  constructor
  · intro j
    fin_cases j
    · change width m+15/4≤oldCenterX m+TwoBoxLeftBoxMotion.leftScale m t*(p 0-oldCenterX m)
      nlinarith
    · exact hp.1 1
    · exact hp.1 2
  · intro j
    fin_cases j
    · change oldCenterX m+TwoBoxLeftBoxMotion.leftScale m t*(p 0-oldCenterX m)≤2*width m+17/4
      nlinarith
    · exact hp.2 1
    · exact hp.2 2

theorem shrinkTrajectory_hasDerivAt (m : ℕ) {p : R3} (hp : p∈shrinkBox m) (t : ℝ) :
    HasDerivAt (shrinkTrajectory m p) (shrinkField m (t,shrinkTrajectory m p t)) t := by
  have hτ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hd := (hτ.differentiable (by simp) t).hasDerivAt
  have hcut := boxCutoff_plateau (shrinkTrajectory_track m hp t)
  have he : shrinkField m (t,shrinkTrajectory m p t) 0=
      deriv Real.smoothTransition t*TwoBoxLeftBoxMotion.leftRate m*(p 0-oldCenterX m) := by
    change (boxCutoff (shrinkLower m) (shrinkUpper m) (shrinkTrajectory m p t)*deriv Real.smoothTransition t)*
      (TwoBoxLeftBoxMotion.leftRate m/TwoBoxLeftBoxMotion.leftScale m t*
        (shrinkTrajectory m p t 0-oldCenterX m))=_
    rw [hcut,one_mul]
    change deriv Real.smoothTransition t*(TwoBoxLeftBoxMotion.leftRate m/TwoBoxLeftBoxMotion.leftScale m t*
      (oldCenterX m+TwoBoxLeftBoxMotion.leftScale m t*(p 0-oldCenterX m)-oldCenterX m))=_
    field_simp [(TwoBoxLeftBoxMotion.leftScale_pos m t).ne']
    ring
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · change HasDerivAt (fun s=>oldCenterX m+TwoBoxLeftBoxMotion.leftScale m s*(p 0-oldCenterX m))
      (shrinkField m (t,shrinkTrajectory m p t) 0) t
    rw [he]
    have hf : (fun s=>oldCenterX m+TwoBoxLeftBoxMotion.leftScale m s*(p 0-oldCenterX m))=
        fun s=>p 0+Real.smoothTransition s*(TwoBoxLeftBoxMotion.leftRate m*(p 0-oldCenterX m)) := by
      funext s; dsimp [TwoBoxLeftBoxMotion.leftScale]; ring
    rw [hf]
    convert (hd.mul_const (TwoBoxLeftBoxMotion.leftRate m*(p 0-oldCenterX m))).const_add (p 0) using 1; ring
  · simpa [shrinkTrajectory,shrinkField,cutField,shrinkVelocity] using hasDerivAt_const t (p 1)
  · simpa [shrinkTrajectory,shrinkField,cutField,shrinkVelocity] using hasDerivAt_const t (p 2)

def shrinkMotion (m : ℕ) (t : ℝ) : R3 ≃ₘ[ℝ] R3 :=
  ParametricLocalMotion.flowDiffeomorph (shrinkField m) (shrinkField_smooth m) (shrinkField_compact m) t

theorem shrinkMotion_smooth (m : ℕ) : ContDiff ℝ ∞ (fun q : ℝ×R3=>shrinkMotion m q.1 q.2) :=
  ParametricLocalMotion.flowDiffeomorph_contDiff _ _ _
theorem shrinkMotion_inverse_smooth (m : ℕ) : ContDiff ℝ ∞ (fun q : ℝ×R3=>(shrinkMotion m q.1).symm q.2) :=
  ParametricLocalMotion.flowDiffeomorph_inverse_contDiff _ _ _
@[simp] theorem shrinkMotion_zero (m : ℕ) (p : R3) : shrinkMotion m 0 p=p := by simp [shrinkMotion]

theorem shrinkMotion_fatBox (m : ℕ) {p : R3} (hp : p∈shrinkBox m) (t : ℝ) :
    shrinkMotion m t p=shrinkTrajectory m p t :=
  normedTimeDependentFlow_eq_solution (shrinkField m) (shrinkField_smooth m) (shrinkField_compact m)
    (fun s=>shrinkTrajectory_hasDerivAt m hp s)
    (shrinkTrajectory_zero m p) t

theorem shrinkMotion_z (m : ℕ) (t : ℝ) (p : R3) : shrinkMotion m t p 2=p 2 :=
  flow_z_of_field (shrinkField_smooth m) (shrinkField_compact m) (shrinkField_z m) t p

theorem shrinkMotion_protectedK (m : ℕ) {p : R3} (hp : p 0≤0) (t : ℝ) : shrinkMotion m t p=p := by
  apply normedTimeDependentFlow_eq_solution (shrinkField m) (shrinkField_smooth m)
    (shrinkField_compact m) (γ:=fun _=>p)
  · intro s
    have hc : boxCutoff (shrinkLower m) (shrinkUpper m) p=0 := by
      apply boxCutoff_zero_coordinate (0:Fin 3)
      left
      change p 0≤width m+15/4-1/4
      linarith [width_ge_two m]
    simp only [shrinkField,cutField,hc,zero_mul,zero_smul]
    exact hasDerivAt_const s p
  · rfl


/-- Whole shrunken fat-box input to the translation stage. -/
def translationBox (m : ℕ) : Set R3 :=
  Icc ![oldCenterX m-5/4,-13/4,-5/4] ![oldCenterX m+5/4,-3/4,5/4]

def translationLower : R3 := ![7/4,-13/4,-5/4]
def translationUpper (m : ℕ) : R3 := ![oldCenterX m+5/4,5/4,5/4]
def translationTrack (m : ℕ) : Set R3 := Icc translationLower (translationUpper m)

/-- Literal translation from the shrunken center to (3,0), with negative x shift. -/
def translationShift (m : ℕ) : R3 := ![3-oldCenterX m,2,0]

theorem translationShift_x_neg (m : ℕ) : translationShift m 0<0 := by
  change 3-(3*width m/2+4)<0
  linarith [width_ge_two m]

def translationField (m : ℕ) : ℝ×R3→R3 :=
  cutField translationLower (translationUpper m) (fun _=>translationShift m)

theorem translationField_smooth (m : ℕ) : ContDiff ℝ ∞ (translationField m) :=
  cutField_smooth _ _ contDiff_const
theorem translationField_compact (m : ℕ) : HasCompactSupport (translationField m) := cutField_compact _ _ _
@[simp] theorem translationField_z (m : ℕ) (q : ℝ×R3) : translationField m q 2=0 := by
  simp [translationField,cutField,translationShift]

def translationTrajectory (m : ℕ) (p : R3) (t : ℝ) : R3 :=
  ![p 0+Real.smoothTransition t*(3-oldCenterX m),p 1+2*Real.smoothTransition t,p 2]

@[simp] theorem translationTrajectory_zero (m : ℕ) (p : R3) : translationTrajectory m p 0=p := by
  ext j; fin_cases j <;> simp [translationTrajectory,Real.smoothTransition.zero]

theorem shrinkTrajectory_final_mem_translationBox (m : ℕ) {p : R3} (hp : p∈shrinkBox m) :
    shrinkTrajectory m p 1∈translationBox m := by
  have hw := TwoBoxFamilyCoordinates.width_positive m
  have hw2 := width_ge_two m
  have hx0 := hp.1 0
  have hx1 := hp.2 0
  change width m+15/4≤p 0 at hx0
  change p 0≤2*width m+17/4 at hx1
  have hx : (-5/4:ℝ)≤2*(p 0-oldCenterX m)/width m ∧ 2*(p 0-oldCenterX m)/width m≤5/4 := by
    constructor
    · apply (le_div_iff₀ hw).2
      dsimp [oldCenterX]; linarith
    · apply (div_le_iff₀ hw).2
      dsimp [oldCenterX]; linarith
  have he : 2/width m*(p 0-oldCenterX m)=2*(p 0-oldCenterX m)/width m := by ring
  constructor
  · intro j
    fin_cases j
    · change oldCenterX m-5/4≤oldCenterX m+TwoBoxLeftBoxMotion.leftScale m 1*(p 0-oldCenterX m)
      rw [TwoBoxLeftBoxMotion.leftScale_one,he]
      linarith [hx.1]
    · exact hp.1 1
    · exact hp.1 2
  · intro j
    fin_cases j
    · change oldCenterX m+TwoBoxLeftBoxMotion.leftScale m 1*(p 0-oldCenterX m)≤oldCenterX m+5/4
      rw [TwoBoxLeftBoxMotion.leftScale_one,he]
      linarith [hx.2]
    · exact hp.2 1
    · exact hp.2 2

theorem translationTrajectory_track (m : ℕ) {p : R3} (hp : p∈translationBox m) (t : ℝ) :
    translationTrajectory m p t∈translationTrack m := by
  have h0 := Real.smoothTransition.nonneg t
  have h1 := Real.smoothTransition.le_one t
  have hv : 3-oldCenterX m≤0 := (translationShift_x_neg m).le
  have hd0 := mul_nonpos_of_nonneg_of_nonpos h0 hv
  have hd1 := mul_le_mul_of_nonpos_right h1 hv
  constructor
  · intro j
    fin_cases j
    · change 7/4≤p 0+Real.smoothTransition t*(3-oldCenterX m)
      have hx : oldCenterX m-5/4≤p 0 := hp.1 0
      linarith
    · change -13/4≤p 1+2*Real.smoothTransition t
      have hy : (-13/4:ℝ)≤p 1 := by simpa using hp.1 1
      linarith
    · exact hp.1 2
  · intro j
    fin_cases j
    · change p 0+Real.smoothTransition t*(3-oldCenterX m)≤oldCenterX m+5/4
      have hx : p 0≤oldCenterX m+5/4 := hp.2 0
      linarith
    · change p 1+2*Real.smoothTransition t≤5/4
      have hy : p 1≤(-3/4:ℝ) := by simpa using hp.2 1
      linarith
    · exact hp.2 2

theorem translationTrajectory_hasDerivAt (m : ℕ) {p : R3} (hp : p∈translationBox m) (t : ℝ) :
    HasDerivAt (translationTrajectory m p) (translationField m (t,translationTrajectory m p t)) t := by
  have hτ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hd := (hτ.differentiable (by simp) t).hasDerivAt
  have hcut := boxCutoff_plateau (translationTrajectory_track m hp t)
  have he : translationField m (t,translationTrajectory m p t)=
      deriv Real.smoothTransition t • translationShift m := by
    change (boxCutoff translationLower (translationUpper m) (translationTrajectory m p t)*deriv Real.smoothTransition t)•translationShift m=_
    rw [hcut,one_mul]
  rw [he]
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · simpa [translationTrajectory,translationShift] using
      (hd.mul_const (3-oldCenterX m)).const_add (p 0)
  · convert (hd.const_mul 2).const_add (p 1) using 1 <;> simp [translationTrajectory,translationShift]; ring
  · simpa [translationTrajectory,translationShift] using hasDerivAt_const t (p 2)

def translationMotion (m : ℕ) (t : ℝ) : R3 ≃ₘ[ℝ] R3 :=
  ParametricLocalMotion.flowDiffeomorph (translationField m) (translationField_smooth m) (translationField_compact m) t

theorem translationMotion_smooth (m : ℕ) : ContDiff ℝ ∞ (fun q : ℝ×R3=>translationMotion m q.1 q.2) :=
  ParametricLocalMotion.flowDiffeomorph_contDiff _ _ _
theorem translationMotion_inverse_smooth (m : ℕ) : ContDiff ℝ ∞ (fun q : ℝ×R3=>(translationMotion m q.1).symm q.2) :=
  ParametricLocalMotion.flowDiffeomorph_inverse_contDiff _ _ _
@[simp] theorem translationMotion_zero (m : ℕ) (p : R3) : translationMotion m 0 p=p := by simp [translationMotion]

theorem translationMotion_fatBox (m : ℕ) {p : R3} (hp : p∈translationBox m) (t : ℝ) :
    translationMotion m t p=translationTrajectory m p t :=
  normedTimeDependentFlow_eq_solution (translationField m) (translationField_smooth m) (translationField_compact m)
    (fun s=>translationTrajectory_hasDerivAt m hp s) (translationTrajectory_zero m p) t

theorem translationMotion_z (m : ℕ) (t : ℝ) (p : R3) : translationMotion m t p 2=p 2 :=
  flow_z_of_field (translationField_smooth m) (translationField_compact m) (translationField_z m) t p

theorem translationMotion_protectedK (m : ℕ) {p : R3} (hp : p 0≤0) (t : ℝ) : translationMotion m t p=p := by
  apply normedTimeDependentFlow_eq_solution (translationField m) (translationField_smooth m)
    (translationField_compact m) (γ:=fun _=>p)
  · intro s
    have hc : boxCutoff translationLower (translationUpper m) p=0 := by
      apply boxCutoff_zero_coordinate (0:Fin 3)
      left
      change p 0≤7/4-1/4
      linarith
    simp only [translationField,cutField,hc,zero_mul,zero_smul]
    exact hasDerivAt_const s p
  · rfl

/-- Actual fat input to the rotation around (3,0), with Euclidean coordinate radius controlled. -/
def rotationBox : Set R3 := Icc ![7/4,-5/4,-5/4] ![17/4,5/4,5/4]

theorem translationTrajectory_final_mem_rotationBox (m : ℕ) {p : R3} (hp : p∈translationBox m) :
    translationTrajectory m p 1∈rotationBox := by
  have h0 : oldCenterX m-5/4≤p 0 := hp.1 0
  have h1 : p 0≤oldCenterX m+5/4 := hp.2 0
  have h2 : (-13/4:ℝ)≤p 1 := by simpa using hp.1 1
  have h3 : p 1≤(-3/4:ℝ) := by simpa using hp.2 1
  constructor
  · intro j
    fin_cases j
    · change 7/4≤p 0+Real.smoothTransition 1*(3-oldCenterX m)
      rw [Real.smoothTransition.one]; linarith
    · change -5/4≤p 1+2*Real.smoothTransition 1
      rw [Real.smoothTransition.one]; linarith
    · exact hp.1 2
  · intro j
    fin_cases j
    · change p 0+Real.smoothTransition 1*(3-oldCenterX m)≤17/4
      rw [Real.smoothTransition.one]; linarith
    · change p 1+2*Real.smoothTransition 1≤5/4
      rw [Real.smoothTransition.one]; linarith
    · exact hp.2 2


/-- Actual coordinate frame for the existing normal-tube rotation. -/
def rotationFrame (p : R3) : R3 := ![p 2,p 0-3,p 1]
def rotationFrameInverse (p : R3) : R3 := ![p 1+3,p 2,p 0]

@[simp] theorem rotationFrameInverse_frame (p : R3) : rotationFrameInverse (rotationFrame p)=p := by
  ext j; fin_cases j <;> simp [rotationFrame,rotationFrameInverse]
@[simp] theorem rotationFrame_inverse (p : R3) : rotationFrame (rotationFrameInverse p)=p := by
  ext j; fin_cases j <;> simp [rotationFrame,rotationFrameInverse]

theorem rotationFrame_smooth : ContDiff ℝ ∞ rotationFrame := by
  apply contDiff_pi.mpr; intro j; fin_cases j <;> dsimp [rotationFrame] <;> fun_prop
theorem rotationFrameInverse_smooth : ContDiff ℝ ∞ rotationFrameInverse := by
  apply contDiff_pi.mpr; intro j; fin_cases j <;> dsimp [rotationFrameInverse] <;> fun_prop

def rotationFrameDiffeomorph : R3 ≃ₘ[ℝ] R3 where
  toFun := rotationFrame
  invFun := rotationFrameInverse
  left_inv := rotationFrameInverse_frame
  right_inv := rotationFrame_inverse
  contMDiff_toFun := rotationFrame_smooth.contMDiff
  contMDiff_invFun := rotationFrameInverse_smooth.contMDiff

/-- Negative amplitude cancels the actual tube API's negative-time angle sign. -/
def rotationAmplitude (z : ℝ) : ℝ := -(Real.pi/2)*TwoBoxLeftBoxMotion.heightCutoff z

def radialCutoff (s : ℝ) : ℝ := 1-Real.smoothTransition ((s-13/4)/(3/4))

def rotationRadiusSq (p : R3) : ℝ := (p 0-3)^2+(p 1)^2

theorem rotationAmplitude_smooth : ContDiff ℝ ∞ rotationAmplitude :=
  contDiff_const.mul TwoBoxLeftBoxMotion.heightCutoff_smooth

theorem rotationAmplitude_support_subset : support rotationAmplitude⊆Icc ((-3/2):ℝ) (3/2) := by
  intro z hz
  have hn : rotationAmplitude z≠0 := hz
  constructor
  · by_contra h
    have hzero := TwoBoxLeftBoxMotion.heightCutoff_zero (z:=z) (Or.inl (not_le.mp h).le)
    exact hn (by simp only [rotationAmplitude,hzero,mul_zero])
  · by_contra h
    have hzero := TwoBoxLeftBoxMotion.heightCutoff_zero (z:=z) (Or.inr (not_le.mp h).le)
    exact hn (by simp only [rotationAmplitude,hzero,mul_zero])

theorem rotationAmplitude_compact : HasCompactSupport rotationAmplitude :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc rotationAmplitude_support_subset

theorem rotationAmplitude_tsupport_subset : tsupport rotationAmplitude⊆Icc ((-3/2):ℝ) (3/2) :=
  closure_minimal rotationAmplitude_support_subset isClosed_Icc

theorem radialCutoff_smooth : ContDiff ℝ ∞ radialCutoff :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))

theorem radialCutoff_eq_one {s : ℝ} (hs : s≤13/4) : radialCutoff s=1 := by
  rw [radialCutoff,Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem radialCutoff_zero {s : ℝ} (hs : 4≤s) : radialCutoff s=0 := by
  rw [radialCutoff,Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem rotationRadiusSq_nonneg (p : R3) : 0≤rotationRadiusSq p := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem rotationRadiusSq_frame (p : R3) :
    Geometry.SupportedNormalTubeRotation.radiusSq (rotationFrame p)=rotationRadiusSq p := by
  simp [Geometry.SupportedNormalTubeRotation.radiusSq,rotationFrame,rotationRadiusSq]

theorem rotationRadiusSq_frameInverse (p : R3) :
    rotationRadiusSq (rotationFrameInverse p)=Geometry.SupportedNormalTubeRotation.radiusSq p := by
  simp [Geometry.SupportedNormalTubeRotation.radiusSq,rotationFrameInverse,rotationRadiusSq]

/-- Genuine native positive xy rotation with the proved actual opposite-angle inverse. -/
def rotationMotion (t : ℝ) : R3 ≃ₘ[ℝ] R3 :=
  rotationFrameDiffeomorph.trans
    ((Geometry.SupportedNormalTubeRotation.diffeomorph rotationAmplitude radialCutoff
      rotationAmplitude_smooth radialCutoff_smooth (Real.smoothTransition t)).trans rotationFrameDiffeomorph.symm)

@[simp] theorem rotationMotion_apply (t : ℝ) (p : R3) :
    rotationMotion t p=rotationFrameInverse (Geometry.SupportedNormalTubeRotation.rotate
      rotationAmplitude radialCutoff (Real.smoothTransition t) (rotationFrame p)) := rfl

@[simp] theorem rotationMotion_inverse_apply (t : ℝ) (p : R3) :
    (rotationMotion t).symm p=rotationFrameInverse (Geometry.SupportedNormalTubeRotation.rotate
      rotationAmplitude radialCutoff (-Real.smoothTransition t) (rotationFrame p)) := rfl

theorem rotationMotion_smooth : ContDiff ℝ ∞ (fun q : ℝ×R3=>rotationMotion q.1 q.2) :=
  rotationFrameInverse_smooth.comp ((Geometry.SupportedNormalTubeRotation.joint_smooth
    rotationAmplitude radialCutoff rotationAmplitude_smooth radialCutoff_smooth).comp
    ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk (rotationFrame_smooth.comp contDiff_snd)))

theorem rotationMotion_inverse_smooth : ContDiff ℝ ∞ (fun q : ℝ×R3=>(rotationMotion q.1).symm q.2) :=
  rotationFrameInverse_smooth.comp ((Geometry.SupportedNormalTubeRotation.joint_inverse_smooth
    rotationAmplitude radialCutoff rotationAmplitude_smooth radialCutoff_smooth).comp
    ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk (rotationFrame_smooth.comp contDiff_snd)))

@[simp] theorem rotationMotion_zero (p : R3) : rotationMotion 0 p=p := by
  simp only [rotationMotion_apply,Real.smoothTransition.zero,Geometry.SupportedNormalTubeRotation.rotate_zero,
    rotationFrameInverse_frame]

theorem rotationMotion_z (t : ℝ) (p : R3) : rotationMotion t p 2=p 2 := by
  simp [rotationMotion_apply,rotationFrameInverse,rotationFrame,Geometry.SupportedNormalTubeRotation.rotate_y]

theorem rotationMotion_radius (t : ℝ) (p : R3) : rotationRadiusSq (rotationMotion t p)=rotationRadiusSq p := by
  rw [rotationMotion_apply,rotationRadiusSq_frameInverse,
    Geometry.SupportedNormalTubeRotation.rotate_radiusSq,rotationRadiusSq_frame]

/-- The actual physical xy angle is positive pi/2 times the two plateaux. -/
def rotationAngle (t : ℝ) (p : R3) : ℝ :=
  (Real.pi/2)*Real.smoothTransition t*TwoBoxLeftBoxMotion.heightCutoff (p 2)*radialCutoff (rotationRadiusSq p)

theorem rotationAngle_frame (t : ℝ) (p : R3) :
    Geometry.SupportedNormalTubeRotation.angle rotationAmplitude radialCutoff (Real.smoothTransition t)
      (rotationFrame p)=rotationAngle t p := by
  rw [Geometry.SupportedNormalTubeRotation.angle,rotationRadiusSq_frame]
  simp only [rotationFrame,rotationAmplitude,rotationAngle,Matrix.cons_val_zero]
  ring

theorem rotationMotion_coordinates (t : ℝ) (p : R3) : rotationMotion t p=
    ![3+Real.cos (rotationAngle t p)*(p 0-3)-Real.sin (rotationAngle t p)*p 1,
      Real.sin (rotationAngle t p)*(p 0-3)+Real.cos (rotationAngle t p)*p 1,p 2] := by
  rw [rotationMotion_apply]
  simp only [Geometry.SupportedNormalTubeRotation.rotate,rotationAngle_frame]
  change ![Real.cos (rotationAngle t p)*(p 0-3)-Real.sin (rotationAngle t p)*p 1+3,
      Real.sin (rotationAngle t p)*(p 0-3)+Real.cos (rotationAngle t p)*p 1,p 2]=_
  congr 1
  ring
/-- The whole actual fat rotation input has squared radius at most 25/8. -/
theorem rotationBox_radius_bound {p : R3} (hp : p∈rotationBox) : rotationRadiusSq p≤25/8 := by
  have hx0 : (7/4:ℝ)≤p 0 := hp.1 0
  have hx1 : p 0≤17/4 := hp.2 0
  have hy0 : (-5/4:ℝ)≤p 1 := by simpa using hp.1 1
  have hy1 : p 1≤5/4 := hp.2 1
  have hx := mul_nonneg (sub_nonneg.mpr hx0) (sub_nonneg.mpr hx1)
  have hy := mul_nonneg (sub_nonneg.mpr hy0) (sub_nonneg.mpr hy1)
  dsimp [rotationRadiusSq]
  nlinarith

theorem rotationBox_angle (t : ℝ) {p : R3} (hp : p∈rotationBox) : rotationAngle t p=(Real.pi/2)*Real.smoothTransition t := by
  have hz : TwoBoxLeftBoxMotion.heightCutoff (p 2)=1 :=
    TwoBoxLeftBoxMotion.heightCutoff_eq_one ⟨hp.1 2,hp.2 2⟩
  have hr : radialCutoff (rotationRadiusSq p)=1 := radialCutoff_eq_one (by linarith [rotationBox_radius_bound hp])
  rw [rotationAngle,hz,hr,mul_one,mul_one]

theorem rotationMotion_fatBox (t : ℝ) {p : R3} (hp : p∈rotationBox) : rotationMotion t p=
    ![3+Real.cos ((Real.pi/2)*Real.smoothTransition t)*(p 0-3)-Real.sin ((Real.pi/2)*Real.smoothTransition t)*p 1,
      Real.sin ((Real.pi/2)*Real.smoothTransition t)*(p 0-3)+Real.cos ((Real.pi/2)*Real.smoothTransition t)*p 1,p 2] := by
  rw [rotationMotion_coordinates,rotationBox_angle t hp]

/-- Actual pure quarter-turn about the translated center; no height reflection. -/
def quarterAboutCenter (p : R3) : R3 := ![3-p 1,p 0-3,p 2]

theorem rotationMotion_fatBox_final {p : R3} (hp : p∈rotationBox) : rotationMotion 1 p=quarterAboutCenter p := by
  rw [rotationMotion_fatBox 1 hp,Real.smoothTransition.one]
  ext j; fin_cases j <;> simp [quarterAboutCenter,Real.cos_pi_div_two,Real.sin_pi_div_two]

theorem rotationMotion_protectedK {p : R3} (hp : p 0≤0) (t : ℝ) : rotationMotion t p=p := by
  have hr : 4≤rotationRadiusSq p := by
    dsimp [rotationRadiusSq]; nlinarith [sq_nonneg (p 0),sq_nonneg (p 1)]
  have ha : rotationAngle t p=0 := by rw [rotationAngle,radialCutoff_zero hr,mul_zero]
  rw [rotationMotion_coordinates,ha]
  ext j; fin_cases j <;> simp

/-- Actual compact carrier for the specialized rotation, obtained from the genuine tube cylinder. -/
def rotationSupport : Set R3 :=
  rotationFrameInverse '' Geometry.SupportedNormalTubeRotation.cylinder rotationAmplitude 2

theorem rotationSupport_compact : IsCompact rotationSupport :=
  (Geometry.SupportedNormalTubeRotation.cylinder_isCompact rotationAmplitude rotationAmplitude_compact 2
    (by norm_num)).image rotationFrameInverse_smooth.continuous

theorem rotationMotion_fixed_off_support {p : R3} (hp : p∉rotationSupport) (t : ℝ) : rotationMotion t p=p := by
  have hc : rotationFrame p∉Geometry.SupportedNormalTubeRotation.cylinder rotationAmplitude 2 := by
    intro h
    exact hp ⟨rotationFrame p,h,rotationFrameInverse_frame p⟩
  rw [rotationMotion_apply,Geometry.SupportedNormalTubeRotation.rotate_eq_self_off_cylinder rotationAmplitude
    radialCutoff 2 (fun s _ hs=>radialCutoff_zero (by norm_num at hs; exact hs)) (Real.smoothTransition t) (rotationFrame p) hc,
    rotationFrameInverse_frame]

theorem rotationSupport_coordinate_bounds {p : R3} (hp : p∈rotationSupport) :
    p∈Icc (![1,-2,-3/2]:R3) ![5,2,3/2] := by
  obtain ⟨q,hq,rfl⟩ := hp
  have hz := rotationAmplitude_tsupport_subset hq.1
  have hr := hq.2
  change (q 1)^2+(q 2)^2≤2^2 at hr
  have hx : (-2:ℝ)≤q 1 ∧ q 1≤2 := by constructor <;> nlinarith [sq_nonneg (q 2)]
  have hy : (-2:ℝ)≤q 2 ∧ q 2≤2 := by constructor <;> nlinarith [sq_nonneg (q 1)]
  constructor
  · intro j; fin_cases j
    · change 1≤q 1+3; linarith [hx.1]
    · exact hy.1
    · change -(3:ℝ)/2≤q 0
      exact hz.1
  · intro j; fin_cases j
    · change q 1+3≤5; linarith [hx.2]
    · exact hy.2
    · exact hz.2


/-- Literal compact shrink field bounds, including the whole space-time support. -/
theorem shrinkField_support_bounds (m : ℕ) {q : ℝ×R3} (hq : q∈support (shrinkField m)) :
    q.1∈Icc (0:ℝ) 1 ∧ q.2 0∈Icc (width m+7/2) (2*width m+9/2) ∧
      q.2 1∈Icc ((-7/2):ℝ) ((-1/2)) ∧ q.2 2∈Icc ((-3/2):ℝ) (3/2) := by
  have h := cutField_support_subset (shrinkLower m) (shrinkUpper m) (shrinkVelocity m) hq
  refine ⟨h.1,?_,?_,?_⟩
  · have hl := h.2.1 0
    have hu := h.2.2 0
    dsimp [shrinkLower,shrinkUpper] at hl hu
    constructor <;> linarith
  · have hl := h.2.1 1
    have hu := h.2.2 1
    dsimp [shrinkLower,shrinkUpper] at hl hu
    constructor <;> linarith
  · have hl := h.2.1 2
    have hu := h.2.2 2
    dsimp [shrinkLower,shrinkUpper] at hl hu
    constructor <;> linarith

/-- Literal compact translation field bounds; the protected K halfspace is disjoint. -/
theorem translationField_support_bounds (m : ℕ) {q : ℝ×R3} (hq : q∈support (translationField m)) :
    q.1∈Icc (0:ℝ) 1 ∧ q.2 0∈Icc (3/2:ℝ) (oldCenterX m+3/2) ∧
      q.2 1∈Icc ((-7/2):ℝ) (3/2) ∧ q.2 2∈Icc ((-3/2):ℝ) (3/2) := by
  have h := cutField_support_subset translationLower (translationUpper m) (fun _=>translationShift m) hq
  refine ⟨h.1,?_,?_,?_⟩
  · have hl := h.2.1 0
    have hu := h.2.2 0
    dsimp [translationLower,translationUpper] at hl hu
    constructor <;> linarith
  · have hl := h.2.1 1
    have hu := h.2.2 1
    dsimp [translationLower,translationUpper] at hl hu
    constructor <;> linarith
  · have hl := h.2.1 2
    have hu := h.2.2 2
    dsimp [translationLower,translationUpper] at hl hu
    constructor <;> linarith

theorem rotationBox_radius_lt {p : R3} (hp : p∈rotationBox) : rotationRadiusSq p<13/4 := by
  linarith [rotationBox_radius_bound hp]

/-- Entire actual rotation fat-box track stays on the radial/height plateaux. -/
theorem rotationMotion_fatBox_track (t : ℝ) {p : R3} (hp : p∈rotationBox) :
    rotationRadiusSq (rotationMotion t p)≤25/8 ∧
      rotationMotion t p 2∈Icc ((-5/4):ℝ) (5/4) := by
  rw [rotationMotion_radius,rotationMotion_z]
  exact ⟨rotationBox_radius_bound hp,⟨by simpa using hp.1 2,hp.2 2⟩⟩


/-- Actual positive phase clock for each of four separated motion stages. -/
def stageClock (j : Fin 4) (t : ℝ) : ℝ := Real.smoothTransition (7*t-2*(j.val:ℝ))

theorem stageClock_smooth (j : Fin 4) : ContDiff ℝ ∞ (stageClock j) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem stageClock_bounds (j : Fin 4) (t : ℝ) : 0≤stageClock j t ∧ stageClock j t≤1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

@[simp] theorem stageClock_zero (j : Fin 4) : stageClock j 0=0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hj : (0:ℝ)≤(j.val:ℝ) := Nat.cast_nonneg _
  linarith

@[simp] theorem stageClock_one (j : Fin 4) : stageClock j 1=1 := by
  apply Real.smoothTransition.one_of_one_le
  have hj : j.val≤3 := by omega
  have hr : (j.val:ℝ)≤3 := by exact_mod_cast hj
  linarith

/-- A later moving stage starts only after every earlier stage reaches its actual endpoint. -/
theorem stageClock_previous_one {i j : Fin 4} (hij : i<j) {t : ℝ} (ht : 0<stageClock j t) :
    stageClock i t=1 := by
  have hj : 0<7*t-2*(j.val:ℝ) := by
    by_contra h
    have he : stageClock j t=0 := Real.smoothTransition.zero_of_nonpos (not_lt.mp h)
    linarith
  have hd : i.val+1≤j.val := by omega
  have hr : (i.val:ℝ)+1≤(j.val:ℝ) := by exact_mod_cast hd
  apply Real.smoothTransition.one_of_one_le
  linarith

private theorem rescale_joint {f : ℝ×R3→R3} (hf : ContDiff ℝ ∞ f)
    (s : ℝ→ℝ) (hs : ContDiff ℝ ∞ s) : ContDiff ℝ ∞ (fun q : ℝ×R3=>f (s q.1,q.2)) :=
  hf.comp ((hs.comp contDiff_fst).prodMk contDiff_snd)

private theorem compose_joint {f g : ℝ×R3→R3} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun q : ℝ×R3=>g (q.1,f q)) := hg.comp (contDiff_fst.prodMk hf)

/-- Literal four-stage native ambient motion, first reusing the frozen actual K flow. -/
def twoBoxMotion (m : ℕ) (t : ℝ) : R3 ≃ₘ[ℝ] R3 :=
  (((TwoBoxLeftBoxMotion.leftMotion m (stageClock 0 t)).trans
    (shrinkMotion m (stageClock 1 t))).trans (translationMotion m (stageClock 2 t))).trans
    (rotationMotion (stageClock 3 t))

@[simp] theorem twoBoxMotion_apply (m : ℕ) (t : ℝ) (p : R3) : twoBoxMotion m t p=
    rotationMotion (stageClock 3 t) (translationMotion m (stageClock 2 t)
      (shrinkMotion m (stageClock 1 t) (TwoBoxLeftBoxMotion.leftMotion m (stageClock 0 t) p))) := rfl

@[simp] theorem twoBoxMotion_inverse_apply (m : ℕ) (t : ℝ) (p : R3) : (twoBoxMotion m t).symm p=
    (TwoBoxLeftBoxMotion.leftMotion m (stageClock 0 t)).symm
      ((shrinkMotion m (stageClock 1 t)).symm ((translationMotion m (stageClock 2 t)).symm
        ((rotationMotion (stageClock 3 t)).symm p))) := rfl

theorem twoBoxMotion_smooth (m : ℕ) : ContDiff ℝ ∞ (fun q : ℝ×R3=>twoBoxMotion m q.1 q.2) := by
  have hk := rescale_joint (TwoBoxLeftBoxMotion.leftMotion_smooth m) (stageClock 0) (stageClock_smooth 0)
  have hs := rescale_joint (shrinkMotion_smooth m) (stageClock 1) (stageClock_smooth 1)
  have ht := rescale_joint (translationMotion_smooth m) (stageClock 2) (stageClock_smooth 2)
  have hr := rescale_joint rotationMotion_smooth (stageClock 3) (stageClock_smooth 3)
  exact compose_joint (compose_joint (compose_joint hk hs) ht) hr

theorem twoBoxMotion_inverse_smooth (m : ℕ) : ContDiff ℝ ∞ (fun q : ℝ×R3=>(twoBoxMotion m q.1).symm q.2) := by
  have hk := rescale_joint (TwoBoxLeftBoxMotion.leftMotion_inverse_smooth m) (stageClock 0) (stageClock_smooth 0)
  have hs := rescale_joint (shrinkMotion_inverse_smooth m) (stageClock 1) (stageClock_smooth 1)
  have ht := rescale_joint (translationMotion_inverse_smooth m) (stageClock 2) (stageClock_smooth 2)
  have hr := rescale_joint rotationMotion_inverse_smooth (stageClock 3) (stageClock_smooth 3)
  exact compose_joint (compose_joint (compose_joint hr ht) hs) hk

@[simp] theorem twoBoxMotion_zero (m : ℕ) (p : R3) : twoBoxMotion m 0 p=p := by simp

theorem twoBoxMotion_z (m : ℕ) (t : ℝ) (p : R3) : twoBoxMotion m t p 2=p 2 := by
  rw [twoBoxMotion_apply,rotationMotion_z,translationMotion_z,shrinkMotion_z,TwoBoxLeftBoxMotion.leftMotion_z]

def shrinkMotionSupport (m : ℕ) : Set R3 := normedTimeFlowSupport (shrinkField m)
def translationMotionSupport (m : ℕ) : Set R3 := normedTimeFlowSupport (translationField m)

theorem shrinkMotionSupport_compact (m : ℕ) : IsCompact (shrinkMotionSupport m) :=
  normedTimeFlowSupport_isCompact (shrinkField m) (shrinkField_compact m)
theorem translationMotionSupport_compact (m : ℕ) : IsCompact (translationMotionSupport m) :=
  normedTimeFlowSupport_isCompact (translationField m) (translationField_compact m)

theorem shrinkMotion_fixed_off_support (m : ℕ) {p : R3} (hp : p∉shrinkMotionSupport m) (t : ℝ) :
    shrinkMotion m t p=p := normedTimeDependentFlow_eq_self (shrinkField m) (shrinkField_smooth m)
      (shrinkField_compact m) hp t

theorem translationMotion_fixed_off_support (m : ℕ) {p : R3} (hp : p∉translationMotionSupport m) (t : ℝ) :
    translationMotion m t p=p := normedTimeDependentFlow_eq_self (translationField m) (translationField_smooth m)
      (translationField_compact m) hp t

def twoBoxMotionSupport (m : ℕ) : Set R3 :=
  ((TwoBoxLeftBoxMotion.leftMotionSupport m ∪ shrinkMotionSupport m) ∪ translationMotionSupport m) ∪ rotationSupport

theorem twoBoxMotionSupport_compact (m : ℕ) : IsCompact (twoBoxMotionSupport m) :=
  (((TwoBoxLeftBoxMotion.leftMotionSupport_compact m).union (shrinkMotionSupport_compact m)).union
    (translationMotionSupport_compact m)).union rotationSupport_compact

theorem twoBoxMotion_fixed_off_support (m : ℕ) {p : R3} (hp : p∉twoBoxMotionSupport m) (t : ℝ) :
    twoBoxMotion m t p=p := by
  have hk : p∉TwoBoxLeftBoxMotion.leftMotionSupport m := fun h=>hp (Or.inl (Or.inl (Or.inl h)))
  have hs : p∉shrinkMotionSupport m := fun h=>hp (Or.inl (Or.inl (Or.inr h)))
  have ht : p∉translationMotionSupport m := fun h=>hp (Or.inl (Or.inr h))
  have hr : p∉rotationSupport := fun h=>hp (Or.inr h)
  rw [twoBoxMotion_apply,TwoBoxLeftBoxMotion.leftMotion_fixed_off_support m hk,
    shrinkMotion_fixed_off_support m hs,translationMotion_fixed_off_support m ht,rotationMotion_fixed_off_support hr]

private def jointDiffeotopy (ρ : ℝ→R3≃ₘ[ℝ]R3)
    (hρ : ContDiff ℝ ∞ (fun q : ℝ×R3=>ρ q.1 q.2))
    (hi : ContDiff ℝ ∞ (fun q : ℝ×R3=>(ρ q.1).symm q.2))
    (h0 : ∀p,ρ 0 p=p) : TauCeti.Diffeotopy 𝓘(ℝ,R3) ∞ R3 := by
  have ht : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ,R3)) 𝓘(ℝ,ℝ) ∞
      (fun q : unitInterval×R3=>(q.1:ℝ)) := contMDiff_subtypeVal_Icc.comp contMDiff_fst
  have hp : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ,R3)) 𝓘(ℝ,ℝ×R3) ∞
      (fun q : unitInterval×R3=>((q.1:ℝ),q.2)) :=
    (contMDiff_prod_module_iff _).mpr ⟨ht,contMDiff_snd⟩
  refine {
    toDiffeomorph := {
      toEquiv := {
        toFun := fun q=> (q.1,ρ (q.1:ℝ) q.2)
        invFun := fun q=> (q.1,(ρ (q.1:ℝ)).symm q.2)
        left_inv := fun q=>Prod.ext rfl ((ρ (q.1:ℝ)).symm_apply_apply q.2)
        right_inv := fun q=>Prod.ext rfl ((ρ (q.1:ℝ)).apply_symm_apply q.2) }
      contMDiff_toFun := contMDiff_fst.prodMk (hρ.comp_contMDiff hp)
      contMDiff_invFun := contMDiff_fst.prodMk (hi.comp_contMDiff hp) }
    fst_apply := fun _=>rfl
    snd_apply_zero' := h0 }

/-- The actual native unit-interval ambient diffeotopy; source/inverse are constructed maps. -/
def twoBoxDiffeotopy (m : ℕ) : TauCeti.Diffeotopy 𝓘(ℝ,R3) ∞ R3 :=
  jointDiffeotopy (twoBoxMotion m) (twoBoxMotion_smooth m) (twoBoxMotion_inverse_smooth m)
    (twoBoxMotion_zero m)
@[simp] theorem twoBoxDiffeotopy_apply (m : ℕ) (t : unitInterval) (p : R3) :
    twoBoxDiffeotopy m (t,p)=twoBoxMotion m (t:ℝ) p := rfl
@[simp] theorem twoBoxDiffeotopy_final (m : ℕ) (p : R3) : (twoBoxDiffeotopy m).final p=twoBoxMotion m 1 p := by
  simp [TauCeti.Diffeotopy.final_apply]

theorem twoBoxDiffeotopy_fixed_off_support (m : ℕ) {p : R3} (hp : p∉twoBoxMotionSupport m) (t : unitInterval) :
    twoBoxDiffeotopy m (t,p)=p := twoBoxMotion_fixed_off_support m hp t

/-- The normalized actual K fat box has x<0, so each later stage protects it. -/
theorem leftAffine_fatBox_x_nonpos (m : ℕ) {p : R3} (hp : p∈TwoBoxLeftBoxMotion.leftFatBox m) :
    TwoBoxFamilyCoordinates.leftAffine m p 0≤0 := by
  have hd : 2*p 0/width m≤4 := (div_le_iff₀ (TwoBoxFamilyCoordinates.width_positive m)).2
    (by linarith [hp.1.2,width_ge_two m])
  rw [TwoBoxFamilyCoordinates.leftAffine_apply]
  change -4+2*p 0/width m≤0
  linarith

theorem twoBoxMotion_K_fatBox_final (m : ℕ) {p : R3} (hp : p∈TwoBoxLeftBoxMotion.leftFatBox m) :
    twoBoxMotion m 1 p=TwoBoxFamilyCoordinates.leftAffine m p := by
  have hn := leftAffine_fatBox_x_nonpos m hp
  rw [twoBoxMotion_apply,stageClock_one,stageClock_one,stageClock_one,stageClock_one,
    TwoBoxLeftBoxMotion.leftMotion_fatBox_final m hp,shrinkMotion_protectedK m hn,
    translationMotion_protectedK m hn,rotationMotion_protectedK hn]

/-- Actual unrestricted algebra of the three prescribed local endpoint formulae. -/
theorem quarter_translation_shrink_eq_rightAffine (m : ℕ) (p : R3) :
    quarterAboutCenter (translationTrajectory m (shrinkTrajectory m p 1) 1)=TwoBoxFamilyCoordinates.rightAffine m p := by
  ext j
  fin_cases j
  · simp [quarterAboutCenter,translationTrajectory,shrinkTrajectory,
      Real.smoothTransition.one,oldCenterX,TwoBoxFamilyCoordinates.rightAffine_apply]
    ring
  · simp [quarterAboutCenter,translationTrajectory,shrinkTrajectory,
      Real.smoothTransition.one,oldCenterX,TwoBoxFamilyCoordinates.rightAffine_apply]
    field_simp [TwoBoxFamilyCoordinates.width_nonzero m]
    ring
  · simp [quarterAboutCenter,translationTrajectory,shrinkTrajectory,
      TwoBoxFamilyCoordinates.rightAffine_apply]
theorem twoBoxMotion_L_fatBox_final (m : ℕ) {p : R3} (hp : p∈shrinkBox m) :
    twoBoxMotion m 1 p=TwoBoxFamilyCoordinates.rightAffine m p := by
  have hpL : p∈TwoBoxLeftBoxMotion.rightFatBox m := shrinkBox_eq_rightFatBox m ▸ hp
  have hpS := shrinkTrajectory_final_mem_translationBox m hp
  have hpT := translationTrajectory_final_mem_rotationBox m hpS
  rw [twoBoxMotion_apply,stageClock_one,stageClock_one,stageClock_one,stageClock_one,
    TwoBoxLeftBoxMotion.leftMotion_protectedL m hpL,shrinkMotion_fatBox m hp 1,
    translationMotion_fatBox m hpS 1,rotationMotion_fatBox_final hpT,
    quarter_translation_shrink_eq_rightAffine]

/-- Both local final affine linear parts have the actual positive determinant 2/W. -/
theorem actualFinal_rightAffine_det (m : ℕ) :
    (NormalizedIntegerTangle.coordinateMatrix (TwoBoxFamilyCoordinates.rightAffine m).linear).det=2/width m :=
  TwoBoxFamilyCoordinates.rightLinear_det m

theorem actualFinal_rightAffine_det_pos (m : ℕ) :
    0<(NormalizedIntegerTangle.coordinateMatrix (TwoBoxFamilyCoordinates.rightAffine m).linear).det :=
  TwoBoxFamilyCoordinates.rightAffine_det_pos m

theorem actualQuarterTurn_det : (NormalizedIntegerTangle.coordinateMatrix NormalizedIntegerTangle.quarterTurn).det=1 :=
  NormalizedIntegerTangle.quarterTurn_det

/-- The entire old L strands lie in the actual shrink plateau, including endpoints. -/
theorem oldRightStrand_mem_shrinkBox (m : ℕ) (i : Fin 2) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    TwoBoxFamilyCoordinates.oldBoxStrand m 1 i s∈shrinkBox m := by
  have hx : TwoBoxFamilyCoordinates.oldBoxStrand m 1 i s 0=width m+4+width m*s := by
    simp [TwoBoxFamilyCoordinates.oldBoxStrand,DoubleTwistCrossingIndex.physicalTranslation,
      strand,TwoBoxFamilyCoordinates.normalizedClock_eq]
    ring
  have hy : |TwoBoxFamilyCoordinates.oldBoxStrand m 1 i s 1+2|≤1 := by
    simpa [TwoBoxFamilyCoordinates.oldBoxStrand,DoubleTwistCrossingIndex.physicalTranslation] using
      TwoBoxLeftBoxMotion.strand_transverse_abs_le (fullPhase m) i
        (NormalizedIntegerTangle.sourceClock (2*m) s)
  have hz : |TwoBoxFamilyCoordinates.oldBoxStrand m 1 i s 2|≤1 := by
    simpa [TwoBoxFamilyCoordinates.oldBoxStrand,DoubleTwistCrossingIndex.physicalTranslation] using
      TwoBoxLeftBoxMotion.strand_height_abs_le (fullPhase m) i
        (NormalizedIntegerTangle.sourceClock (2*m) s)
  rw [shrinkBox_eq_rightFatBox]
  refine ⟨?_,?_,?_⟩
  · rw [hx]
    have hw := (TwoBoxFamilyCoordinates.width_positive m).le
    have h0 := mul_nonneg hw hs.1
    have h1 := mul_le_mul_of_nonneg_left hs.2 hw
    constructor <;> linarith
  · constructor <;> linarith [(abs_le.mp hy).1,(abs_le.mp hy).2]
  · constructor <;> linarith [(abs_le.mp hz).1,(abs_le.mp hz).2]

/-- Genuine old Circle L-box membership, using the literal complete source interval. -/
theorem oldCircle_L_mem_shrinkBox (m : ℕ) (i : Fin 2) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    circleCurve m (Circle.exp (2*Real.pi/period m*TwoBoxFamilyCoordinates.oldBoxClock m 1 i s))
      ∈shrinkBox m := by
  rw [TwoBoxFamilyCoordinates.oldCircle_box m 1 i hs]
  exact oldRightStrand_mem_shrinkBox m i hs

/-- Literal intermediate actual circle family, without replacing its flow-image connectors. -/
def twoBoxFamily (m : ℕ) (q : ℝ×Circle) : R3 := twoBoxMotion m q.1 (circleCurve m q.2)

private theorem circleFamily_joint (F : ℝ×R3→R3) (hF : ContDiff ℝ ∞ F)
    (γ : Circle→R3) (hγ : ContMDiff (𝓡 1) 𝓘(ℝ,R3) ∞ γ) :
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,R3) ∞ (fun q : ℝ×Circle=>F (q.1,γ q.2)) := by
  have ht : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,ℝ) ∞
      (fun q : ℝ×Circle=>q.1) := contMDiff_fst
  have hs : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) (𝓡 1) ∞
      (fun q : ℝ×Circle=>q.2) := contMDiff_snd
  have hp : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,ℝ×R3) ∞
      (fun q : ℝ×Circle=>(q.1,γ q.2)) :=
    (contMDiff_prod_module_iff (fun q : ℝ×Circle=>(q.1,γ q.2))).mpr ⟨ht,hγ.comp hs⟩
  exact hF.comp_contMDiff hp

theorem twoBoxFamily_smooth (m : ℕ) :
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,R3) ∞ (twoBoxFamily m) := by
  exact circleFamily_joint (fun q=>twoBoxMotion m q.1 q.2) (twoBoxMotion_smooth m)
    (circleCurve m) (DoubleTwistEmbedding.circleCurve_isSmoothEmbedding m).contMDiff
/-- Every real-time member is a native smooth circle embedding by the actual ambient diffeomorphism. -/
theorem twoBoxFamily_embedding (m : ℕ) (t : ℝ) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ,R3) ∞ (fun z=>twoBoxFamily m (t,z)) :=
  ⟨(DoubleTwistEmbedding.circleCurve_isSmoothEmbedding m).isImmersion.comp_diffeomorph (twoBoxMotion m t),
    (twoBoxMotion m t).toHomeomorph.isEmbedding.comp
      (DoubleTwistEmbedding.circleCurve_isSmoothEmbedding m).isEmbedding⟩

@[simp] theorem twoBoxFamily_zero (m : ℕ) (z : Circle) : twoBoxFamily m (0,z)=circleCurve m z := by
  simp [twoBoxFamily]

theorem twoBoxFamily_height (m : ℕ) (t : ℝ) (z : Circle) :
    twoBoxFamily m (t,z) 2=circleCurve m z 2 := twoBoxMotion_z m t _

theorem twoBoxFamily_height_abs_le (m : ℕ) (t : ℝ) (z : Circle) :
    |twoBoxFamily m (t,z) 2|≤1 := by
  rw [twoBoxFamily_height]
  exact TwoBoxLeftBoxMotion.oldCurve_height_abs_le m z

/-- Both actual K strands are transported on their whole compact source intervals. -/
theorem twoBoxFamily_K_box (m : ℕ) (i : Fin 2) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    twoBoxFamily m (1,Circle.exp (2*Real.pi/period m*TwoBoxFamilyCoordinates.oldBoxClock m 0 i s))=
      TwoBoxFamilyCoordinates.leftAffine m
        (circleCurve m (Circle.exp (2*Real.pi/period m*TwoBoxFamilyCoordinates.oldBoxClock m 0 i s))) :=
  twoBoxMotion_K_fatBox_final m (TwoBoxLeftBoxMotion.leftCore_subset_fatBox m
    (TwoBoxLeftBoxMotion.oldCircle_K_mem_core m i hs))

/-- Both actual L strands are transported on their whole compact source intervals. -/
theorem twoBoxFamily_L_box (m : ℕ) (i : Fin 2) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    twoBoxFamily m (1,Circle.exp (2*Real.pi/period m*TwoBoxFamilyCoordinates.oldBoxClock m 1 i s))=
      TwoBoxFamilyCoordinates.rightAffine m
        (circleCurve m (Circle.exp (2*Real.pi/period m*TwoBoxFamilyCoordinates.oldBoxClock m 1 i s))) :=
  twoBoxMotion_L_fatBox_final m (oldCircle_L_mem_shrinkBox m i hs)

/-- Literal K-box comparison with the independent curve only on the proved compact interval. -/
theorem twoBoxFamily_K_box_new (m : ℕ) (i : Fin 2) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    twoBoxFamily m (1,Circle.exp (2*Real.pi/period m*TwoBoxFamilyCoordinates.oldBoxClock m 0 i s))=
      TwoBoxClosedCurve.circleCurve (IntegerTwistTangle.decreasingWord m) (IntegerTwistTangle.decreasingWord m)
        (Circle.exp (2*Real.pi/28*TwoBoxFamilyCoordinates.newBoxClock 0 i s)) := by
  rw [twoBoxFamily_K_box m i hs]
  exact TwoBoxFamilyCoordinates.leftAffine_oldCircle_box m i hs

/-- Literal L-box comparison with the independent pure-quarter-turn construction. -/
theorem twoBoxFamily_L_box_new (m : ℕ) (i : Fin 2) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    twoBoxFamily m (1,Circle.exp (2*Real.pi/period m*TwoBoxFamilyCoordinates.oldBoxClock m 1 i s))=
      TwoBoxClosedCurve.circleCurve (IntegerTwistTangle.decreasingWord m) (IntegerTwistTangle.decreasingWord m)
        (Circle.exp (2*Real.pi/28*TwoBoxFamilyCoordinates.newBoxClock 1 i s)) := by
  rw [twoBoxFamily_L_box m i hs]
  exact TwoBoxFamilyCoordinates.rightAffine_oldCircle_box m i hs

/-- Native old-clock K caller over each complete closed source interval. -/
theorem twoBoxFamily_K_source_interval (m : ℕ) (i : Fin 2) {t : ℝ}
    (ht : t∈Icc (boxStart m (DoubleTwistCrossingIndex.physicalBoxTraversal 0 i))
      (boxStart m (DoubleTwistCrossingIndex.physicalBoxTraversal 0 i)+width m)) :
    twoBoxFamily m (1,Circle.exp (2*Real.pi/period m*t))=
      TwoBoxFamilyCoordinates.leftAffine m (circleCurve m (Circle.exp (2*Real.pi/period m*t))) := by
  have h := twoBoxFamily_K_box m i (TwoBoxFamilyCoordinates.normalizedBoxSource_mem m 0 i ht)
  simpa only [TwoBoxFamilyCoordinates.oldBoxClock_normalizedBoxSource] using h

/-- Native old-clock L caller over each complete closed source interval. -/
theorem twoBoxFamily_L_source_interval (m : ℕ) (i : Fin 2) {t : ℝ}
    (ht : t∈Icc (boxStart m (DoubleTwistCrossingIndex.physicalBoxTraversal 1 i))
      (boxStart m (DoubleTwistCrossingIndex.physicalBoxTraversal 1 i)+width m)) :
    twoBoxFamily m (1,Circle.exp (2*Real.pi/period m*t))=
      TwoBoxFamilyCoordinates.rightAffine m (circleCurve m (Circle.exp (2*Real.pi/period m*t))) := by
  have h := twoBoxFamily_L_box m i (TwoBoxFamilyCoordinates.normalizedBoxSource_mem m 1 i ht)
  simpa only [TwoBoxFamilyCoordinates.oldBoxClock_normalizedBoxSource] using h

/-- Actual native intermediate embedding; no embedding input field is introduced. -/
def twoBoxSpaceEmbedding (m : ℕ) (t : ℝ) : TauCeti.SmoothCircleEmbedding 𝓘(ℝ,R3) R3 :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (fun z=>twoBoxFamily m (t,z)) (twoBoxFamily_embedding m t)

/-- The constructed family is realized using the fixed explicit positive sphere chart. -/
def twoBoxRepresentative (m : ℕ) (t : ℝ) : KnotType.Representative :=
  OrientedDoubleTwistEmbedding.representativeOfSpaceEmbedding (twoBoxSpaceEmbedding m t)

@[simp] theorem twoBoxRepresentative_apply (m : ℕ) (t : ℝ) (z : Circle) :
    twoBoxRepresentative m t z=Geometry.OrientedSphereChart.embedding (twoBoxFamily m (t,z)) := rfl

def twoBoxKnot (m : ℕ) (t : ℝ) : KnotType.Knot := KnotType.mk (twoBoxRepresentative m t)

theorem twoBoxRepresentative_zero (m : ℕ) :
    twoBoxRepresentative m 0=OrientedDoubleTwistEmbedding.actualRepresentative m := by
  apply TauCeti.SmoothEmbedding.ext
  intro z
  simp [OrientedDoubleTwistEmbedding.actualRepresentative_apply]

@[simp] theorem twoBoxKnot_zero (m : ℕ) : twoBoxKnot m 0=OrientedDoubleTwistEmbedding.actualKnot m := by
  rw [twoBoxKnot,twoBoxRepresentative_zero]
  rfl

/-- Actual positive-chart equivalence to the intermediate motion image only. -/
theorem twoBoxRepresentative_endpoint_ambientEquiv (m : ℕ) :
    KnotType.AmbientEquiv (OrientedDoubleTwistEmbedding.actualRepresentative m) (twoBoxRepresentative m 1) := by
  apply Geometry.PositiveDiagramRealization.ambientEquiv_of_positiveChartIsotopy
    (twoBoxFamily m) (twoBoxFamily_smooth m) (fun t _=>twoBoxFamily_embedding m t)
  · intro z
    simp [OrientedDoubleTwistEmbedding.actualRepresentative_apply]
  · intro z
    rfl

theorem twoBoxKnot_one_eq_actual (m : ℕ) :
    twoBoxKnot m 1=OrientedDoubleTwistEmbedding.actualKnot m :=
  ((KnotType.mk_eq_mk_iff _ _).2 (twoBoxRepresentative_endpoint_ambientEquiv m)).symm
/-- This high point is outside the z plateaux; compact motion fixes it for every real time. -/
theorem twoBoxMotion_high_point (m : ℕ) (t : ℝ) : twoBoxMotion m t ![0,0,2]=![0,0,2] := by
  have hp : (![0,0,2] : R3) 0≤0 := by norm_num
  rw [twoBoxMotion_apply,TwoBoxLeftBoxMotion.leftMotion_high_point,
    shrinkMotion_protectedK m hp,translationMotion_protectedK m hp,rotationMotion_protectedK hp]

/-- The proved local K transport must not be promoted to a false whole-R3 affine identity. -/
theorem twoBoxMotion_final_ne_leftAffine (m : ℕ) :
    (twoBoxMotion m 1 : R3→R3)≠TwoBoxFamilyCoordinates.leftAffine m := by
  intro h
  have he := congrArg (fun f : R3→R3=>f ![0,0,2] 0) h
  rw [twoBoxMotion_high_point] at he
  norm_num [TwoBoxFamilyCoordinates.leftAffine_apply] at he

/-- The proved local L transport must not be promoted to a false whole-R3 affine identity. -/
theorem twoBoxMotion_final_ne_rightAffine (m : ℕ) :
    (twoBoxMotion m 1 : R3→R3)≠TwoBoxFamilyCoordinates.rightAffine m := by
  intro h
  have he := congrArg (fun f : R3→R3=>f ![0,0,2] 0) h
  rw [twoBoxMotion_high_point] at he
  norm_num [TwoBoxFamilyCoordinates.rightAffine_apply] at he
/-- A later stage is exactly idle unless the earlier stage is already at its endpoint. -/
theorem stageClock_eq_zero_of_previous_ne_one {i j : Fin 4} (hij : i<j) {t : ℝ}
    (hi : stageClock i t≠1) : stageClock j t=0 := by
  apply le_antisymm
  · by_contra h
    exact hi (stageClock_previous_one hij (lt_of_not_ge h))
  · exact (stageClock_bounds j t).1

/-- Across the entire schedule, later stages protect the actual moving K fat box. -/
theorem twoBoxMotion_K_fatBox_alltime (m : ℕ) {p : R3}
    (hp : p∈TwoBoxLeftBoxMotion.leftFatBox m) (t : ℝ) :
    twoBoxMotion m t p=TwoBoxLeftBoxMotion.leftMotion m (stageClock 0 t) p := by
  by_cases h1 : stageClock 1 t=0
  · have hne : stageClock 1 t≠1 := by rw [h1]; norm_num
    have h2 := stageClock_eq_zero_of_previous_ne_one (show (1:Fin 4)<2 by decide) hne
    have h3 := stageClock_eq_zero_of_previous_ne_one (show (1:Fin 4)<3 by decide) hne
    rw [twoBoxMotion_apply,h1,h2,h3,shrinkMotion_zero,translationMotion_zero,rotationMotion_zero]
  · have hpos : 0<stageClock 1 t := lt_of_le_of_ne (stageClock_bounds 1 t).1 (Ne.symm h1)
    have h0 := stageClock_previous_one (show (0:Fin 4)<1 by decide) hpos
    have hn := leftAffine_fatBox_x_nonpos m hp
    rw [h0,TwoBoxLeftBoxMotion.leftMotion_fatBox_final m hp]
    rw [twoBoxMotion_apply,h0,TwoBoxLeftBoxMotion.leftMotion_fatBox_final m hp,
      shrinkMotion_protectedK m hn,translationMotion_protectedK m hn,rotationMotion_protectedK hn]
end KnotHolonomy.Family.TwoBoxRightBoxMotion




