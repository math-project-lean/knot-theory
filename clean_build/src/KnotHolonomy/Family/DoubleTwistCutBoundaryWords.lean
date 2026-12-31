import KnotHolonomy.Family.DoubleTwistOriginalUntwist
import KnotHolonomy.Family.DoubleTwistCutBoundaryAction
import KnotHolonomy.Topology.CircleAngleWinding
import KnotHolonomy.Topology.AnnulusRadialTransport
import KnotHolonomy.Topology.CollinearPuncturesUpperHalfPlane

/-! Actual full annular boundary actions on the original frozen cut meridians.
The original basepoint, upper/down accesses and quarter circles are retained.
Finite-puncture avoidance, actual annular winding, literal two-lobe deformation
and moving-basepoint transport yield four exact inclusion words in each actual
spatial tangle factor's F2 basis. The final spatial presentation, S3 infinity
bridge and preferred-longitude realization are separate obligations. -/
noncomputable section
open Set Function Topology
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace KnotHolonomy.Family.DoubleTwistCutBoundaryWords
open DoubleTwistComplementCover DoubleTwistOverlapRetraction DoubleTwistOriginalUntwist
open KnotHolonomy.Topology.FourPuncturedPlane

/-- The literal first coordinate of the original down-access line. -/
def accessOffset (j : Fin 4) : ℝ := cutY j + meridianRadius

def kAccessSquared (j : Fin 4) (t : ℝ) : ℝ := (t * accessOffset j) ^ 2 + 1
def lAccessSquared (j : Fin 4) (t : ℝ) : ℝ := (t * accessOffset j + 2) ^ 2 + 1

theorem kAccessSquared_coordinates (j : Fin 4) (t : unitInterval) :
    kAccessSquared j t = (upperWhisker j t).val 0 ^ 2 + (upperWhisker j t).val 1 ^ 2 := by simp [kAccessSquared, upperWhisker, accessOffset]

theorem lAccessSquared_coordinates (j : Fin 4) (t : unitInterval) :
    lAccessSquared j t = ((upperWhisker j t).val 0 + 2) ^ 2 + (upperWhisker j t).val 1 ^ 2 := by simp [lAccessSquared, upperWhisker, accessOffset]

/-- Both outer K down-access paths really lie outside the full support. -/
theorem kDownWhisker_outer_radius (j : Fin 4) (hj : j = 2 ∨ j = 3) (t : unitInterval) :
    25 / 4 ≤ (downWhisker j t).val 0 ^ 2 + (downWhisker j t).val 1 ^ 2 := by
  rcases hj with rfl | rfl <;> norm_num [downWhisker, upperPoint, cutY, meridianRadius] <;>
    nlinarith [sq_nonneg (1 - (t : ℝ))]

/-- The -3 puncture L down-access stays in the full-turn inner disk. -/
theorem lDownWhisker_two_inner_radius (t : unitInterval) :
    ((downWhisker 2 t).val 0 + 2) ^ 2 + (downWhisker 2 t).val 1 ^ 2 ≤ 9 / 4 := by
  have hs : (1 - (t : ℝ)) ^ 2 ≤ 1 := by
    nlinarith [t.property.1, t.property.2,
      mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2)]
  norm_num [downWhisker, upperPoint, cutY, meridianRadius]
  nlinarith

/-- The -1 puncture L down-access starts in the genuine transition annulus. -/
theorem lDownWhisker_one_source_annular :
    9 / 4 < ((downWhisker 1 0).val 0 + 2) ^ 2 + (downWhisker 1 0).val 1 ^ 2 ∧
    ((downWhisker 1 0).val 0 + 2) ^ 2 + (downWhisker 1 0).val 1 ^ 2 < 4 := by
  norm_num [downWhisker, upperPoint, cutY, meridianRadius]

/-- Exact original horizontal K access times at radii2 and5/2. -/
def kEntryReal (j : Fin 4) : ℝ := Real.sqrt 3 / |accessOffset j|
def kExitReal (j : Fin 4) : ℝ := Real.sqrt (21 / 4) / |accessOffset j|

theorem kEntryExitReal_bounds (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    0 < kEntryReal j ∧ kEntryReal j < kExitReal j ∧ kExitReal j < 1 := by
  have ha11 : 11 / 4 ≤ |accessOffset j| := by
    rcases hj with rfl | rfl <;> norm_num [accessOffset, cutY, meridianRadius]
  have ha : 0 < |accessOffset j| := lt_of_lt_of_le (by norm_num) ha11
  have hip : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hio : Real.sqrt (3 : ℝ) < Real.sqrt (21 / 4 : ℝ) :=
    (Real.sqrt_lt_sqrt_iff (by norm_num)).mpr (by norm_num)
  have hob : Real.sqrt (21 / 4 : ℝ) < 11 / 4 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 21 / 4 by norm_num), Real.sqrt_nonneg (21 / 4 : ℝ)]
  exact ⟨div_pos hip ha, div_lt_div_of_pos_right hio ha,
    (div_lt_one ha).mpr (hob.trans_le ha11)⟩
theorem kEntryReal_radius (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    kAccessSquared j (kEntryReal j) = 4 := by
  rcases hj with rfl | rfl <;>
    norm_num [kAccessSquared, kEntryReal, accessOffset, cutY, meridianRadius]
theorem kExitReal_radius (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    kAccessSquared j (kExitReal j) = 25 / 4 := by
  have ho2 := Real.sq_sqrt (show (0 : ℝ) ≤ 21 by norm_num)
  rcases hj with rfl | rfl <;>
    norm_num [kAccessSquared, kExitReal, accessOffset, cutY, meridianRadius] <;> nlinarith

def kEntryTime (j : Fin 4) (hj : j = 2 ∨ j = 3) : unitInterval :=
  ⟨kEntryReal j, (kEntryExitReal_bounds j hj).1.le,
    ((kEntryExitReal_bounds j hj).2.1.trans (kEntryExitReal_bounds j hj).2.2).le⟩

def kExitTime (j : Fin 4) (hj : j = 2 ∨ j = 3) : unitInterval :=
  ⟨kExitReal j, ((kEntryExitReal_bounds j hj).1.trans (kEntryExitReal_bounds j hj).2.1).le,
    (kEntryExitReal_bounds j hj).2.2.le⟩

theorem kEntryTime_radius (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    (upperWhisker j (kEntryTime j hj)).val 0 ^ 2 +
      (upperWhisker j (kEntryTime j hj)).val 1 ^ 2 = 4 := by
  rw [← kAccessSquared_coordinates]
  exact kEntryReal_radius j hj

theorem kExitTime_radius (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    (upperWhisker j (kExitTime j hj)).val 0 ^ 2 +
      (upperWhisker j (kExitTime j hj)).val 1 ^ 2 = 25 / 4 := by
  rw [← kAccessSquared_coordinates]
  exact kExitReal_radius j hj

/-- Exact original L -1 down-access time entering radius3/2. -/
def lDownEntryReal : ℝ := 1 - Real.sqrt 11 / 4

theorem lDownEntryReal_bounds : 0 < lDownEntryReal ∧ lDownEntryReal < 1 := by
  have hs0 := Real.sqrt_nonneg (11 : ℝ)
  have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ 11 by norm_num)
  dsimp [lDownEntryReal]
  constructor <;> nlinarith

def lDownEntryTime : unitInterval :=
  ⟨lDownEntryReal, lDownEntryReal_bounds.1.le, lDownEntryReal_bounds.2.le⟩

theorem lDownEntryTime_radius :
    ((downWhisker 1 lDownEntryTime).val 0 + 2) ^ 2 +
      (downWhisker 1 lDownEntryTime).val 1 ^ 2 = 9 / 4 := by
  have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ 11 by norm_num)
  norm_num [downWhisker, cutY, meridianRadius, lDownEntryTime, lDownEntryReal]
  nlinarith



private def timeSegment (u v : unitInterval) : Path u v where
  toFun t := ⟨(1 - (t : ℝ)) * (u : ℝ) + (t : ℝ) * (v : ℝ), by
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) u.property.1)
        (mul_nonneg t.property.1 v.property.1)
    · calc
        (1 - (t : ℝ)) * (u : ℝ) + (t : ℝ) * (v : ℝ) ≤
            (1 - (t : ℝ)) * 1 + (t : ℝ) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left u.property.2 (sub_nonneg.mpr t.property.2))
            (mul_le_mul_of_nonneg_left v.property.2 t.property.1)
        _ = 1 := by ring⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  source' := by apply Subtype.ext; simp
  target' := by apply Subtype.ext; simp

private def pathSlice {X : Type*} [TopologicalSpace X] {a b : X} (p : Path a b)
    (u v : unitInterval) : Path (p u) (p v) := (timeSegment u v).map p.continuous

private def pathPrefix {X : Type*} [TopologicalSpace X] {a b : X} (p : Path a b)
    (u : unitInterval) : Path a (p u) := (pathSlice p 0 u).cast p.source.symm rfl

private def pathSuffix {X : Type*} [TopologicalSpace X] {a b : X} (p : Path a b)
    (u : unitInterval) : Path (p u) b := (pathSlice p u 1).cast rfl p.target.symm

private def splitTime (u v : unitInterval) : Path (0 : unitInterval) 1 :=
  (timeSegment 0 u).trans ((timeSegment u v).trans (timeSegment v 1))

private def splitPath {X : Type*} [TopologicalSpace X] {a b : X} (p : Path a b)
    (u v : unitInterval) : Path a b :=
  (pathPrefix p u).trans ((pathSlice p u v).trans (pathSuffix p v))

private theorem splitPath_eq_reparam {X : Type*} [TopologicalSpace X] {a b : X}
    (p : Path a b) (u v : unitInterval) :
    splitPath p u v = p.reparam (splitTime u v) (splitTime u v).continuous
      (splitTime u v).source (splitTime u v).target := by
  symm
  change ((splitTime u v).map p.continuous).cast p.source.symm p.target.symm = splitPath p u v
  unfold splitTime
  rw [Path.map_trans, Path.map_trans]
  apply Path.ext
  rfl

/-- Literal prefix of the actual original upper access, before K radius2. -/
def kBeforeAnnulus (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    Path planeBasePoint (upperWhisker j (kEntryTime j hj)) :=
  pathPrefix (upperWhisker j) (kEntryTime j hj)

/-- Literal actual original access segment between the two K support radii. -/
def kAcrossAnnulus (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    Path (upperWhisker j (kEntryTime j hj)) (upperWhisker j (kExitTime j hj)) :=
  pathSlice (upperWhisker j) (kEntryTime j hj) (kExitTime j hj)

/-- Literal suffix of the actual original access after K radius5/2. -/
def kAfterAnnulus (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    Path (upperWhisker j (kExitTime j hj)) (upperPoint j) :=
  pathSuffix (upperWhisker j) (kExitTime j hj)

/-- Actual endpoint-relative path homotopy splits the frozen access at the exact radii. -/
theorem kUpperWhisker_split (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    (upperWhisker j).Homotopic
      ((kBeforeAnnulus j hj).trans ((kAcrossAnnulus j hj).trans (kAfterAnnulus j hj))) := by
  change (upperWhisker j).Homotopic
    (splitPath (upperWhisker j) (kEntryTime j hj) (kExitTime j hj))
  rw [splitPath_eq_reparam]
  exact ⟨Path.Homotopy.reparam (upperWhisker j) (splitTime (kEntryTime j hj) (kExitTime j hj))
    (splitTime (kEntryTime j hj) (kExitTime j hj)).continuous
    (splitTime (kEntryTime j hj) (kExitTime j hj)).source
    (splitTime (kEntryTime j hj) (kExitTime j hj)).target⟩





open CategoryTheory
open KnotHolonomy.Topology
open DoubleTwistCutBoundaryAction
open KnotHolonomy.Topology.CircleFundamentalGroup

private def mappedAccess (j : Fin 4) (f : C(PuncturedPlane, PuncturedPlane))
    (hb : f planeBasePoint = planeBasePoint) (hp : f (meridianPoint j) = meridianPoint j) :
    Path planeBasePoint (meridianPoint j) := ((baseWhisker j).map f.continuous).cast hb.symm hp.symm

private theorem mappedMeridian_decomposition (j : Fin 4) (f : C(PuncturedPlane, PuncturedPlane))
    (hb : f planeBasePoint = planeBasePoint) (hp : f (meridianPoint j) = meridianPoint j)
    (hc : ∀ t, f (smallCircleLoop j t) = smallCircleLoop j t) :
    ((meridianLoop j).map f.continuous).cast hb.symm hb.symm =
      (mappedAccess j f hb hp).trans ((smallCircleLoop j).trans (mappedAccess j f hb hp).symm) := by
  rw [meridianLoop, Path.map_trans, Path.map_trans]
  rw [Path.cast_trans _ _ hb.symm hp.symm hb.symm]
  rw [Path.cast_trans _ _ hp.symm hp.symm hb.symm]
  rw [← Path.map_symm, Path.cast_symm]
  have hcircle : ((smallCircleLoop j).map f.continuous).cast hp.symm hp.symm = smallCircleLoop j := by
    apply Path.ext
    funext t
    exact hc t
  rw [hcircle]
  rfl

private theorem accessDifference_conjugation {X : Type*} [TopologicalSpace X] {b p : X}
    (f a : Path b p) (r : Path p p) :
    FundamentalGroup.fromPath ⟦f.trans (r.trans f.symm)⟧ =
      (FundamentalGroup.fromPath ⟦f.trans a.symm⟧)⁻¹ *
      FundamentalGroup.fromPath ⟦a.trans (r.trans a.symm)⟧ *
      FundamentalGroup.fromPath ⟦f.trans a.symm⟧ := by
  let F := DisconnectedVanKampen.pathArrow f
  let A := DisconnectedVanKampen.pathArrow a
  let R := DisconnectedVanKampen.pathArrow r
  change (F ≫ R ≫ Groupoid.inv F) =
    (F ≫ Groupoid.inv A) ≫ (A ≫ R ≫ Groupoid.inv A) ≫ Groupoid.inv (F ≫ Groupoid.inv A)
  simp [Groupoid.inv_eq_inv, Category.assoc]

/-- Actual mapped original access under the frozen original K homeomorphism. -/
def kMappedAccess (m : ℕ) (j : Fin 4) : Path planeBasePoint (meridianPoint j) :=
  mappedAccess j (kPlaneUntwist m : C(PuncturedPlane, PuncturedPlane)) (kPlaneUntwist_basePoint m)
    (by simpa only [meridianPoint, ContinuousMap.coe_coe] using kPlaneUntwist_circleAround m j 1)

/-- Actual mapped original access under the completed original L homeomorphism. -/
def lMappedAccess (m : ℕ) (j : Fin 4) : Path planeBasePoint (meridianPoint j) :=
  mappedAccess j (lPlaneUntwist m : C(PuncturedPlane, PuncturedPlane)) (lPlaneUntwist_basePoint m)
    (by simpa only [meridianPoint, ContinuousMap.coe_coe] using lPlaneUntwist_circleAround m j 1)

/-- Constructed actual access-difference loop, without an assumed conjugator word. -/
def kAccessDifferenceLoop (m : ℕ) (j : Fin 4) : Path planeBasePoint planeBasePoint :=
  (kMappedAccess m j).trans (baseWhisker j).symm

def lAccessDifferenceLoop (m : ℕ) (j : Fin 4) : Path planeBasePoint planeBasePoint :=
  (lMappedAccess m j).trans (baseWhisker j).symm

def kAccessDifferenceClass (m : ℕ) (j : Fin 4) : PlaneGroup :=
  FundamentalGroup.fromPath ⟦kAccessDifferenceLoop m j⟧
def lAccessDifferenceClass (m : ℕ) (j : Fin 4) : PlaneGroup :=
  FundamentalGroup.fromPath ⟦lAccessDifferenceLoop m j⟧

/-- Actual K action is determined by the constructed access loop; its word is still a separate obligation. -/
theorem kPlaneGroupEquiv_meridian_actual_access (m : ℕ) (j : Fin 4) :
    kPlaneGroupEquiv m (meridianClass j) =
      (kAccessDifferenceClass m j)⁻¹ * meridianClass j * kAccessDifferenceClass m j := by
  rw [kPlaneGroupEquiv_apply, FundamentalGroup.mapOfEq_apply]
  change ((Path.Homotopic.Quotient.mk (meridianLoop j)).map (kPlaneUntwist m : C(PuncturedPlane, PuncturedPlane))).cast _ _ = _
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  rw [mappedMeridian_decomposition j (kPlaneUntwist m : C(PuncturedPlane, PuncturedPlane)) (kPlaneUntwist_basePoint m)
    (by simpa only [meridianPoint, ContinuousMap.coe_coe] using kPlaneUntwist_circleAround m j 1)
    (fun t => by simpa only [smallCircleLoop, Path.map_coe, Function.comp_apply, ContinuousMap.coe_coe]
      using kPlaneUntwist_circleAround m j (positiveLoop t))]
  exact accessDifference_conjugation (kMappedAccess m j) (baseWhisker j) (smallCircleLoop j)

/-- Actual L action uses the same native reversed-product convention and constructed actual access loop. -/
theorem lPlaneGroupEquiv_meridian_actual_access (m : ℕ) (j : Fin 4) :
    lPlaneGroupEquiv m (meridianClass j) =
      (lAccessDifferenceClass m j)⁻¹ * meridianClass j * lAccessDifferenceClass m j := by
  rw [lPlaneGroupEquiv_apply, FundamentalGroup.mapOfEq_apply]
  change ((Path.Homotopic.Quotient.mk (meridianLoop j)).map (lPlaneUntwist m : C(PuncturedPlane, PuncturedPlane))).cast _ _ = _
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  rw [mappedMeridian_decomposition j (lPlaneUntwist m : C(PuncturedPlane, PuncturedPlane)) (lPlaneUntwist_basePoint m)
    (by simpa only [meridianPoint, ContinuousMap.coe_coe] using lPlaneUntwist_circleAround m j 1)
    (fun t => by simpa only [smallCircleLoop, Path.map_coe, Function.comp_apply, ContinuousMap.coe_coe]
      using lPlaneUntwist_circleAround m j (positiveLoop t))]
  exact accessDifference_conjugation (lMappedAccess m j) (baseWhisker j) (smallCircleLoop j)



open KnotHolonomy.Topology.FourPuncturedPlaneSinglePoint
open KnotHolonomy.Topology.AnnulusRadialTransport

/-- Literal displacement norm, with no abstract annulus membership surrogate. -/
theorem displacement_norm_sq (a : ℝ) (p : SinglePlane a) :
    ‖displacement a p‖ ^ 2 = (p.val 0 - a) ^ 2 + p.val 1 ^ 2 := by
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply, displacement, pow_two]

abbrev KAnnulus := Annulus 0 2 (5 / 2)
abbrev LAnnulus := Annulus (-2) (3 / 2) 2

/-- Every actual K support-band point avoids all four literal punctures. -/
theorem kAnnulus_avoids (p : KAnnulus) : p.val.val ∉ range puncture := by
  rintro ⟨j, hj⟩
  have hs := displacement_norm_sq 0 p.val
  have hlow : 2 ≤ ‖displacement 0 p.val‖ := p.property.1
  have hhigh : ‖displacement 0 p.val‖ ≤ 5 / 2 := p.property.2
  have hbad : (cutY j) ^ 2 < 4 ∨ 25 / 4 < (cutY j) ^ 2 := by
    fin_cases j <;> norm_num [cutY]
  rw [← hj] at hs
  simp only [puncture, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
    ] at hs
  rcases hbad with hbad | hbad <;> nlinarith [norm_nonneg (displacement 0 p.val)]

/-- Every actual L support-band point avoids all four literal punctures. -/
theorem lAnnulus_avoids (p : LAnnulus) : p.val.val ∉ range puncture := by
  rintro ⟨j, hj⟩
  have hs := displacement_norm_sq (-2) p.val
  have hlow : 3 / 2 ≤ ‖displacement (-2) p.val‖ := p.property.1
  have hhigh : ‖displacement (-2) p.val‖ ≤ 2 := p.property.2
  have hbad : (cutY j + 2) ^ 2 < 9 / 4 ∨ 4 < (cutY j + 2) ^ 2 := by
    fin_cases j <;> norm_num [cutY]
  rw [← hj] at hs
  simp only [puncture, Matrix.cons_val_zero, Matrix.cons_val_one, sub_neg_eq_add,
    ] at hs
  rcases hbad with hbad | hbad <;> nlinarith [norm_nonneg (displacement (-2) p.val)]

/-- The actual closed K annulus is included in the frozen four-punctured plane. -/
def kAnnulusInclusion : C(KAnnulus, PuncturedPlane) :=
  ⟨fun p => ⟨p.val.val, kAnnulus_avoids p⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

def lAnnulusInclusion : C(LAnnulus, PuncturedPlane) :=
  ⟨fun p => ⟨p.val.val, lAnnulus_avoids p⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

private theorem timeSegment_bounds (u v t : unitInterval) (huv : u ≤ v) :
    (u : ℝ) ≤ (timeSegment u v t : ℝ) ∧ (timeSegment u v t : ℝ) ≤ v := by
  have huv' : (u : ℝ) ≤ v := huv
  change (u : ℝ) ≤ (1 - (t : ℝ)) * (u : ℝ) + (t : ℝ) * (v : ℝ) ∧
    (1 - (t : ℝ)) * (u : ℝ) + (t : ℝ) * (v : ℝ) ≤ v
  constructor <;> nlinarith [mul_nonneg t.property.1 (sub_nonneg.mpr huv'),
    mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr huv')]

private theorem kAccessSquared_mono (j : Fin 4) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    kAccessSquared j u ≤ kAccessSquared j v := by
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr huv) (by linarith : 0 ≤ v + u))
    (sq_nonneg (accessOffset j))
  dsimp [kAccessSquared]
  nlinarith

/-- The literal original K crossing stays in the true closed support annulus. -/
theorem kAcrossAnnulus_radius_bounds (j : Fin 4) (hj : j = 2 ∨ j = 3) (t : unitInterval) :
    4 ≤ (kAcrossAnnulus j hj t).val 0 ^ 2 + (kAcrossAnnulus j hj t).val 1 ^ 2 ∧
      (kAcrossAnnulus j hj t).val 0 ^ 2 + (kAcrossAnnulus j hj t).val 1 ^ 2 ≤ 25 / 4 := by
  have huv : kEntryTime j hj ≤ kExitTime j hj := (kEntryExitReal_bounds j hj).2.1.le
  have hb := timeSegment_bounds (kEntryTime j hj) (kExitTime j hj) t huv
  change 4 ≤ (upperWhisker j (timeSegment (kEntryTime j hj) (kExitTime j hj) t)).val 0 ^ 2 +
      (upperWhisker j (timeSegment (kEntryTime j hj) (kExitTime j hj) t)).val 1 ^ 2 ∧ _
  rw [← kAccessSquared_coordinates]
  constructor
  · rw [← kEntryReal_radius j hj]
    exact kAccessSquared_mono j (kEntryTime j hj).property.1 hb.1
  · change (upperWhisker j (timeSegment (kEntryTime j hj) (kExitTime j hj) t)).val 0 ^ 2 +
      (upperWhisker j (timeSegment (kEntryTime j hj) (kExitTime j hj) t)).val 1 ^ 2 ≤ 25 / 4
    rw [← kAccessSquared_coordinates, ← kExitReal_radius j hj]
    exact kAccessSquared_mono j (timeSegment _ _ t).property.1 hb.2

/-- Before the actual inner boundary, the original K access is pointwise fixed. -/
theorem kBeforeAnnulus_fixed (m : ℕ) (j : Fin 4) (hj : j = 2 ∨ j = 3) (t : unitInterval) :
    kPlaneUntwist m (kBeforeAnnulus j hj t) = kBeforeAnnulus j hj t := by
  apply Subtype.ext
  apply kBoundary_inner_fixed
  change (upperWhisker j (timeSegment 0 (kEntryTime j hj) t)).val 0 ^ 2 +
    (upperWhisker j (timeSegment 0 (kEntryTime j hj) t)).val 1 ^ 2 ≤ 4
  rw [← kAccessSquared_coordinates, ← kEntryReal_radius j hj]
  exact kAccessSquared_mono j (timeSegment _ _ t).property.1
    (timeSegment_bounds 0 (kEntryTime j hj) t (kEntryTime j hj).property.1).2

/-- After the actual outer boundary, the original K access is pointwise fixed. -/
theorem kAfterAnnulus_fixed (m : ℕ) (j : Fin 4) (hj : j = 2 ∨ j = 3) (t : unitInterval) :
    kPlaneUntwist m (kAfterAnnulus j hj t) = kAfterAnnulus j hj t := by
  apply Subtype.ext
  apply kBoundary_outer_fixed
  change 25 / 4 ≤ (upperWhisker j (timeSegment (kExitTime j hj) 1 t)).val 0 ^ 2 +
    (upperWhisker j (timeSegment (kExitTime j hj) 1 t)).val 1 ^ 2
  rw [← kAccessSquared_coordinates, ← kExitReal_radius j hj]
  exact kAccessSquared_mono j (kExitTime j hj).property.1
    (timeSegment_bounds (kExitTime j hj) 1 t (kExitTime j hj).property.2).1

/-- The actual outer K access tail is pointwise fixed, including its final endpoint. -/
theorem kDownWhisker_fixed (m : ℕ) (j : Fin 4) (hj : j = 2 ∨ j = 3) (t : unitInterval) :
    kPlaneUntwist m (downWhisker j t) = downWhisker j t := by
  apply Subtype.ext
  exact kBoundary_outer_fixed m _ (kDownWhisker_outer_radius j hj t)

private def kUpperSingle (j : Fin 4) (t : unitInterval) : SinglePlane 0 :=
  ⟨(upperWhisker j t).val, by
    intro h
    have hy := congrFun (mem_singleton_iff.mp h) 1
    norm_num [singlePuncture, upperWhisker] at hy⟩

private theorem kUpperSingle_norm_sq (j : Fin 4) (t : unitInterval) :
    ‖displacement 0 (kUpperSingle j t)‖ ^ 2 = kAccessSquared j t := by
  rw [displacement_norm_sq]
  simp only [kUpperSingle, sub_zero]
  exact (kAccessSquared_coordinates j t).symm

/-- Literal annular start and end points, retaining the original access gate. -/
def kAnnulusStart (j : Fin 4) (hj : j = 2 ∨ j = 3) : KAnnulus :=
  ⟨kUpperSingle j (kEntryTime j hj), by
    change 2 ≤ ‖displacement 0 (kUpperSingle j (kEntryTime j hj))‖ ∧
      ‖displacement 0 (kUpperSingle j (kEntryTime j hj))‖ ≤ 5 / 2
    have hs := kUpperSingle_norm_sq j (kEntryTime j hj)
    change ‖displacement 0 (kUpperSingle j (kEntryTime j hj))‖ ^ 2 = kAccessSquared j (kEntryReal j) at hs
    rw [kEntryReal_radius j hj] at hs
    constructor <;> nlinarith [norm_nonneg (displacement 0 (kUpperSingle j (kEntryTime j hj)))]⟩

def kAnnulusEnd (j : Fin 4) (hj : j = 2 ∨ j = 3) : KAnnulus :=
  ⟨kUpperSingle j (kExitTime j hj), by
    change 2 ≤ ‖displacement 0 (kUpperSingle j (kExitTime j hj))‖ ∧
      ‖displacement 0 (kUpperSingle j (kExitTime j hj))‖ ≤ 5 / 2
    have hs := kUpperSingle_norm_sq j (kExitTime j hj)
    change ‖displacement 0 (kUpperSingle j (kExitTime j hj))‖ ^ 2 = kAccessSquared j (kExitReal j) at hs
    rw [kExitReal_radius j hj] at hs
    constructor <;> nlinarith [norm_nonneg (displacement 0 (kUpperSingle j (kExitTime j hj)))]⟩

/-- The original K access crossing is an actual path in the literal four-point-free annulus. -/
def kAnnulusCrossing (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    Path (kAnnulusStart j hj) (kAnnulusEnd j hj) where
  toFun t := ⟨kUpperSingle j (timeSegment (kEntryTime j hj) (kExitTime j hj) t), by
    have hs := kUpperSingle_norm_sq j (timeSegment (kEntryTime j hj) (kExitTime j hj) t)
    have hr := kAcrossAnnulus_radius_bounds j hj t
    change 4 ≤ (upperWhisker j (timeSegment (kEntryTime j hj) (kExitTime j hj) t)).val 0 ^ 2 +
        (upperWhisker j (timeSegment (kEntryTime j hj) (kExitTime j hj) t)).val 1 ^ 2 ∧
      (upperWhisker j (timeSegment (kEntryTime j hj) (kExitTime j hj) t)).val 0 ^ 2 +
        (upperWhisker j (timeSegment (kEntryTime j hj) (kExitTime j hj) t)).val 1 ^ 2 ≤ 25 / 4 at hr
    rcases hr with ⟨hlow, hhigh⟩
    rw [← kAccessSquared_coordinates] at hlow hhigh
    change 2 ≤ ‖displacement 0 (kUpperSingle j _)‖ ∧ ‖displacement 0 (kUpperSingle j _)‖ ≤ 5 / 2
    constructor <;> nlinarith [norm_nonneg (displacement 0 (kUpperSingle j
      (timeSegment (kEntryTime j hj) (kExitTime j hj) t)))]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (kAcrossAnnulus j hj).continuous
  source' := by apply Subtype.ext; exact congrArg (kUpperSingle j) (timeSegment _ _).source
  target' := by apply Subtype.ext; exact congrArg (kUpperSingle j) (timeSegment _ _).target

theorem kAnnulusStart_radius (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    ‖displacement 0 (kAnnulusStart j hj).val‖ = 2 := by
  change ‖displacement 0 (kUpperSingle j (kEntryTime j hj))‖ = 2
  have hs := kUpperSingle_norm_sq j (kEntryTime j hj)
  change ‖displacement 0 (kUpperSingle j (kEntryTime j hj))‖ ^ 2 = kAccessSquared j (kEntryReal j) at hs
  rw [kEntryReal_radius j hj] at hs
  nlinarith [norm_nonneg (displacement 0 (kUpperSingle j (kEntryTime j hj)))]


private def kSingleForward (m : ℕ) (p : SinglePlane 0) : SinglePlane 0 :=
  ⟨kBoundary m p.val, by
    intro h
    apply p.property
    apply mem_singleton_iff.mpr
    apply (kRawPlaneUntwist m).injective
    exact (mem_singleton_iff.mp h).trans
      (kBoundary_inner_fixed m (singlePuncture 0) (by norm_num [singlePuncture])).symm⟩

private theorem kSingleForward_norm (m : ℕ) (p : SinglePlane 0) :
    ‖displacement 0 (kSingleForward m p)‖ = ‖displacement 0 p‖ := by
  have hnew := displacement_norm_sq 0 (kSingleForward m p)
  have hold := displacement_norm_sq 0 p
  have hrot := kBoundary_radiusSquared m p.val
  simp only [sub_zero] at hnew hold
  change ‖displacement 0 (kSingleForward m p)‖ ^ 2 =
    (kBoundary m p.val 0) ^ 2 + (kBoundary m p.val 1) ^ 2 at hnew
  nlinarith only [hnew, hold, hrot, norm_nonneg (displacement 0 (kSingleForward m p)),
    norm_nonneg (displacement 0 p)]

/-- Actual full original K rotation preserves the literal positive annulus. -/
def kAnnulusForward (m : ℕ) : C(KAnnulus, KAnnulus) :=
  ⟨fun p => ⟨kSingleForward m p.val, by
    change 2 ≤ ‖displacement 0 (kSingleForward m p.val)‖ ∧
      ‖displacement 0 (kSingleForward m p.val)‖ ≤ 5 / 2
    rw [kSingleForward_norm]
    exact p.property⟩, by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (kRawPlaneUntwist m).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)⟩

theorem kAnnulusForward_start (m : ℕ) (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    kAnnulusForward m (kAnnulusStart j hj) = kAnnulusStart j hj := by
  apply Subtype.ext
  apply Subtype.ext
  exact kBoundary_inner_fixed m _ (kEntryTime_radius j hj).le

theorem kAnnulusForward_end (m : ℕ) (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    kAnnulusForward m (kAnnulusEnd j hj) = kAnnulusEnd j hj := by
  apply Subtype.ext
  apply Subtype.ext
  exact kBoundary_outer_fixed m _ (kExitTime_radius j hj).ge

/-- Actual rotated annular crossing followed by the original crossing in reverse. -/
def kAnnulusDifferenceLoop (m : ℕ) (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    Path (kAnnulusStart j hj) (kAnnulusStart j hj) :=
  (((kAnnulusCrossing j hj).map (kAnnulusForward m).continuous).cast
    (kAnnulusForward_start m j hj).symm (kAnnulusForward_end m j hj).symm).trans
      (kAnnulusCrossing j hj).symm

private def kCrossingComplex (j : Fin 4) (hj : j = 2 ∨ j = 3) : C(unitInterval, ℂ) :=
  ⟨fun t => displacement 0 (kAnnulusCrossing j hj t).val, by
    exact continuous_subtype_val.comp ((singlePlaneNonzeroHomeomorph 0).continuous.comp
      (continuous_subtype_val.comp (kAnnulusCrossing j hj).continuous))⟩

private theorem kCrossingComplex_im (j : Fin 4) (hj : j = 2 ∨ j = 3) (t : unitInterval) :
    (kCrossingComplex j hj t).im = 1 := by
  simp [kCrossingComplex, displacement, kAnnulusCrossing, kUpperSingle, upperWhisker]

/-- The actual original crossing has a continuous principal argument because its height is1. -/
def kCrossingArg (j : Fin 4) (hj : j = 2 ∨ j = 3) : C(unitInterval, ℝ) :=
  ⟨fun t => Complex.arg (kCrossingComplex j hj t), by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (Complex.continuousAt_arg
      (Complex.mem_slitPlane_iff.mpr (Or.inr (by rw [kCrossingComplex_im]; exact one_ne_zero)))).comp
        (kCrossingComplex j hj).continuous.continuousAt⟩

/-- Actual original full-phase cutoff along the actual crossing, retaining all intermediate values. -/
def kCrossingCutoff (j : Fin 4) (hj : j = 2 ∨ j = 3) : C(unitInterval, ℝ) :=
  ⟨fun t => kRadialCutoff (‖kCrossingComplex j hj t‖ ^ 2), by
    exact kRadialCutoff_continuous.comp ((kCrossingComplex j hj).continuous.norm.pow 2)⟩

@[simp] theorem kCrossingCutoff_zero (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    kCrossingCutoff j hj 0 = 1 := by
  change kRadialCutoff (‖displacement 0 (kAnnulusCrossing j hj 0).val‖ ^ 2) = 1
  rw [(kAnnulusCrossing j hj).source, kAnnulusStart_radius]
  exact kRadialCutoff_one (2 ^ 2) (by norm_num)

@[simp] theorem kCrossingCutoff_one (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    kCrossingCutoff j hj 1 = 0 := by
  change kRadialCutoff (‖displacement 0 (kAnnulusCrossing j hj 1).val‖ ^ 2) = 0
  rw [(kAnnulusCrossing j hj).target]
  apply kRadialCutoff_zero
  have hs := displacement_norm_sq 0 (kAnnulusEnd j hj).val
  have hr := kExitTime_radius j hj
  simp only [sub_zero] at hs
  change ‖displacement 0 (kAnnulusEnd j hj).val‖ ^ 2 =
    (upperWhisker j (kExitTime j hj)).val 0 ^ 2 + (upperWhisker j (kExitTime j hj)).val 1 ^ 2 at hs
  exact (hs.trans hr).ge

private def kOriginalArgPath (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    Path (kCrossingArg j hj 0) (kCrossingArg j hj 1) where
  toFun := kCrossingArg j hj
  continuous_toFun := (kCrossingArg j hj).continuous
  source' := rfl
  target' := rfl

/-- Literal real lift on the rotated outward leg; the full turn is subtracted at its inner start. -/
def kAnnularAngleFirst (m : ℕ) (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    Path (0 : ℝ) (kCrossingArg j hj 1 - fullTurn m - kCrossingArg j hj 0) where
  toFun t := kCrossingArg j hj t + fullTurn m * kCrossingCutoff j hj t -
    fullTurn m - kCrossingArg j hj 0
  continuous_toFun := (((kCrossingArg j hj).continuous.add
    (continuous_const.mul (kCrossingCutoff j hj).continuous)).sub continuous_const).sub continuous_const
  source' := by rw [kCrossingCutoff_zero]; ring
  target' := by rw [kCrossingCutoff_one]; ring

/-- Literal lift on the original return leg, continuing at the same real midpoint value. -/
def kAnnularAngleSecond (m : ℕ) (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    Path (kCrossingArg j hj 1 - fullTurn m - kCrossingArg j hj 0) (-fullTurn m) where
  toFun t := (kOriginalArgPath j hj).symm t - fullTurn m - kCrossingArg j hj 0
  continuous_toFun := ((kOriginalArgPath j hj).symm.continuous.sub continuous_const).sub continuous_const
  source' := by rw [Path.source]
  target' := by rw [Path.target]; ring

/-- Actual continuous real trace of the whole rotated/outward plus unrotated/return loop. -/
def kAnnularAngleTrace (m : ℕ) (j : Fin 4) (hj : j = 2 ∨ j = 3) : Path (0 : ℝ) (-fullTurn m) :=
  (kAnnularAngleFirst m j hj).trans (kAnnularAngleSecond m j hj)

/-- The literal trace endpoints compute the exact negative power, including zero turns. -/
theorem kAnnularAngleClass (m : ℕ) (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    CircleAngleWinding.angleClass (-(m : ℤ)) (kAnnularAngleTrace m j hj).toContinuousMap
      (kAnnularAngleTrace m j hj).source
      (by simp [fullTurn, zsmul_eq_mul]) =
        CircleFundamentalGroup.positiveClass ^ (-(m : ℤ)) :=
  CircleAngleWinding.angleClass_eq_positive_zpow _ _ _ _




/-- Literal original L horizontal time entering the outer radius2 boundary. -/
def lUpperOuterReal (j : Fin 4) : ℝ := (2 - Real.sqrt 3) / (-accessOffset j)

theorem lUpperOuterReal_bounds (j : Fin 4) (hj : j = 1 ∨ j = 2) :
    0 < lUpperOuterReal j ∧ lUpperOuterReal j < 1 := by
  have hs0 := Real.sqrt_nonneg (3 : ℝ)
  have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rcases hj with rfl | rfl <;>
    norm_num [lUpperOuterReal, accessOffset, cutY, meridianRadius] <;> constructor <;> nlinarith

def lUpperOuterTime (j : Fin 4) (hj : j = 1 ∨ j = 2) : unitInterval :=
  ⟨lUpperOuterReal j, (lUpperOuterReal_bounds j hj).1.le, (lUpperOuterReal_bounds j hj).2.le⟩

/-- Both original L accesses cross the exact same outer annular gate. -/
theorem lUpperOuterTime_point (j : Fin 4) (hj : j = 1 ∨ j = 2) :
    (upperWhisker j (lUpperOuterTime j hj)).val = ![-2 + Real.sqrt 3, 1] := by
  rcases hj with rfl | rfl <;> ext k <;> fin_cases k <;>
    norm_num [upperWhisker, lUpperOuterTime, lUpperOuterReal, accessOffset, cutY, meridianRadius] <;> ring

theorem lUpperOuterTime_radius (j : Fin 4) (hj : j = 1 ∨ j = 2) :
    ((upperWhisker j (lUpperOuterTime j hj)).val 0 + 2) ^ 2 +
      (upperWhisker j (lUpperOuterTime j hj)).val 1 ^ 2 = 4 := by
  rw [lUpperOuterTime_point]
  norm_num

/-- The -3 original L access reaches the inner radius3/2 during its horizontal leg. -/
def lUpperInnerReal : ℝ := (2 - Real.sqrt 5 / 2) / (11 / 4)

theorem lUpperInnerReal_bounds :
    lUpperOuterReal 2 < lUpperInnerReal ∧ lUpperInnerReal < 1 := by
  have h30 := Real.sqrt_nonneg (3 : ℝ)
  have h32 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h50 := Real.sqrt_nonneg (5 : ℝ)
  have h52 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  norm_num [lUpperOuterReal, lUpperInnerReal, accessOffset, cutY, meridianRadius]
  constructor <;> nlinarith

def lUpperInnerTime : unitInterval :=
  ⟨lUpperInnerReal, ((lUpperOuterReal_bounds 2 (Or.inr rfl)).1.trans lUpperInnerReal_bounds.1).le,
    lUpperInnerReal_bounds.2.le⟩

theorem lUpperInnerTime_point :
    (upperWhisker 2 lUpperInnerTime).val = ![-2 + Real.sqrt 5 / 2, 1] := by
  ext k
  fin_cases k
  · norm_num [upperWhisker, lUpperInnerTime, lUpperInnerReal, accessOffset, cutY, meridianRadius]
    ring
  · rfl

theorem lUpperInnerTime_radius :
    ((upperWhisker 2 lUpperInnerTime).val 0 + 2) ^ 2 +
      (upperWhisker 2 lUpperInnerTime).val 1 ^ 2 = 9 / 4 := by
  rw [lUpperInnerTime_point]
  have h52 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  norm_num
  nlinarith

/-- The -1 L crossing genuinely spans the end of its upper leg and beginning of its down leg. -/
def lAcrossAnnulusOne : Path (upperWhisker 1 (lUpperOuterTime 1 (Or.inl rfl)))
    (downWhisker 1 lDownEntryTime) :=
  (pathSuffix (upperWhisker 1) (lUpperOuterTime 1 (Or.inl rfl))).trans
    (pathPrefix (downWhisker 1) lDownEntryTime)

def lAcrossAnnulusTwo : Path (upperWhisker 2 (lUpperOuterTime 2 (Or.inr rfl)))
    (upperWhisker 2 lUpperInnerTime) :=
  pathSlice (upperWhisker 2) (lUpperOuterTime 2 (Or.inr rfl)) lUpperInnerTime



/-- Literal radius of the deformation from the outer circle to two tangent lobes. -/
def twoLobeRadius (t : unitInterval) (z : Circle) : ℝ :=
  2 * ((1 - (t : ℝ)) + (t : ℝ) * |(z : ℂ).re|)

private theorem cutY_ne_boundaryCenter (a : ℝ) (ha : a = 0 ∨ a = -2) (j : Fin 4) : cutY j ≠ a := by
  rcases ha with rfl | rfl <;> fin_cases j <;> norm_num [cutY]

private theorem cutY_ne_boundaryRadius (a : ℝ) (ha : a = 0 ∨ a = -2) (j : Fin 4) :
    (cutY j - a) ^ 2 ≠ 4 := by
  rcases ha with rfl | rfl <;> fin_cases j <;> norm_num [cutY]

/-- The entire literal two-lobe homotopy avoids the actual four frozen punctures. -/
theorem twoLobe_avoids (a : ℝ) (ha : a = 0 ∨ a = -2) (t : unitInterval) (z : Circle) :
    ![a + twoLobeRadius t z * (z : ℂ).re, twoLobeRadius t z * (z : ℂ).im] ∉ range puncture := by
  rintro ⟨j, hj⟩
  have hx := congrFun hj 0
  have hy := congrFun hj 1
  simp only [puncture, Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
  rcases mul_eq_zero.mp hy.symm with hr | him
  · rw [hr, zero_mul, add_zero] at hx
    exact cutY_ne_boundaryCenter a ha j hx
  · have hz := Circle.normSq_coe z
    simp only [Complex.normSq_apply, him, mul_zero, add_zero] at hz
    have habs : |(z : ℂ).re| = 1 := by
      nlinarith [sq_abs (z : ℂ).re, abs_nonneg (z : ℂ).re]
    have hr : twoLobeRadius t z = 2 := by simp [twoLobeRadius, habs]
    rw [hr] at hx
    apply cutY_ne_boundaryRadius a ha j
    have he : cutY j - a = 2 * (z : ℂ).re := by linarith only [hx]
    rw [he]
    nlinarith only [hz]

/-- Actual PuncturedPlane point of the complete two-lobe deformation. -/
def twoLobePoint (a : ℝ) (ha : a = 0 ∨ a = -2) (t : unitInterval) (z : Circle) : PuncturedPlane :=
  ⟨![a + twoLobeRadius t z * (z : ℂ).re, twoLobeRadius t z * (z : ℂ).im], twoLobe_avoids a ha t z⟩

def twoLobeCircleMap (a : ℝ) (ha : a = 0 ∨ a = -2) (t : unitInterval) : C(Circle, PuncturedPlane) :=
  ⟨twoLobePoint a ha t, by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro k
    fin_cases k
    · change Continuous (fun z : Circle => a + twoLobeRadius t z * (z : ℂ).re)
      unfold twoLobeRadius
      fun_prop
    · change Continuous (fun z : Circle => twoLobeRadius t z * (z : ℂ).im)
      unfold twoLobeRadius
      fun_prop⟩

/-- Actual jointly continuous circle-map homotopy; the moving top basepoint is not assumed fixed. -/
def twoLobeHomotopy (a : ℝ) (ha : a = 0 ∨ a = -2) :
    (twoLobeCircleMap a ha 0).Homotopy (twoLobeCircleMap a ha 1) where
  toFun tp := twoLobePoint a ha tp.1 tp.2
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro k
    fin_cases k
    · change Continuous (fun tp : unitInterval × Circle => a + twoLobeRadius tp.1 tp.2 * (tp.2 : ℂ).re)
      unfold twoLobeRadius
      fun_prop
    · change Continuous (fun tp : unitInterval × Circle => twoLobeRadius tp.1 tp.2 * (tp.2 : ℂ).im)
      unfold twoLobeRadius
      fun_prop
  map_zero_left z := rfl
  map_one_left z := rfl

theorem twoLobe_start_val (a : ℝ) (ha : a = 0 ∨ a = -2) (z : Circle) :
    (twoLobeCircleMap a ha 0 z).val = ![a + 2 * (z : ℂ).re, 2 * (z : ℂ).im] := by
  simp [twoLobeCircleMap, twoLobePoint, twoLobeRadius]

theorem twoLobe_end_val (a : ℝ) (ha : a = 0 ∨ a = -2) (z : Circle) :
    (twoLobeCircleMap a ha 1 z).val =
      ![a + 2 * |(z : ℂ).re| * (z : ℂ).re, 2 * |(z : ℂ).re| * (z : ℂ).im] := by
  simp [twoLobeCircleMap, twoLobePoint, twoLobeRadius, mul_assoc]



private theorem radial_eq_exp_arg (a lo hi : ℝ) (hlo : 0 < lo) (p : Annulus a lo hi) :
    annulusRadialMap a lo hi hlo p = Circle.exp (Complex.arg (displacement a p.val)) := by
  apply Subtype.ext
  rw [annulusRadial_val, Circle.coe_exp]
  let z := displacement a p.val
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (displacement_ne_zero a p.val))
  calc
    ‖z‖⁻¹ • z = ‖z‖⁻¹ • ((‖z‖ : ℂ) * Complex.exp (Complex.arg z * Complex.I)) :=
      congrArg (fun w : ℂ => ‖z‖⁻¹ • w) (Complex.norm_mul_exp_arg_mul_I z).symm
    _ = Complex.exp (Complex.arg z * Complex.I) := by
      simp only [Complex.real_smul, Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

private theorem kSingleForward_displacement (m : ℕ) (p : SinglePlane 0) :
    displacement 0 (kSingleForward m p) =
      (Circle.exp (fullTurn m * kRadialCutoff (‖displacement 0 p‖ ^ 2)) : ℂ) * displacement 0 p := by
  rw [displacement_norm_sq]
  simp only [sub_zero]
  apply Complex.ext <;>
    simp [displacement, kSingleForward, kBoundary, Circle.coe_exp, Complex.exp_mul_I] <;> ring

/-- The literal angular image of the actual full K map retains its complete cutoff angle. -/
theorem kAnnulusForward_radial (m : ℕ) (p : KAnnulus) :
    annulusRadialMap 0 2 (5 / 2) (by norm_num) (kAnnulusForward m p) =
      Circle.exp (fullTurn m * kRadialCutoff (‖displacement 0 p.val‖ ^ 2)) *
        annulusRadialMap 0 2 (5 / 2) (by norm_num) p := by
  apply Subtype.ext
  rw [annulusRadial_val, Circle.coe_mul, annulusRadial_val]
  change ‖displacement 0 (kSingleForward m p.val)‖⁻¹ • displacement 0 (kSingleForward m p.val) = _
  rw [kSingleForward_norm, kSingleForward_displacement]
  simp only [Complex.real_smul]
  ring

private theorem kCrossingArg_circle (j : Fin 4) (hj : j = 2 ∨ j = 3) (t : unitInterval) :
    Circle.exp (kCrossingArg j hj t) = annulusRadialMap 0 2 (5 / 2) (by norm_num) (kAnnulusCrossing j hj t) :=
  (radial_eq_exp_arg 0 2 (5 / 2) (by norm_num) (kAnnulusCrossing j hj t)).symm

private theorem kCrossingArg_start_radial (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    Circle.exp (kCrossingArg j hj 0) = annulusRadialMap 0 2 (5 / 2) (by norm_num) (kAnnulusStart j hj) := by
  rw [kCrossingArg_circle, (kAnnulusCrossing j hj).source]

private theorem circle_exp_fullTurn (m : ℕ) : Circle.exp (fullTurn m) = 1 := by
  simp [fullTurn]

/-- Actual angular normalization at the original K inner entry gate. -/
def kAnnulusNormalization (j : Fin 4) (hj : j = 2 ∨ j = 3) : C(KAnnulus, Circle) :=
  ⟨fun p => (annulusRadialMap 0 2 (5 / 2) (by norm_num) (kAnnulusStart j hj))⁻¹ *
    annulusRadialMap 0 2 (5 / 2) (by norm_num) p,
    continuous_const.mul (annulusRadialMap 0 2 (5 / 2) (by norm_num)).continuous⟩

/-- Angular image of the constructed actual annular difference loop, based literally at1. -/
def kNormalizedDifferenceLoop (m : ℕ) (j : Fin 4) (hj : j = 2 ∨ j = 3) : Path (1 : Circle) 1 :=
  ((kAnnulusDifferenceLoop m j hj).map (kAnnulusNormalization j hj).continuous).cast
    (by simp [kAnnulusNormalization]) (by simp [kAnnulusNormalization])

private theorem kNormalized_outward (m : ℕ) (j : Fin 4) (hj : j = 2 ∨ j = 3) (t : unitInterval) :
    kAnnulusNormalization j hj (kAnnulusForward m (kAnnulusCrossing j hj t)) =
      Circle.exp (kAnnularAngleFirst m j hj t) := by
  change (annulusRadialMap 0 2 (5 / 2) (by norm_num) (kAnnulusStart j hj))⁻¹ *
      annulusRadialMap 0 2 (5 / 2) (by norm_num) (kAnnulusForward m (kAnnulusCrossing j hj t)) = _
  rw [kAnnulusForward_radial, ← kCrossingArg_start_radial, ← kCrossingArg_circle]
  change (Circle.exp (kCrossingArg j hj 0))⁻¹ *
    (Circle.exp (fullTurn m * kCrossingCutoff j hj t) * Circle.exp (kCrossingArg j hj t)) =
      Circle.exp (kCrossingArg j hj t + fullTurn m * kCrossingCutoff j hj t - fullTurn m - kCrossingArg j hj 0)
  simp only [sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, circle_exp_fullTurn, inv_one, mul_one]
  ac_rfl

private theorem kNormalized_return (m : ℕ) (j : Fin 4) (hj : j = 2 ∨ j = 3) (t : unitInterval) :
    kAnnulusNormalization j hj ((kAnnulusCrossing j hj).symm t) =
      Circle.exp (kAnnularAngleSecond m j hj t) := by
  change (annulusRadialMap 0 2 (5 / 2) (by norm_num) (kAnnulusStart j hj))⁻¹ *
    annulusRadialMap 0 2 (5 / 2) (by norm_num) (kAnnulusCrossing j hj (unitInterval.symm t)) = _
  rw [← kCrossingArg_start_radial, ← kCrossingArg_circle]
  change (Circle.exp (kCrossingArg j hj 0))⁻¹ * Circle.exp (kCrossingArg j hj (unitInterval.symm t)) =
    Circle.exp (kCrossingArg j hj (unitInterval.symm t) - fullTurn m - kCrossingArg j hj 0)
  simp only [sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, circle_exp_fullTurn, inv_one, mul_one]
  ac_rfl

/-- The real angle trace is literally the angular image of the actual rotated-access loop. -/
theorem kNormalizedDifferenceLoop_eq_angle (m : ℕ) (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    kNormalizedDifferenceLoop m j hj =
      CircleAngleWinding.angleLoop (-(m : ℤ)) (kAnnularAngleTrace m j hj).toContinuousMap
        (kAnnularAngleTrace m j hj).source
        (by simp [fullTurn, zsmul_eq_mul]) := by
  apply Path.ext
  funext t
  change kAnnulusNormalization j hj (kAnnulusDifferenceLoop m j hj t) =
    Circle.exp (kAnnularAngleTrace m j hj t)
  unfold kAnnulusDifferenceLoop kAnnularAngleTrace
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs with h
  · exact kNormalized_outward m j hj _
  · exact kNormalized_return m j hj _

/-- Actual normalized annular winding, now derived from the literal loop-image identity. -/
theorem kNormalizedDifferenceClass (m : ℕ) (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    FundamentalGroup.fromPath ⟦kNormalizedDifferenceLoop m j hj⟧ =
      CircleFundamentalGroup.positiveClass ^ (-(m : ℤ)) := by
  rw [kNormalizedDifferenceLoop_eq_angle]
  exact kAnnularAngleClass m j hj



/-- Actual chosen radius2, including the closed inner endpoint of KAnnulus. -/
def kRadiusTwo : RadiusBand 2 (5 / 2) := ⟨2, le_rfl, by norm_num⟩

/-- Actual positive radius2 circle based at the literal original K access gate. -/
def kGateCircleMap (j : Fin 4) (hj : j = 2 ∨ j = 3) : C(Circle, KAnnulus) :=
  (annulusCircleMap 0 2 (5 / 2) (by norm_num) kRadiusTwo).comp
    ⟨fun z => annulusRadialMap 0 2 (5 / 2) (by norm_num) (kAnnulusStart j hj) * z,
      continuous_const.mul continuous_id⟩

theorem kGateCircleMap_base (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    kGateCircleMap j hj 1 = kAnnulusStart j hj := by
  change annulusCircleMap 0 2 (5 / 2) (by norm_num) kRadiusTwo
    (annulusRadialMap 0 2 (5 / 2) (by norm_num) (kAnnulusStart j hj) * 1) = kAnnulusStart j hj
  rw [mul_one]
  exact annulusRetraction_base 0 2 (5 / 2) (by norm_num) kRadiusTwo _ (kAnnulusStart_radius j hj)

def kGateCircleHom (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    FundamentalGroup Circle (1 : Circle) →* FundamentalGroup KAnnulus (kAnnulusStart j hj) :=
  FundamentalGroup.mapOfEq (kGateCircleMap j hj) (kGateCircleMap_base j hj)

/-- An actual positive based circle class, not a requested conjugator word. -/
def kGatePositiveClass (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    FundamentalGroup KAnnulus (kAnnulusStart j hj) :=
  kGateCircleHom j hj CircleFundamentalGroup.positiveClass

private theorem kRadialLoop_eq_mappedNormalized (m : ℕ) (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    radialLoop 0 2 (5 / 2) (by norm_num) kRadiusTwo (kAnnulusStart j hj)
      (kAnnulusStart_radius j hj) (kAnnulusDifferenceLoop m j hj) =
    ((kNormalizedDifferenceLoop m j hj).map (kGateCircleMap j hj).continuous).cast
      (kGateCircleMap_base j hj).symm (kGateCircleMap_base j hj).symm := by
  apply Path.ext
  funext t
  change annulusCircleMap 0 2 (5 / 2) (by norm_num) kRadiusTwo
      (annulusRadialMap 0 2 (5 / 2) (by norm_num) (kAnnulusDifferenceLoop m j hj t)) =
    annulusCircleMap 0 2 (5 / 2) (by norm_num) kRadiusTwo
      (annulusRadialMap 0 2 (5 / 2) (by norm_num) (kAnnulusStart j hj) *
        ((annulusRadialMap 0 2 (5 / 2) (by norm_num) (kAnnulusStart j hj))⁻¹ *
          annulusRadialMap 0 2 (5 / 2) (by norm_num) (kAnnulusDifferenceLoop m j hj t)))
  simp only [mul_inv_cancel_left]

/-- The actual K annular loop is the exact negative power of its actual positive gate circle. -/
theorem kAnnulusDifferenceClass_eq_gatePower (m : ℕ) (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    FundamentalGroup.fromPath ⟦kAnnulusDifferenceLoop m j hj⟧ =
      kGatePositiveClass j hj ^ (-(m : ℤ)) := by
  calc
    _ = FundamentalGroup.fromPath ⟦radialLoop 0 2 (5 / 2) (by norm_num) kRadiusTwo
      (kAnnulusStart j hj) (kAnnulusStart_radius j hj) (kAnnulusDifferenceLoop m j hj)⟧ :=
      loop_class_eq_radial 0 2 (5 / 2) (by norm_num) kRadiusTwo _ (kAnnulusStart_radius j hj) _
    _ = kGateCircleHom j hj (FundamentalGroup.fromPath ⟦kNormalizedDifferenceLoop m j hj⟧) := by
      unfold kGateCircleHom
      rw [FundamentalGroup.mapOfEq_apply]
      change Path.Homotopic.Quotient.mk _ =
        ((Path.Homotopic.Quotient.mk _).map (kGateCircleMap j hj)).cast _ _
      rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
      rw [kRadialLoop_eq_mappedNormalized]
    _ = kGatePositiveClass j hj ^ (-(m : ℤ)) := by
      rw [kNormalizedDifferenceClass, map_zpow]
      rfl



private def mappedFixedEndpoints {X : Type*} [TopologicalSpace X] {a b : X}
    (f : C(X, X)) (p : Path a b) (ha : f a = a) (hb : f b = b) : Path a b :=
  (p.map f.continuous).cast ha.symm hb.symm

private theorem mappedFixedEndpoints_trans {X : Type*} [TopologicalSpace X] {a b c : X}
    (f : C(X, X)) (p : Path a b) (q : Path b c) (ha : f a = a) (hb : f b = b) (hc : f c = c) :
    mappedFixedEndpoints f (p.trans q) ha hc =
      (mappedFixedEndpoints f p ha hb).trans (mappedFixedEndpoints f q hb hc) := by
  unfold mappedFixedEndpoints
  rw [Path.map_trans, Path.cast_trans _ _ ha.symm hb.symm hc.symm]

private theorem kInnerGate_fixed (m : ℕ) (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    kPlaneUntwist m (upperWhisker j (kEntryTime j hj)) = upperWhisker j (kEntryTime j hj) := by
  apply Subtype.ext
  exact kBoundary_inner_fixed m _ (kEntryTime_radius j hj).le

private theorem kOuterGate_fixed (m : ℕ) (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    kPlaneUntwist m (upperWhisker j (kExitTime j hj)) = upperWhisker j (kExitTime j hj) := by
  apply Subtype.ext
  exact kBoundary_outer_fixed m _ (kExitTime_radius j hj).ge

private theorem kUpperPoint_fixed (m : ℕ) (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    kPlaneUntwist m (upperPoint j) = upperPoint j := by
  simpa only [Path.source] using kDownWhisker_fixed m j hj 0

private theorem kMeridianPoint_fixed (m : ℕ) (j : Fin 4) :
    kPlaneUntwist m (meridianPoint j) = meridianPoint j := by
  simpa only [meridianPoint] using kPlaneUntwist_circleAround m j 1

private def kMappedCrossing (m : ℕ) (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    Path (upperWhisker j (kEntryTime j hj)) (upperWhisker j (kExitTime j hj)) :=
  mappedFixedEndpoints (kPlaneUntwist m : C(PuncturedPlane, PuncturedPlane)) (kAcrossAnnulus j hj)
    (kInnerGate_fixed m j hj) (kOuterGate_fixed m j hj)

private theorem kOriginalAccess_split_arrow (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    DisconnectedVanKampen.pathArrow (baseWhisker j) =
      DisconnectedVanKampen.pathArrow (kBeforeAnnulus j hj) ≫
      DisconnectedVanKampen.pathArrow (kAcrossAnnulus j hj) ≫
      DisconnectedVanKampen.pathArrow (kAfterAnnulus j hj) ≫
      DisconnectedVanKampen.pathArrow (downWhisker j) := by
  have h : DisconnectedVanKampen.pathArrow (upperWhisker j) =
    DisconnectedVanKampen.pathArrow (kBeforeAnnulus j hj) ≫
    DisconnectedVanKampen.pathArrow (kAcrossAnnulus j hj) ≫
    DisconnectedVanKampen.pathArrow (kAfterAnnulus j hj) := Quotient.sound (kUpperWhisker_split j hj)
  change DisconnectedVanKampen.pathArrow (upperWhisker j) ≫
    DisconnectedVanKampen.pathArrow (downWhisker j) = _
  rw [h]
  simp only [Category.assoc]

private theorem kMappedAccess_split_arrow (m : ℕ) (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    DisconnectedVanKampen.pathArrow (kMappedAccess m j) =
      DisconnectedVanKampen.pathArrow (kBeforeAnnulus j hj) ≫
      DisconnectedVanKampen.pathArrow (kMappedCrossing m j hj) ≫
      DisconnectedVanKampen.pathArrow (kAfterAnnulus j hj) ≫
      DisconnectedVanKampen.pathArrow (downWhisker j) := by
  let f : C(PuncturedPlane, PuncturedPlane) := kPlaneUntwist m
  have hP : mappedFixedEndpoints f (kBeforeAnnulus j hj) (kPlaneUntwist_basePoint m)
      (kInnerGate_fixed m j hj) = kBeforeAnnulus j hj := by
    apply Path.ext
    funext t
    exact kBeforeAnnulus_fixed m j hj t
  have hS : mappedFixedEndpoints f (kAfterAnnulus j hj) (kOuterGate_fixed m j hj)
      (kUpperPoint_fixed m j hj) = kAfterAnnulus j hj := by
    apply Path.ext
    funext t
    exact kAfterAnnulus_fixed m j hj t
  have hD : mappedFixedEndpoints f (downWhisker j) (kUpperPoint_fixed m j hj)
      (kMeridianPoint_fixed m j) = downWhisker j := by
    apply Path.ext
    funext t
    exact kDownWhisker_fixed m j hj t
  have h := ((kUpperWhisker_split j hj).hcomp (Path.Homotopic.refl (downWhisker j))).map f
  have hc := h.pathCast (kPlaneUntwist_basePoint m).symm (kMeridianPoint_fixed m j).symm
  change (kMappedAccess m j).Homotopic
    (mappedFixedEndpoints f (((kBeforeAnnulus j hj).trans
      ((kAcrossAnnulus j hj).trans (kAfterAnnulus j hj))).trans (downWhisker j))
        (kPlaneUntwist_basePoint m) (kMeridianPoint_fixed m j)) at hc
  rw [mappedFixedEndpoints_trans f _ _ (kPlaneUntwist_basePoint m) (kUpperPoint_fixed m j hj)
    (kMeridianPoint_fixed m j)] at hc
  rw [mappedFixedEndpoints_trans f _ _ (kPlaneUntwist_basePoint m) (kInnerGate_fixed m j hj)
    (kUpperPoint_fixed m j hj)] at hc
  rw [mappedFixedEndpoints_trans f _ _ (kInnerGate_fixed m j hj) (kOuterGate_fixed m j hj)
    (kUpperPoint_fixed m j hj)] at hc
  rw [hP, hS, hD] at hc
  have hq : DisconnectedVanKampen.pathArrow (kMappedAccess m j) =
    (DisconnectedVanKampen.pathArrow (kBeforeAnnulus j hj) ≫
      DisconnectedVanKampen.pathArrow (kMappedCrossing m j hj) ≫
      DisconnectedVanKampen.pathArrow (kAfterAnnulus j hj)) ≫
      DisconnectedVanKampen.pathArrow (downWhisker j) := Quotient.sound hc
  exact hq.trans (by simp only [Category.assoc])

/-- The actual annular loop includes as the actual rotated crossing followed by its original reverse. -/
theorem kAnnulusDifference_inclusion (m : ℕ) (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    (kAnnulusDifferenceLoop m j hj).map kAnnulusInclusion.continuous =
      (kMappedCrossing m j hj).trans (kAcrossAnnulus j hj).symm := by
  apply Path.ext
  funext t
  change kAnnulusInclusion (kAnnulusDifferenceLoop m j hj t) =
    ((kMappedCrossing m j hj).trans (kAcrossAnnulus j hj).symm) t
  unfold kAnnulusDifferenceLoop
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs <;> rfl

/-- Actual inclusion followed by actual original inner-prefix whisker transport. -/
def kGateTransport (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    FundamentalGroup KAnnulus (kAnnulusStart j hj) →* PlaneGroup :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath (kBeforeAnnulus j hj).symm).toMonoidHom.comp
    (FundamentalGroup.mapOfEq kAnnulusInclusion rfl)

private theorem kGateTransport_apply (j : Fin 4) (hj : j = 2 ∨ j = 3)
    (r : FundamentalGroup KAnnulus (kAnnulusStart j hj)) :
    kGateTransport j hj r = DisconnectedVanKampen.pathArrow (kBeforeAnnulus j hj) ≫
      (FundamentalGroup.mapOfEq kAnnulusInclusion rfl r) ≫
        Groupoid.inv (DisconnectedVanKampen.pathArrow (kBeforeAnnulus j hj)) := by
  change Groupoid.inv (Groupoid.inv (DisconnectedVanKampen.pathArrow (kBeforeAnnulus j hj))) ≫
    (FundamentalGroup.mapOfEq kAnnulusInclusion rfl r) ≫
      Groupoid.inv (DisconnectedVanKampen.pathArrow (kBeforeAnnulus j hj)) = _
  simp

/-- The entire original mapped-access difference reduces by actual prefix/tail cancellation. -/
theorem kAccessDifferenceClass_eq_annularTransport (m : ℕ) (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    kAccessDifferenceClass m j = kGateTransport j hj (FundamentalGroup.fromPath ⟦kAnnulusDifferenceLoop m j hj⟧) := by
  rw [kGateTransport_apply, FundamentalGroup.mapOfEq_apply]
  change (DisconnectedVanKampen.pathArrow (kMappedAccess m j) ≫
    Groupoid.inv (DisconnectedVanKampen.pathArrow (baseWhisker j))) =
      DisconnectedVanKampen.pathArrow (kBeforeAnnulus j hj) ≫
      DisconnectedVanKampen.pathArrow ((kAnnulusDifferenceLoop m j hj).map kAnnulusInclusion.continuous) ≫
        Groupoid.inv (DisconnectedVanKampen.pathArrow (kBeforeAnnulus j hj))
  rw [kAnnulusDifference_inclusion, kMappedAccess_split_arrow m j hj, kOriginalAccess_split_arrow j hj]
  change _ = DisconnectedVanKampen.pathArrow (kBeforeAnnulus j hj) ≫
    (DisconnectedVanKampen.pathArrow (kMappedCrossing m j hj) ≫
      Groupoid.inv (DisconnectedVanKampen.pathArrow (kAcrossAnnulus j hj))) ≫
        Groupoid.inv (DisconnectedVanKampen.pathArrow (kBeforeAnnulus j hj))
  simp [Groupoid.inv_eq_inv, Category.assoc]

/-- Actual based positive radius2 circle with exactly the original prefix whisker. -/
def kOriginalGatePositiveClass (j : Fin 4) (hj : j = 2 ∨ j = 3) : PlaneGroup :=
  kGateTransport j hj (kGatePositiveClass j hj)

/-- Exact full original K access winding in the actual four-punctured plane. -/
theorem kAccessDifferenceClass_eq_actual_gatePower (m : ℕ) (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    kAccessDifferenceClass m j = kOriginalGatePositiveClass j hj ^ (-(m : ℤ)) := by
  rw [kAccessDifferenceClass_eq_annularTransport, kAnnulusDifferenceClass_eq_gatePower, map_zpow]
  rfl




/-- Actual original K action after the proved full-access winding computation.
The remaining boundary-circle-to-old-meridians word is a separate geometric lemma. -/
theorem kPlaneGroupEquiv_meridian_actual_gatePower (m : ℕ) (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    kPlaneGroupEquiv m (meridianClass j) =
      kOriginalGatePositiveClass j hj ^ (m : ℤ) * meridianClass j *
        kOriginalGatePositiveClass j hj ^ (-(m : ℤ)) := by
  rw [kPlaneGroupEquiv_meridian_actual_access, kAccessDifferenceClass_eq_actual_gatePower m j hj]
  simp only [zpow_neg, inv_inv]


private theorem lOneUpper_geometry (u : unitInterval) (hu : lUpperOuterTime 1 (Or.inl rfl) ≤ u) :
    9 / 4 ≤ ((upperWhisker 1 u).val 0 + 2) ^ 2 + (upperWhisker 1 u).val 1 ^ 2 ∧
    ((upperWhisker 1 u).val 0 + 2) ^ 2 + (upperWhisker 1 u).val 1 ^ 2 ≤ 4 ∧
      0 < (upperWhisker 1 u).val 1 := by
  have ht : lUpperOuterReal 1 ≤ (u : ℝ) := hu
  norm_num [lUpperOuterReal, accessOffset, cutY, meridianRadius] at ht
  have hx : 5 / 4 ≤ 2 - (3 / 4) * (u : ℝ) ∧ 2 - (3 / 4) * (u : ℝ) ≤ Real.sqrt 3 := by
    constructor <;> nlinarith only [ht, u.property.2]
  have hlo := (sq_le_sq₀ (show (0 : ℝ) ≤ 5 / 4 by norm_num) (by linarith [hx.1])).2 hx.1
  have hhi := (sq_le_sq₀ (by linarith [hx.1]) (Real.sqrt_nonneg (3 : ℝ))).2 hx.2
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  norm_num [upperWhisker, cutY, meridianRadius]
  constructor <;> nlinarith only [hlo, hhi, hs]

private theorem lOneDown_geometry (u : unitInterval) (hu : u ≤ lDownEntryTime) :
    9 / 4 ≤ ((downWhisker 1 u).val 0 + 2) ^ 2 + (downWhisker 1 u).val 1 ^ 2 ∧
    ((downWhisker 1 u).val 0 + 2) ^ 2 + (downWhisker 1 u).val 1 ^ 2 ≤ 4 ∧
      0 < (downWhisker 1 u).val 1 := by
  have ht : (u : ℝ) ≤ 1 - Real.sqrt 11 / 4 := hu
  have hy : Real.sqrt 11 / 4 ≤ 1 - (u : ℝ) ∧ 1 - (u : ℝ) ≤ 1 := by
    constructor <;> linarith only [ht, u.property.1]
  have hypos : 0 < 1 - (u : ℝ) := lt_of_lt_of_le (by positivity) hy.1
  have hlo := (sq_le_sq₀ (by positivity : (0 : ℝ) ≤ Real.sqrt 11 / 4) hypos.le).2 hy.1
  have hhi := (sq_le_sq₀ hypos.le (by norm_num : (0 : ℝ) ≤ 1)).2 hy.2
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 11 by norm_num)
  norm_num [downWhisker, cutY, meridianRadius]
  exact ⟨by nlinarith only [hlo, hs], by nlinarith only [hhi], by change (u : ℝ) < 1; linarith only [hypos]⟩

private theorem lTwoUpper_geometry (u : unitInterval)
    (hlo : lUpperOuterTime 2 (Or.inr rfl) ≤ u) (hhi : u ≤ lUpperInnerTime) :
    9 / 4 ≤ ((upperWhisker 2 u).val 0 + 2) ^ 2 + (upperWhisker 2 u).val 1 ^ 2 ∧
    ((upperWhisker 2 u).val 0 + 2) ^ 2 + (upperWhisker 2 u).val 1 ^ 2 ≤ 4 ∧
      0 < (upperWhisker 2 u).val 1 := by
  have houter : lUpperOuterReal 2 ≤ (u : ℝ) := hlo
  have hinner : (u : ℝ) ≤ lUpperInnerReal := hhi
  norm_num [lUpperOuterReal, lUpperInnerReal, accessOffset, cutY, meridianRadius] at houter hinner
  have hx : Real.sqrt 5 / 2 ≤ 2 - (11 / 4) * (u : ℝ) ∧
      2 - (11 / 4) * (u : ℝ) ≤ Real.sqrt 3 := by
    constructor <;> nlinarith only [houter, hinner]
  have hxs : 0 ≤ 2 - (11 / 4) * (u : ℝ) := le_trans (by positivity) hx.1
  have hls := (sq_le_sq₀ (by positivity : (0 : ℝ) ≤ Real.sqrt 5 / 2) hxs).2 hx.1
  have hhs := (sq_le_sq₀ hxs (Real.sqrt_nonneg (3 : ℝ))).2 hx.2
  have hs3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hs5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  norm_num [upperWhisker, cutY, meridianRadius]
  constructor <;> nlinarith only [hls, hhs, hs3, hs5]

/-- The actual -1 L crossing stays in the literal support annulus and strictly above the axis. -/
theorem lAcrossAnnulusOne_geometry (t : unitInterval) :
    9 / 4 ≤ ((lAcrossAnnulusOne t).val 0 + 2) ^ 2 + (lAcrossAnnulusOne t).val 1 ^ 2 ∧
    ((lAcrossAnnulusOne t).val 0 + 2) ^ 2 + (lAcrossAnnulusOne t).val 1 ^ 2 ≤ 4 ∧
      0 < (lAcrossAnnulusOne t).val 1 := by
  unfold lAcrossAnnulusOne
  rw [Path.trans_apply]
  split_ifs with ht
  · exact lOneUpper_geometry _
      (timeSegment_bounds (lUpperOuterTime 1 (Or.inl rfl)) 1 _
        (lUpperOuterTime 1 (Or.inl rfl)).property.2).1
  · exact lOneDown_geometry _ (timeSegment_bounds 0 lDownEntryTime _ lDownEntryTime.property.1).2

/-- The actual -3 L crossing stays in the literal support annulus and strictly above the axis. -/
theorem lAcrossAnnulusTwo_geometry (t : unitInterval) :
    9 / 4 ≤ ((lAcrossAnnulusTwo t).val 0 + 2) ^ 2 + (lAcrossAnnulusTwo t).val 1 ^ 2 ∧
    ((lAcrossAnnulusTwo t).val 0 + 2) ^ 2 + (lAcrossAnnulusTwo t).val 1 ^ 2 ≤ 4 ∧
      0 < (lAcrossAnnulusTwo t).val 1 := by
  have htimes : lUpperOuterTime 2 (Or.inr rfl) ≤ lUpperInnerTime := lUpperInnerReal_bounds.1.le
  exact lTwoUpper_geometry _ (timeSegment_bounds _ _ t htimes).1 (timeSegment_bounds _ _ t htimes).2



/-- Literal original L annular crossing source; false is the -1 access, true the -3 access. -/
def lCrossingSource : Bool → PuncturedPlane
  | false => upperWhisker 1 (lUpperOuterTime 1 (Or.inl rfl))
  | true => upperWhisker 2 (lUpperOuterTime 2 (Or.inr rfl))

def lCrossingTarget : Bool → PuncturedPlane
  | false => downWhisker 1 lDownEntryTime
  | true => upperWhisker 2 lUpperInnerTime

def lOriginalCrossing (q : Bool) : Path (lCrossingSource q) (lCrossingTarget q) :=
  match q with
  | false => lAcrossAnnulusOne
  | true => lAcrossAnnulusTwo

theorem lOriginalCrossing_geometry (q : Bool) (t : unitInterval) :
    9 / 4 ≤ ((lOriginalCrossing q t).val 0 + 2) ^ 2 + (lOriginalCrossing q t).val 1 ^ 2 ∧
    ((lOriginalCrossing q t).val 0 + 2) ^ 2 + (lOriginalCrossing q t).val 1 ^ 2 ≤ 4 ∧
      0 < (lOriginalCrossing q t).val 1 := by
  cases q
  · exact lAcrossAnnulusOne_geometry t
  · exact lAcrossAnnulusTwo_geometry t

private def lSingleCrossing (q : Bool) (t : unitInterval) : SinglePlane (-2) :=
  ⟨(lOriginalCrossing q t).val, by
    intro h
    have hy := congrFun (mem_singleton_iff.mp h) 1
    simp only [singlePuncture, Matrix.cons_val_one] at hy
    exact (ne_of_gt (lOriginalCrossing_geometry q t).2.2) hy⟩

/-- Every literal point of each original L crossing is in the actual support annulus. -/
def lAnnulusPoint (q : Bool) (t : unitInterval) : LAnnulus :=
  ⟨lSingleCrossing q t, by
    have hs := displacement_norm_sq (-2) (lSingleCrossing q t)
    simp only [sub_neg_eq_add] at hs
    change ‖displacement (-2) (lSingleCrossing q t)‖ ^ 2 =
      ((lOriginalCrossing q t).val 0 + 2) ^ 2 + (lOriginalCrossing q t).val 1 ^ 2 at hs
    have hg := lOriginalCrossing_geometry q t
    change 3 / 2 ≤ ‖displacement (-2) (lSingleCrossing q t)‖ ∧
      ‖displacement (-2) (lSingleCrossing q t)‖ ≤ 2
    constructor <;> nlinarith only [hs, hg.1, hg.2.1, norm_nonneg (displacement (-2) (lSingleCrossing q t))]⟩

def lAnnulusStart (q : Bool) : LAnnulus := lAnnulusPoint q 0
def lAnnulusEnd (q : Bool) : LAnnulus := lAnnulusPoint q 1

/-- The actual old L annular crossing, with its actual subtype endpoints. -/
def lAnnulusCrossing (q : Bool) : Path (lAnnulusStart q) (lAnnulusEnd q) where
  toFun := lAnnulusPoint q
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (lOriginalCrossing q).continuous
  source' := rfl
  target' := rfl

theorem lAnnulusStart_radius (q : Bool) : ‖displacement (-2) (lAnnulusStart q).val‖ = 2 := by
  have hs := displacement_norm_sq (-2) (lAnnulusStart q).val
  simp only [sub_neg_eq_add] at hs
  change ‖displacement (-2) (lAnnulusStart q).val‖ ^ 2 =
    ((lOriginalCrossing q 0).val 0 + 2) ^ 2 + (lOriginalCrossing q 0).val 1 ^ 2 at hs
  have hr : ((lOriginalCrossing q 0).val 0 + 2) ^ 2 + (lOriginalCrossing q 0).val 1 ^ 2 = 4 := by
    rw [(lOriginalCrossing q).source]
    cases q
    · exact lUpperOuterTime_radius 1 (Or.inl rfl)
    · exact lUpperOuterTime_radius 2 (Or.inr rfl)
  nlinarith only [hs, hr, norm_nonneg (displacement (-2) (lAnnulusStart q).val)]

theorem lAnnulusEnd_radius (q : Bool) : ‖displacement (-2) (lAnnulusEnd q).val‖ = 3 / 2 := by
  have hs := displacement_norm_sq (-2) (lAnnulusEnd q).val
  simp only [sub_neg_eq_add] at hs
  change ‖displacement (-2) (lAnnulusEnd q).val‖ ^ 2 =
    ((lOriginalCrossing q 1).val 0 + 2) ^ 2 + (lOriginalCrossing q 1).val 1 ^ 2 at hs
  have hr : ((lOriginalCrossing q 1).val 0 + 2) ^ 2 + (lOriginalCrossing q 1).val 1 ^ 2 = 9 / 4 := by
    rw [(lOriginalCrossing q).target]
    cases q
    · exact lDownEntryTime_radius
    · exact lUpperInnerTime_radius
  nlinarith only [hs, hr, norm_nonneg (displacement (-2) (lAnnulusEnd q).val)]



private def lSingleForward (m : ℕ) (p : SinglePlane (-2)) : SinglePlane (-2) :=
  ⟨lBoundary m p.val, by
    intro h
    apply p.property
    apply mem_singleton_iff.mpr
    apply (lRawPlaneUntwist m).injective
    exact (mem_singleton_iff.mp h).trans
      (lBoundary_inner_fixed m (singlePuncture (-2)) (by norm_num [singlePuncture])).symm⟩

private theorem lSingleForward_norm (m : ℕ) (p : SinglePlane (-2)) :
    ‖displacement (-2) (lSingleForward m p)‖ = ‖displacement (-2) p‖ := by
  have hnew := displacement_norm_sq (-2) (lSingleForward m p)
  have hold := displacement_norm_sq (-2) p
  have hrot := lBoundary_radiusSquared m p.val
  simp only [sub_neg_eq_add] at hnew hold
  change ‖displacement (-2) (lSingleForward m p)‖ ^ 2 =
    (lBoundary m p.val 0 + 2) ^ 2 + (lBoundary m p.val 1) ^ 2 at hnew
  nlinarith only [hnew, hold, hrot, norm_nonneg (displacement (-2) (lSingleForward m p)),
    norm_nonneg (displacement (-2) p)]

/-- Actual completed-end original L rotation restricts to its literal support annulus. -/
def lAnnulusForward (m : ℕ) : C(LAnnulus, LAnnulus) :=
  ⟨fun p => ⟨lSingleForward m p.val, by
    change 3 / 2 ≤ ‖displacement (-2) (lSingleForward m p.val)‖ ∧
      ‖displacement (-2) (lSingleForward m p.val)‖ ≤ 2
    rw [lSingleForward_norm]
    exact p.property⟩, by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (lRawPlaneUntwist m).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)⟩

theorem lAnnulusForward_start (m : ℕ) (q : Bool) :
    lAnnulusForward m (lAnnulusStart q) = lAnnulusStart q := by
  apply Subtype.ext
  apply Subtype.ext
  apply lBoundary_outer_fixed
  have hs := displacement_norm_sq (-2) (lAnnulusStart q).val
  rw [lAnnulusStart_radius] at hs
  simp only [sub_neg_eq_add] at hs
  nlinarith only [hs]

theorem lAnnulusForward_end (m : ℕ) (q : Bool) :
    lAnnulusForward m (lAnnulusEnd q) = lAnnulusEnd q := by
  apply Subtype.ext
  apply Subtype.ext
  apply lBoundary_inner_fixed
  have hs := displacement_norm_sq (-2) (lAnnulusEnd q).val
  rw [lAnnulusEnd_radius] at hs
  simp only [sub_neg_eq_add] at hs
  nlinarith only [hs]

/-- Actual rotated inward L crossing followed by the original crossing in reverse. -/
def lAnnulusDifferenceLoop (m : ℕ) (q : Bool) : Path (lAnnulusStart q) (lAnnulusStart q) :=
  (((lAnnulusCrossing q).map (lAnnulusForward m).continuous).cast
    (lAnnulusForward_start m q).symm (lAnnulusForward_end m q).symm).trans (lAnnulusCrossing q).symm

private def lCrossingComplex (q : Bool) : C(unitInterval, ℂ) :=
  ⟨fun t => displacement (-2) (lAnnulusCrossing q t).val, by
    exact continuous_subtype_val.comp ((singlePlaneNonzeroHomeomorph (-2)).continuous.comp
      (continuous_subtype_val.comp (lAnnulusCrossing q).continuous))⟩

private theorem lCrossingComplex_im_pos (q : Bool) (t : unitInterval) : 0 < (lCrossingComplex q t).im := by
  change 0 < (displacement (-2) (lSingleCrossing q t)).im
  simpa only [displacement, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, mul_zero, mul_one, zero_add, add_zero, lSingleCrossing]
    using (lOriginalCrossing_geometry q t).2.2

/-- The actual original L crossing has a continuous argument, including the vertical subleg. -/
def lCrossingArg (q : Bool) : C(unitInterval, ℝ) :=
  ⟨fun t => Complex.arg (lCrossingComplex q t), by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (Complex.continuousAt_arg
      (Complex.mem_slitPlane_iff.mpr (Or.inr (ne_of_gt (lCrossingComplex_im_pos q t))))).comp
        (lCrossingComplex q).continuous.continuousAt⟩

def lCrossingCutoff (q : Bool) : C(unitInterval, ℝ) :=
  ⟨fun t => lRadialCutoff (‖lCrossingComplex q t‖ ^ 2),
    lRadialCutoff_continuous.comp ((lCrossingComplex q).continuous.norm.pow 2)⟩

@[simp] theorem lCrossingCutoff_zero (q : Bool) : lCrossingCutoff q 0 = 0 := by
  change lRadialCutoff (‖displacement (-2) (lAnnulusCrossing q 0).val‖ ^ 2) = 0
  rw [(lAnnulusCrossing q).source, lAnnulusStart_radius]
  exact lRadialCutoff_zero (2 ^ 2) (by norm_num)

@[simp] theorem lCrossingCutoff_one (q : Bool) : lCrossingCutoff q 1 = 1 := by
  change lRadialCutoff (‖displacement (-2) (lAnnulusCrossing q 1).val‖ ^ 2) = 1
  rw [(lAnnulusCrossing q).target, lAnnulusEnd_radius]
  exact lRadialCutoff_one ((3 / 2) ^ 2) (by norm_num)

private def lOriginalArgPath (q : Bool) : Path (lCrossingArg q 0) (lCrossingArg q 1) where
  toFun := lCrossingArg q
  continuous_toFun := (lCrossingArg q).continuous
  source' := rfl
  target' := rfl

/-- Actual inward rotated leg, using the original completed-end negative angle. -/
def lAnnularAngleFirst (m : ℕ) (q : Bool) : Path (0 : ℝ) (lCrossingArg q 1 - fullTurn m - lCrossingArg q 0) where
  toFun t := lCrossingArg q t - fullTurn m * lCrossingCutoff q t - lCrossingArg q 0
  continuous_toFun := ((lCrossingArg q).continuous.sub
    (continuous_const.mul (lCrossingCutoff q).continuous)).sub continuous_const
  source' := by rw [lCrossingCutoff_zero]; ring
  target' := by rw [lCrossingCutoff_one]; ring

def lAnnularAngleSecond (m : ℕ) (q : Bool) :
    Path (lCrossingArg q 1 - fullTurn m - lCrossingArg q 0) (-fullTurn m) where
  toFun t := (lOriginalArgPath q).symm t - fullTurn m - lCrossingArg q 0
  continuous_toFun := ((lOriginalArgPath q).symm.continuous.sub continuous_const).sub continuous_const
  source' := by rw [Path.source]
  target' := by rw [Path.target]; ring

def lAnnularAngleTrace (m : ℕ) (q : Bool) : Path (0 : ℝ) (-fullTurn m) :=
  (lAnnularAngleFirst m q).trans (lAnnularAngleSecond m q)

theorem lAnnularAngleClass (m : ℕ) (q : Bool) :
    CircleAngleWinding.angleClass (-(m : ℤ)) (lAnnularAngleTrace m q).toContinuousMap
      (lAnnularAngleTrace m q).source (by simp [fullTurn, zsmul_eq_mul]) =
        CircleFundamentalGroup.positiveClass ^ (-(m : ℤ)) :=
  CircleAngleWinding.angleClass_eq_positive_zpow _ _ _ _

private theorem realRotationComplex (x y θ : ℝ) :
    ((x * Real.cos θ - y * Real.sin θ : ℝ) : ℂ) +
      ((x * Real.sin θ + y * Real.cos θ : ℝ) : ℂ) * Complex.I =
        (Circle.exp θ : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) := by
  apply Complex.ext <;> simp [Circle.coe_exp, Complex.exp_mul_I] <;> ring

private theorem lSingleForward_displacement (m : ℕ) (p : SinglePlane (-2)) :
    displacement (-2) (lSingleForward m p) =
      (Circle.exp (-fullTurn m * lRadialCutoff (‖displacement (-2) p‖ ^ 2)) : ℂ) * displacement (-2) p := by
  rw [displacement_norm_sq]
  simp only [sub_neg_eq_add]
  let θ : ℝ := -fullTurn m * lRadialCutoff ((p.val 0 + 2) ^ 2 + p.val 1 ^ 2)
  simp only [displacement, lSingleForward, lBoundary, Matrix.cons_val_zero, Matrix.cons_val_one, sub_neg_eq_add]
  change (((p.val 0 + 2) * Real.cos θ - p.val 1 * Real.sin θ - 2 + 2 : ℝ) : ℂ) +
      (((p.val 0 + 2) * Real.sin θ + p.val 1 * Real.cos θ : ℝ) : ℂ) * Complex.I =
    (Circle.exp θ : ℂ) * (((p.val 0 + 2 : ℝ) : ℂ) + (p.val 1 : ℂ) * Complex.I)
  simpa only [sub_add_cancel] using realRotationComplex (p.val 0 + 2) (p.val 1) θ


theorem lAnnulusForward_radial (m : ℕ) (p : LAnnulus) :
    annulusRadialMap (-2) (3 / 2) 2 (by norm_num) (lAnnulusForward m p) =
      Circle.exp (-fullTurn m * lRadialCutoff (‖displacement (-2) p.val‖ ^ 2)) *
        annulusRadialMap (-2) (3 / 2) 2 (by norm_num) p := by
  apply Subtype.ext
  rw [annulusRadial_val, Circle.coe_mul, annulusRadial_val]
  change ‖displacement (-2) (lSingleForward m p.val)‖⁻¹ • displacement (-2) (lSingleForward m p.val) = _
  rw [lSingleForward_norm, lSingleForward_displacement]
  simp only [Complex.real_smul]
  ring

private theorem lCrossingArg_circle (q : Bool) (t : unitInterval) :
    Circle.exp (lCrossingArg q t) = annulusRadialMap (-2) (3 / 2) 2 (by norm_num) (lAnnulusCrossing q t) :=
  (radial_eq_exp_arg (-2) (3 / 2) 2 (by norm_num) (lAnnulusCrossing q t)).symm

private theorem lCrossingArg_start_radial (q : Bool) :
    Circle.exp (lCrossingArg q 0) = annulusRadialMap (-2) (3 / 2) 2 (by norm_num) (lAnnulusStart q) := by
  rw [lCrossingArg_circle, (lAnnulusCrossing q).source]

def lAnnulusNormalization (q : Bool) : C(LAnnulus, Circle) :=
  ⟨fun p => (annulusRadialMap (-2) (3 / 2) 2 (by norm_num) (lAnnulusStart q))⁻¹ *
    annulusRadialMap (-2) (3 / 2) 2 (by norm_num) p,
    continuous_const.mul (annulusRadialMap (-2) (3 / 2) 2 (by norm_num)).continuous⟩

def lNormalizedDifferenceLoop (m : ℕ) (q : Bool) : Path (1 : Circle) 1 :=
  ((lAnnulusDifferenceLoop m q).map (lAnnulusNormalization q).continuous).cast
    (by simp [lAnnulusNormalization]) (by simp [lAnnulusNormalization])

private theorem lNormalized_inward (m : ℕ) (q : Bool) (t : unitInterval) :
    lAnnulusNormalization q (lAnnulusForward m (lAnnulusCrossing q t)) = Circle.exp (lAnnularAngleFirst m q t) := by
  change (annulusRadialMap (-2) (3 / 2) 2 (by norm_num) (lAnnulusStart q))⁻¹ *
      annulusRadialMap (-2) (3 / 2) 2 (by norm_num) (lAnnulusForward m (lAnnulusCrossing q t)) = _
  rw [lAnnulusForward_radial, ← lCrossingArg_start_radial, ← lCrossingArg_circle]
  change (Circle.exp (lCrossingArg q 0))⁻¹ *
    (Circle.exp (-fullTurn m * lCrossingCutoff q t) * Circle.exp (lCrossingArg q t)) =
      Circle.exp (lCrossingArg q t - fullTurn m * lCrossingCutoff q t - lCrossingArg q 0)
  rw [show lCrossingArg q t - fullTurn m * lCrossingCutoff q t - lCrossingArg q 0 =
    -lCrossingArg q 0 + (-fullTurn m * lCrossingCutoff q t + lCrossingArg q t) by ring]
  simp only [Circle.exp_add, Circle.exp_neg]

private theorem lNormalized_return (m : ℕ) (q : Bool) (t : unitInterval) :
    lAnnulusNormalization q ((lAnnulusCrossing q).symm t) = Circle.exp (lAnnularAngleSecond m q t) := by
  change (annulusRadialMap (-2) (3 / 2) 2 (by norm_num) (lAnnulusStart q))⁻¹ *
    annulusRadialMap (-2) (3 / 2) 2 (by norm_num) (lAnnulusCrossing q (unitInterval.symm t)) = _
  rw [← lCrossingArg_start_radial, ← lCrossingArg_circle]
  change (Circle.exp (lCrossingArg q 0))⁻¹ * Circle.exp (lCrossingArg q (unitInterval.symm t)) =
    Circle.exp (lCrossingArg q (unitInterval.symm t) - fullTurn m - lCrossingArg q 0)
  simp only [sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, circle_exp_fullTurn, inv_one, mul_one]
  ac_rfl

/-- The literal real trace is the actual normalized L angular-image loop. -/
theorem lNormalizedDifferenceLoop_eq_angle (m : ℕ) (q : Bool) :
    lNormalizedDifferenceLoop m q =
      CircleAngleWinding.angleLoop (-(m : ℤ)) (lAnnularAngleTrace m q).toContinuousMap
        (lAnnularAngleTrace m q).source (by simp [fullTurn, zsmul_eq_mul]) := by
  apply Path.ext
  funext t
  change lAnnulusNormalization q (lAnnulusDifferenceLoop m q t) = Circle.exp (lAnnularAngleTrace m q t)
  unfold lAnnulusDifferenceLoop lAnnularAngleTrace
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs with h
  · exact lNormalized_inward m q _
  · exact lNormalized_return m q _

theorem lNormalizedDifferenceClass (m : ℕ) (q : Bool) :
    FundamentalGroup.fromPath ⟦lNormalizedDifferenceLoop m q⟧ = CircleFundamentalGroup.positiveClass ^ (-(m : ℤ)) := by
  rw [lNormalizedDifferenceLoop_eq_angle]
  exact lAnnularAngleClass m q



/-- The actual outer closed endpoint radius2 of LAnnulus. -/
def lRadiusTwo : RadiusBand (3 / 2) 2 := ⟨2, by norm_num, le_rfl⟩

def lGateCircleMap (q : Bool) : C(Circle, LAnnulus) :=
  (annulusCircleMap (-2) (3 / 2) 2 (by norm_num) lRadiusTwo).comp
    ⟨fun z => annulusRadialMap (-2) (3 / 2) 2 (by norm_num) (lAnnulusStart q) * z,
      continuous_const.mul continuous_id⟩

theorem lGateCircleMap_base (q : Bool) : lGateCircleMap q 1 = lAnnulusStart q := by
  change annulusCircleMap (-2) (3 / 2) 2 (by norm_num) lRadiusTwo
    (annulusRadialMap (-2) (3 / 2) 2 (by norm_num) (lAnnulusStart q) * 1) = lAnnulusStart q
  rw [mul_one]
  exact annulusRetraction_base (-2) (3 / 2) 2 (by norm_num) lRadiusTwo _ (lAnnulusStart_radius q)

def lGateCircleHom (q : Bool) : FundamentalGroup Circle (1 : Circle) →* FundamentalGroup LAnnulus (lAnnulusStart q) :=
  FundamentalGroup.mapOfEq (lGateCircleMap q) (lGateCircleMap_base q)

def lGatePositiveClass (q : Bool) : FundamentalGroup LAnnulus (lAnnulusStart q) :=
  lGateCircleHom q CircleFundamentalGroup.positiveClass

private theorem lRadialLoop_eq_mappedNormalized (m : ℕ) (q : Bool) :
    radialLoop (-2) (3 / 2) 2 (by norm_num) lRadiusTwo (lAnnulusStart q)
      (lAnnulusStart_radius q) (lAnnulusDifferenceLoop m q) =
    ((lNormalizedDifferenceLoop m q).map (lGateCircleMap q).continuous).cast
      (lGateCircleMap_base q).symm (lGateCircleMap_base q).symm := by
  apply Path.ext
  funext t
  change annulusCircleMap (-2) (3 / 2) 2 (by norm_num) lRadiusTwo
      (annulusRadialMap (-2) (3 / 2) 2 (by norm_num) (lAnnulusDifferenceLoop m q t)) =
    annulusCircleMap (-2) (3 / 2) 2 (by norm_num) lRadiusTwo
      (annulusRadialMap (-2) (3 / 2) 2 (by norm_num) (lAnnulusStart q) *
        ((annulusRadialMap (-2) (3 / 2) 2 (by norm_num) (lAnnulusStart q))⁻¹ *
          annulusRadialMap (-2) (3 / 2) 2 (by norm_num) (lAnnulusDifferenceLoop m q t)))
  simp only [mul_inv_cancel_left]

/-- Actual L annular loop is its actual radius2 positive gate-circle class to the exact negative power. -/
theorem lAnnulusDifferenceClass_eq_gatePower (m : ℕ) (q : Bool) :
    FundamentalGroup.fromPath ⟦lAnnulusDifferenceLoop m q⟧ = lGatePositiveClass q ^ (-(m : ℤ)) := by
  calc
    _ = FundamentalGroup.fromPath ⟦radialLoop (-2) (3 / 2) 2 (by norm_num) lRadiusTwo
      (lAnnulusStart q) (lAnnulusStart_radius q) (lAnnulusDifferenceLoop m q)⟧ :=
      loop_class_eq_radial (-2) (3 / 2) 2 (by norm_num) lRadiusTwo _ (lAnnulusStart_radius q) _
    _ = lGateCircleHom q (FundamentalGroup.fromPath ⟦lNormalizedDifferenceLoop m q⟧) := by
      unfold lGateCircleHom
      rw [FundamentalGroup.mapOfEq_apply]
      change Path.Homotopic.Quotient.mk _ = ((Path.Homotopic.Quotient.mk _).map (lGateCircleMap q)).cast _ _
      rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
      rw [lRadialLoop_eq_mappedNormalized]
    _ = lGatePositiveClass q ^ (-(m : ℤ)) := by
      rw [lNormalizedDifferenceClass, map_zpow]
      rfl



/-- Actual top unit direction used in the geometric two-lobe boundary decomposition. -/
def boundaryTopUnit : Circle := Circle.exp (Real.pi / 2)

@[simp] theorem boundaryTopUnit_val : (boundaryTopUnit : ℂ) = Complex.I := by
  simp [boundaryTopUnit, Circle.coe_exp, Complex.exp_mul_I]

def boundaryTopRotation : C(Circle, Circle) := ⟨fun z => boundaryTopUnit * z, continuous_const.mul continuous_id⟩

def boundaryTopPositiveLoop : Path boundaryTopUnit boundaryTopUnit :=
  (CircleFundamentalGroup.positiveLoop.map boundaryTopRotation.continuous).cast
    (by simp [boundaryTopRotation]) (by simp [boundaryTopRotation])

/-- Actual moving basepoint trace is the literal vertical top-to-midpoint path. -/
theorem twoLobe_top_trace_val (a : ℝ) (ha : a = 0 ∨ a = -2) (t : unitInterval) :
    ((twoLobeHomotopy a ha).evalAt boundaryTopUnit t).val = ![a, 2 * (1 - (t : ℝ))] := by
  change (twoLobePoint a ha t boundaryTopUnit).val = _
  simp [twoLobePoint, twoLobeRadius]

/-- Actual outer radius2 loop based at its top. -/
def outerBoundaryTopLoop (a : ℝ) (ha : a = 0 ∨ a = -2) :
    Path (twoLobeCircleMap a ha 0 boundaryTopUnit) (twoLobeCircleMap a ha 0 boundaryTopUnit) :=
  boundaryTopPositiveLoop.map (twoLobeCircleMap a ha 0).continuous

/-- Actual final tangent-lobe loop, based at the actual nonpuncture midpoint. -/
def tangentBoundaryTopLoop (a : ℝ) (ha : a = 0 ∨ a = -2) :
    Path (twoLobeCircleMap a ha 1 boundaryTopUnit) (twoLobeCircleMap a ha 1 boundaryTopUnit) :=
  boundaryTopPositiveLoop.map (twoLobeCircleMap a ha 1).continuous

/-- Actual homotopy square transports the boundary loop through its literal moving basepoint.
No fixed-basepoint conclusion is asserted for the moving top circle. -/
theorem boundaryTopLoop_trace_naturality (a : ℝ) (ha : a = 0 ∨ a = -2) :
    ((outerBoundaryTopLoop a ha).trans ((twoLobeHomotopy a ha).evalAt boundaryTopUnit)).Homotopic
      (((twoLobeHomotopy a ha).evalAt boundaryTopUnit).trans (tangentBoundaryTopLoop a ha)) :=
  Path.Homotopic.map_trans_evalAt (twoLobeHomotopy a ha) boundaryTopPositiveLoop



/-- Actual small-to-unit-radius annulus about one of the four frozen holes. -/
abbrev MeridianAnnulus (j : Fin 4) := Annulus (cutY j) meridianRadius 1

/-- All these actual hole-centered bands avoid every one of the four literal punctures. -/
theorem meridianAnnulus_avoids (j : Fin 4) (p : MeridianAnnulus j) : p.val.val ∉ range puncture := by
  rintro ⟨k, hk⟩
  have hs := displacement_norm_sq (cutY j) p.val
  have hlo : meridianRadius ≤ ‖displacement (cutY j) p.val‖ := p.property.1
  have hhi : ‖displacement (cutY j) p.val‖ ≤ 1 := p.property.2
  have hbad : (cutY k - cutY j) ^ 2 = 0 ∨ 4 ≤ (cutY k - cutY j) ^ 2 := by
    fin_cases j <;> fin_cases k <;> norm_num [cutY]
  rw [← hk] at hs
  simp only [puncture, Matrix.cons_val_zero, Matrix.cons_val_one] at hs
  have hn := norm_nonneg (displacement (cutY j) p.val)
  norm_num [meridianRadius] at hlo
  have hsHi : ‖displacement (cutY j) p.val‖ ^ 2 ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq₀ hn (show (0 : ℝ) ≤ 1 by norm_num)).2 hhi
  have hp0 : 0 < ‖displacement (cutY j) p.val‖ := lt_of_lt_of_le (by norm_num) hlo
  have hsPos := sq_pos_of_pos hp0
  rcases hbad with hbad | hbad <;> nlinarith only [hs, hsHi, hsPos, hbad]

def meridianAnnulusInclusion (j : Fin 4) : C(MeridianAnnulus j, PuncturedPlane) :=
  ⟨fun p => ⟨p.val.val, meridianAnnulus_avoids j p⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

def unitMeridianRadius : RadiusBand meridianRadius 1 := ⟨1, by norm_num [meridianRadius], le_rfl⟩
def smallMeridianRadius : RadiusBand meridianRadius 1 := ⟨meridianRadius, le_rfl, by norm_num [meridianRadius]⟩

def meridianBandCircleMap (j : Fin 4) (r : RadiusBand meridianRadius 1) : C(Circle, PuncturedPlane) :=
  (meridianAnnulusInclusion j).comp (annulusCircleMap (cutY j) meridianRadius 1 (by norm_num [meridianRadius]) r)

@[simp] theorem meridianBandCircleMap_val (j : Fin 4) (r : RadiusBand meridianRadius 1) (z : Circle) :
    (meridianBandCircleMap j r z).val = ![cutY j + r.val * (z : ℂ).re, r.val * (z : ℂ).im] :=
  annulusCircle_val (cutY j) meridianRadius 1 (by norm_num [meridianRadius]) r z

/-- The target is literally the original frozen quarter-radius circle map. -/
theorem meridianBand_small_eq (j : Fin 4) : meridianBandCircleMap j smallMeridianRadius = circleAroundMap j := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  change (annulusCircleMap (cutY j) meridianRadius 1 (by norm_num [meridianRadius]) smallMeridianRadius z).val.val = _
  rw [annulusCircle_val]
  rfl

private def radiusInterpolation (r1 r0 : RadiusBand meridianRadius 1) (t : unitInterval) : RadiusBand meridianRadius 1 :=
  ⟨(1 - (t : ℝ)) * r1.val + (t : ℝ) * r0.val,
    (convex_Icc meridianRadius 1) r1.property r0.property
      (sub_nonneg.mpr t.property.2) t.property.1 (by ring)⟩

private theorem radiusInterpolation_zero (r1 r0 : RadiusBand meridianRadius 1) : radiusInterpolation r1 r0 0 = r1 := by
  apply Subtype.ext
  simp [radiusInterpolation]
private theorem radiusInterpolation_one (r1 r0 : RadiusBand meridianRadius 1) : radiusInterpolation r1 r0 1 = r0 := by
  apply Subtype.ext
  simp [radiusInterpolation]

private def circleRotation (φ : ℝ) : C(Circle, Circle) :=
  ⟨fun z => Circle.exp φ * z, continuous_const.mul continuous_id⟩

def meridianRotatedCircleMap (j : Fin 4) (r : RadiusBand meridianRadius 1) (φ : ℝ) : C(Circle, PuncturedPlane) :=
  (meridianBandCircleMap j r).comp (circleRotation φ)

/-- Actual radius/phase motion through the literal four-hole-free band. -/
def meridianCircleMotion (j : Fin 4) (r1 r0 : RadiusBand meridianRadius 1) (θ : C(unitInterval, ℝ)) :
    (meridianRotatedCircleMap j r1 (θ 0)).Homotopy (meridianRotatedCircleMap j r0 (θ 1)) where
  toFun tp := meridianAnnulusInclusion j
    ((annulusPolarHomeomorph (cutY j) meridianRadius 1 (by norm_num [meridianRadius])).symm
      (Circle.exp (θ tp.1) * tp.2, radiusInterpolation r1 r0 tp.1))
  continuous_toFun := by
    apply (meridianAnnulusInclusion j).continuous.comp
    apply (annulusPolarHomeomorph (cutY j) meridianRadius 1 (by norm_num [meridianRadius])).symm.continuous.comp
    apply Continuous.prodMk
    · exact (Circle.exp.continuous.comp (θ.continuous.comp continuous_fst)).mul continuous_snd
    · apply Continuous.subtype_mk
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
  map_zero_left z := by
    change meridianAnnulusInclusion j
      ((annulusPolarHomeomorph (cutY j) meridianRadius 1 (by norm_num [meridianRadius])).symm
        (Circle.exp (θ 0) * z, radiusInterpolation r1 r0 0)) = _
    rw [radiusInterpolation_zero]
    rfl
  map_one_left z := by
    change meridianAnnulusInclusion j
      ((annulusPolarHomeomorph (cutY j) meridianRadius 1 (by norm_num [meridianRadius])).symm
        (Circle.exp (θ 1) * z, radiusInterpolation r1 r0 1)) = _
    rw [radiusInterpolation_one]
    rfl

/-- Literal all-time coordinates of the actual radius/phase motion. -/
theorem meridianCircleMotion_val (j : Fin 4) (r1 r0 : RadiusBand meridianRadius 1) (θ : C(unitInterval, ℝ))
    (t : unitInterval) (z : Circle) :
    (meridianCircleMotion j r1 r0 θ (t, z)).val =
      ![cutY j + (radiusInterpolation r1 r0 t).val * (Circle.exp (θ t) * z : ℂ).re,
        (radiusInterpolation r1 r0 t).val * (Circle.exp (θ t) * z : ℂ).im] :=
  annulusCircle_val (cutY j) meridianRadius 1 (by norm_num [meridianRadius]) (radiusInterpolation r1 r0 t) _



private theorem circle_exp_im (x : ℝ) : (Circle.exp x : ℂ).im = Real.sin x := by
  rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]

private def unitShrinkAngle (φ : ℝ) : C(unitInterval, ℝ) :=
  ⟨fun t => (1 - (t : ℝ)) * φ, (continuous_const.sub continuous_subtype_val).mul continuous_const⟩
private theorem unitShrinkAngle_zero (φ : ℝ) : unitShrinkAngle φ 0 = φ := by simp [unitShrinkAngle]
private theorem unitShrinkAngle_one (φ : ℝ) : unitShrinkAngle φ 1 = 0 := by simp [unitShrinkAngle]

private theorem meridianRotatedCircleMap_zero (j : Fin 4) (r : RadiusBand meridianRadius 1) :
    meridianRotatedCircleMap j r 0 = meridianBandCircleMap j r := by
  apply ContinuousMap.ext
  intro z
  simp [meridianRotatedCircleMap, circleRotation]

/-- Actual unit circle shrinks and rotates along the upper half to the frozen original small circle. -/
def unitToQuarterMotion (j : Fin 4) (φ : ℝ) :
    (meridianRotatedCircleMap j unitMeridianRadius φ).Homotopy (circleAroundMap j) where
  toFun tp := meridianCircleMotion j unitMeridianRadius smallMeridianRadius (unitShrinkAngle φ) tp
  continuous_toFun := (meridianCircleMotion j unitMeridianRadius smallMeridianRadius (unitShrinkAngle φ)).continuous
  map_zero_left z := by
    rw [(meridianCircleMotion j unitMeridianRadius smallMeridianRadius (unitShrinkAngle φ)).apply_zero]
    rw [unitShrinkAngle_zero]
  map_one_left z := by
    rw [(meridianCircleMotion j unitMeridianRadius smallMeridianRadius (unitShrinkAngle φ)).apply_one]
    rw [unitShrinkAngle_one, meridianRotatedCircleMap_zero, meridianBand_small_eq]

/-- Only the basepoint trace, not the full circular loop, is asserted upper. -/
theorem unitToQuarter_trace_upper (j : Fin 4) (φ : ℝ) (hφ : 0 ≤ φ ∧ φ ≤ Real.pi) (t : unitInterval) :
    0 ≤ ((unitToQuarterMotion j φ).evalAt (1 : Circle) t).val 1 := by
  change 0 ≤ (meridianCircleMotion j unitMeridianRadius smallMeridianRadius (unitShrinkAngle φ) (t, 1)).val 1
  rw [meridianCircleMotion_val]
  simp only [Matrix.cons_val_one, Circle.coe_one, mul_one, circle_exp_im]
  apply mul_nonneg
  · exact (show (0 : ℝ) ≤ meridianRadius by norm_num [meridianRadius]).trans
      (radiusInterpolation unitMeridianRadius smallMeridianRadius t).property.1
  · apply Real.sin_nonneg_of_nonneg_of_le_pi
    · exact mul_nonneg (sub_nonneg.mpr t.property.2) hφ.1
    · have hs : (1 - (t : ℝ)) * φ ≤ φ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (show 1 - (t : ℝ) ≤ 1 by linarith [t.property.1]) hφ.1
      exact hs.trans hφ.2

private theorem oldBaseWhisker_upper (j : Fin 4) (t : unitInterval) : 0 ≤ (baseWhisker j t).val 1 := by
  unfold baseWhisker
  rw [Path.trans_apply]
  split_ifs
  · norm_num [upperWhisker]
  · change 0 ≤ 1 - (_ : ℝ)
    exact sub_nonneg.mpr (by unit_interval)

private theorem whiskered_motion_loop_class {c : Circle} {f g : C(Circle, PuncturedPlane)}
    (H : f.Homotopy g) (p : Path c c) (w : Path planeBasePoint (f c)) :
    FundamentalGroup.fromPath ⟦w.trans ((p.map f.continuous).trans w.symm)⟧ =
      FundamentalGroup.fromPath ⟦(w.trans (H.evalAt c)).trans
        ((p.map g.continuous).trans (w.trans (H.evalAt c)).symm)⟧ := by
  let W := DisconnectedVanKampen.pathArrow w
  let F := DisconnectedVanKampen.pathArrow (p.map f.continuous)
  let G := DisconnectedVanKampen.pathArrow (p.map g.continuous)
  let T := DisconnectedVanKampen.pathArrow (H.evalAt c)
  have hn : F ≫ T = T ≫ G := Quotient.sound (Path.Homotopic.map_trans_evalAt H p)
  have hc := congrArg (fun r : FundamentalGroupoid.mk (f c) ⟶ FundamentalGroupoid.mk (g c) =>
    W ≫ r ≫ Groupoid.inv T ≫ Groupoid.inv W) hn
  change W ≫ F ≫ Groupoid.inv W = (W ≫ T) ≫ G ≫ Groupoid.inv (W ≫ T)
  simpa [Groupoid.inv_eq_inv, Category.assoc] using hc

/-- Actual unit lobe with any genuine upper access normalizes to the original meridian class.
The parameter bounds are actual upper-phase geometry, not an assumed group word. -/
theorem unitLobe_class_eq_meridian (j : Fin 4) (φ : ℝ) (hφ : 0 ≤ φ ∧ φ ≤ Real.pi)
    (w : Path planeBasePoint (meridianRotatedCircleMap j unitMeridianRadius φ 1))
    (hw : ∀ t, 0 ≤ (w t).val 1) :
    FundamentalGroup.fromPath ⟦w.trans
      ((CircleFundamentalGroup.positiveLoop.map (meridianRotatedCircleMap j unitMeridianRadius φ).continuous).trans w.symm)⟧ =
        meridianClass j := by
  rw [whiskered_motion_loop_class (unitToQuarterMotion j φ) CircleFundamentalGroup.positiveLoop w]
  have hupper : ∀ t, 0 ≤ ((w.trans ((unitToQuarterMotion j φ).evalAt 1)) t).val 1 := by
    intro t
    rw [Path.trans_apply]
    split_ifs
    · exact hw _
    · exact unitToQuarter_trace_upper j φ hφ _
  let wsmall : Path planeBasePoint (meridianPoint j) :=
    (w.trans ((unitToQuarterMotion j φ).evalAt 1)).cast rfl rfl
  have haccess := KnotHolonomy.Topology.CollinearPuncturesUpperHalfPlane.upperPaths_class_eq
    wsmall (baseWhisker j) hupper (oldBaseWhisker_upper j)
  change DisconnectedVanKampen.pathArrow wsmall = DisconnectedVanKampen.pathArrow (baseWhisker j) at haccess
  change DisconnectedVanKampen.pathArrow wsmall ≫ DisconnectedVanKampen.pathArrow (smallCircleLoop j) ≫
      Groupoid.inv (DisconnectedVanKampen.pathArrow wsmall) =
    DisconnectedVanKampen.pathArrow (baseWhisker j) ≫ DisconnectedVanKampen.pathArrow (smallCircleLoop j) ≫
      Groupoid.inv (DisconnectedVanKampen.pathArrow (baseWhisker j))
  rw [haccess]

/-- Literal centers and hole labels of the two actual boundary circles. -/
def boundaryCenter (isL : Bool) : ℝ := if isL then -2 else 0
private theorem boundaryCenter_allowed (isL : Bool) : boundaryCenter isL = 0 ∨ boundaryCenter isL = -2 := by
  cases isL <;> simp [boundaryCenter]
def boundaryLeftIndex (isL : Bool) : Fin 4 := if isL then 2 else 1
def boundaryRightIndex (isL : Bool) : Fin 4 := if isL then 1 else 0
@[simp] theorem boundaryLeft_cutY (isL : Bool) : cutY (boundaryLeftIndex isL) = boundaryCenter isL - 1 := by
  cases isL <;> norm_num [boundaryLeftIndex, boundaryCenter, cutY]
@[simp] theorem boundaryRight_cutY (isL : Bool) : cutY (boundaryRightIndex isL) = boundaryCenter isL + 1 := by
  cases isL <;> norm_num [boundaryRightIndex, boundaryCenter, cutY]

def boundaryMidPoint (isL : Bool) : PuncturedPlane :=
  twoLobeCircleMap (boundaryCenter isL) (boundaryCenter_allowed isL) 1 boundaryTopUnit
@[simp] theorem boundaryMidPoint_val (isL : Bool) : (boundaryMidPoint isL).val = ![boundaryCenter isL, 0] := by
  rw [boundaryMidPoint, twoLobe_end_val]
  simp

@[simp] theorem meridianRotatedCircleMap_val (j : Fin 4) (r : RadiusBand meridianRadius 1) (φ : ℝ) (z : Circle) :
    (meridianRotatedCircleMap j r φ z).val =
      ![cutY j + r.val * (Circle.exp φ * z : ℂ).re, r.val * (Circle.exp φ * z : ℂ).im] := by
  exact meridianBandCircleMap_val j r (Circle.exp φ * z)

private theorem circle_exp_pi_val : (Circle.exp Real.pi : ℂ) = -1 := by
  rw [Circle.coe_exp, Complex.exp_pi_mul_I]

private theorem leftLobe_base (isL : Bool) :
    meridianRotatedCircleMap (boundaryLeftIndex isL) unitMeridianRadius 0 1 = boundaryMidPoint isL := by
  apply Subtype.ext
  rw [meridianRotatedCircleMap_val, boundaryMidPoint_val, boundaryLeft_cutY]
  simp [unitMeridianRadius]
private theorem rightLobe_base (isL : Bool) :
    meridianRotatedCircleMap (boundaryRightIndex isL) unitMeridianRadius Real.pi 1 = boundaryMidPoint isL := by
  apply Subtype.ext
  rw [meridianRotatedCircleMap_val, boundaryMidPoint_val, boundaryRight_cutY]
  simp [unitMeridianRadius]

/-- The actual positive left/right unit lobes have the same nonpuncture midpoint. -/
def boundaryLeftLobe (isL : Bool) : Path (boundaryMidPoint isL) (boundaryMidPoint isL) :=
  (CircleFundamentalGroup.positiveLoop.map
    (meridianRotatedCircleMap (boundaryLeftIndex isL) unitMeridianRadius 0).continuous).cast
      (leftLobe_base isL).symm (leftLobe_base isL).symm
def boundaryRightLobe (isL : Bool) : Path (boundaryMidPoint isL) (boundaryMidPoint isL) :=
  (CircleFundamentalGroup.positiveLoop.map
    (meridianRotatedCircleMap (boundaryRightIndex isL) unitMeridianRadius Real.pi).continuous).cast
      (rightLobe_base isL).symm (rightLobe_base isL).symm

private theorem twoLobe_left_val (a : ℝ) (ha : a = 0 ∨ a = -2) (z : Circle) (hz : (z : ℂ).re ≤ 0) :
    (twoLobeCircleMap a ha 1 z).val = ![a - 1 - ((z : ℂ) ^ 2).re, -((z : ℂ) ^ 2).im] := by
  rw [twoLobe_end_val, abs_of_nonpos hz]
  have hunit := Circle.normSq_coe z
  simp only [Complex.normSq_apply] at hunit
  ext k
  fin_cases k
  · change a + 2 * (-(z : ℂ).re) * (z : ℂ).re = a - 1 - ((z : ℂ) ^ 2).re
    rw [pow_two, Complex.mul_re]
    nlinarith only [hunit]
  · change 2 * (-(z : ℂ).re) * (z : ℂ).im = -((z : ℂ) ^ 2).im
    rw [pow_two, Complex.mul_im]
    ring
private theorem twoLobe_right_val (a : ℝ) (ha : a = 0 ∨ a = -2) (z : Circle) (hz : 0 ≤ (z : ℂ).re) :
    (twoLobeCircleMap a ha 1 z).val = ![a + 1 + ((z : ℂ) ^ 2).re, ((z : ℂ) ^ 2).im] := by
  rw [twoLobe_end_val, abs_of_nonneg hz]
  have hunit := Circle.normSq_coe z
  simp only [Complex.normSq_apply] at hunit
  ext k
  fin_cases k
  · change a + 2 * (z : ℂ).re * (z : ℂ).re = a + 1 + ((z : ℂ) ^ 2).re
    rw [pow_two, Complex.mul_re]
    nlinarith only [hunit]
  · change 2 * (z : ℂ).re * (z : ℂ).im = ((z : ℂ) ^ 2).im
    rw [pow_two, Complex.mul_im]
    ring

private theorem boundaryTopPositiveLoop_val (t : unitInterval) :
    (boundaryTopPositiveLoop t : ℂ) = Complex.I * (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ) := by
  change (boundaryTopUnit * Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ) = _
  rw [boundaryTopUnit_val]
private theorem boundaryTopPositiveLoop_re (t : unitInterval) :
    (boundaryTopPositiveLoop t : ℂ).re = -Real.sin (2 * Real.pi * (t : ℝ)) := by
  rw [boundaryTopPositiveLoop_val]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, circle_exp_im]
private theorem boundaryTopPositiveLoop_square (t : unitInterval) :
    (boundaryTopPositiveLoop t : ℂ) ^ 2 = -(Circle.exp (4 * Real.pi * (t : ℝ)) : ℂ) := by
  have he : Circle.exp (4 * Real.pi * (t : ℝ)) = Circle.exp (2 * Real.pi * (t : ℝ)) ^ 2 := by
    rw [show 4 * Real.pi * (t : ℝ) = (2 : ℕ) * (2 * Real.pi * (t : ℝ)) by push_cast; ring]
    exact Circle.exp_natCast_mul _ 2
  rw [boundaryTopPositiveLoop_val, mul_pow, Complex.I_sq, he, Circle.coe_pow]
  ring

private theorem boundaryTopPositiveLoop_left (t : unitInterval) (ht : (t : ℝ) ≤ 1 / 2) :
    (boundaryTopPositiveLoop t : ℂ).re ≤ 0 := by
  rw [boundaryTopPositiveLoop_re]
  apply neg_nonpos.mpr
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · exact mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) t.property.1
  · nlinarith [Real.pi_pos]
private theorem boundaryTopPositiveLoop_right (t : unitInterval) (ht : 1 / 2 ≤ (t : ℝ)) :
    0 ≤ (boundaryTopPositiveLoop t : ℂ).re := by
  rw [boundaryTopPositiveLoop_re, ← Real.sin_sub_two_pi (2 * Real.pi * (t : ℝ))]
  apply neg_nonneg.mpr
  apply Real.sin_nonpos_of_nonpos_of_neg_pi_le
  · nlinarith [t.property.2, Real.pi_pos]
  · nlinarith [Real.pi_pos]

/-- Literal two-half parameterization, before any fundamental-group calculation. -/
theorem tangentBoundaryTopLoop_eq_lobes (isL : Bool) :
    tangentBoundaryTopLoop (boundaryCenter isL) (boundaryCenter_allowed isL) =
      (boundaryLeftLobe isL).trans (boundaryRightLobe isL) := by
  apply Path.ext
  funext t
  apply Subtype.ext
  rw [Path.trans_apply]
  split_ifs with ht
  · change (twoLobeCircleMap (boundaryCenter isL) (boundaryCenter_allowed isL) 1 (boundaryTopPositiveLoop t)).val =
      (meridianRotatedCircleMap (boundaryLeftIndex isL) unitMeridianRadius 0
        (Circle.exp (2 * Real.pi * (2 * (t : ℝ))))).val
    rw [twoLobe_left_val _ _ _ (boundaryTopPositiveLoop_left t ht), boundaryTopPositiveLoop_square,
      meridianRotatedCircleMap_val, boundaryLeft_cutY]
    simp only [Circle.exp_zero, Circle.coe_one, one_mul, unitMeridianRadius, Complex.neg_re, Complex.neg_im]
    have hp : 2 * Real.pi * (2 * (t : ℝ)) = 4 * Real.pi * (t : ℝ) := by ring
    rw [hp]
    simp
  · have htr : 1 / 2 ≤ (t : ℝ) := le_of_lt (lt_of_not_ge ht)
    change (twoLobeCircleMap (boundaryCenter isL) (boundaryCenter_allowed isL) 1 (boundaryTopPositiveLoop t)).val =
      (meridianRotatedCircleMap (boundaryRightIndex isL) unitMeridianRadius Real.pi
        (Circle.exp (2 * Real.pi * (2 * (t : ℝ) - 1)))).val
    rw [twoLobe_right_val _ _ _ (boundaryTopPositiveLoop_right t htr), boundaryTopPositiveLoop_square,
      meridianRotatedCircleMap_val, boundaryRight_cutY]
    have hp : Circle.exp (2 * Real.pi * (2 * (t : ℝ) - 1)) = Circle.exp (4 * Real.pi * (t : ℝ)) := by
      rw [show 2 * Real.pi * (2 * (t : ℝ) - 1) = 4 * Real.pi * (t : ℝ) - 2 * Real.pi by ring]
      exact Circle.exp_sub_two_pi _
    rw [hp]
    simp [unitMeridianRadius]
private theorem cast_unit_lobe_class (j : Fin 4) (φ : ℝ) (hφ : 0 ≤ φ ∧ φ ≤ Real.pi)
    (b : PuncturedPlane) (hb : meridianRotatedCircleMap j unitMeridianRadius φ 1 = b)
    (w : Path planeBasePoint b) (hw : ∀ t, 0 ≤ (w t).val 1) :
    FundamentalGroup.fromPath ⟦w.trans
      ((((CircleFundamentalGroup.positiveLoop.map (meridianRotatedCircleMap j unitMeridianRadius φ).continuous).cast
        hb.symm hb.symm)).trans w.symm)⟧ = meridianClass j := by
  have hh := unitLobe_class_eq_meridian j φ hφ (w.cast rfl hb) hw
  have he : w.trans
      (((CircleFundamentalGroup.positiveLoop.map (meridianRotatedCircleMap j unitMeridianRadius φ).continuous).cast
        hb.symm hb.symm).trans w.symm) =
      (w.cast rfl hb).trans
        ((CircleFundamentalGroup.positiveLoop.map (meridianRotatedCircleMap j unitMeridianRadius φ).continuous).trans
          (w.cast rfl hb).symm) := by
    apply Path.ext
    funext t
    rfl
  rw [he]
  exact hh

/-- Genuine literal left/right lobes normalize with any proved upper midpoint access. -/
theorem boundaryLeftLobe_class (isL : Bool) (w : Path planeBasePoint (boundaryMidPoint isL))
    (hw : ∀ t, 0 ≤ (w t).val 1) :
    FundamentalGroup.fromPath ⟦w.trans ((boundaryLeftLobe isL).trans w.symm)⟧ =
      meridianClass (boundaryLeftIndex isL) :=
  cast_unit_lobe_class _ 0 ⟨le_rfl, Real.pi_pos.le⟩ _ (leftLobe_base isL) w hw

theorem boundaryRightLobe_class (isL : Bool) (w : Path planeBasePoint (boundaryMidPoint isL))
    (hw : ∀ t, 0 ≤ (w t).val 1) :
    FundamentalGroup.fromPath ⟦w.trans ((boundaryRightLobe isL).trans w.symm)⟧ =
      meridianClass (boundaryRightIndex isL) :=
  cast_unit_lobe_class _ Real.pi ⟨Real.pi_pos.le, le_rfl⟩ _ (rightLobe_base isL) w hw

/-- The boundary product order follows actual Mathlib multiplication, `p*q=q.trans p`. -/
theorem tangentBoundary_class_word (isL : Bool) (w : Path planeBasePoint (boundaryMidPoint isL))
    (hw : ∀ t, 0 ≤ (w t).val 1) :
    FundamentalGroup.fromPath ⟦w.trans
      ((tangentBoundaryTopLoop (boundaryCenter isL) (boundaryCenter_allowed isL)).trans w.symm)⟧ =
      meridianClass (boundaryRightIndex isL) * meridianClass (boundaryLeftIndex isL) := by
  rw [tangentBoundaryTopLoop_eq_lobes]
  rw [← boundaryLeftLobe_class isL w hw, ← boundaryRightLobe_class isL w hw]
  change DisconnectedVanKampen.pathArrow w ≫
      (DisconnectedVanKampen.pathArrow (boundaryLeftLobe isL) ≫ DisconnectedVanKampen.pathArrow (boundaryRightLobe isL)) ≫
        Groupoid.inv (DisconnectedVanKampen.pathArrow w) =
    (DisconnectedVanKampen.pathArrow w ≫ DisconnectedVanKampen.pathArrow (boundaryLeftLobe isL) ≫
      Groupoid.inv (DisconnectedVanKampen.pathArrow w)) ≫
    (DisconnectedVanKampen.pathArrow w ≫ DisconnectedVanKampen.pathArrow (boundaryRightLobe isL) ≫
      Groupoid.inv (DisconnectedVanKampen.pathArrow w))
  simp [Groupoid.inv_eq_inv, Category.assoc]

def boundaryTopPoint (isL : Bool) : PuncturedPlane :=
  twoLobeCircleMap (boundaryCenter isL) (boundaryCenter_allowed isL) 0 boundaryTopUnit
@[simp] theorem boundaryTopPoint_val (isL : Bool) : (boundaryTopPoint isL).val = ![boundaryCenter isL, 2] := by
  rw [boundaryTopPoint, twoLobe_start_val]
  simp

/-- Actual diagonal access from the fixed original `(0,1)` basepoint to the large-circle top. -/
def boundaryTopAccess (isL : Bool) : Path planeBasePoint (boundaryTopPoint isL) where
  toFun t := ⟨![(t : ℝ) * boundaryCenter isL, 1 + (t : ℝ)],
    offAxis_avoids _ _ (ne_of_gt (by linarith [t.property.1]))⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro k
    fin_cases k <;> fun_prop
  source' := by
    apply Subtype.ext
    simp [planeBasePoint]
  target' := by
    apply Subtype.ext
    rw [boundaryTopPoint_val]
    norm_num

theorem boundaryTopAccess_upper (isL : Bool) (t : unitInterval) : 0 ≤ (boundaryTopAccess isL t).val 1 := by
  change 0 ≤ 1 + (t : ℝ)
  linarith [t.property.1]

def boundaryMidAccess (isL : Bool) : Path planeBasePoint (boundaryMidPoint isL) :=
  (boundaryTopAccess isL).trans ((twoLobeHomotopy (boundaryCenter isL) (boundaryCenter_allowed isL)).evalAt boundaryTopUnit)

theorem boundaryMidAccess_upper (isL : Bool) (t : unitInterval) : 0 ≤ (boundaryMidAccess isL t).val 1 := by
  unfold boundaryMidAccess
  rw [Path.trans_apply]
  split_ifs
  · exact boundaryTopAccess_upper isL _
  · rw [twoLobe_top_trace_val]
    simp only [Matrix.cons_val_one]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (by linarith [t.property.2]))

/-- Actual canonical boundary circle class, drawn with its genuine upper access. -/
def boundaryCircleClass (isL : Bool) : PlaneGroup :=
  FundamentalGroup.fromPath ⟦(boundaryTopAccess isL).trans
    ((outerBoundaryTopLoop (boundaryCenter isL) (boundaryCenter_allowed isL)).trans (boundaryTopAccess isL).symm)⟧

/-- Actual two-hole boundary is the exact old-meridian word; no conjugator field is assumed. -/
theorem boundaryCircleClass_word (isL : Bool) :
    boundaryCircleClass isL = meridianClass (boundaryRightIndex isL) * meridianClass (boundaryLeftIndex isL) := by
  unfold boundaryCircleClass outerBoundaryTopLoop
  rw [whiskered_motion_loop_class (twoLobeHomotopy (boundaryCenter isL) (boundaryCenter_allowed isL))
    boundaryTopPositiveLoop (boundaryTopAccess isL)]
  exact tangentBoundary_class_word isL (boundaryMidAccess isL) (boundaryMidAccess_upper isL)

@[simp] theorem kBoundaryCircleClass_word : boundaryCircleClass false = meridianClass 0 * meridianClass 1 :=
  boundaryCircleClass_word false
@[simp] theorem lBoundaryCircleClass_word : boundaryCircleClass true = meridianClass 1 * meridianClass 2 :=
  boundaryCircleClass_word true

/-- Actual fixed-radius circle with its explicitly varied phase. -/
def boundaryRotatedCircleMap (isL : Bool) (φ : ℝ) : C(Circle, PuncturedPlane) :=
  (twoLobeCircleMap (boundaryCenter isL) (boundaryCenter_allowed isL) 0).comp (circleRotation φ)

def boundaryCircleRotationMotion (isL : Bool) (φ ψ : ℝ) :
    (boundaryRotatedCircleMap isL φ).Homotopy (boundaryRotatedCircleMap isL ψ) where
  toFun tp := twoLobeCircleMap (boundaryCenter isL) (boundaryCenter_allowed isL) 0
    (Circle.exp ((1 - (tp.1 : ℝ)) * φ + (tp.1 : ℝ) * ψ) * tp.2)
  continuous_toFun := by
    apply (twoLobeCircleMap (boundaryCenter isL) (boundaryCenter_allowed isL) 0).continuous.comp
    apply Continuous.mul
    · apply Circle.exp.continuous.comp
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
    · exact continuous_snd
  map_zero_left z := by simp [boundaryRotatedCircleMap, circleRotation]
  map_one_left z := by simp [boundaryRotatedCircleMap, circleRotation]

private theorem boundaryCircleRotation_trace_upper (isL : Bool) (φ : ℝ) (hφ : 0 ≤ φ ∧ φ ≤ Real.pi)
    (t : unitInterval) :
    0 ≤ ((boundaryCircleRotationMotion isL φ (Real.pi / 2)).evalAt (1 : Circle) t).val 1 := by
  change 0 ≤ (twoLobeCircleMap (boundaryCenter isL) (boundaryCenter_allowed isL) 0
    (Circle.exp ((1 - (t : ℝ)) * φ + (t : ℝ) * (Real.pi / 2)) * 1)).val 1
  rw [mul_one, twoLobe_start_val]
  simp only [Matrix.cons_val_one, circle_exp_im]
  apply mul_nonneg (by norm_num)
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) hφ.1)
      (mul_nonneg t.property.1 (by positivity))
  · calc
      (1 - (t : ℝ)) * φ + (t : ℝ) * (Real.pi / 2) ≤
        (1 - (t : ℝ)) * Real.pi + (t : ℝ) * Real.pi :=
          add_le_add (mul_le_mul_of_nonneg_left hφ.2 (sub_nonneg.mpr t.property.2))
            (mul_le_mul_of_nonneg_left (by linarith [Real.pi_pos]) t.property.1)
      _ = Real.pi := by ring

private theorem boundaryRotatedCircleMap_top_base (isL : Bool) :
    boundaryRotatedCircleMap isL (Real.pi / 2) 1 = boundaryTopPoint isL := by
  change twoLobeCircleMap (boundaryCenter isL) (boundaryCenter_allowed isL) 0
    (Circle.exp (Real.pi / 2) * 1) = _
  rw [mul_one]
  rfl

private theorem boundaryTopRotated_whisker_class (isL : Bool)
    (w : Path planeBasePoint (boundaryRotatedCircleMap isL (Real.pi / 2) 1))
    (hw : ∀ t, 0 ≤ (w t).val 1) :
    FundamentalGroup.fromPath ⟦w.trans
      ((CircleFundamentalGroup.positiveLoop.map (boundaryRotatedCircleMap isL (Real.pi / 2)).continuous).trans w.symm)⟧ =
      boundaryCircleClass isL := by
  let wt : Path planeBasePoint (boundaryTopPoint isL) :=
    w.cast rfl (boundaryRotatedCircleMap_top_base isL).symm
  have he : w.trans
      ((CircleFundamentalGroup.positiveLoop.map (boundaryRotatedCircleMap isL (Real.pi / 2)).continuous).trans w.symm) =
      wt.trans ((outerBoundaryTopLoop (boundaryCenter isL) (boundaryCenter_allowed isL)).trans wt.symm) := by
    apply Path.ext
    funext t
    rfl
  rw [he]
  have ha := KnotHolonomy.Topology.CollinearPuncturesUpperHalfPlane.upperPaths_class_eq wt
    (boundaryTopAccess isL) hw (boundaryTopAccess_upper isL)
  change DisconnectedVanKampen.pathArrow wt = DisconnectedVanKampen.pathArrow (boundaryTopAccess isL) at ha
  change DisconnectedVanKampen.pathArrow wt ≫
      DisconnectedVanKampen.pathArrow (outerBoundaryTopLoop (boundaryCenter isL) (boundaryCenter_allowed isL)) ≫
        Groupoid.inv (DisconnectedVanKampen.pathArrow wt) =
    DisconnectedVanKampen.pathArrow (boundaryTopAccess isL) ≫
      DisconnectedVanKampen.pathArrow (outerBoundaryTopLoop (boundaryCenter isL) (boundaryCenter_allowed isL)) ≫
        Groupoid.inv (DisconnectedVanKampen.pathArrow (boundaryTopAccess isL))
  rw [ha]

/-- Any genuinely upper gate angle/access determines the exact canonical actual boundary word. -/
theorem boundaryGate_class_word (isL : Bool) (φ : ℝ) (hφ : 0 ≤ φ ∧ φ ≤ Real.pi)
    (w : Path planeBasePoint (boundaryRotatedCircleMap isL φ 1)) (hw : ∀ t, 0 ≤ (w t).val 1) :
    FundamentalGroup.fromPath ⟦w.trans
      ((CircleFundamentalGroup.positiveLoop.map (boundaryRotatedCircleMap isL φ).continuous).trans w.symm)⟧ =
      meridianClass (boundaryRightIndex isL) * meridianClass (boundaryLeftIndex isL) := by
  rw [whiskered_motion_loop_class (boundaryCircleRotationMotion isL φ (Real.pi / 2))
    CircleFundamentalGroup.positiveLoop w]
  rw [boundaryTopRotated_whisker_class]
  · exact boundaryCircleClass_word isL
  · intro t
    rw [Path.trans_apply]
    split_ifs
    · exact hw _
    · exact boundaryCircleRotation_trace_upper isL φ hφ _

private theorem boundaryGate_cast_class_word (isL : Bool) (φ : ℝ) (hφ : 0 ≤ φ ∧ φ ≤ Real.pi)
    (b : PuncturedPlane) (hb : boundaryRotatedCircleMap isL φ 1 = b)
    (w : Path planeBasePoint b) (hw : ∀ t, 0 ≤ (w t).val 1) :
    FundamentalGroup.fromPath ⟦w.trans
      (((CircleFundamentalGroup.positiveLoop.map (boundaryRotatedCircleMap isL φ).continuous).cast
        hb.symm hb.symm).trans w.symm)⟧ =
      meridianClass (boundaryRightIndex isL) * meridianClass (boundaryLeftIndex isL) := by
  have hh := boundaryGate_class_word isL φ hφ (w.cast rfl hb) hw
  have he : w.trans
      (((CircleFundamentalGroup.positiveLoop.map (boundaryRotatedCircleMap isL φ).continuous).cast
        hb.symm hb.symm).trans w.symm) =
      (w.cast rfl hb).trans
        ((CircleFundamentalGroup.positiveLoop.map (boundaryRotatedCircleMap isL φ).continuous).trans (w.cast rfl hb).symm) := by
    apply Path.ext
    funext t
    rfl
  rw [he]
  exact hh

/-- The actual K gate circle includes as the literal radius2 circle at its principal gate angle. -/
theorem kGateCircle_inclusion (j : Fin 4) (hj : j = 2 ∨ j = 3) (z : Circle) :
    kAnnulusInclusion (kGateCircleMap j hj z) = boundaryRotatedCircleMap false (kCrossingArg j hj 0) z := by
  apply Subtype.ext
  change (annulusCircleMap 0 2 (5 / 2) (by norm_num) kRadiusTwo
    (annulusRadialMap 0 2 (5 / 2) (by norm_num) (kAnnulusStart j hj) * z)).val.val =
      (twoLobeCircleMap 0 (boundaryCenter_allowed false) 0 (Circle.exp (kCrossingArg j hj 0) * z)).val
  rw [annulusCircle_val, twoLobe_start_val, ← kCrossingArg_start_radial]
  rfl

private theorem kGateAngle_upper (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    0 ≤ kCrossingArg j hj 0 ∧ kCrossingArg j hj 0 ≤ Real.pi := by
  constructor
  · exact Complex.arg_nonneg_iff.mpr (by rw [kCrossingComplex_im]; norm_num)
  · exact Complex.arg_le_pi _

private theorem kBoundaryGate_base (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    boundaryRotatedCircleMap false (kCrossingArg j hj 0) 1 = upperWhisker j (kEntryTime j hj) := by
  rw [← kGateCircle_inclusion, kGateCircleMap_base]
  rfl

/-- Both actual K inner gate whiskers yield the same exact old-meridian boundary product. -/
theorem kOriginalGatePositiveClass_word (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    kOriginalGatePositiveClass j hj = meridianClass 0 * meridianClass 1 := by
  have hc := boundaryGate_cast_class_word false (kCrossingArg j hj 0) (kGateAngle_upper j hj)
    _ (kBoundaryGate_base j hj) (kBeforeAnnulus j hj) (fun t => by norm_num [kBeforeAnnulus, pathPrefix, pathSlice, upperWhisker])
  change _ = meridianClass 0 * meridianClass 1 at hc
  rw [← hc]
  change kGateTransport j hj (kGatePositiveClass j hj) = _
  rw [kGateTransport_apply, FundamentalGroup.mapOfEq_apply]
  unfold kGatePositiveClass kGateCircleHom
  rw [FundamentalGroup.mapOfEq_apply]
  change Path.Homotopic.Quotient.mk
      ((kBeforeAnnulus j hj).trans
        (((((CircleFundamentalGroup.positiveLoop.map (kGateCircleMap j hj).continuous).cast
          (kGateCircleMap_base j hj).symm (kGateCircleMap_base j hj).symm).map kAnnulusInclusion.continuous).cast rfl rfl).trans
            (kBeforeAnnulus j hj).symm)) = _
  apply congrArg Path.Homotopic.Quotient.mk
  apply Path.ext
  funext t
  simp only [Path.trans_apply, Path.map_coe, Path.cast_coe, Path.symm_apply, Function.comp_apply]
  split_ifs <;> simp only [kGateCircle_inclusion]

/-- Exact original full K action on the two outer old meridians. -/
theorem kPlaneGroupEquiv_meridian_word (m : ℕ) (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    kPlaneGroupEquiv m (meridianClass j) =
      (meridianClass 0 * meridianClass 1) ^ (m : ℤ) * meridianClass j *
        (meridianClass 0 * meridianClass 1) ^ (-(m : ℤ)) := by
  rw [kPlaneGroupEquiv_meridian_actual_gatePower m j hj, kOriginalGatePositiveClass_word]
private def twoSplitTime (u : unitInterval) : Path (0 : unitInterval) 1 :=
  (timeSegment 0 u).trans (timeSegment u 1)
private theorem prefix_suffix_homotopic {X : Type*} [TopologicalSpace X] {a b : X}
    (p : Path a b) (u : unitInterval) : p.Homotopic ((pathPrefix p u).trans (pathSuffix p u)) := by
  have he : (pathPrefix p u).trans (pathSuffix p u) =
      p.reparam (twoSplitTime u) (twoSplitTime u).continuous (twoSplitTime u).source (twoSplitTime u).target := by
    symm
    change ((twoSplitTime u).map p.continuous).cast p.source.symm p.target.symm = _
    unfold twoSplitTime
    rw [Path.map_trans]
    apply Path.ext
    rfl
  rw [he]
  exact ⟨Path.Homotopy.reparam p (twoSplitTime u) (twoSplitTime u).continuous (twoSplitTime u).source (twoSplitTime u).target⟩

def lAccessIndex : Bool → Fin 4 | false => 1 | true => 2
def lBeforeAnnulus (q : Bool) : Path planeBasePoint (lCrossingSource q) :=
  match q with
  | false => pathPrefix (upperWhisker 1) (lUpperOuterTime 1 (Or.inl rfl))
  | true => pathPrefix (upperWhisker 2) (lUpperOuterTime 2 (Or.inr rfl))
def lAfterAnnulus (q : Bool) : Path (lCrossingTarget q) (meridianPoint (lAccessIndex q)) :=
  match q with
  | false => pathSuffix (downWhisker 1) lDownEntryTime
  | true => (pathSuffix (upperWhisker 2) lUpperInnerTime).trans (downWhisker 2)

private theorem lOriginalAccess_split_arrow (q : Bool) :
    DisconnectedVanKampen.pathArrow (baseWhisker (lAccessIndex q)) =
      DisconnectedVanKampen.pathArrow (lBeforeAnnulus q) ≫
        DisconnectedVanKampen.pathArrow (lOriginalCrossing q) ≫ DisconnectedVanKampen.pathArrow (lAfterAnnulus q) := by
  cases q
  · have hu : DisconnectedVanKampen.pathArrow (upperWhisker 1) =
        DisconnectedVanKampen.pathArrow (pathPrefix (upperWhisker 1) (lUpperOuterTime 1 (Or.inl rfl))) ≫
          DisconnectedVanKampen.pathArrow (pathSuffix (upperWhisker 1) (lUpperOuterTime 1 (Or.inl rfl))) :=
      Quotient.sound (prefix_suffix_homotopic _ _)
    have hd : DisconnectedVanKampen.pathArrow (downWhisker 1) =
        DisconnectedVanKampen.pathArrow (pathPrefix (downWhisker 1) lDownEntryTime) ≫
          DisconnectedVanKampen.pathArrow (pathSuffix (downWhisker 1) lDownEntryTime) :=
      Quotient.sound (prefix_suffix_homotopic _ _)
    change DisconnectedVanKampen.pathArrow (upperWhisker 1) ≫ DisconnectedVanKampen.pathArrow (downWhisker 1) = _
    have hC : DisconnectedVanKampen.pathArrow (lOriginalCrossing false) =
        DisconnectedVanKampen.pathArrow (pathSuffix (upperWhisker 1) (lUpperOuterTime 1 (Or.inl rfl))) ≫
          DisconnectedVanKampen.pathArrow (pathPrefix (downWhisker 1) lDownEntryTime) :=
      Path.Homotopic.Quotient.mk_trans _ _
    rw [hu, hd, hC]
    simp only [lBeforeAnnulus, lAfterAnnulus, Category.assoc]
  · have hs : (upperWhisker 2).Homotopic
        (splitPath (upperWhisker 2) (lUpperOuterTime 2 (Or.inr rfl)) lUpperInnerTime) := by
      rw [splitPath_eq_reparam]
      exact ⟨Path.Homotopy.reparam _ _ (splitTime _ _).continuous (splitTime _ _).source (splitTime _ _).target⟩
    have hu : DisconnectedVanKampen.pathArrow (upperWhisker 2) =
        DisconnectedVanKampen.pathArrow (pathPrefix (upperWhisker 2) (lUpperOuterTime 2 (Or.inr rfl))) ≫
          DisconnectedVanKampen.pathArrow (lAcrossAnnulusTwo) ≫
            DisconnectedVanKampen.pathArrow (pathSuffix (upperWhisker 2) lUpperInnerTime) := Quotient.sound hs
    change DisconnectedVanKampen.pathArrow (upperWhisker 2) ≫ DisconnectedVanKampen.pathArrow (downWhisker 2) = _
    rw [hu]
    change (DisconnectedVanKampen.pathArrow (pathPrefix (upperWhisker 2) (lUpperOuterTime 2 (Or.inr rfl))) ≫
      DisconnectedVanKampen.pathArrow lAcrossAnnulusTwo ≫ DisconnectedVanKampen.pathArrow (pathSuffix (upperWhisker 2) lUpperInnerTime)) ≫
        DisconnectedVanKampen.pathArrow (downWhisker 2) =
      DisconnectedVanKampen.pathArrow (pathPrefix (upperWhisker 2) (lUpperOuterTime 2 (Or.inr rfl))) ≫
        DisconnectedVanKampen.pathArrow lAcrossAnnulusTwo ≫
          (DisconnectedVanKampen.pathArrow (pathSuffix (upperWhisker 2) lUpperInnerTime) ≫ DisconnectedVanKampen.pathArrow (downWhisker 2))
    simp only [Category.assoc]

private theorem lOriginalAccess_split (q : Bool) :
    (baseWhisker (lAccessIndex q)).Homotopic
      ((lBeforeAnnulus q).trans ((lOriginalCrossing q).trans (lAfterAnnulus q))) := by
  apply Path.Homotopic.Quotient.eq.mp
  change DisconnectedVanKampen.pathArrow (baseWhisker (lAccessIndex q)) =
    DisconnectedVanKampen.pathArrow (lBeforeAnnulus q) ≫
      (DisconnectedVanKampen.pathArrow (lOriginalCrossing q) ≫ DisconnectedVanKampen.pathArrow (lAfterAnnulus q))
  simpa only [Category.assoc] using lOriginalAccess_split_arrow q

private theorem lUpper_before_outer_radius (j : Fin 4) (hj : j = 1 ∨ j = 2) (u : unitInterval)
    (hu : u ≤ lUpperOuterTime j hj) :
    4 ≤ ((upperWhisker j u).val 0 + 2) ^ 2 + (upperWhisker j u).val 1 ^ 2 := by
  have ht : (u : ℝ) ≤ lUpperOuterReal j := hu
  have hs0 := Real.sqrt_nonneg (3 : ℝ)
  have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rcases hj with rfl | rfl
  · norm_num [lUpperOuterReal, accessOffset, cutY, meridianRadius] at ht
    have hx : Real.sqrt 3 ≤ 2 - (3 / 4) * (u : ℝ) := by linarith only [ht]
    have hsq := (sq_le_sq₀ hs0 (hs0.trans hx)).2 hx
    norm_num [upperWhisker, cutY, meridianRadius]
    nlinarith only [hsq, hs2]
  · norm_num [lUpperOuterReal, accessOffset, cutY, meridianRadius] at ht
    have hx : Real.sqrt 3 ≤ 2 - (11 / 4) * (u : ℝ) := by linarith only [ht]
    have hsq := (sq_le_sq₀ hs0 (hs0.trans hx)).2 hx
    norm_num [upperWhisker, cutY, meridianRadius]
    nlinarith only [hsq, hs2]

private theorem lTwoUpper_after_inner_radius (u : unitInterval) (hu : lUpperInnerTime ≤ u) :
    ((upperWhisker 2 u).val 0 + 2) ^ 2 + (upperWhisker 2 u).val 1 ^ 2 ≤ 9 / 4 := by
  have ht : lUpperInnerReal ≤ (u : ℝ) := hu
  norm_num [lUpperInnerReal] at ht
  have hs0 := Real.sqrt_nonneg (5 : ℝ)
  have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hx : -(Real.sqrt 5 / 2) ≤ 2 - (11 / 4) * (u : ℝ) ∧
      2 - (11 / 4) * (u : ℝ) ≤ Real.sqrt 5 / 2 := by
    constructor <;> nlinarith [u.property.2]
  have hab : |2 - (11 / 4) * (u : ℝ)| ≤ Real.sqrt 5 / 2 := abs_le.mpr hx
  have hsq := (sq_le_sq₀ (abs_nonneg _) (div_nonneg hs0 (by norm_num))).2 hab
  rw [sq_abs] at hsq
  norm_num [upperWhisker, cutY, meridianRadius]
  nlinarith only [hsq, hs2]

private theorem lOneDown_after_inner_radius (u : unitInterval) (hu : lDownEntryTime ≤ u) :
    ((downWhisker 1 u).val 0 + 2) ^ 2 + (downWhisker 1 u).val 1 ^ 2 ≤ 9 / 4 := by
  have ht : 1 - Real.sqrt 11 / 4 ≤ (u : ℝ) := hu
  have hy : 1 - (u : ℝ) ≤ Real.sqrt 11 / 4 := by linarith only [ht]
  have hsq := (sq_le_sq₀ (sub_nonneg.mpr u.property.2) (by positivity)).2 hy
  have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ 11 by norm_num)
  norm_num [downWhisker, cutY, meridianRadius]
  nlinarith only [hsq, hs2]

private theorem lBeforeAnnulus_fixed (m : ℕ) (q : Bool) (t : unitInterval) :
    lPlaneUntwist m (lBeforeAnnulus q t) = lBeforeAnnulus q t := by
  apply Subtype.ext
  apply lBoundary_outer_fixed
  cases q
  · exact lUpper_before_outer_radius 1 (Or.inl rfl) _
      (timeSegment_bounds 0 (lUpperOuterTime 1 (Or.inl rfl)) t (lUpperOuterTime 1 (Or.inl rfl)).property.1).2
  · exact lUpper_before_outer_radius 2 (Or.inr rfl) _
      (timeSegment_bounds 0 (lUpperOuterTime 2 (Or.inr rfl)) t (lUpperOuterTime 2 (Or.inr rfl)).property.1).2

private theorem lAfterAnnulus_fixed (m : ℕ) (q : Bool) (t : unitInterval) :
    lPlaneUntwist m (lAfterAnnulus q t) = lAfterAnnulus q t := by
  have hr : ((lAfterAnnulus q t).val 0 + 2) ^ 2 + (lAfterAnnulus q t).val 1 ^ 2 ≤ 9 / 4 := by
    cases q
    · exact lOneDown_after_inner_radius _ (timeSegment_bounds lDownEntryTime 1 t lDownEntryTime.property.2).1
    · change (( ((pathSuffix (upperWhisker 2) lUpperInnerTime).trans (downWhisker 2)) t).val 0 + 2) ^ 2 +
        (((pathSuffix (upperWhisker 2) lUpperInnerTime).trans (downWhisker 2)) t).val 1 ^ 2 ≤ 9 / 4
      rw [Path.trans_apply]
      split_ifs
      · exact lTwoUpper_after_inner_radius _ (timeSegment_bounds lUpperInnerTime 1 _ lUpperInnerTime.property.2).1
      · exact lDownWhisker_two_inner_radius _
  apply Subtype.ext
  exact lBoundary_inner_fixed m _ hr

private theorem lCrossingSource_fixed (m : ℕ) (q : Bool) : lPlaneUntwist m (lCrossingSource q) = lCrossingSource q := by
  simpa only [Path.target] using lBeforeAnnulus_fixed m q 1
private theorem lCrossingTarget_fixed (m : ℕ) (q : Bool) : lPlaneUntwist m (lCrossingTarget q) = lCrossingTarget q := by
  simpa only [Path.source] using lAfterAnnulus_fixed m q 0
private theorem lMeridianPoint_fixed (m : ℕ) (j : Fin 4) : lPlaneUntwist m (meridianPoint j) = meridianPoint j := by
  simpa only [meridianPoint] using lPlaneUntwist_circleAround m j 1

private def lMappedCrossing (m : ℕ) (q : Bool) : Path (lCrossingSource q) (lCrossingTarget q) :=
  mappedFixedEndpoints (lPlaneUntwist m : C(PuncturedPlane, PuncturedPlane)) (lOriginalCrossing q)
    (lCrossingSource_fixed m q) (lCrossingTarget_fixed m q)

private theorem lMappedAccess_split_arrow (m : ℕ) (q : Bool) :
    DisconnectedVanKampen.pathArrow (lMappedAccess m (lAccessIndex q)) =
      DisconnectedVanKampen.pathArrow (lBeforeAnnulus q) ≫
        DisconnectedVanKampen.pathArrow (lMappedCrossing m q) ≫ DisconnectedVanKampen.pathArrow (lAfterAnnulus q) := by
  let f : C(PuncturedPlane, PuncturedPlane) := lPlaneUntwist m
  have hP : mappedFixedEndpoints f (lBeforeAnnulus q) (lPlaneUntwist_basePoint m) (lCrossingSource_fixed m q) =
      lBeforeAnnulus q := by
    apply Path.ext
    funext t
    exact lBeforeAnnulus_fixed m q t
  have hT : mappedFixedEndpoints f (lAfterAnnulus q) (lCrossingTarget_fixed m q) (lMeridianPoint_fixed m (lAccessIndex q)) =
      lAfterAnnulus q := by
    apply Path.ext
    funext t
    exact lAfterAnnulus_fixed m q t
  have hh := (lOriginalAccess_split q).map f
  have hc := hh.pathCast (lPlaneUntwist_basePoint m).symm (lMeridianPoint_fixed m (lAccessIndex q)).symm
  change (lMappedAccess m (lAccessIndex q)).Homotopic
    (mappedFixedEndpoints f ((lBeforeAnnulus q).trans ((lOriginalCrossing q).trans (lAfterAnnulus q)))
      (lPlaneUntwist_basePoint m) (lMeridianPoint_fixed m (lAccessIndex q))) at hc
  rw [mappedFixedEndpoints_trans f _ _ (lPlaneUntwist_basePoint m) (lCrossingSource_fixed m q)
    (lMeridianPoint_fixed m (lAccessIndex q))] at hc
  rw [mappedFixedEndpoints_trans f _ _ (lCrossingSource_fixed m q) (lCrossingTarget_fixed m q)
    (lMeridianPoint_fixed m (lAccessIndex q))] at hc
  rw [hP, hT] at hc
  have hq : DisconnectedVanKampen.pathArrow (lMappedAccess m (lAccessIndex q)) =
      DisconnectedVanKampen.pathArrow (lBeforeAnnulus q) ≫
        (DisconnectedVanKampen.pathArrow (lMappedCrossing m q) ≫ DisconnectedVanKampen.pathArrow (lAfterAnnulus q)) := Quotient.sound hc
  simpa only [Category.assoc] using hq

/-- Actual annular endpoint inclusion equals the literal original crossing source. -/
theorem lAnnulusStart_inclusion (q : Bool) : lAnnulusInclusion (lAnnulusStart q) = lCrossingSource q := by
  apply Subtype.ext
  exact congrArg Subtype.val (lOriginalCrossing q).source

/-- Actual annular loop includes as the actual rotated crossing followed by its original reverse. -/
theorem lAnnulusDifference_inclusion (m : ℕ) (q : Bool) :
    ((lAnnulusDifferenceLoop m q).map lAnnulusInclusion.continuous).cast
      (lAnnulusStart_inclusion q).symm (lAnnulusStart_inclusion q).symm =
        (lMappedCrossing m q).trans (lOriginalCrossing q).symm := by
  apply Path.ext
  funext t
  change lAnnulusInclusion (lAnnulusDifferenceLoop m q t) = ((lMappedCrossing m q).trans (lOriginalCrossing q).symm) t
  unfold lAnnulusDifferenceLoop
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs <;> rfl

/-- Actual inclusion with the exact original outer-prefix whisker, including the non-definitional source equality. -/
def lGateTransport (q : Bool) : FundamentalGroup LAnnulus (lAnnulusStart q) →* PlaneGroup :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath (lBeforeAnnulus q).symm).toMonoidHom.comp
    (FundamentalGroup.mapOfEq lAnnulusInclusion (lAnnulusStart_inclusion q))
private theorem lGateTransport_apply (q : Bool) (r : FundamentalGroup LAnnulus (lAnnulusStart q)) :
    lGateTransport q r = DisconnectedVanKampen.pathArrow (lBeforeAnnulus q) ≫
      (FundamentalGroup.mapOfEq lAnnulusInclusion (lAnnulusStart_inclusion q) r) ≫
        Groupoid.inv (DisconnectedVanKampen.pathArrow (lBeforeAnnulus q)) := by
  change Groupoid.inv (Groupoid.inv (DisconnectedVanKampen.pathArrow (lBeforeAnnulus q))) ≫
    (FundamentalGroup.mapOfEq lAnnulusInclusion (lAnnulusStart_inclusion q) r) ≫
      Groupoid.inv (DisconnectedVanKampen.pathArrow (lBeforeAnnulus q)) = _
  simp

/-- Actual whole original L access reduces by actual fixed prefix/tail cancellation. -/
theorem lAccessDifferenceClass_eq_annularTransport (m : ℕ) (q : Bool) :
    lAccessDifferenceClass m (lAccessIndex q) =
      lGateTransport q (FundamentalGroup.fromPath ⟦lAnnulusDifferenceLoop m q⟧) := by
  rw [lGateTransport_apply, FundamentalGroup.mapOfEq_apply]
  change (DisconnectedVanKampen.pathArrow (lMappedAccess m (lAccessIndex q)) ≫
    Groupoid.inv (DisconnectedVanKampen.pathArrow (baseWhisker (lAccessIndex q)))) =
      DisconnectedVanKampen.pathArrow (lBeforeAnnulus q) ≫
        DisconnectedVanKampen.pathArrow (((lAnnulusDifferenceLoop m q).map lAnnulusInclusion.continuous).cast
          (lAnnulusStart_inclusion q).symm (lAnnulusStart_inclusion q).symm) ≫
            Groupoid.inv (DisconnectedVanKampen.pathArrow (lBeforeAnnulus q))
  rw [lAnnulusDifference_inclusion, lMappedAccess_split_arrow m q, lOriginalAccess_split_arrow q]
  change _ = DisconnectedVanKampen.pathArrow (lBeforeAnnulus q) ≫
    (DisconnectedVanKampen.pathArrow (lMappedCrossing m q) ≫ Groupoid.inv (DisconnectedVanKampen.pathArrow (lOriginalCrossing q))) ≫
      Groupoid.inv (DisconnectedVanKampen.pathArrow (lBeforeAnnulus q))
  simp [Groupoid.inv_eq_inv, Category.assoc]

def lOriginalGatePositiveClass (q : Bool) : PlaneGroup := lGateTransport q (lGatePositiveClass q)
theorem lAccessDifferenceClass_eq_actual_gatePower (m : ℕ) (q : Bool) :
    lAccessDifferenceClass m (lAccessIndex q) = lOriginalGatePositiveClass q ^ (-(m : ℤ)) := by
  rw [lAccessDifferenceClass_eq_annularTransport, lAnnulusDifferenceClass_eq_gatePower, map_zpow]
  rfl


/-- The actual L gate circle includes as its literal centered radius2 circle. -/
theorem lGateCircle_inclusion (q : Bool) (z : Circle) :
    lAnnulusInclusion (lGateCircleMap q z) = boundaryRotatedCircleMap true (lCrossingArg q 0) z := by
  apply Subtype.ext
  change (annulusCircleMap (-2) (3 / 2) 2 (by norm_num) lRadiusTwo
    (annulusRadialMap (-2) (3 / 2) 2 (by norm_num) (lAnnulusStart q) * z)).val.val =
      (twoLobeCircleMap (-2) (boundaryCenter_allowed true) 0 (Circle.exp (lCrossingArg q 0) * z)).val
  rw [annulusCircle_val, twoLobe_start_val, ← lCrossingArg_start_radial]
  rfl
private theorem lGateAngle_upper (q : Bool) : 0 ≤ lCrossingArg q 0 ∧ lCrossingArg q 0 ≤ Real.pi := by
  constructor
  · exact Complex.arg_nonneg_iff.mpr (lCrossingComplex_im_pos q 0).le
  · exact Complex.arg_le_pi _
private theorem lBoundaryGate_base (q : Bool) :
    boundaryRotatedCircleMap true (lCrossingArg q 0) 1 = lCrossingSource q := by
  rw [← lGateCircle_inclusion, lGateCircleMap_base]
  exact lAnnulusStart_inclusion q

/-- Both actual L outer gate whiskers yield the same exact old-meridian boundary product. -/
theorem lOriginalGatePositiveClass_word (q : Bool) :
    lOriginalGatePositiveClass q = meridianClass 1 * meridianClass 2 := by
  have hu : ∀ t, 0 ≤ (lBeforeAnnulus q t).val 1 := by
    intro t
    cases q <;> norm_num [lBeforeAnnulus, pathPrefix, pathSlice, upperWhisker]
  have hc := boundaryGate_cast_class_word true (lCrossingArg q 0) (lGateAngle_upper q)
    _ (lBoundaryGate_base q) (lBeforeAnnulus q) hu
  change _ = meridianClass 1 * meridianClass 2 at hc
  rw [← hc]
  change lGateTransport q (lGatePositiveClass q) = _
  rw [lGateTransport_apply, FundamentalGroup.mapOfEq_apply]
  unfold lGatePositiveClass lGateCircleHom
  rw [FundamentalGroup.mapOfEq_apply]
  change Path.Homotopic.Quotient.mk
      ((lBeforeAnnulus q).trans
        (((((CircleFundamentalGroup.positiveLoop.map (lGateCircleMap q).continuous).cast
          (lGateCircleMap_base q).symm (lGateCircleMap_base q).symm).map lAnnulusInclusion.continuous).cast
            (lAnnulusStart_inclusion q).symm (lAnnulusStart_inclusion q).symm).trans (lBeforeAnnulus q).symm)) = _
  apply congrArg Path.Homotopic.Quotient.mk
  apply Path.ext
  funext t
  simp only [Path.trans_apply, Path.map_coe, Path.cast_coe, Path.symm_apply, Function.comp_apply]
  split_ifs <;> simp only [lGateCircle_inclusion]

/-- Exact original full L action on the two inner old meridians. -/
theorem lPlaneGroupEquiv_meridian_word (m : ℕ) (q : Bool) :
    lPlaneGroupEquiv m (meridianClass (lAccessIndex q)) =
      (meridianClass 1 * meridianClass 2) ^ (m : ℤ) * meridianClass (lAccessIndex q) *
        (meridianClass 1 * meridianClass 2) ^ (-(m : ℤ)) := by
  rw [lPlaneGroupEquiv_meridian_actual_access, lAccessDifferenceClass_eq_actual_gatePower m q,
    lOriginalGatePositiveClass_word]
  simp only [zpow_neg, inv_inv]

def kMeridianWord (m : ℕ) : Fin 4 → PlaneGroup :=
  ![meridianClass 0, meridianClass 1,
    (meridianClass 0 * meridianClass 1) ^ (m : ℤ) * meridianClass 2 * (meridianClass 0 * meridianClass 1) ^ (-(m : ℤ)),
    (meridianClass 0 * meridianClass 1) ^ (m : ℤ) * meridianClass 3 * (meridianClass 0 * meridianClass 1) ^ (-(m : ℤ))]
def lMeridianWord (m : ℕ) : Fin 4 → PlaneGroup :=
  ![meridianClass 0,
    (meridianClass 1 * meridianClass 2) ^ (m : ℤ) * meridianClass 1 * (meridianClass 1 * meridianClass 2) ^ (-(m : ℤ)),
    (meridianClass 1 * meridianClass 2) ^ (m : ℤ) * meridianClass 2 * (meridianClass 1 * meridianClass 2) ^ (-(m : ℤ)),
    meridianClass 3]

/-- Actual full K action on all four frozen based meridians. -/
theorem kPlaneGroupEquiv_meridian_all (m : ℕ) (j : Fin 4) : kPlaneGroupEquiv m (meridianClass j) = kMeridianWord m j := by
  fin_cases j
  · exact kPlaneGroupEquiv_meridianClass m 0 (Or.inl rfl)
  · exact kPlaneGroupEquiv_meridianClass m 1 (Or.inr rfl)
  · exact kPlaneGroupEquiv_meridian_word m 2 (Or.inl rfl)
  · exact kPlaneGroupEquiv_meridian_word m 3 (Or.inr rfl)
/-- Actual completed-end-normalized full L action on all four frozen based meridians. -/
theorem lPlaneGroupEquiv_meridian_all (m : ℕ) (j : Fin 4) : lPlaneGroupEquiv m (meridianClass j) = lMeridianWord m j := by
  fin_cases j
  · exact lPlaneGroupEquiv_meridianClass m 0 (Or.inl rfl)
  · exact lPlaneGroupEquiv_meridian_word m false
  · exact lPlaneGroupEquiv_meridian_word m true
  · exact lPlaneGroupEquiv_meridianClass m 3 (Or.inr rfl)

private def basedEquivOfEq {Y G : Type*} [TopologicalSpace Y] [Group G]
    {b b' : Y} (h : b = b') (E : FundamentalGroup Y b ≃* G) : FundamentalGroup Y b' ≃* G := by
  rw [← h]
  exact E

private theorem transportedEquiv_mapOfEq {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G]
    {a : X} {b b' : Y} (h : b = b') (E : FundamentalGroup Y b ≃* G)
    (f : C(X, Y)) (hf : f a = b) (r : FundamentalGroup X a) :
    (basedEquivOfEq h E) (FundamentalGroup.mapOfEq f (hf.trans h) r) = E (FundamentalGroup.mapOfEq f hf r) := by
  cases h
  rfl

/-- Native equality transport from actual sharp-cover basepoint to the frozen sharp basepoint. -/
theorem straightLeftFree_meridian (m : ℕ) (j : Fin 4) :
    DoubleTwistSharpCapPi1.leftSharpFrozenBasePi1EquivFree m (straightLeftCutHom m (meridianClass j)) =
      DoubleTwistSharpCapPi1.normalizedCutWord 0 j := by
  change (basedEquivOfEq (DoubleTwistSharpCapOpenCover.basePoint_left m) (DoubleTwistSharpCapPi1.cutPi1EquivFree m 0))
    (FundamentalGroup.mapOfEq (DoubleTwistSharpCapPi1.cutMap m 0)
      ((DoubleTwistSharpCapPi1.cutMap_base m 0).trans (DoubleTwistSharpCapOpenCover.basePoint_left m)) (meridianClass j)) = _
  rw [transportedEquiv_mapOfEq]
  exact DoubleTwistSharpCapPi1.cutPi1EquivFree_cutMeridian m 0 j

theorem straightRightFree_meridian (m : ℕ) (j : Fin 4) :
    DoubleTwistSharpCapPi1.rightSharpFrozenBasePi1EquivFree m (straightRightCutHom m (meridianClass j)) =
      DoubleTwistSharpCapPi1.normalizedCutWord 1 j := by
  change (basedEquivOfEq (DoubleTwistSharpCapOpenCover.basePoint_right m) (DoubleTwistSharpCapPi1.cutPi1EquivFree m 1))
    (FundamentalGroup.mapOfEq (DoubleTwistSharpCapPi1.cutMap m 1)
      ((DoubleTwistSharpCapPi1.cutMap_base m 1).trans (DoubleTwistSharpCapOpenCover.basePoint_right m)) (meridianClass j)) = _
  rw [transportedEquiv_mapOfEq]
  exact DoubleTwistSharpCapPi1.cutPi1EquivFree_cutMeridian m 1 j

/-- Literal four words in the actual left-factor F2 basis; proved below from actual inclusion maps. -/
def originalLeftCutWord (m : ℕ) : Fin 4 → FreeGroup (Fin 2) :=
  let a := FreeGroup.of (0 : Fin 2)
  let b := FreeGroup.of (1 : Fin 2)
  ![a, b, (a * b) ^ (m : ℤ) * b⁻¹ * (a * b) ^ (-(m : ℤ)),
    (a * b) ^ (m : ℤ) * a⁻¹ * (a * b) ^ (-(m : ℤ))]
/-- Literal four words in the actual right-factor F2 basis, with the completed L phase retained. -/
def originalRightCutWord (m : ℕ) : Fin 4 → FreeGroup (Fin 2) :=
  let a := FreeGroup.of (0 : Fin 2)
  let b := FreeGroup.of (1 : Fin 2)
  ![a, (a⁻¹ * b⁻¹) ^ (m : ℤ) * a⁻¹ * (a⁻¹ * b⁻¹) ^ (-(m : ℤ)),
    (a⁻¹ * b⁻¹) ^ (m : ℤ) * b⁻¹ * (a⁻¹ * b⁻¹) ^ (-(m : ℤ)), b]

/-- Exact images of the four original based planar CCW cut meridians in the actual spatial left factor. -/
theorem originalLeftPi1EquivFree_cut_word (m : ℕ) (j : Fin 4) :
    DoubleTwistSharpCapPi1.originalLeftPi1EquivFree m
      (FundamentalGroup.mapOfEq (DoubleTwistUntwistedFactorGeometry.leftCutInclusion m)
        (DoubleTwistUntwistedFactorGeometry.leftCutInclusion_basePoint m) (meridianClass j)) = originalLeftCutWord m j := by
  rw [originalLeftPi1EquivFree_annular, kPlaneGroupEquiv_meridian_all]
  let h : PlaneGroup →* FreeGroup (Fin 2) :=
    (DoubleTwistSharpCapPi1.leftSharpFrozenBasePi1EquivFree m).toMonoidHom.comp (straightLeftCutHom m)
  have hm : ∀ i, h (meridianClass i) = DoubleTwistSharpCapPi1.normalizedCutWord 0 i := by
    intro i
    exact straightLeftFree_meridian m i
  change h (kMeridianWord m j) = originalLeftCutWord m j
  fin_cases j <;> simp only [kMeridianWord, originalLeftCutWord, Matrix.cons_val_zero', Matrix.cons_val_succ', map_mul, map_zpow, hm,
    DoubleTwistSharpCapPi1.normalizedCutWord] <;> simp

/-- Exact images of the four original based planar CCW cut meridians in the actual spatial right factor. -/
theorem originalRightPi1EquivFree_cut_word (m : ℕ) (j : Fin 4) :
    DoubleTwistSharpCapPi1.originalRightPi1EquivFree m
      (FundamentalGroup.mapOfEq (DoubleTwistUntwistedFactorGeometry.rightCutInclusion m)
        (DoubleTwistUntwistedFactorGeometry.rightCutInclusion_basePoint m) (meridianClass j)) = originalRightCutWord m j := by
  rw [originalRightPi1EquivFree_annular, lPlaneGroupEquiv_meridian_all]
  let h : PlaneGroup →* FreeGroup (Fin 2) :=
    (DoubleTwistSharpCapPi1.rightSharpFrozenBasePi1EquivFree m).toMonoidHom.comp (straightRightCutHom m)
  have hm : ∀ i, h (meridianClass i) = DoubleTwistSharpCapPi1.normalizedCutWord 1 i := by
    intro i
    exact straightRightFree_meridian m i
  change h (lMeridianWord m j) = originalRightCutWord m j
  fin_cases j <;> simp only [lMeridianWord, originalRightCutWord, Matrix.cons_val_zero', Matrix.cons_val_succ', map_mul, map_zpow, hm,
    DoubleTwistSharpCapPi1.normalizedCutWord] <;> simp

end KnotHolonomy.Family.DoubleTwistCutBoundaryWords






















