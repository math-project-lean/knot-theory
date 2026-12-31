import KnotHolonomy.Family.IntegerTwistTangle
import KnotHolonomy.Geometry.OrientedSphereChart
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Actual normalized four-ended integer-tangle maps

The shared R3 coordinates are Fin 3 -> Real. Euclidean proper-ball statements
use the shared continuous linear coordinates R3 -> E3, not the Pi norm.
A finite signed word generates two actual global smooth strand embeddings.
Their restrictions to [0,1] lie in the closed Euclidean ball of radius sqrt 2,
with precisely the four boundary endpoints and the actual word parity pairing.

Literal height reflection, planar quarter-turn, and their reciprocal composite
are separate actual linear constructions. No reflection is called an isotopy,
and no Conway-family, rational closure, or classification theorem is asserted.
-/

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace KnotHolonomy.Family.NormalizedIntegerTangle

open IntegerTwistTangle SmoothTwistBox
open KnotHolonomy.Unknotting

abbrev R3 := SphereChart.R3
abbrev E3 := SphereChart.E3
abbrev EndpointIndex := Fin 2 × Fin 2

/-- The actual source clock includes one full collar on either side of the word. -/
def sourceClock (n : ℕ) (s : ℝ) : ℝ := ((n : ℝ) + 2) * s - 1

theorem sourceClock_smooth (n : ℕ) : ContDiff ℝ ∞ (sourceClock n) :=
  (contDiff_const.mul contDiff_id).sub contDiff_const

@[simp] theorem sourceClock_zero (n : ℕ) : sourceClock n 0 = -1 := by simp [sourceClock]

@[simp] theorem sourceClock_one (n : ℕ) : sourceClock n 1 = (n : ℝ) + 1 := by
  simp [sourceClock]
  ring

/-- The actual word phase at the normalized source clock. -/
def normalizedPhase {n : ℕ} (w : Word n) (s : ℝ) : ℝ :=
  phase w (sourceClock n s)

theorem normalizedPhase_smooth {n : ℕ} (w : Word n) :
    ContDiff ℝ ∞ (normalizedPhase w) :=
  (phase_smooth w).comp (sourceClock_smooth n)

/-- The requested literal shared-coordinate map. -/
def normalizedMap {n : ℕ} (w : Word n) (i : Fin 2) (s : ℝ) : R3 :=
  ![2 * s - 1, strandSign i * Real.cos (normalizedPhase w s),
    strandSign i * Real.sin (normalizedPhase w s)]

/-- A fixed actual affine coordinate change of the generic spatial graph. -/
def axialDiffeomorph : R3 ≃ₘ⟮𝓘(ℝ, R3), 𝓘(ℝ, R3)⟯ R3 where
  toEquiv :=
    { toFun := fun x => ![2 * x 0 - 1, x 1, x 2]
      invFun := fun x => ![(x 0 + 1) / 2, x 1, x 2]
      left_inv := by intro x; ext j; fin_cases j <;> simp
      right_inv := by intro x; ext j; fin_cases j <;> simp; ring }
  contMDiff_toFun := by
    apply ContDiff.contMDiff
    apply contDiff_pi.mpr
    intro j
    fin_cases j
    · exact (contDiff_const.mul (contDiff_apply ℝ ℝ 0)).sub contDiff_const
    · exact contDiff_apply ℝ ℝ 1
    · exact contDiff_apply ℝ ℝ 2
  contMDiff_invFun := by
    apply ContDiff.contMDiff
    apply contDiff_pi.mpr
    intro j
    fin_cases j
    · exact ((contDiff_apply ℝ ℝ 0).add contDiff_const).div_const 2
    · exact contDiff_apply ℝ ℝ 1
    · exact contDiff_apply ℝ ℝ 2

theorem normalizedMap_eq_axial (n : ℕ) (w : Word n) (i : Fin 2) (s : ℝ) :
    normalizedMap w i s = axialDiffeomorph (strand (normalizedPhase w) i s) := rfl

theorem normalizedMap_smooth {n : ℕ} (w : Word n) (i : Fin 2) :
    ContDiff ℝ ∞ (normalizedMap w i) := by
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · exact (contDiff_const.mul contDiff_id).sub contDiff_const
  · exact contDiff_const.mul (Real.contDiff_cos.comp (normalizedPhase_smooth w))
  · exact contDiff_const.mul (Real.contDiff_sin.comp (normalizedPhase_smooth w))

/-- Genuine global topological embedding, not an assumed tangle certificate. -/
theorem normalizedMap_isEmbedding {n : ℕ} (w : Word n) (i : Fin 2) :
    IsEmbedding (normalizedMap w i) := by
  exact axialDiffeomorph.toHomeomorph.isEmbedding.comp
    (strand_isEmbedding (normalizedPhase_smooth w) i)

/-- Genuine global immersion via the fixed affine diffeomorphism. -/
theorem normalizedMap_isImmersion {n : ℕ} (w : Word n) (i : Fin 2) :
    Manifold.IsImmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, R3) ∞ (normalizedMap w i) := by
  exact (strand_isImmersion (normalizedPhase_smooth w) i).comp_diffeomorph axialDiffeomorph

def normalizedMapEmbedding {n : ℕ} (w : Word n) (i : Fin 2) :
    TauCeti.SmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, R3) ∞ ℝ R3 :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (normalizedMap w i)
    ⟨normalizedMap_isImmersion w i, normalizedMap_isEmbedding w i⟩

@[simp] theorem normalizedMapEmbedding_apply {n : ℕ} (w : Word n) (i : Fin 2) (s : ℝ) :
    normalizedMapEmbedding w i s = normalizedMap w i s := rfl

/-- The full two-strand union is actually separated in R3. -/
theorem normalizedMap_union_injective {n : ℕ} (w : Word n) :
    Injective (fun p : Fin 2 × ℝ => normalizedMap w p.1 p.2) := by
  intro p q hpq
  apply strand_union_injective (normalizedPhase w)
  exact axialDiffeomorph.injective hpq

/-- Actual Euclidean spatial coordinates, with the standard E3 norm. -/
def euclideanMap {n : ℕ} (w : Word n) (i : Fin 2) (s : ℝ) : E3 :=
  SphereChart.euclideanCoordinates (normalizedMap w i s)

/-- Actual velocity of the normalized shared-coordinate curve. -/
def normalizedVelocity {n : ℕ} (w : Word n) (i : Fin 2) (s : ℝ) : R3 :=
  ![2, strandSign i * (-Real.sin (normalizedPhase w s) * deriv (normalizedPhase w) s),
    strandSign i * (Real.cos (normalizedPhase w s) * deriv (normalizedPhase w) s)]

theorem normalizedMap_hasDerivAt {n : ℕ} (w : Word n) (i : Fin 2) (s : ℝ) :
    HasDerivAt (normalizedMap w i) (normalizedVelocity w i s) s := by
  have hd := ((normalizedPhase_smooth w).differentiable (by simp) s).hasDerivAt
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · convert ((hasDerivAt_id s).const_mul 2).sub_const 1 using 1 <;> simp [normalizedMap, normalizedVelocity]
  · exact ((Real.hasDerivAt_cos (normalizedPhase w s)).comp s hd).const_mul (strandSign i)
  · exact ((Real.hasDerivAt_sin (normalizedPhase w s)).comp s hd).const_mul (strandSign i)

theorem normalizedMap_fderiv_injective {n : ℕ} (w : Word n) (i : Fin 2) (s : ℝ) :
    Injective (fderiv ℝ (normalizedMap w i) s) := by
  intro u v h
  rw [(normalizedMap_hasDerivAt w i s).hasFDerivAt.fderiv] at h
  have hx := congrFun h 0
  simp [ContinuousLinearMap.toSpanSingleton_apply, normalizedVelocity] at hx
  linarith

theorem euclideanMap_smooth {n : ℕ} (w : Word n) (i : Fin 2) :
    ContDiff ℝ ∞ (euclideanMap w i) :=
  SphereChart.euclideanCoordinates.contDiff.comp (normalizedMap_smooth w i)

theorem euclideanMap_hasDerivAt {n : ℕ} (w : Word n) (i : Fin 2) (s : ℝ) :
    HasDerivAt (euclideanMap w i)
      (SphereChart.euclideanCoordinates (normalizedVelocity w i s)) s :=
  SphereChart.euclideanCoordinates.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
    (normalizedMap_hasDerivAt w i s)

theorem euclideanMap_fderiv_injective {n : ℕ} (w : Word n) (i : Fin 2) (s : ℝ) :
    Injective (fderiv ℝ (euclideanMap w i) s) := by
  intro u v h
  rw [(euclideanMap_hasDerivAt w i s).hasFDerivAt.fderiv] at h
  apply normalizedMap_fderiv_injective w i s
  rw [(normalizedMap_hasDerivAt w i s).hasFDerivAt.fderiv]
  apply SphereChart.euclideanCoordinates.injective
  simpa only [ContinuousLinearMap.toSpanSingleton_apply, map_smul] using h

/-- The different E3 target model is handled by actual injective derivatives and inverse charts. -/
theorem euclideanMap_isImmersion {n : ℕ} (w : Word n) (i : Fin 2) :
    Manifold.IsImmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) ∞ (euclideanMap w i) := by
  apply TauCeti.isImmersion_iff_forall_isImmersionAt.mpr
  intro s
  exact KnotHolonomy.Unknotting.DiagramEquivalence.isImmersionAt_of_injective_fderiv
    (euclideanMap_smooth w i) s (euclideanMap_fderiv_injective w i s)

theorem euclideanMap_isSmoothEmbedding {n : ℕ} (w : Word n) (i : Fin 2) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) ∞ (euclideanMap w i) :=
  ⟨euclideanMap_isImmersion w i,
    SphereChart.euclideanCoordinates.toHomeomorph.isEmbedding.comp
      (normalizedMap_isEmbedding w i)⟩

theorem euclideanMap_union_injective {n : ℕ} (w : Word n) :
    Injective (fun p : Fin 2 × ℝ => euclideanMap w p.1 p.2) := by
  intro p q h
  apply normalizedMap_union_injective w
  exact SphereChart.euclideanCoordinates.injective h

/-- Squared Euclidean norm equals the literal three-coordinate quadratic form. -/
theorem euclideanCoordinates_norm_sq (x : R3) :
    ‖SphereChart.euclideanCoordinates x‖ ^ 2 =
      KnotHolonomy.Geometry.OrientedSphereChart.squaredRadius x := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [SphereChart.euclideanCoordinates,
    KnotHolonomy.Geometry.OrientedSphereChart.squaredRadius, Fin.sum_univ_succ]
  ring

/-- The actual norm formula holds globally, independently of the signed word. -/
theorem euclideanMap_norm_sq {n : ℕ} (w : Word n) (i : Fin 2) (s : ℝ) :
    ‖euclideanMap w i s‖ ^ 2 = (2 * s - 1) ^ 2 + 1 := by
  rw [euclideanMap, euclideanCoordinates_norm_sq]
  simp [KnotHolonomy.Geometry.OrientedSphereChart.squaredRadius,
    normalizedMap, mul_pow, strandSign_sq]
  nlinarith [Real.cos_sq_add_sin_sq (normalizedPhase w s)]

/-- The compact source interval maps into the actual closed Euclidean ball. -/
theorem euclideanMap_mem_closedBall {n : ℕ} (w : Word n) (i : Fin 2)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    euclideanMap w i s ∈ Metric.closedBall (0 : E3) (Real.sqrt 2) := by
  have hp : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (by linarith [hs.2])
  have hn := euclideanMap_norm_sq w i s
  have hr : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [Metric.mem_closedBall, dist_zero_right]
  nlinarith [norm_nonneg (euclideanMap w i s), Real.sqrt_nonneg 2]

/-- The open source interval lies strictly inside the Euclidean ball. -/
theorem euclideanMap_mem_ball {n : ℕ} (w : Word n) (i : Fin 2)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    euclideanMap w i s ∈ Metric.ball (0 : E3) (Real.sqrt 2) := by
  have hp : 0 < s * (1 - s) := mul_pos hs.1 (by linarith [hs.2])
  have hn := euclideanMap_norm_sq w i s
  have hr : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [Metric.mem_ball, dist_zero_right]
  nlinarith [norm_nonneg (euclideanMap w i s), Real.sqrt_nonneg 2]

/-- Exactly the source endpoints meet the actual ball boundary. -/
theorem euclideanMap_norm_eq_sqrt_two_iff {n : ℕ} (w : Word n) (i : Fin 2) (s : ℝ) :
    ‖euclideanMap w i s‖ = Real.sqrt 2 ↔ s = 0 ∨ s = 1 := by
  have hn := euclideanMap_norm_sq w i s
  have hr : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · intro h
    rw [h] at hn
    have hp : s * (s - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hp with hs | hs
    · exact Or.inl hs
    · exact Or.inr (by linarith)
  · rintro (hs | hs)
    · subst s
      nlinarith [norm_nonneg (euclideanMap w i 0), Real.sqrt_nonneg 2]
    · subst s
      nlinarith [norm_nonneg (euclideanMap w i 1), Real.sqrt_nonneg 2]

/-- Each signed elementary count has exactly the same odd endpoint factor. -/
theorem elementary_endpoint_factor (a : HalfTurn) :
    (-1 : ℝ) ^ HalfTurn.count a = -1 := by
  cases a <;> norm_num [HalfTurn.count]

/-- Endpoint label exchange depends on word length parity, not the choice of signs. -/
theorem word_endpoint_factor {n : ℕ} (w : Word n) :
    (-1 : ℝ) ^ signedCount w = (-1 : ℝ) ^ n := by
  induction n with
  | zero => simp [signedCount]
  | succ n ih =>
    have hs : signedCount w =
        HalfTurn.count (w 0) + signedCount (fun j : Fin n => w j.succ) := by
      simp only [signedCount, Fin.sum_univ_succ]
    rw [hs, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
      elementary_endpoint_factor, ih, pow_succ]
    ring

/-- Four fixed physical boundary points: side 0 is left, side 1 is right. -/
def endpoint (p : EndpointIndex) : R3 :=
  ![2 * (p.1.val : ℝ) - 1, strandSign p.2, 0]

theorem endpoint_injective : Injective endpoint := by
  rintro ⟨a, i⟩ ⟨b, j⟩ h
  have hx := congrFun h 0
  have hy := congrFun h 1
  have hab : a = b := by
    apply Fin.ext
    dsimp [endpoint] at hx
    exact_mod_cast (show (a.val : ℝ) = (b.val : ℝ) by linarith)
  exact Prod.ext hab (strandSign_injective hy)

/-- The actual label arriving on the right after the word. -/
def endLabel (n : ℕ) (i : Fin 2) : Fin 2 := if Even n then i else Fin.rev i

@[simp] theorem endLabel_involutive (n : ℕ) : Involutive (endLabel n) := by
  intro i
  by_cases hn : Even n <;> simp [endLabel, hn]

theorem strandSign_endLabel (n : ℕ) (i : Fin 2) :
    strandSign (endLabel n i) = strandSign i * (-1 : ℝ) ^ n := by
  rw [neg_one_pow_eq_ite]
  by_cases hn : Even n
  · simp [endLabel, hn]
  · fin_cases i <;> simp [endLabel, hn, strandSign, Fin.rev]

/-- Actual straight initial collar, stated in the source clock used by the word. -/
theorem normalizedMap_left_collar {n : ℕ} (w : Word n) (i : Fin 2)
    {s : ℝ} (hs : sourceClock n s ≤ 0) :
    normalizedMap w i s = ![2 * s - 1, strandSign i, 0] := by
  have hp : normalizedPhase w s = 0 := phase_left_collar w hs
  simp [normalizedMap, hp]

/-- Actual straight final collar with the length-parity endpoint frame. -/
theorem normalizedMap_right_collar {n : ℕ} (w : Word n) (i : Fin 2)
    {s : ℝ} (hs : (n : ℝ) ≤ sourceClock n s) :
    normalizedMap w i s = ![2 * s - 1, strandSign (endLabel n i), 0] := by
  have hp : normalizedPhase w s = totalAngle w := phase_right_collar w hs
  have hcos : Real.cos (totalAngle w) = (-1 : ℝ) ^ n := by
    rw [totalAngle, mul_comm, Real.cos_int_mul_pi, word_endpoint_factor]
  have hsin : Real.sin (totalAngle w) = 0 := by
    rw [totalAngle, mul_comm, Real.sin_int_mul_pi]
  simp [normalizedMap, hp, hcos, hsin, strandSign_endLabel]

theorem normalizedMap_left_endpoint {n : ℕ} (w : Word n) (i : Fin 2) :
    normalizedMap w i 0 = endpoint (0, i) := by
  have hp : normalizedPhase w 0 = 0 := by
    rw [normalizedPhase, sourceClock_zero]
    exact phase_left_collar w (by norm_num)
  simp [normalizedMap, endpoint, hp]

theorem normalizedMap_right_endpoint {n : ℕ} (w : Word n) (i : Fin 2) :
    normalizedMap w i 1 = endpoint (1, endLabel n i) := by
  have hp : normalizedPhase w 1 = totalAngle w := by
    rw [normalizedPhase, sourceClock_one]
    exact phase_right_collar w (by linarith)
  have hcos : Real.cos (totalAngle w) = (-1 : ℝ) ^ n := by
    rw [totalAngle, mul_comm, Real.cos_int_mul_pi, word_endpoint_factor]
  have hsin : Real.sin (totalAngle w) = 0 := by
    rw [totalAngle, mul_comm, Real.sin_int_mul_pi]
  simp [normalizedMap, endpoint, hp, hcos, hsin, strandSign_endLabel]

/-- The four source endpoints exhaust precisely the four fixed physical endpoints. -/
theorem normalizedMap_boundary_range {n : ℕ} (w : Word n) :
    (range (fun i : Fin 2 => normalizedMap w i 0)) ∪
      range (fun i : Fin 2 => normalizedMap w i 1) = range endpoint := by
  ext x
  constructor
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨(0, i), (normalizedMap_left_endpoint w i).symm⟩
    · exact ⟨(1, endLabel n i), (normalizedMap_right_endpoint w i).symm⟩
  · rintro ⟨⟨a, i⟩, rfl⟩
    fin_cases a
    · exact Or.inl ⟨i, normalizedMap_left_endpoint w i⟩
    · exact Or.inr ⟨endLabel n i, by
        change normalizedMap w (endLabel n i) 1 = endpoint (1, i)
        rw [normalizedMap_right_endpoint]
        exact congrArg (fun j => endpoint (1, j)) (endLabel_involutive n i)⟩

/-- Flip each elementary phase sign, with no named tangle convention. -/
def negateTurn : HalfTurn → HalfTurn
  | .decreasing => .increasing
  | .increasing => .decreasing

def negateWord {n : ℕ} (w : Word n) : Word n := fun j => negateTurn (w j)

theorem negateTurn_coefficient (a : HalfTurn) :
    HalfTurn.coefficient (negateTurn a) = -HalfTurn.coefficient a := by
  cases a <;> norm_num [negateTurn, HalfTurn.coefficient]

theorem phase_negateWord {n : ℕ} (w : Word n) (s : ℝ) :
    phase (negateWord w) s = -phase w s := by
  simp [phase, negateWord, negateTurn_coefficient, Finset.sum_neg_distrib]

/-- Actual diagram height reflection in the fixed coordinate frame. -/
def planeMirror (x : R3) : R3 := ![x 0, x 1, -x 2]

/-- Actual counterclockwise quarter-turn of the projection plane. -/
def quarterTurn (x : R3) : R3 := ![-x 1, x 0, x 2]

/-- Actual quarter-turn-plus-height-reflection construction, separately defined. -/
def reciprocal (x : R3) : R3 := ![-x 1, x 0, -x 2]

/-- Word negation is literally actual height reflection of the generated map. -/
theorem normalizedMap_negateWord {n : ℕ} (w : Word n) (i : Fin 2) (s : ℝ) :
    normalizedMap (negateWord w) i s = planeMirror (normalizedMap w i s) := by
  ext j
  fin_cases j <;> simp [normalizedMap, normalizedPhase, phase_negateWord, planeMirror]

theorem reciprocal_eq_quarterTurn_planeMirror (x : R3) :
    reciprocal x = quarterTurn (planeMirror x) := rfl

def planeMirrorLinearEquiv : R3 ≃ₗ[ℝ] R3 where
  toFun := planeMirror
  invFun := planeMirror
  left_inv x := by ext j; fin_cases j <;> simp [planeMirror]
  right_inv x := by ext j; fin_cases j <;> simp [planeMirror]
  map_add' x y := by ext j; fin_cases j <;> simp [planeMirror]; ring
  map_smul' a x := by ext j; fin_cases j <;> simp [planeMirror]

def quarterTurnLinearEquiv : R3 ≃ₗ[ℝ] R3 where
  toFun := quarterTurn
  invFun := fun x => ![x 1, -x 0, x 2]
  left_inv x := by ext j; fin_cases j <;> simp [quarterTurn]
  right_inv x := by ext j; fin_cases j <;> simp [quarterTurn]
  map_add' x y := by ext j; fin_cases j <;> simp [quarterTurn]; ring
  map_smul' a x := by ext j; fin_cases j <;> simp [quarterTurn]

def reciprocalLinearEquiv : R3 ≃ₗ[ℝ] R3 :=
  planeMirrorLinearEquiv.trans quarterTurnLinearEquiv

@[simp] theorem reciprocalLinearEquiv_apply (x : R3) :
    reciprocalLinearEquiv x = reciprocal x := rfl

/-- The actual coordinate matrix is computed from images of the standard basis. -/
def coordinateMatrix (f : R3 → R3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => f (Pi.single j 1) i

theorem planeMirror_det : (coordinateMatrix planeMirror).det = -1 := by
  norm_num [coordinateMatrix, planeMirror, Matrix.det_fin_three, Pi.single_apply]

theorem quarterTurn_det : (coordinateMatrix quarterTurn).det = 1 := by
  norm_num [coordinateMatrix, quarterTurn, Matrix.det_fin_three, Pi.single_apply]

theorem reciprocal_det : (coordinateMatrix reciprocal).det = -1 := by
  norm_num [coordinateMatrix, reciprocal, Matrix.det_fin_three, Pi.single_apply]

theorem planeMirror_squaredRadius (x : R3) :
    KnotHolonomy.Geometry.OrientedSphereChart.squaredRadius (planeMirror x) =
      KnotHolonomy.Geometry.OrientedSphereChart.squaredRadius x := by
  simp [KnotHolonomy.Geometry.OrientedSphereChart.squaredRadius, planeMirror]

theorem quarterTurn_squaredRadius (x : R3) :
    KnotHolonomy.Geometry.OrientedSphereChart.squaredRadius (quarterTurn x) =
      KnotHolonomy.Geometry.OrientedSphereChart.squaredRadius x := by
  simp [KnotHolonomy.Geometry.OrientedSphereChart.squaredRadius, quarterTurn]
  ring

theorem reciprocal_squaredRadius (x : R3) :
    KnotHolonomy.Geometry.OrientedSphereChart.squaredRadius (reciprocal x) =
      KnotHolonomy.Geometry.OrientedSphereChart.squaredRadius x := by
  simp [KnotHolonomy.Geometry.OrientedSphereChart.squaredRadius, reciprocal]
  ring

/-- Euclidean norm preservation, explicitly through the shared R3 -> E3 coordinates. -/
theorem planeMirror_euclidean_norm (x : R3) :
    ‖SphereChart.euclideanCoordinates (planeMirror x)‖ =
      ‖SphereChart.euclideanCoordinates x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [euclideanCoordinates_norm_sq, euclideanCoordinates_norm_sq, planeMirror_squaredRadius]

theorem quarterTurn_euclidean_norm (x : R3) :
    ‖SphereChart.euclideanCoordinates (quarterTurn x)‖ =
      ‖SphereChart.euclideanCoordinates x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [euclideanCoordinates_norm_sq, euclideanCoordinates_norm_sq, quarterTurn_squaredRadius]

theorem reciprocal_euclidean_norm (x : R3) :
    ‖SphereChart.euclideanCoordinates (reciprocal x)‖ =
      ‖SphereChart.euclideanCoordinates x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [euclideanCoordinates_norm_sq, euclideanCoordinates_norm_sq, reciprocal_squaredRadius]

/-- The actual quarter-turn permutation of the four fixed endpoints. -/
def quarterTurnEndpoint : EndpointIndex ≃ EndpointIndex where
  toFun p := (p.2, Fin.rev p.1)
  invFun p := (Fin.rev p.2, p.1)
  left_inv p := by simp
  right_inv p := by simp

theorem planeMirror_endpoint (p : EndpointIndex) :
    planeMirror (endpoint p) = endpoint p := by
  simp [planeMirror, endpoint]

theorem quarterTurn_endpoint (p : EndpointIndex) :
    quarterTurn (endpoint p) = endpoint (quarterTurnEndpoint p) := by
  rcases p with ⟨a, i⟩
  fin_cases a <;> fin_cases i <;>
    norm_num [quarterTurn, endpoint, quarterTurnEndpoint, strandSign, Fin.rev]

theorem reciprocal_endpoint (p : EndpointIndex) :
    reciprocal (endpoint p) = endpoint (quarterTurnEndpoint p) := by
  rw [reciprocal_eq_quarterTurn_planeMirror, planeMirror_endpoint, quarterTurn_endpoint]

/-- Actual transformed maps, without any isotopy or rational-classification claim. -/
def quarterTurnedMap {n : ℕ} (w : Word n) (i : Fin 2) (s : ℝ) : R3 :=
  quarterTurn (normalizedMap w i s)

def reciprocalMap {n : ℕ} (w : Word n) (i : Fin 2) (s : ℝ) : R3 :=
  reciprocal (normalizedMap w i s)

end KnotHolonomy.Family.NormalizedIntegerTangle
