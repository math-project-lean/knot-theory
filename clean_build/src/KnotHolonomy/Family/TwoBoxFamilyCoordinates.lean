import KnotHolonomy.Family.TwoBoxProjection
import KnotHolonomy.Family.DoubleTwistDiagram
import KnotHolonomy.Family.DoubleTwistSeifertPermutation
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

/-!
# Actual finite data and full-box coordinates of the two concrete families

This module compares literal source clocks, heights, over choices, and compact
box maps. Its two affine equivalences preserve ambient orientation and z.
No simultaneous ambient extension, Circle diffeomorphism, named Conway equality,
or knot isotopy is assumed or concluded.
-/

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace KnotHolonomy.Family.TwoBoxFamilyCoordinates
open SmoothTwistBox IntegerTwistTangle DoubleTwistLayout
open KnotHolonomy.Unknotting KnotHolonomy.Unknotting.DiagramEquivalence

abbrev R3 := SphereChart.R3
abbrev NewIndex (m : ℕ) := TwoBoxProjection.CrossingIndex m m
abbrev NewDart (m : ℕ) := NewIndex m × Fin 2

/-- Exact actual finite crossing correspondence, retaining the physical box label. -/
def crossingIndexEquiv (m : ℕ) : NewIndex m ≃ DoubleTwistCrossingIndex.CrossingIndex m where
  toFun q := match q with | .inl j => (0,j) | .inr j => (1,j)
  invFun q := if q.1=0 then .inl q.2 else .inr q.2
  left_inv q := by cases q <;> simp
  right_inv q := by rcases q with ⟨p,j⟩; fin_cases p <;> simp

@[simp] theorem crossingIndexEquiv_inl (m : ℕ) (j : Fin (2*m)) :
    crossingIndexEquiv m (Sum.inl j)=(0,j) := rfl

@[simp] theorem crossingIndexEquiv_inr (m : ℕ) (j : Fin (2*m)) :
    crossingIndexEquiv m (Sum.inr j)=(1,j) := rfl

def crossingDartEquiv (m : ℕ) : NewDart m ≃ DoubleTwistSeifertPermutation.CrossingDart m :=
  (crossingIndexEquiv m).prodCongr (Equiv.refl _)

@[simp] theorem crossingDartEquiv_apply (m : ℕ) (q : NewIndex m) (i : Fin 2) :
    crossingDartEquiv m (q,i)=(crossingIndexEquiv m q,i) := rfl

theorem width_positive (m : ℕ) : 0<width m := lt_of_lt_of_le (by norm_num) (width_ge_two m)

theorem width_nonzero (m : ℕ) : width m ≠ 0 := (width_positive m).ne'

theorem width_eq_normalization (m : ℕ) :
    width m=((2*m : ℕ) : ℝ)+2 := by simp [width,Nat.cast_mul]

theorem normalizedClock_eq (m : ℕ) (s : ℝ) :
    NormalizedIntegerTangle.sourceClock (2*m) s=width m*s-1 := by
  rw [NormalizedIntegerTangle.sourceClock,← width_eq_normalization]

theorem cellSource_oldRoot (m : ℕ) (j : Fin (2*m)) :
    NormalizedIntegerTangle.sourceClock (2*m) (TwoBoxProjection.cellSource (2*m) j)=
      DoubleTwistCrossingIndex.rootParameter m j := TwoBoxProjection.cellSource_clock _ _

theorem cellSource_mul_width (m : ℕ) (j : Fin (2*m)) :
    width m*TwoBoxProjection.cellSource (2*m) j=
      DoubleTwistCrossingIndex.rootParameter m j+1 := by
  have h := cellSource_oldRoot m j
  rw [normalizedClock_eq] at h
  linarith

/-- Genuine linear part of the actual first-box positive affine map. -/
def leftLinear (m : ℕ) : R3 ≃ₗ[ℝ] R3 where
  toFun p := ![2*p 0/width m,p 1,p 2]
  invFun p := ![width m*p 0/2,p 1,p 2]
  left_inv p := by
    ext j; fin_cases j <;> simp; field_simp [width_nonzero m]
  right_inv p := by
    ext j; fin_cases j <;> simp; field_simp [width_nonzero m]
  map_add' p q := by
    ext j; fin_cases j <;> simp [Pi.add_apply]; ring
  map_smul' a p := by
    ext j; fin_cases j <;> simp [Pi.smul_apply]; ring

/-- Positive axial scale followed by the actual pure quarter-turn, preserving z. -/
def rightLinear (m : ℕ) : R3 ≃ₗ[ℝ] R3 where
  toFun p := ![-p 1,2*p 0/width m,p 2]
  invFun p := ![width m*p 1/2,-p 0,p 2]
  left_inv p := by
    ext j; fin_cases j <;> simp; field_simp [width_nonzero m]
  right_inv p := by
    ext j; fin_cases j <;> simp; field_simp [width_nonzero m]
  map_add' p q := by
    ext j; fin_cases j <;> simp [Pi.add_apply] <;> ring
  map_smul' a p := by
    ext j; fin_cases j <;> simp [Pi.smul_apply]; ring

/-- Actual K affine map, not an assumed isotopy. -/
def leftAffine (m : ℕ) : R3 ≃ᵃ[ℝ] R3 :=
  AffineEquiv.ofLinearEquiv (leftLinear m) 0 ![-4,0,0]

/-- Actual L affine map, with determinant +2/W and unchanged z. -/
def rightAffine (m : ℕ) : R3 ≃ᵃ[ℝ] R3 :=
  AffineEquiv.ofLinearEquiv (rightLinear m) ![width m+4,0,0] ![1,-1,0]

theorem leftAffine_apply (m : ℕ) (p : R3) :
    leftAffine m p=![-4+2*p 0/width m,p 1,p 2] := by
  ext j
  fin_cases j <;> simp [leftAffine,AffineEquiv.ofLinearEquiv_apply,leftLinear]; ring

theorem rightAffine_apply (m : ℕ) (p : R3) :
    rightAffine m p=![1-p 1,2*(p 0-width m-4)/width m-1,p 2] := by
  ext j
  fin_cases j <;> simp [rightAffine,AffineEquiv.ofLinearEquiv_apply,rightLinear,
    Matrix.vecHead,Matrix.vecTail] <;> ring

theorem leftAffine_symm_apply (m : ℕ) (p : R3) :
    (leftAffine m).symm p=![width m*(p 0+4)/2,p 1,p 2] := by
  apply (leftAffine m).injective
  rw [AffineEquiv.apply_symm_apply,leftAffine_apply]
  ext j
  fin_cases j <;> simp; field_simp [width_nonzero m]
  ring

theorem rightAffine_symm_apply (m : ℕ) (p : R3) :
    (rightAffine m).symm p=![width m*(p 1+1)/2+width m+4,1-p 0,p 2] := by
  apply (rightAffine m).injective
  rw [AffineEquiv.apply_symm_apply,rightAffine_apply]
  ext j
  fin_cases j <;> simp; field_simp [width_nonzero m]
  ring

theorem leftAffine_smooth (m : ℕ) : ContDiff ℝ ∞ (leftAffine m : R3→R3) := by
  rw [show (leftAffine m : R3→R3)=fun p => ![-4+2*p 0/width m,p 1,p 2] from funext (leftAffine_apply m)]
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · change ContDiff ℝ ∞ (fun p : R3 => -4+2*p 0/width m)
    fun_prop
  · change ContDiff ℝ ∞ (fun p : R3 => p 1)
    fun_prop
  · change ContDiff ℝ ∞ (fun p : R3 => p 2)
    fun_prop

theorem rightAffine_smooth (m : ℕ) : ContDiff ℝ ∞ (rightAffine m : R3→R3) := by
  rw [show (rightAffine m : R3→R3)=fun p => ![1-p 1,2*(p 0-width m-4)/width m-1,p 2] from funext (rightAffine_apply m)]
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · change ContDiff ℝ ∞ (fun p : R3 => 1-p 1)
    fun_prop
  · change ContDiff ℝ ∞ (fun p : R3 => 2*(p 0-width m-4)/width m-1)
    fun_prop
  · change ContDiff ℝ ∞ (fun p : R3 => p 2)
    fun_prop

theorem leftAffine_symm_smooth (m : ℕ) : ContDiff ℝ ∞ ((leftAffine m).symm : R3→R3) := by
  rw [show ((leftAffine m).symm : R3→R3)=fun p => ![width m*(p 0+4)/2,p 1,p 2] from funext (leftAffine_symm_apply m)]
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · change ContDiff ℝ ∞ (fun p : R3 => width m*(p 0+4)/2)
    fun_prop
  · change ContDiff ℝ ∞ (fun p : R3 => p 1)
    fun_prop
  · change ContDiff ℝ ∞ (fun p : R3 => p 2)
    fun_prop

theorem rightAffine_symm_smooth (m : ℕ) : ContDiff ℝ ∞ ((rightAffine m).symm : R3→R3) := by
  rw [show ((rightAffine m).symm : R3→R3)=fun p => ![width m*(p 1+1)/2+width m+4,1-p 0,p 2] from funext (rightAffine_symm_apply m)]
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · change ContDiff ℝ ∞ (fun p : R3 => width m*(p 1+1)/2+width m+4)
    fun_prop
  · change ContDiff ℝ ∞ (fun p : R3 => 1-p 0)
    fun_prop
  · change ContDiff ℝ ∞ (fun p : R3 => p 2)
    fun_prop

theorem leftLinear_det (m : ℕ) :
    (NormalizedIntegerTangle.coordinateMatrix (leftAffine m).linear).det=2/width m := by
  norm_num [leftAffine,NormalizedIntegerTangle.coordinateMatrix,AffineEquiv.linear_ofLinearEquiv,
    leftLinear,Matrix.det_fin_three,Pi.single_apply]

theorem rightLinear_det (m : ℕ) :
    (NormalizedIntegerTangle.coordinateMatrix (rightAffine m).linear).det=2/width m := by
  norm_num [rightAffine,NormalizedIntegerTangle.coordinateMatrix,AffineEquiv.linear_ofLinearEquiv,
    rightLinear,Matrix.det_fin_three,Pi.single_apply]

theorem leftAffine_det_pos (m : ℕ) :
    0<(NormalizedIntegerTangle.coordinateMatrix (leftAffine m).linear).det := by
  rw [leftLinear_det]; exact div_pos (by norm_num) (width_positive m)

theorem rightAffine_det_pos (m : ℕ) :
    0<(NormalizedIntegerTangle.coordinateMatrix (rightAffine m).linear).det := by
  rw [rightLinear_det]; exact div_pos (by norm_num) (width_positive m)

theorem leftAffine_z (m : ℕ) (p : R3) : leftAffine m p 2=p 2 := by rw [leftAffine_apply]; rfl

theorem rightAffine_z (m : ℕ) (p : R3) : rightAffine m p 2=p 2 := by rw [rightAffine_apply]; rfl

/-- Literal old physical strands, with the actual normalized full-phase source. -/
def oldBoxStrand (m : ℕ) (p i : Fin 2) (s : ℝ) : R3 :=
  DoubleTwistCrossingIndex.physicalTranslation m p+
    strand (fullPhase m) i (NormalizedIntegerTangle.sourceClock (2*m) s)

/-- First-box equality on ALL real sources; compact boxes and literal collars are included. -/
theorem leftAffine_oldBoxStrand (m : ℕ) (i : Fin 2) (s : ℝ) :
    leftAffine m (oldBoxStrand m 0 i s)=TwoBoxTangleClosure.leftBox (decreasingWord m) i s := by
  rw [leftAffine_apply,TwoBoxClosedCurve.leftBox_decreasingWord_coordinates]
  ext j
  fin_cases j <;> simp [oldBoxStrand,DoubleTwistCrossingIndex.physicalTranslation,strand,normalizedClock_eq]
  field_simp [width_nonzero m]
  ring

/-- Pure-quarter-turn second-box equality on ALL real sources, preserving physical height. -/
theorem rightAffine_oldBoxStrand (m : ℕ) (i : Fin 2) (s : ℝ) :
    rightAffine m (oldBoxStrand m 1 i s)=TwoBoxTangleClosure.rightBox (decreasingWord m) i s := by
  rw [rightAffine_apply,TwoBoxClosedCurve.rightBox_decreasingWord_coordinates]
  ext j
  fin_cases j <;> simp [oldBoxStrand,DoubleTwistCrossingIndex.physicalTranslation,strand,normalizedClock_eq]
    <;> field_simp [width_nonzero m] <;> ring

/-- Actual cell height of the decreasing word, compared through the literal full phase. -/
theorem cellHeight_decreasingWord (m : ℕ) (j : Fin (2*m)) :
    TwoBoxProjection.cellHeight (decreasingWord m) j =
      Real.sin (fullPhase m (DoubleTwistCrossingIndex.rootParameter m j)) := by
  have h := TwoBoxProjection.sin_normalizedPhase_cell (decreasingWord m) j
  rw [NormalizedIntegerTangle.normalizedPhase,phase_decreasingWord_eq_fullPhase,
    cellSource_oldRoot] at h
  exact h.symm

/-- Actual z at every corresponding finite crossing branch; no mirror or knot equality is used. -/
theorem height_transport (m : ℕ) (q : NewIndex m) (i : Fin 2) :
    TwoBoxProjection.height (decreasingWord m) (decreasingWord m) (TwoBoxProjection.crossingSource q i)=
      DoubleTwistCrossingIndex.actualHeight m
        (DoubleTwistCrossingIndex.sourcePoint m (crossingIndexEquiv m q) i) := by
  rw [TwoBoxProjection.height_crossingSource,DoubleTwistCrossingIndex.actualHeight_sourcePoint]
  cases q <;> simp only [TwoBoxProjection.crossingHeight,crossingIndexEquiv_inl,
    crossingIndexEquiv_inr,cellHeight_decreasingWord,DoubleTwistCrossingIndex.rootParameter_sin]

theorem over_transport (m : ℕ) (q : NewIndex m) :
    (TwoBoxProjection.decreasingDiagram m m).over
        (TwoBoxProjection.crossingDouble (decreasingWord m) (decreasingWord m) q)=
      (DoubleTwistDiagram.actualDiagram m).over
        (DoubleTwistDiagram.actualCrossingDouble m (crossingIndexEquiv m q)) := by
  change decide (TwoBoxProjection.height (decreasingWord m) (decreasingWord m)
      (TwoBoxProjection.crossingSource q 1) <
      TwoBoxProjection.height (decreasingWord m) (decreasingWord m)
        (TwoBoxProjection.crossingSource q 0)) =
    decide (DoubleTwistCrossingIndex.actualHeight m
      (DoubleTwistCrossingIndex.sourcePoint m (crossingIndexEquiv m q) 1) <
      DoubleTwistCrossingIndex.actualHeight m
        (DoubleTwistCrossingIndex.sourcePoint m (crossingIndexEquiv m q) 0))
  rw [height_transport,height_transport]

/-- Actual old global source clock for an entire normalized physical box strand. -/
def oldBoxClock (m : ℕ) (p i : Fin 2) (s : ℝ) : ℝ :=
  DoubleTwistCrossingIndex.traversalClock m
    (DoubleTwistCrossingIndex.physicalBoxTraversal p i)
    (NormalizedIntegerTangle.sourceClock (2*m) s)

/-- Actual new period-28 clock for the same physical strand, with source reversal retained. -/
def newBoxClock (p i : Fin 2) (s : ℝ) : ℝ :=
  ![s,4-s,7-s,17+s] (DoubleTwistCrossingIndex.physicalBoxTraversal p i)

theorem oldBoxClock_mem_box (m : ℕ) (p i : Fin 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    oldBoxClock m p i s ∈ Icc (boxStart m (DoubleTwistCrossingIndex.physicalBoxTraversal p i))
      (boxStart m (DoubleTwistCrossingIndex.physicalBoxTraversal p i)+width m) := by
  apply DoubleTwistCrossingIndex.traversalClock_mem_box
  rw [normalizedClock_eq]
  have hw := width_positive m
  constructor <;> nlinarith [hs.1,hs.2]

/-- Every point of the old compact box, including both collars/endpoints, occurs on its actual Circle. -/
theorem oldCircle_box (m : ℕ) (p i : Fin 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    DoubleTwistCurve.circleCurve m (Circle.exp (2*Real.pi/period m*oldBoxClock m p i s))=
      oldBoxStrand m p i s := by
  have ht := oldBoxClock_mem_box m p i hs
  rw [DoubleTwistCurve.circleCurve_scaled_exp m _
    (DoubleTwistEmbedding.box_source_mem_Ico m _ _ ht),
    DoubleTwistEmbedding.rawCurve_box_source m _ _ ht]
  simp only [oldBoxClock,DoubleTwistCrossingIndex.physicalBoxTraversal_translation,
    DoubleTwistCrossingIndex.physicalBoxTraversal_label,
    DoubleTwistCrossingIndex.traversalClock_parameter,oldBoxStrand]

private theorem reversed_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    1-s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2],by linarith [hs.1]⟩

theorem newCircle_leftBox (m : ℕ) (i : Fin 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    TwoBoxClosedCurve.circleCurve (decreasingWord m) (decreasingWord m)
      (Circle.exp (2*Real.pi/28*newBoxClock 0 i s))=
      TwoBoxTangleClosure.leftBox (decreasingWord m) i s := by
  fin_cases i
  · have h := TwoBoxClosedCurve.circleCurve_scaled_exp_arc (decreasingWord m) (decreasingWord m)
      (0 : Fin 8) hs
    simpa [newBoxClock,DoubleTwistCrossingIndex.physicalBoxTraversal,TwoBoxClosedCurve.arcOffset,
      TwoBoxClosedCurve.prescribedArc,TwoBoxClosedCurve.pairIndex,TwoBoxClosedCurve.directedBox] using h
  · have h := TwoBoxClosedCurve.circleCurve_scaled_exp_arc (decreasingWord m) (decreasingWord m)
      (4 : Fin 8) (reversed_mem hs)
    have harg : 6+(1-s)=7-s := by ring
    have hh : 1-(1-s)=s := by ring
    simpa [newBoxClock,DoubleTwistCrossingIndex.physicalBoxTraversal,TwoBoxClosedCurve.arcOffset,
      TwoBoxClosedCurve.prescribedArc,TwoBoxClosedCurve.pairIndex,TwoBoxClosedCurve.directedBox,harg,hh] using h

theorem newCircle_rightBox (m : ℕ) (i : Fin 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    TwoBoxClosedCurve.circleCurve (decreasingWord m) (decreasingWord m)
      (Circle.exp (2*Real.pi/28*newBoxClock 1 i s))=
      TwoBoxTangleClosure.rightBox (decreasingWord m) i s := by
  fin_cases i
  · have h := TwoBoxClosedCurve.circleCurve_scaled_exp_arc (decreasingWord m) (decreasingWord m)
      (2 : Fin 8) (reversed_mem hs)
    have harg : 3+(1-s)=4-s := by ring
    have hh : 1-(1-s)=s := by ring
    simpa [newBoxClock,DoubleTwistCrossingIndex.physicalBoxTraversal,TwoBoxClosedCurve.arcOffset,
      TwoBoxClosedCurve.prescribedArc,TwoBoxClosedCurve.pairIndex,TwoBoxClosedCurve.directedBox,harg,hh] using h
  · have h := TwoBoxClosedCurve.circleCurve_scaled_exp_arc (decreasingWord m) (decreasingWord m)
      (6 : Fin 8) hs
    simpa [newBoxClock,DoubleTwistCrossingIndex.physicalBoxTraversal,TwoBoxClosedCurve.arcOffset,
      TwoBoxClosedCurve.prescribedArc,TwoBoxClosedCurve.pairIndex,TwoBoxClosedCurve.directedBox] using h

/-- Actual full compact K source interval equality, not merely equality at crossing cells. -/
theorem leftAffine_oldCircle_box (m : ℕ) (i : Fin 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    leftAffine m (DoubleTwistCurve.circleCurve m
        (Circle.exp (2*Real.pi/period m*oldBoxClock m 0 i s)))=
      TwoBoxClosedCurve.circleCurve (decreasingWord m) (decreasingWord m)
        (Circle.exp (2*Real.pi/28*newBoxClock 0 i s)) := by
  rw [oldCircle_box m 0 i hs,newCircle_leftBox m i hs,leftAffine_oldBoxStrand]

/-- Actual full compact L source interval equality via the pure orientation-preserving quarter-turn. -/
theorem rightAffine_oldCircle_box (m : ℕ) (i : Fin 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    rightAffine m (DoubleTwistCurve.circleCurve m
        (Circle.exp (2*Real.pi/period m*oldBoxClock m 1 i s)))=
      TwoBoxClosedCurve.circleCurve (decreasingWord m) (decreasingWord m)
        (Circle.exp (2*Real.pi/28*newBoxClock 1 i s)) := by
  rw [oldCircle_box m 1 i hs,newCircle_rightBox m i hs,rightAffine_oldBoxStrand]

theorem oldBoxClock_cell (m : ℕ) (q : NewIndex m) (i : Fin 2) :
    DoubleTwistCrossingIndex.sourceClock m (crossingIndexEquiv m q) i=
      oldBoxClock m (crossingIndexEquiv m q).1 i
        (match q with
          | .inl j => TwoBoxProjection.cellSource (2*m) j
          | .inr j => TwoBoxProjection.cellSource (2*m) j) := by
  cases q <;> simp only [crossingIndexEquiv_inl,crossingIndexEquiv_inr,oldBoxClock,
    cellSource_oldRoot,DoubleTwistCrossingIndex.sourceClock]

theorem newBoxClock_cell (m : ℕ) (q : NewIndex m) (i : Fin 2) :
    TwoBoxProjection.crossingClock q i=
      newBoxClock (crossingIndexEquiv m q).1 i
        (match q with
          | .inl j => TwoBoxProjection.cellSource (2*m) j
          | .inr j => TwoBoxProjection.cellSource (2*m) j) := by
  cases q <;> fin_cases i <;>
    simp [newBoxClock,crossingIndexEquiv_inl,crossingIndexEquiv_inr,
      DoubleTwistCrossingIndex.physicalBoxTraversal,TwoBoxProjection.crossingClock]

theorem cellSource_lt_iff (m : ℕ) (a b : Fin (2*m)) :
    TwoBoxProjection.cellSource (2*m) a<TwoBoxProjection.cellSource (2*m) b ↔
      DoubleTwistCrossingIndex.rootParameter m a<DoubleTwistCrossingIndex.rootParameter m b := by
  have h : width m*TwoBoxProjection.cellSource (2*m) a<
      width m*TwoBoxProjection.cellSource (2*m) b ↔
      TwoBoxProjection.cellSource (2*m) a<TwoBoxProjection.cellSource (2*m) b :=
    mul_lt_mul_iff_of_pos_left (width_positive m)
  rw [cellSource_mul_width,cellSource_mul_width,add_lt_add_iff_right] at h
  exact h.symm

def newDartClock (m : ℕ) (d : NewDart m) : ℝ :=
  TwoBoxProjection.crossingClock d.1 d.2

/-- Actual new positive-clock comparison is equivalent to actual old positive-clock comparison. -/
theorem newClock_lt_iff_oldClock (m : ℕ) (d e : NewDart m) :
    newDartClock m d<newDartClock m e ↔
      DoubleTwistSeifertPermutation.dartClock m (crossingDartEquiv m d)<
        DoubleTwistSeifertPermutation.dartClock m (crossingDartEquiv m e) := by
  rcases d with ⟨q,i⟩
  rcases e with ⟨r,j⟩
  cases q with
  | inl a =>
    cases r with
    | inl b =>
      have ha := TwoBoxProjection.cellSource_mem_Ioo (2*m) a
      have hb := TwoBoxProjection.cellSource_mem_Ioo (2*m) b
      have hA := DoubleTwistCrossingIndex.rootParameter_bounds m a
      have hB := DoubleTwistCrossingIndex.rootParameter_bounds m b
      have hw := width_ge_two m
      have hA' : DoubleTwistCrossingIndex.rootParameter m a<width m-2 := by
        dsimp [width]; linarith [hA.2]
      have hB' : DoubleTwistCrossingIndex.rootParameter m b<width m-2 := by
        dsimp [width]; linarith [hB.2]
      fin_cases i <;> fin_cases j <;>
        simp only [newDartClock,TwoBoxProjection.crossingClock,crossingDartEquiv_apply,
          crossingIndexEquiv_inl,DoubleTwistSeifertPermutation.dartClock,
          DoubleTwistCrossingIndex.sourceClock,DoubleTwistCrossingIndex.traversalClock,
          DoubleTwistCrossingIndex.physicalBoxTraversal]
      · norm_num
        constructor
        · intro h
          have hn : TwoBoxProjection.cellSource (2*m) a<TwoBoxProjection.cellSource (2*m) b := by linarith
          have hh := (cellSource_lt_iff m a b).mp hn
          linarith
        · intro h
          have hn : DoubleTwistCrossingIndex.rootParameter m a<DoubleTwistCrossingIndex.rootParameter m b := by linarith
          have hh := (cellSource_lt_iff m a b).mpr hn
          linarith
      · norm_num
        constructor <;> intro h <;> linarith [ha.1,ha.2,hb.1,hb.2,hA.1,hB.1]
      · norm_num
        constructor <;> intro h <;> linarith [ha.1,ha.2,hb.1,hb.2,hA.1,hB.1]
      · norm_num
        constructor
        · intro h
          have hn : TwoBoxProjection.cellSource (2*m) b<TwoBoxProjection.cellSource (2*m) a := by linarith
          have hh := (cellSource_lt_iff m b a).mp hn
          linarith
        · intro h
          have hn : DoubleTwistCrossingIndex.rootParameter m b<DoubleTwistCrossingIndex.rootParameter m a := by linarith
          have hh := (cellSource_lt_iff m b a).mpr hn
          linarith
    | inr b =>
      have ha := TwoBoxProjection.cellSource_mem_Ioo (2*m) a
      have hb := TwoBoxProjection.cellSource_mem_Ioo (2*m) b
      have hA := DoubleTwistCrossingIndex.rootParameter_bounds m a
      have hB := DoubleTwistCrossingIndex.rootParameter_bounds m b
      have hw := width_ge_two m
      have hA' : DoubleTwistCrossingIndex.rootParameter m a<width m-2 := by
        dsimp [width]; linarith [hA.2]
      have hB' : DoubleTwistCrossingIndex.rootParameter m b<width m-2 := by
        dsimp [width]; linarith [hB.2]
      fin_cases i <;> fin_cases j <;>
        simp only [newDartClock,TwoBoxProjection.crossingClock,crossingDartEquiv_apply,
          crossingIndexEquiv_inl,crossingIndexEquiv_inr,DoubleTwistSeifertPermutation.dartClock,
          DoubleTwistCrossingIndex.sourceClock,DoubleTwistCrossingIndex.traversalClock,
          DoubleTwistCrossingIndex.physicalBoxTraversal]
      · norm_num
        constructor <;> intro h <;> linarith [ha.1,ha.2,hb.1,hb.2,hA.1,hB.1]
      · norm_num
        constructor <;> intro h <;> linarith [ha.1,ha.2,hb.1,hb.2,hA.1,hB.1]
      · norm_num
        constructor <;> intro h <;> linarith [ha.1,ha.2,hb.1,hb.2,hA.1,hB.1]
      · norm_num
        constructor <;> intro h <;> linarith [ha.1,ha.2,hb.1,hb.2,hA.1,hB.1]
  | inr a =>
    cases r with
    | inl b =>
      have ha := TwoBoxProjection.cellSource_mem_Ioo (2*m) a
      have hb := TwoBoxProjection.cellSource_mem_Ioo (2*m) b
      have hA := DoubleTwistCrossingIndex.rootParameter_bounds m a
      have hB := DoubleTwistCrossingIndex.rootParameter_bounds m b
      have hw := width_ge_two m
      have hA' : DoubleTwistCrossingIndex.rootParameter m a<width m-2 := by
        dsimp [width]; linarith [hA.2]
      have hB' : DoubleTwistCrossingIndex.rootParameter m b<width m-2 := by
        dsimp [width]; linarith [hB.2]
      fin_cases i <;> fin_cases j <;>
        simp only [newDartClock,TwoBoxProjection.crossingClock,crossingDartEquiv_apply,
          crossingIndexEquiv_inl,crossingIndexEquiv_inr,DoubleTwistSeifertPermutation.dartClock,
          DoubleTwistCrossingIndex.sourceClock,DoubleTwistCrossingIndex.traversalClock,
          DoubleTwistCrossingIndex.physicalBoxTraversal]
      · norm_num
        constructor <;> intro h <;> linarith [ha.1,ha.2,hb.1,hb.2,hA.1,hB.1]
      · norm_num
        constructor <;> intro h <;> linarith [ha.1,ha.2,hb.1,hb.2,hA.1,hB.1]
      · norm_num
        constructor <;> intro h <;> linarith [ha.1,ha.2,hb.1,hb.2,hA.1,hB.1]
      · norm_num
        constructor <;> intro h <;> linarith [ha.1,ha.2,hb.1,hb.2,hA.1,hB.1]
    | inr b =>
      have ha := TwoBoxProjection.cellSource_mem_Ioo (2*m) a
      have hb := TwoBoxProjection.cellSource_mem_Ioo (2*m) b
      have hA := DoubleTwistCrossingIndex.rootParameter_bounds m a
      have hB := DoubleTwistCrossingIndex.rootParameter_bounds m b
      have hw := width_ge_two m
      have hA' : DoubleTwistCrossingIndex.rootParameter m a<width m-2 := by
        dsimp [width]; linarith [hA.2]
      have hB' : DoubleTwistCrossingIndex.rootParameter m b<width m-2 := by
        dsimp [width]; linarith [hB.2]
      fin_cases i <;> fin_cases j <;>
        simp only [newDartClock,TwoBoxProjection.crossingClock,crossingDartEquiv_apply,
          crossingIndexEquiv_inr,DoubleTwistSeifertPermutation.dartClock,
          DoubleTwistCrossingIndex.sourceClock,DoubleTwistCrossingIndex.traversalClock,
          DoubleTwistCrossingIndex.physicalBoxTraversal]
      · norm_num
        constructor
        · intro h
          have hn : TwoBoxProjection.cellSource (2*m) b<TwoBoxProjection.cellSource (2*m) a := by linarith
          have hh := (cellSource_lt_iff m b a).mp hn
          linarith
        · intro h
          have hn : DoubleTwistCrossingIndex.rootParameter m b<DoubleTwistCrossingIndex.rootParameter m a := by linarith
          have hh := (cellSource_lt_iff m b a).mpr hn
          linarith
      · norm_num
        constructor <;> intro h <;> linarith [ha.1,ha.2,hb.1,hb.2,hA.1,hB.1]
      · norm_num
        constructor <;> intro h <;> linarith [ha.1,ha.2,hb.1,hb.2,hA.1,hB.1]
      · norm_num
        constructor
        · intro h
          have hn : TwoBoxProjection.cellSource (2*m) a<TwoBoxProjection.cellSource (2*m) b := by linarith
          have hh := (cellSource_lt_iff m a b).mp hn
          linarith
        · intro h
          have hn : DoubleTwistCrossingIndex.rootParameter m a<DoubleTwistCrossingIndex.rootParameter m b := by linarith
          have hh := (cellSource_lt_iff m a b).mpr hn
          linarith

theorem newClock_le_iff_oldClock (m : ℕ) (d e : NewDart m) :
    newDartClock m d≤newDartClock m e ↔
      DoubleTwistSeifertPermutation.dartClock m (crossingDartEquiv m d)≤
        DoubleTwistSeifertPermutation.dartClock m (crossingDartEquiv m e) := by
  rw [← not_lt,← not_lt,newClock_lt_iff_oldClock]

/-- The finite actual positive-clock order transported to the new physical sources. -/
def sourceOrderEquiv (m : ℕ) : NewDart m ≃ Fin (8*m) :=
  (crossingDartEquiv m).trans (DoubleTwistSeifertPermutation.sourceOrderEquiv m)

theorem newClock_lt_iff_rank_lt (m : ℕ) (d e : NewDart m) :
    newDartClock m d<newDartClock m e ↔ sourceOrderEquiv m d<sourceOrderEquiv m e := by
  rw [newClock_lt_iff_oldClock,DoubleTwistSeifertPermutation.sourceClock_lt_iff_sourceRank_lt]
  rfl

def rankedNewSourcePoint (m : ℕ) (j : Fin (8*m)) : Circle :=
  TwoBoxProjection.crossingSource ((sourceOrderEquiv m).symm j).1 ((sourceOrderEquiv m).symm j).2

def rankedNewSourceClock (m : ℕ) (j : Fin (8*m)) : ℝ :=
  newDartClock m ((sourceOrderEquiv m).symm j)

theorem rankedNewSourceClock_strictMono (m : ℕ) : StrictMono (rankedNewSourceClock m) := by
  intro i j hij
  apply (newClock_lt_iff_rank_lt m _ _).mpr
  simpa only [Equiv.apply_symm_apply] using hij

theorem rankedNewSourceClock_mem_Ico (m : ℕ) (j : Fin (8*m)) :
    rankedNewSourceClock m j ∈ Ico (0 : ℝ) 28 :=
  TwoBoxProjection.crossingClock_mem_Ico _ _

theorem rankedNewSourcePoint_injective (m : ℕ) : Function.Injective (rankedNewSourcePoint m) :=
  (TwoBoxProjection.crossingSource_injective (decreasingWord m) (decreasingWord m)).comp
    (sourceOrderEquiv m).symm.injective

theorem newDiagram_preimages_in_source_order (m : ℕ) :
    (TwoBoxProjection.decreasingDiagram m m).crossingPreimages=range (rankedNewSourcePoint m) := by
  ext x
  rw [Diagram.mem_crossingPreimages_iff]
  constructor
  · rintro ⟨y,hne,he⟩
    obtain ⟨q,h | h⟩ := (TwoBoxProjection.projectedPlane_double_iff
      (decreasingWord m) (decreasingWord m) x y).mp ⟨hne,he⟩
    · refine ⟨sourceOrderEquiv m (q,0),?_⟩
      simp only [rankedNewSourcePoint,Equiv.symm_apply_apply]
      exact h.1.symm
    · refine ⟨sourceOrderEquiv m (q,1),?_⟩
      simp only [rankedNewSourcePoint,Equiv.symm_apply_apply]
      exact h.1.symm
  · rintro ⟨j,rfl⟩
    let d := (sourceOrderEquiv m).symm j
    have hd := (TwoBoxProjection.projectedPlane_double_iff (decreasingWord m) (decreasingWord m))
    change ∃ y,TwoBoxProjection.crossingSource d.1 d.2≠y ∧
      TwoBoxProjection.projectedPlane (decreasingWord m) (decreasingWord m)
        (TwoBoxProjection.crossingSource d.1 d.2)=
      TwoBoxProjection.projectedPlane (decreasingWord m) (decreasingWord m) y
    rcases d with ⟨q,i⟩
    fin_cases i
    · exact ⟨TwoBoxProjection.crossingSource q 1,(hd _ _).mpr ⟨q,Or.inl ⟨rfl,rfl⟩⟩⟩
    · exact ⟨TwoBoxProjection.crossingSource q 0,(hd _ _).mpr ⟨q,Or.inr ⟨rfl,rfl⟩⟩⟩

def sourceSuccessor (m : ℕ) : Equiv.Perm (NewDart m) :=
  ((sourceOrderEquiv m).trans (finRotate (8*m))).trans (sourceOrderEquiv m).symm

/-- Exact cyclic successor conjugacy, retaining actual positive clock direction. -/
theorem sourceSuccessor_transport (m : ℕ) (d : NewDart m) :
    crossingDartEquiv m (sourceSuccessor m d)=
      DoubleTwistSeifertPermutation.sourceSuccessor m (crossingDartEquiv m d) := by
  simp [sourceSuccessor,sourceOrderEquiv,DoubleTwistSeifertPermutation.sourceSuccessor,
    Equiv.trans_apply]

/-- Actual next-crossing predicate on the new positive source clock, including the wrap. -/
def IsNextActualSource (m : ℕ) (d e : NewDart m) : Prop :=
  (newDartClock m d<newDartClock m e ∧
    ∀ a : NewDart m,newDartClock m d<newDartClock m a → newDartClock m e≤newDartClock m a) ∨
  (newDartClock m e≤newDartClock m d ∧
    (∀ a : NewDart m,newDartClock m a≤newDartClock m d) ∧
    ∀ a : NewDart m,newDartClock m e≤newDartClock m a)

theorem sourceSuccessor_is_actual (m : ℕ) (d : NewDart m) :
    IsNextActualSource m d (sourceSuccessor m d) := by
  have h := DoubleTwistSeifertPermutation.sourceSuccessor_is_actual m (crossingDartEquiv m d)
  rw [← sourceSuccessor_transport] at h
  rcases h with h | h
  · exact Or.inl ⟨(newClock_lt_iff_oldClock m _ _).mpr h.1,
      fun a ha => (newClock_le_iff_oldClock m _ _).mpr
        (h.2 (crossingDartEquiv m a) ((newClock_lt_iff_oldClock m _ _).mp ha))⟩
  · exact Or.inr ⟨(newClock_le_iff_oldClock m _ _).mpr h.1,
      fun a => (newClock_le_iff_oldClock m _ _).mpr (h.2.1 (crossingDartEquiv m a)),
      fun a => (newClock_le_iff_oldClock m _ _).mpr (h.2.2 (crossingDartEquiv m a))⟩

theorem rightLinear_eq_scale_quarterTurn (m : ℕ) :
    rightLinear m=(leftLinear m).trans NormalizedIntegerTangle.quarterTurnLinearEquiv := by
  ext p j
  fin_cases j <;> simp [rightLinear,leftLinear,NormalizedIntegerTangle.quarterTurnLinearEquiv,
    NormalizedIntegerTangle.quarterTurn]

theorem leftAffine_y (m : ℕ) (p : R3) : leftAffine m p 1=p 1 := by rw [leftAffine_apply]; rfl

/-- The actual old reserved straight run immediately after K0, beyond its compact box. -/
theorem oldCircle_after_K0 (m : ℕ) {r : ℝ} (hr : 0<r) (hrw : r≤1/width m) :
    DoubleTwistCurve.circleCurve m
      (Circle.exp (2*Real.pi/period m*oldBoxClock m 0 0 (1+r)))=
      ![width m*(1+r),1,0] := by
  have hw := width_ge_two m
  have hwp := width_positive m
  have hwr : width m*r≤1 := by
    have h := (le_div_iff₀ hwp).mp hrw
    nlinarith
  have hwr0 := mul_pos hwp hr
  have ht : width m*(1+r) ∈ Ico (0 : ℝ) (period m) := by
    dsimp [period]
    constructor <;> nlinarith
  have hrun : width m*(1+r) ∈ DoubleTwistIntervals.runInterval m 0 := by
    norm_num [DoubleTwistIntervals.runInterval,DoubleTwistIntervals.runStart,
      DoubleTwistIntervals.runEnd,DoubleTwistIntervals.cornerStart,cornerTime,radius]
    constructor <;> nlinarith
  have hc : DoubleTwistCurve.correction m 0 (width m*(1+r)-1)=0 := by
    apply DoubleTwistCurve.correction_zero_collar
    right
    have he : width m=2*(m : ℝ)+2 := rfl
    nlinarith
  have hclock : oldBoxClock m 0 0 (1+r)=width m*(1+r) := by
    simp [oldBoxClock,DoubleTwistCrossingIndex.traversalClock,
      DoubleTwistCrossingIndex.physicalBoxTraversal,normalizedClock_eq]
  rw [hclock,DoubleTwistCurve.circleCurve_scaled_exp m _ ht,
    DoubleTwistPieceEvaluations.rawCurve_eq_runPoint m 0 _ hrun]
  simp [DoubleTwistPieceData.runPoint,DoubleTwistPieceData.runAffine,
    DoubleTwistPieceData.runCorrection,hc]

/-- Every positive interior source of the new U connector has actual y>1. -/
theorem upperConnection_y_gt {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 2) :
    1<TwoBoxTangleClosure.upperConnection r 1 := by
  have hh := Real.smoothTransition.pos_of_pos (by linarith [hr.1] : 0<r/2)
  have ht : 0<1-r/2 := by linarith [hr.2]
  have hp := mul_pos ht hh
  change 1<1+4*((1-r/2)*Real.smoothTransition (r/2))
  linarith

/-- Actual new y on the other side of the K0 seam is strictly above the old affine ray. -/
theorem newCircle_after_K0_y_gt (m : ℕ) {r : ℝ} (hr : 0<r) (hrw : r≤1/width m) :
    1<TwoBoxClosedCurve.circleCurve (decreasingWord m) (decreasingWord m)
      (Circle.exp (2*Real.pi/28*newBoxClock 0 0 (1+r))) 1 := by
  have hwp := width_positive m
  have hw := width_ge_two m
  have hwr : width m*r≤1 := by
    have h := (le_div_iff₀ hwp).mp hrw
    nlinarith
  have hm := mul_nonneg (sub_nonneg.mpr hw) hr.le
  have hr2 : r<2 := by nlinarith
  have h := TwoBoxClosedCurve.circleCurve_scaled_exp_arc (decreasingWord m) (decreasingWord m)
    (1 : Fin 8) (s := r) ⟨hr.le,hr2.le⟩
  have he : TwoBoxClosedCurve.circleCurve (decreasingWord m) (decreasingWord m)
      (Circle.exp (2*Real.pi/28*newBoxClock 0 0 (1+r)))=
      TwoBoxTangleClosure.upperConnection r := by
    simpa [newBoxClock,DoubleTwistCrossingIndex.physicalBoxTraversal,TwoBoxClosedCurve.arcOffset,
      TwoBoxClosedCurve.prescribedArc,TwoBoxClosedCurve.pairIndex,TwoBoxClosedCurve.actualConnection] using h
  rw [he]
  exact upperConnection_y_gt ⟨hr,hr2⟩

/-- Exact actual collar obstruction: the compact box affine equality cannot be
extended to the closed curves by the natural linear box source clock. -/
theorem actual_after_K0_ne (m : ℕ) {r : ℝ} (hr : 0<r) (hrw : r≤1/width m) :
    leftAffine m (DoubleTwistCurve.circleCurve m
      (Circle.exp (2*Real.pi/period m*oldBoxClock m 0 0 (1+r))))≠
      TwoBoxClosedCurve.circleCurve (decreasingWord m) (decreasingWord m)
        (Circle.exp (2*Real.pi/28*newBoxClock 0 0 (1+r))) := by
  intro he
  have hy := congrFun he 1
  rw [leftAffine_y,oldCircle_after_K0 m hr hrw] at hy
  have hn := newCircle_after_K0_y_gt m hr hrw
  change 1=TwoBoxClosedCurve.circleCurve (decreasingWord m) (decreasingWord m)
    (Circle.exp (2*Real.pi/28*newBoxClock 0 0 (1+r))) 1 at hy
  linarith

/-- There is no full closed-curve seam germ identity under these otherwise valid
whole-box affine maps and clocks. No equality of all endpoint jets is claimed. -/
theorem actual_K0_seam_not_eventuallyEq (m : ℕ) :
    ¬(fun r : ℝ => leftAffine m (DoubleTwistCurve.circleCurve m
        (Circle.exp (2*Real.pi/period m*oldBoxClock m 0 0 (1+r))))) =ᶠ[𝓝 0]
      (fun r : ℝ => TwoBoxClosedCurve.circleCurve (decreasingWord m) (decreasingWord m)
        (Circle.exp (2*Real.pi/28*newBoxClock 0 0 (1+r)))) := by
  intro he
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp he
  let r : ℝ := min δ (1/width m)/2
  have hr : 0<r := div_pos (lt_min hδ (div_pos (by norm_num) (width_positive m))) (by norm_num)
  have hrd : r<δ := by
    have hmin := min_le_left δ (1/width m)
    dsimp [r] at hr ⊢
    linarith
  have hrw : r≤1/width m := by
    have hmin := min_le_right δ (1/width m)
    dsimp [r] at hr ⊢
    linarith
  have hdist : dist r 0<δ := by simpa [Real.dist_eq,abs_of_pos hr] using hrd
  exact actual_after_K0_ne m hr hrw (hh hdist)

theorem over_swap_transport (m : ℕ) (q : NewIndex m) :
    (TwoBoxProjection.decreasingDiagram m m).over
        (swapDouble (TwoBoxProjection.crossingDouble (decreasingWord m) (decreasingWord m) q))=
      (DoubleTwistDiagram.actualDiagram m).over
        (swapDouble (DoubleTwistDiagram.actualCrossingDouble m (crossingIndexEquiv m q))) := by
  rw [(TwoBoxProjection.decreasingDiagram m m).over_swap,
    (DoubleTwistDiagram.actualDiagram m).over_swap,over_transport]

/-- Literal whole-box clock relation, including the direction of each traversal. -/
theorem oldBoxClock_affine (m : ℕ) (p i : Fin 2) (s : ℝ) :
    oldBoxClock m p i s=boxStart m (DoubleTwistCrossingIndex.physicalBoxTraversal p i)+
      width m*(if boxOrientation (DoubleTwistCrossingIndex.physicalBoxTraversal p i)=1 then s else 1-s) := by
  fin_cases p <;> fin_cases i <;>
    norm_num [oldBoxClock,DoubleTwistCrossingIndex.traversalClock,
      DoubleTwistCrossingIndex.physicalBoxTraversal,boxStart,boxOrientation,normalizedClock_eq] <;> ring

/-- The actual one-sided source neighborhoods inside a box lie in its entire verified compact interval. -/
theorem inner_collar_mem (m : ℕ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) (1/width m) ∨ s ∈ Icc (1-1/width m) 1) :
    s ∈ Icc (0 : ℝ) 1 := by
  have hp := width_positive m
  have hw := width_ge_two m
  have hd : 1/width m≤1 := by
    apply (div_le_iff₀ hp).mpr
    linarith
  rcases hs with hs | hs
  · exact ⟨hs.1,le_trans hs.2 hd⟩
  · exact ⟨by linarith [hs.1],hs.2⟩

theorem leftAffine_oldCircle_inner_collars (m : ℕ) (i : Fin 2) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) (1/width m) ∨ s ∈ Icc (1-1/width m) 1) :
    leftAffine m (DoubleTwistCurve.circleCurve m
        (Circle.exp (2*Real.pi/period m*oldBoxClock m 0 i s)))=
      TwoBoxClosedCurve.circleCurve (decreasingWord m) (decreasingWord m)
        (Circle.exp (2*Real.pi/28*newBoxClock 0 i s)) :=
  leftAffine_oldCircle_box m i (inner_collar_mem m hs)

theorem rightAffine_oldCircle_inner_collars (m : ℕ) (i : Fin 2) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) (1/width m) ∨ s ∈ Icc (1-1/width m) 1) :
    rightAffine m (DoubleTwistCurve.circleCurve m
        (Circle.exp (2*Real.pi/period m*oldBoxClock m 1 i s)))=
      TwoBoxClosedCurve.circleCurve (decreasingWord m) (decreasingWord m)
        (Circle.exp (2*Real.pi/28*newBoxClock 1 i s)) :=
  rightAffine_oldCircle_box m i (inner_collar_mem m hs)

/-- Genuine inverse normalized source for the whole actual old compact box clock.
This is a real affine coordinate; it is not a global Circle diffeomorphism. -/
def normalizedBoxSource (m : ℕ) (p i : Fin 2) (t : ℝ) : ℝ :=
  let b := DoubleTwistCrossingIndex.physicalBoxTraversal p i
  if boxOrientation b=1 then (t-boxStart m b)/width m
    else 1-(t-boxStart m b)/width m

theorem oldBoxClock_normalizedBoxSource (m : ℕ) (p i : Fin 2) (t : ℝ) :
    oldBoxClock m p i (normalizedBoxSource m p i t)=t := by
  rw [oldBoxClock_affine]
  unfold normalizedBoxSource
  by_cases h : boxOrientation (DoubleTwistCrossingIndex.physicalBoxTraversal p i)=1
  <;> simp only [h,ite_true,ite_false]
  <;> field_simp [width_nonzero m] <;> ring

theorem normalizedBoxSource_oldBoxClock (m : ℕ) (p i : Fin 2) (s : ℝ) :
    normalizedBoxSource m p i (oldBoxClock m p i s)=s := by
  rw [normalizedBoxSource,oldBoxClock_affine]
  by_cases h : boxOrientation (DoubleTwistCrossingIndex.physicalBoxTraversal p i)=1
  <;> simp only [h,ite_true,ite_false]
  <;> field_simp [width_nonzero m] <;> ring

theorem normalizedBoxSource_mem (m : ℕ) (p i : Fin 2) {t : ℝ}
    (ht : t ∈ Icc (boxStart m (DoubleTwistCrossingIndex.physicalBoxTraversal p i))
      (boxStart m (DoubleTwistCrossingIndex.physicalBoxTraversal p i)+width m)) :
    normalizedBoxSource m p i t ∈ Icc (0 : ℝ) 1 := by
  have hp := width_positive m
  have hq0 : 0≤(t-boxStart m (DoubleTwistCrossingIndex.physicalBoxTraversal p i))/width m :=
    div_nonneg (sub_nonneg.mpr ht.1) hp.le
  have hq1 : (t-boxStart m (DoubleTwistCrossingIndex.physicalBoxTraversal p i))/width m≤1 := by
    apply (div_le_iff₀ hp).mpr
    linarith [ht.2]
  unfold normalizedBoxSource
  by_cases h : boxOrientation (DoubleTwistCrossingIndex.physicalBoxTraversal p i)=1
  · simp only [h,ite_true]
    exact ⟨hq0,hq1⟩
  · simp only [h,ite_false]
    exact ⟨by linarith,by linarith⟩

/-- Exact coverage of the entire old closed box interval, in both directions. -/
theorem oldBox_interval_iff (m : ℕ) (p i : Fin 2) (t : ℝ) :
    t ∈ Icc (boxStart m (DoubleTwistCrossingIndex.physicalBoxTraversal p i))
      (boxStart m (DoubleTwistCrossingIndex.physicalBoxTraversal p i)+width m) ↔
      normalizedBoxSource m p i t ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact normalizedBoxSource_mem m p i
  · intro hs
    have h := oldBoxClock_mem_box m p i hs
    rwa [oldBoxClock_normalizedBoxSource] at h

/-- Caller with arbitrary old K clock in the entire actual compact interval. -/
theorem leftAffine_oldCircle_source_interval (m : ℕ) (i : Fin 2) {t : ℝ}
    (ht : t ∈ Icc (boxStart m (DoubleTwistCrossingIndex.physicalBoxTraversal 0 i))
      (boxStart m (DoubleTwistCrossingIndex.physicalBoxTraversal 0 i)+width m)) :
    leftAffine m (DoubleTwistCurve.circleCurve m (Circle.exp (2*Real.pi/period m*t)))=
      TwoBoxClosedCurve.circleCurve (decreasingWord m) (decreasingWord m)
        (Circle.exp (2*Real.pi/28*newBoxClock 0 i (normalizedBoxSource m 0 i t))) := by
  have h := leftAffine_oldCircle_box m i (normalizedBoxSource_mem m 0 i ht)
  rwa [oldBoxClock_normalizedBoxSource] at h

/-- Caller with arbitrary old L clock in the entire actual compact interval. -/
theorem rightAffine_oldCircle_source_interval (m : ℕ) (i : Fin 2) {t : ℝ}
    (ht : t ∈ Icc (boxStart m (DoubleTwistCrossingIndex.physicalBoxTraversal 1 i))
      (boxStart m (DoubleTwistCrossingIndex.physicalBoxTraversal 1 i)+width m)) :
    rightAffine m (DoubleTwistCurve.circleCurve m (Circle.exp (2*Real.pi/period m*t)))=
      TwoBoxClosedCurve.circleCurve (decreasingWord m) (decreasingWord m)
        (Circle.exp (2*Real.pi/28*newBoxClock 1 i (normalizedBoxSource m 1 i t))) := by
  have h := rightAffine_oldCircle_box m i (normalizedBoxSource_mem m 1 i ht)
  rwa [oldBoxClock_normalizedBoxSource] at h

end KnotHolonomy.Family.TwoBoxFamilyCoordinates
