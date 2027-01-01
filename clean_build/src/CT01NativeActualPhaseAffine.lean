import CT01NativeActualBoxPhase
noncomputable section
set_option autoImplicit false
open Set
open KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine
open KnotHolonomy.Family.DoubleTwistLayout
open KnotHolonomy.Family.DoubleTwistCrossingIndex
open CT01NativeActualBoxPhase
namespace CT01NativeActualPhaseAffine

def rawSign (p i : Fin 2) : ℝ := if p=i then 1 else -1
def rawSlope (m : ℕ) (hm : 0 < m) (p i : Fin 2) (w : Width) : ℝ :=
  rawSign p i * (lastWidthClock m hm w - firstWidthClock m hm w)
def rawAffine (m : ℕ) (hm : 0 < m) (p i : Fin 2) (w : Width) (v : ℝ) : ℝ :=
  rawBandPhase m hm p i w 0 + rawSlope m hm p i w * v

theorem actual_raw_box_delta (m : ℕ) (p i : Fin 2) (x y : ℝ) :
    traversalClock m (physicalBoxTraversal p i) y - traversalClock m (physicalBoxTraversal p i) x =
    rawSign p i * (y-x) := by
  fin_cases p <;> fin_cases i
  · change (y+1)-(x+1)=1*(y-x)
    ring
  · change (4*width m+13-y)-(4*width m+13-x)=(-1)*(y-x)
    ring
  · change (3*width m+9-y)-(3*width m+9-x)=(-1)*(y-x)
    ring
  · change (5*width m+25+y)-(5*width m+25+x)=1*(y-x)
    ring

theorem actual_raw_phase_affine (m : ℕ) (hm : 0 < m) (p i : Fin 2) (w : Width) (u : unitInterval) :
    rawBandPhase m hm p i w u = rawAffine m hm p i w u.val := by
  have z : sourceBandClock m hm w 0 = firstWidthClock m hm w := by
    change firstWidthClock m hm w + (lastWidthClock m hm w - firstWidthClock m hm w)*0 =
      firstWidthClock m hm w
    ring
  have h := actual_raw_box_delta m p i (sourceBandClock m hm w 0) (sourceBandClock m hm w u)
  change rawBandPhase m hm p i w u - rawBandPhase m hm p i w 0 =
    rawSign p i * (sourceBandClock m hm w u-sourceBandClock m hm w 0) at h
  rw [z] at h
  unfold sourceBandClock at h
  unfold rawAffine rawSlope
  linear_combination h

theorem opposite_native_raw_multiplier (p : Fin 2) : rawSign p 0 = - rawSign p 1 := by
  fin_cases p
  · change (1:ℝ) = -(-1)
    norm_num
  · rfl

#print axioms actual_raw_box_delta
#print axioms actual_raw_phase_affine
#print axioms opposite_native_raw_multiplier
end CT01NativeActualPhaseAffine
