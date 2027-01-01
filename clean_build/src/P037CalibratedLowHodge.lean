import P037CalibratedHodge
import P026HodgeLowDegreeSlots

/-! Signed metric Hodge readouts in degrees zero and one. The output is the
actual full alternating four/three tensor, and covariance uses the original
coefficient map once and the true derivative in every output slot. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1200000
open Set Function
open scoped BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037Hodge
open P026Hodge
universe u v w
variable {V : Type u} {W : Type v}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def calibratedZero (G : Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ) (a : V) :=
  (s*Real.sqrt G.det) • a

def calibratedOne (G : Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ) (c : Fin 4 → V) :=
  (s*Real.sqrt G.det) • matrixApply G⁻¹ c

theorem calibrated_gram_sqrt (R G H : Matrix (Fin 4) (Fin 4) ℝ)
    (si sj : ℝ) (hi : si^2=1) (hj : sj^2=1)
    (hp : 0<sj*R.det*si) (hg : R.transpose*H*R=G) :
    si*Real.sqrt G.det=R.det*(sj*Real.sqrt H.det) := by
  have hd : G.det=R.det^2*H.det := by
    rw [←hg,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose];ring
  rw [hd,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,←mul_assoc,
    calibrated_abs si sj R.det hi hj hp]
  ring

theorem calibrated_gram_inverse (R G H : Matrix (Fin 4) (Fin 4) ℝ)
    (si sj : ℝ) (hp : 0<sj*R.det*si) (hg : R.transpose*H*R=G) :
    R⁻¹*H⁻¹=G⁻¹*R.transpose := by
  have hn : R.det≠0 := by intro h;rw [h,mul_zero,zero_mul] at hp;exact lt_irrefl _ hp
  have ht : IsUnit R.transpose.det := by
    rw [Matrix.det_transpose];exact isUnit_iff_ne_zero.mpr hn
  rw [←hg,Matrix.mul_inv_rev,Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]
  rw [R.transpose.nonsing_inv_mul ht,Matrix.mul_one]

theorem calibratedZero_pullback (R G H : Matrix (Fin 4) (Fin 4) ℝ)
    (si sj : ℝ) (hi : si^2=1) (hj : sj^2=1)
    (hp : 0<sj*R.det*si) (hg : R.transpose*H*R=G) (a : V) :
    R.det • calibratedZero H sj a=calibratedZero G si a := by
  unfold calibratedZero
  rw [smul_smul,calibrated_gram_sqrt R G H si sj hi hj hp hg]

theorem calibratedOne_pullback (R G H : Matrix (Fin 4) (Fin 4) ℝ)
    (si sj : ℝ) (hi : si^2=1) (hj : sj^2=1)
    (hp : 0<sj*R.det*si) (hg : R.transpose*H*R=G) (c : Fin 4 → V) :
    threeFormPullback R (calibratedOne H sj c)=calibratedOne G si (oneFormPullback R c) := by
  unfold threeFormPullback calibratedOne oneFormPullback
  rw [matrixApply_smul,smul_smul,←matrixApply_mul,
    calibrated_gram_inverse R G H si sj hp hg,matrixApply_mul,
    ←calibrated_gram_sqrt R G H si sj hi hj hp hg]

theorem calibratedZero_map (e : V →L[ℝ] W) (G : Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ) (a : V) :
    calibratedZero G s (e a)=e (calibratedZero G s a) := (e.map_smul _ _).symm

theorem calibratedOne_map (e : V →L[ℝ] W) (G : Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ) (c : Fin 4 → V) :
    calibratedOne G s (fun i => e (c i))=fun i => e (calibratedOne G s c i) := by
  unfold calibratedOne
  rw [matrixApply_map]
  funext i
  exact (e.map_smul _ _).symm

variable {X : Type w} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (b : Module.Basis (Fin 4) ℝ X)

def calibratedHodge0 (g : X →L[ℝ] X →L[ℝ] ℝ) (s : ℝ)
    (T : X [⋀^Fin 0]→L[ℝ] V) := topForm b (calibratedZero (metricGram b g) s (T 0))

def calibratedHodge1 (g : X →L[ℝ] X →L[ℝ] ℝ) (s : ℝ)
    (T : X [⋀^Fin 1]→L[ℝ] V) := threeForm b (calibratedOne (metricGram b g) s (oneCoefficients b T))

theorem calibratedHodge0_all_slots
    (g h : X →L[ℝ] X →L[ℝ] ℝ) (f : X ≃L[ℝ] X) (e : V →L[ℝ] W)
    (si sj : ℝ) (hi : si^2=1) (hj : sj^2=1)
    (hp : 0<sj*f.toLinearMap.det*si)
    (hg : ∀ v w, h (f v) (f w)=g v w)
    (T : X [⋀^Fin 0]→L[ℝ] V) (T' : X [⋀^Fin 0]→L[ℝ] W)
    (hT : T' 0=e (T 0)) (v : Fin 4 → X) :
    calibratedHodge0 b h sj T' (fun i => f (v i))=e (calibratedHodge0 b g si T v) := by
  have hdet : 0<sj*(baseMatrix b f).det*si := by
    simpa only [baseMatrix,LinearMap.det_toMatrix] using hp
  unfold calibratedHodge0
  rw [topForm_pullback,hT,calibratedZero_pullback _ _ _ si sj hi hj hdet
    (metricGram_covariant b g h f hg),calibratedZero_map,topForm_map]

theorem calibratedHodge1_all_slots
    (g h : X →L[ℝ] X →L[ℝ] ℝ) (f : X ≃L[ℝ] X) (e : V →L[ℝ] W)
    (si sj : ℝ) (hi : si^2=1) (hj : sj^2=1)
    (hp : 0<sj*f.toLinearMap.det*si)
    (hg : ∀ v w, h (f v) (f w)=g v w)
    (T : X [⋀^Fin 1]→L[ℝ] V) (T' : X [⋀^Fin 1]→L[ℝ] W)
    (hT : ∀ v, T' ![f v]=e (T ![v])) (v : Fin 3 → X) :
    calibratedHodge1 b h sj T' (fun i => f (v i))=e (calibratedHodge1 b g si T v) := by
  have hdet : 0<sj*(baseMatrix b f).det*si := by
    simpa only [baseMatrix,LinearMap.det_toMatrix] using hp
  unfold calibratedHodge1
  rw [threeForm_pullback,calibratedOne_pullback _ _ _ si sj hi hj hdet
    (metricGram_covariant b g h f hg),oneCoefficients_covariant b f e T T' hT,
    calibratedOne_map,threeForm_map]

#print axioms calibratedHodge0_all_slots
#print axioms calibratedHodge1_all_slots
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037Hodge
