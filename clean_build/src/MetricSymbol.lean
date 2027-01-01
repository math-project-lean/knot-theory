import JetOutput
import SixPointEnergy
import P053E28ProductFrames

noncomputable section
namespace Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeInvariantSmoothing
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open Knot036.Gaussian
open scoped BigOperators Matrix
set_option quotPrecheck false
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1650000
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
local notation "std" d:arg => (EuclideanSpace.basisFun (Fin d) ℝ).toBasis

def EnergyLaw (d : ℕ) (g : NativeE d →L[ℝ] NativeE d →L[ℝ] ℝ)
    (H : NativeAlternating d 2 W → NativeAlternating d 2 W) : Prop :=
  ∀ (e : Fin d → NativeE d) (f : NativeE d ≃L[ℝ] NativeE d),
    (∀ j, f ((std d) j) = e j) → 0 < ((std d).toMatrix e).det →
    (∀ i j, g (e i) (e j) = if i = j then 1 else 0) →
    ∀ (c : NativeE d →L[ℝ] ℝ) (a : NativeOrdered d 1 W),
    let t := firstProduct c a
    let s := realAlternationLinear d 2 W t
    let u := Real.sqrt 2 • ((1/2 : ℝ) • (s + H s))
    ‖-∑ j, t (fun _ => e j)‖ ^ 2 +
      (1/2 : ℝ) * (∑ p : Fin 2 → Fin d, ‖u ![e (p 0),e (p 1)]‖ ^ 2) =
      (∑ i, (c (e i)) ^ 2) * ∑ j, ‖a ![e j]‖ ^ 2

private theorem normalized_frame (g : E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (e : Fin 4 → E4) (f : E4 ≃L[ℝ] E4)
    (hef : ∀ j, f ((std 4) j) = e j) (hd : 0 < ((std 4).toMatrix e).det)
    (hg : ∀ i j, g (e i) (e j) = if i = j then 1 else 0)
    (T : NativeAlternating 4 2 W) :
    actualTwoFormFrameCoefficient (P037Hodge.calibratedHodge (std 4) g 1 T) e =
      actualTwoFormCoefficientHodge (actualTwoFormFrameCoefficient T e) := by
  have he : ⇑((std 4).map f.toLinearEquiv) = e := funext hef
  have hM : P026Hodge.baseMatrix (std 4) f = (std 4).toMatrix e := by
    rw [← he]
    ext j k
    simp only [P026Hodge.baseMatrix,LinearMap.toMatrix_apply,
      Module.Basis.toMatrix_apply,Module.Basis.map_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.coe_coe,ContinuousLinearEquiv.coe_toLinearEquiv]
    rfl
  have hb : P026Hodge.metricGram ((std 4).map f.toLinearEquiv) g = 1 := by
    ext j k
    simp only [P026Hodge.metricGram,LinearMap.BilinForm.toMatrix_apply,
      ContinuousLinearMap.toBilinForm_apply, Matrix.one_apply]
    exact (congrArg₂ (fun v w : E4 => g v w) (hef j) (hef k)).trans (hg j k)
  have ht := P053E28ProductFrames.calibratedHodge_unitFrame (std 4) g f
    (by rw [hM]; exact hd) hb T
  rw [he] at ht
  exact ht

private theorem pure_slots {d : ℕ}
    (c : NativeE d →L[ℝ] ℝ) (a : NativeOrdered d 1 W) (x y : NativeE d) :
    firstProduct c a ![x,y] = c x • a ![y] := by
  rw [firstProduct_apply]
  have ht : (fun k : Fin 1 => (![x,y] : Fin 2 → NativeE d) k.succ) = ![y] := by
    funext k; fin_cases k; rfl
  rw [ht]
  rfl

private theorem pure_diagonal {d : ℕ}
    (c : NativeE d →L[ℝ] ℝ) (a : NativeOrdered d 1 W) (x : NativeE d) :
    firstProduct c a (fun _ => x) = c x • a ![x] := by
  have ht : (fun _ : Fin 2 => x) = ![x,x] := by funext k; fin_cases k <;> rfl
  rw [ht]
  exact pure_slots c a x x

private theorem alternating_swap (T : NativeAlternating 4 2 W) (x y : E4) :
    T ![x,y] = -T ![y,x] := by
  have h := T.toAlternatingMap.map_swap ![y,x] (by decide : (0 : Fin 2) ≠ 1)
  convert h using 1
  apply congrArg T
  funext j
  fin_cases j <;> rfl

theorem calibrated_energy (g : E4 →L[ℝ] E4 →L[ℝ] ℝ) :
    EnergyLaw (W:=W) 4 g (P037Hodge.calibratedHodge (std 4) g 1) := by
  intro e f hef hd hg c a
  let t := firstProduct c a
  let s := realAlternationLinear 4 2 W t
  let H := fun t : NativeAlternating 4 2 W => P037Hodge.calibratedHodge (std 4) g 1 t
  let u := Real.sqrt 2 • ((1/2 : ℝ) • (s + H s))
  let z := fun i => c (e i)
  let v := fun j => a ![e j]
  have hs (i j : Fin 4) : s ![e i,e j] = physicalW z v i j := by
    dsimp only [s,t]
    rw [realAlternationLinear_two, pure_slots, pure_slots]
    rfl
  have hH (k : Fin 6) : H s ![e (pairFirst k),e (pairSecond k)] =
      physicalW z v (pairFirst (complementaryPair k)) (pairSecond (complementaryPair k)) := by
    exact (congrFun (normalized_frame g e f hef hd hg s) k).trans (hs _ _)
  refine six_point_energy z v (-(∑ j, t (fun _ => e j))) (fun i j => u ![e i,e j])
    (fun i j => alternating_swap u _ _) (fun j =>
      u.map_eq_zero_of_eq _ (i:=0) (j:=1) rfl (by decide)) ?_ ?_
  · simp only [t, pure_diagonal]; rfl
  · intro k
    change Real.sqrt 2 • ((1/2 : ℝ) • (s ![e (pairFirst k),e (pairSecond k)] +
      H s ![e (pairFirst k),e (pairSecond k)])) = _
    rw [hs,hH]

variable {M : Type*} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (g : NativeMetricData A) (H : NativeHodgeTwoData A V) (i : A.Chart) (x : A.Model)

theorem symbol_energy (hx : x ∈ A.domain i)
    (hlaw : EnergyLaw A.dimension (g.tensor i x) (H.star i x))
    (c : A.Model →L[ℝ] ℝ) (a : NativeOrdered A.dimension 1 (V i)) :
    let e := Geometry.GG37.nativeMetricFrame A g i x
    let u := sym g H i x c a
    ‖u.1‖ ^ 2 + (1/2 : ℝ) * (∑ p : Fin 2 → Fin A.dimension, ‖u.2 ![e (p 0),e (p 1)]‖ ^ 2) =
      (∑ j, (c (e j)) ^ 2) * ∑ j, ‖a ![e j]‖ ^ 2 := by
  exact hlaw (Geometry.GG37.nativeMetricFrame A g i x) (Geometry.GG37.nativeMetricFrameCLE A g i x hx)
    (Geometry.GG37.nativeMetricFrameCLE_apply_basis A g i x hx)
    (Geometry.GG37.nativeMetricFrame_positive_Gram A g i x hx).1
    (Geometry.GG37.nativeMetricFrame_orthonormal A g i x hx) c a

#print axioms EnergyLaw
#print axioms calibrated_energy
#print axioms symbol_energy
end Knot036.Cutoff
end
