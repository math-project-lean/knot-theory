import FirstProduct
import I13OriginalOperatorNormalization
import PlusRead036
import P053E28ProductFrames
import ReadSymbol036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000
namespace Knot036.Tail
open Set
open Filter
open Function
open MeasureTheory
open Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart
open Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace
open KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets
open NativeInvariantSmoothing
open P038Geometry

open Knot036.Gaussian
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
local notation "std" d:arg => (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
local notation "O" => NativeOrdered 4 1 W
local notation "II" => NativeOrdered 4 2 W
local notation "AA" => NativeAlternating 4 2 W
local notation "TT" => W × NativeAlternating 4 2 W
local notation "GG" => Plane →L[ℝ] Plane →L[ℝ] ℝ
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


def frameVector (R : Frame4) (k : Fin 4) := R (unit k)
def twoStar (g : GG) (t : AA) := P037Hodge.calibratedHodge (std 4) g 1 t

theorem frame_star (g : GG) (R : Frame4)
    (hd : 0 < ((std 4).toMatrix (frameVector R)).det)
    (hg : ∀ i j, g (frameVector R i) (frameVector R j) = if i = j then 1 else 0)
    (T : AA) (k : Fin 6) :
    let e := frameVector R
    twoStar g T ![e (pairFirst k),e (pairSecond k)] =
      T ![e (pairFirst (complementaryPair k)),e (pairSecond (complementaryPair k))] := by
  have he (j : Fin 4) : R ((std 4) j) = frameVector R j := by
    simp only [frameVector,unit,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
  exact congrFun (normalized_frame g (frameVector R) R he hd hg T) k

def firstAlt (ξ : Plane →L[ℝ] ℝ) (a : O) :=
  realAlternationLinear 4 2 W (firstProduct ξ a)

def pairSym (g : GG) (e : Fin 4 → Plane) (ξ : Plane →L[ℝ] ℝ) (a : O) : TT :=
  (-(∑ j, ξ (e j) • a ![e j]),
    Real.sqrt 2 • ((1/2 : ℝ) • (firstAlt ξ a + twoStar g (firstAlt ξ a))))

theorem symbol_frame (g : GG) (R : Frame4) (C : W ≃ₗᵢ[ℝ] RGB)
    (hd : 0 < ((std 4).toMatrix (frameVector R)).det)
    (hg : ∀ i j, g (frameVector R i) (frameVector R j) = if i = j then 1 else 0)
    (ξ : Plane →L[ℝ] ℝ) (a : O) :
    let e := frameVector R
    plusRead C e (pairSym g e ξ a) =
    ∑ j, ξ (e j) • primary j (stack (fun i => C (a ![e i]))) := by
  let e := frameVector R
  let z := fun i => ξ (e i)
  let v := fun j => a ![e j]
  let t := firstAlt ξ a
  have hs (i j : Fin 4) : t ![e i,e j] = physicalW z v i j := by
    dsimp only [t,firstAlt]
    rw [realAlternationLinear_two,pure_slots,pure_slots]
    rfl
  refine read_symbol C e ξ a (pairSym g e ξ a).1 (pairSym g e ξ a).2 rfl ?_
  intro k
  change Real.sqrt 2 • ((1/2 : ℝ) • (t ![e (pairFirst k),e (pairSecond k)] +
    twoStar g t ![e (pairFirst k),e (pairSecond k)])) = _
  rw [hs]
  have hk := frame_star g R hd hg t k
  exact congrArg (fun u => Real.sqrt 2 • ((1/2 : ℝ) • (physicalW z v (pairFirst k) (pairSecond k) + u))) (hk.trans (hs _ _))

variable (U : Set Plane) (g : Plane → GG)
  (symm : ∀ z ∈ U, ∀ v w, g z v w = g z w v)
  (pos : ∀ z ∈ U, ∀ v, v ≠ 0 → 0 < g z v v)

def onFrame (z : Plane) : Frame4 := (coframeField U g symm pos (std 4) z).symm
def onSource (C : W ≃ₗᵢ[ℝ] RGB) (z : Plane) : O ≃L[ℝ] Fibre :=
  sourceFrameField U g symm pos (std 4) C z

local notation "Fr" => onFrame U g symm pos
local notation "Sp" => onSource U g symm pos

theorem onFrame_basis (z : Plane) (hz : z ∈ U) (j : Fin 4) :
    frameVector ((Fr) z) j = unitFrameField U g symm pos (std 4) j z := by
  have h := coframeField_inverse_basis U g symm pos (std 4) z hz j
  rw [EuclideanSpace.basisFun_apply] at h
  exact h

theorem onFrame_metric (z : Plane) (hz : z ∈ U) (j k : Fin 4) :
    g z (frameVector ((Fr) z) j) (frameVector ((Fr) z) k) = if j=k then 1 else 0 := by
  rw [onFrame_basis U g symm pos z hz, onFrame_basis U g symm pos z hz]
  exact unitFrameField_orthonormal U g symm pos (std 4) j k z hz

theorem onSource_value (C : W ≃ₗᵢ[ℝ] RGB) (z : Plane) (hz : z ∈ U) (a : O) :
    (Sp) C z a = stack (fun i => C (a ![frameVector ((Fr) z) i])) := by
  apply (WithLp.ext_iff 2).mpr
  funext k
  obtain ⟨⟨j,c⟩,rfl⟩ := pack.surjective k
  rw [stack_read,onFrame_basis U g symm pos z hz j]
  have ht : (fun _ : Fin 1 => unitFrameField U g symm pos (std 4) j z) =
      ![unitFrameField U g symm pos (std 4) j z] := by funext i; fin_cases i; rfl
  have h := sourceFrameField_apply U g symm pos (std 4) C z hz a j c
  rw [ht] at h
  exact h

#print axioms frameVector
#print axioms twoStar
#print axioms frame_star
#print axioms firstAlt
#print axioms pairSym
#print axioms symbol_frame
#print axioms onFrame
#print axioms onSource
#print axioms onFrame_basis
#print axioms onFrame_metric
#print axioms onSource_value
end Knot036.Tail
end
