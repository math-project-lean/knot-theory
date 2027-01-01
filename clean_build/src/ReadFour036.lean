import PlusUndo036
import CapPrincipal036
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
open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets NativeInvariantSmoothing P038Geometry

def capBasis {d : ℕ} (h : d = 4) : Module.Basis (Fin 4) ℝ (NativeE d) := by
  subst d; exact (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {m : ℕ} (hm : m = 4) (U : Set (NativeE m))
  (g : NativeE m → NativeE m →L[ℝ] NativeE m →L[ℝ] ℝ)
  (symm : ∀ z ∈ U, ∀ v w, g z v w = g z w v)
  (pos : ∀ z ∈ U, ∀ v, v ≠ 0 → 0 < g z v v)
  (C : W ≃ₗᵢ[ℝ] RGB)
local notation "std" d:arg => (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
local notation "E" => NativeE m
local notation "O" => NativeOrdered m 1 W
local notation "AA" => NativeAlternating m 2 W
local notation "TT" => W × NativeAlternating m 2 W

def starFour (z : E) (t : AA) : AA :=
  P037Hodge.calibratedHodge (capBasis hm) (g z) 1 t
def srcFour : E → O ≃L[ℝ] Fibre := by
  subst m
  exact onSource U g symm pos C
def tgtFour : E → TT →L[ℝ] Fibre := by
  subst m
  exact onTarget U g symm pos C
def backFour : E → Fibre →L[ℝ] TT := by
  subst m
  exact fun z => plusUndo C (onFrame U g symm pos z)

local notation "SR" => srcFour hm U g symm pos C
local notation "TR" => tgtFour hm U g symm pos C
local notation "BR" => backFour hm U g symm pos C
local notation "fr" z:arg => (fun j => unitFrameField U g symm pos (std m) j z)

theorem four_smooth (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun z => ((SR) z).toContinuousLinearMap) U ∧
    ContDiffOn ℝ ∞ (fun z => ((SR) z).symm.toContinuousLinearMap) U ∧
    ContDiffOn ℝ ∞ (TR) U ∧ ContDiffOn ℝ ∞ (BR) U := by
  subst m
  obtain ⟨_,hi,hs,hr,ht⟩ := read_smooth U g symm pos C hg
  exact ⟨hs,hr,ht,plusUndo_smooth C U (onFrame U g symm pos) hi⟩

private def oneSlot (I : Type*) : (Fin 1 → I) ≃ I where
  toFun p := p 0
  invFun j := fun _ => j
  left_inv p := funext (fun k => congrArg p (Subsingleton.elim 0 k))
  right_inv _ := rfl

theorem srcFour_norm (z : E) (hz : z ∈ U) (s : O) :
    ‖(SR) z s‖ ^ 2 = orderedCoefficientEnergy (fr z) s := by
  subst m
  refine (sourceFrameField_norm_sq U g symm pos (std 4) C z hz s).trans ?_
  symm
  refine Fintype.sum_equiv (oneSlot (Fin 4)) _ _ ?_
  intro p
  exact congrArg (fun w : Fin 1 → Plane => ‖s w‖ ^ 2)
    (funext fun k => congrArg (fun i => unitFrameField U g symm pos (std 4) i z)
      (congrArg p (Subsingleton.elim k 0)))

theorem tgtFour_norm (z : E) (hz : z ∈ U)
    (hd : 0 < ((std m).toMatrix (fr z)).det)
    (t : TT) (hs : starFour hm g z t.2 = t.2) :
    (‖(TR) z t‖ ^ 2 = ‖t.1‖ ^ 2 + (1/2 : ℝ) *
      orderedCoefficientEnergy (fr z) t.2.toContinuousMultilinearMap) ∧
    (BR) z ((TR) z t) = t := by
  subst m
  let R := onFrame U g symm pos z
  let e := frameVector R
  have he : e = fun j => unitFrameField U g symm pos (std 4) j z :=
    funext (onFrame_basis U g symm pos z hz)
  have hd' : 0 < ((std 4).toMatrix e).det := by rw [he]; exact hd
  have hp (k : Fin 6) : t.2 ![e (pairFirst k), e (pairSecond k)] =
      t.2 ![e (pairFirst (complementaryPair k)), e (pairSecond (complementaryPair k))] := by
    have h := frame_star (g z) R hd' (onFrame_metric U g symm pos z hz) t.2 k
    change twoStar (g z) t.2 = t.2 at hs
    rw [hs] at h
    exact h
  refine ⟨(plusRead_norm C e t hp).trans ?_,plusUndo_left C R t hp⟩
  rw [he]
  rfl

#print axioms capBasis
#print axioms starFour
#print axioms srcFour
#print axioms tgtFour
#print axioms backFour
#print axioms four_smooth
#print axioms srcFour_norm
#print axioms tgtFour_norm
end Knot036.Tail
end
