import SegmentPotential036
import DualSpan036
import TwelvePrimal
import OutgoingRetainedBand
import TwinSquare
import OriginalPhysicalSquare
import SlidePoint036
import AbsolutePair036
import ChangeMark036
import LiftingForms036
import SurfaceJoin036
import SectionPath036
import ClassEquivalence036
import NativeChain036
import SurfaceRep036
import RawSquare036
import RawTest036
import TopPatch036
import TwoThom036
import ModelPairing036
import TwoLinearAction036
import CrossInduction036
import CastTwo036
import FrameMarked036
import UnitCup036
import ChartRay036
import ExceptionalMatrix036
import RealTopCup036
import RationalAW036
import BallAngles036
import RatKronecker036
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial ContDiff
namespace Knot036.Pairing
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual AD01Reentry1013 AD01Reentry1014 AD02Reentry1015 AD03Reentry1023 P009Relative
open Knot036.Chains OX07 SC24 SC22R1 SC25
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261110.SourceOriginalRationalAWCap001
open DifferentialGeometry.Topology
open scoped Manifold
open P040DG11 P040OriginalX DG01.RationalCap
local instance (X : SSet.{0}) (i : ℕ) : AddCommGroup (SC20Actual.Cochain X i) :=
  inferInstanceAs (AddCommGroup (((X.chainComplex rationalCoeff).X i) ⟶ complexCoeff))

open MeasureTheory
variable {M : Type} [TopologicalSpace M] {N : NativeAtlasData M}
variable (N : NativeAtlasData M) (i : N.Chart) (x y : N.Model)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, x + t • (y-x) ∈ N.domain i)

private theorem co_one (z : IF01.Coordinates 1) :
    z ∈ IF01.coordinateSimplex 1 ↔ z 0 ∈ Icc (0:ℝ) 1 := by
  simp [IF01.coordinateSimplex,Fin.forall_fin_one,Fin.sum_univ_one]

theorem int_one (a : ℝ → ℂ) :
    (∫ v in IF01.coordinateSimplex 1, a (v 0)) = ∫ t in Icc (0:ℝ) 1, a t := by
  let f := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hf : MeasurePreserving f volume volume :=
    measurePreserving_funUnique volume (Fin 1)
  have h := (hf.restrict_preimage (measurableSet_Icc (a:=(0:ℝ)) (b:=1))).integral_comp
    f.measurableEmbedding a
  have hs : f ⁻¹' Icc (0:ℝ) 1 = IF01.coordinateSimplex 1 := by
    ext v
    exact (co_one v).symm
  rw [hs] at h
  exact h

def lineEdge (N : NativeAtlasData M) (i : N.Chart) (x y : N.Model)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, x + t • (y-x) ∈ N.domain i) : (nativeSSet N) _⦋1⦌ := by
  let D : (Fin 2 → ℝ) → N.Model := fun z => x + z 1 • (y-x)
  have hD : ContDiff ℝ ∞ D := contDiff_const.add ((contDiff_apply ℝ ℝ (1:Fin 2)).smul contDiff_const)
  have hin (u : Convexity.StdSimplex ℝ (Fin 2)) : D u.weights ∈ N.domain i :=
    hm (u.weights 1) ((co_one _).mp (barycentricTail_mem 1 u))
  let g : C(Convexity.StdSimplex ℝ (Fin 2), M) :=
    ⟨fun u => N.projection i (D u.weights),
      (N.projection_continuous i).comp_continuous
        (by change Continuous (fun u : Convexity.StdSimplex ℝ (Fin 2) => x + u.weights 1 • (y-x)); fun_prop) hin⟩
  let s := (TopCat.toSSetObjEquiv (TopCat.of M) (Opposite.op ⦋1⦌)).symm g
  refine ⟨s,?_⟩
  intro u
  refine ⟨i,D ⁻¹' N.domain i,(N.domain_open i).preimage hD.continuous,hin u, D,
    hD.contDiffOn, fun _ h => h, fun v _ => ?_⟩
  change spl s v = _
  unfold s spl
  rw [Equiv.apply_symm_apply] <;> rfl

theorem line_read (u : Convexity.StdSimplex ℝ (Fin 2)) :
    spl (lineEdge N i x y hm).val u = N.projection i (x + u.weights 1 • (y-x)) := by
  simp only [lineEdge, spl, Equiv.apply_symm_apply] <;> rfl

theorem line_integral (I : OX04Input N) (a : InvariantForm N 1) :
    OX07.simplexIntegral N I 1 (lineEdge N i x y hm) a =
      ∫ t in Icc (0:ℝ) 1, SC03.complexOneCovector (a.coefficient i (x+t • (y-x))) (y-x) := by
  let L : IF01.Coordinates 1 →L[ℝ] N.Model := (ContinuousLinearMap.proj (0 : Fin 1)).smulRight (y-x)
  let F := fun v => x + L v
  let U := F ⁻¹' N.domain i
  have hF : ContDiff ℝ ∞ F := contDiff_const.add L.contDiff
  have hu := (N.domain_open i).preimage hF.continuous
  let s := lineEdge N i x y hm
  have hin (v) (hv : v ∈ IF01.coordinateSimplex 1) : v ∈ U := hm _ ((co_one _).mp hv)
  have hr (v) (hv : v ∈ IF01.coordinateSimplex 1) (hv' : v ∈ U) :
      N.projection i (F v) = spl s.val (affineSimplexPoint 1 v hv) := by
    unfold s
    rw [line_read]
    have h0 := congrFun (barycentricTail_affineSimplexPoint 1 v hv) 0
    exact congrArg (fun t : ℝ => N.projection i (x + t • (y-x))) h0.symm
  refine Eq.trans ?_ (int_one (fun t => SC03.complexOneCovector (a.coefficient i (x+t • (y-x))) (y-x)))
  apply setIntegral_congr_fun (IF01.coordinateSimplex_isCompact 1).measurableSet
  intro v hv
  have h := I.readback 1 1 s a i U hu F hF.contDiffOn (fun _ h => h) hr v hv (hin v hv)
  have hd : fderiv ℝ F v = L := (L.hasFDerivAt.const_add x).fderiv
  change I.coefficient 1 1 s a v (Pi.basisFun ℝ (Fin 1)) = _
  rw [h,hd]
  have he : (fun j => L ((Pi.basisFun ℝ (Fin 1)) j)) = (fun _ : Fin 1 => y-x) := by
    funext j
    fin_cases j
    change (Pi.basisFun ℝ (Fin 1)) 0 0 • (y-x) = _
    simp
  change a.coefficient i (F v) (fun j => L ((Pi.basisFun ℝ (Fin 1)) j)) = _
  rw [he]
  rfl

#print axioms int_one
#print axioms lineEdge
#print axioms line_read
#print axioms line_integral
end Knot036.Pairing
end
