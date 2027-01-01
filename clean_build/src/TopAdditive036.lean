import ProjectedHomotopy036
import SC25CenteredCubeGeometry
import TwelvePrimal
import OutgoingRetainedBand
import TwinSquare
import OriginalPhysicalSquare
import SlidePoint036
import AbsolutePair036
import ChangeMark036
import LiftingForms036
import SurfaceJoin036
import TwoLinear036
import SectionPath036
import ClassEquivalence036
import PointSplit036
import NativeChain036
import SurfaceRep036
import RawSquare036
import RawTest036
import TwoThom036
import ModelPairing036
import TwoLinearAction036
import CrossInduction036
import CastTwo036
import UnitCup036
import ChartRay036
import BallAngles036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial ContDiff
namespace Knot036.Box
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual AD01Reentry1013 AD01Reentry1014 AD02Reentry1015 AD03Reentry1023 P009Relative
open Knot036.Chains OX07 SC24 SC22R1 SC25
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261110.SourceOriginalRationalAWCap001
open DifferentialGeometry.Topology
open scoped Manifold

variable {M : Type} [TopologicalSpace M] {N : NativeAtlasData M}

private theorem simplex_integral_additive (I : OX04Input N) (a b d : InvariantForm N 4)
    (h : ∀ i z, z ∈ N.domain i → a.coefficient i z = b.coefficient i z + d.coefficient i z)
    (s : (nativeSSet N) _⦋4⦌) :
    OX07.simplexIntegral N I 4 s a =
      OX07.simplexIntegral N I 4 s b + OX07.simplexIntegral N I 4 s d := by
  unfold OX07.simplexIntegral
  calc
    _ = coefficientIntegral 4
        (pullbackCoefficient N I 4 4 s b + pullbackCoefficient N I 4 4 s d) := by
      apply coefficientIntegral_congr
      intro z hz
      obtain ⟨i, U, hU, hzU, f, hf, hm, hRead⟩ := actual_native_affine_lift N 4 s z hz
      change I.coefficient 4 4 s a z = I.coefficient 4 4 s b z + I.coefficient 4 4 s d z
      rw [I.readback 4 4 s a i U hU f hf hm hRead z hz hzU,
        I.readback 4 4 s b i U hU f hf hm hRead z hz hzU,
        I.readback 4 4 s d i U hU f hf hm hRead z hz hzU, h i (f z) (hm hzU)] <;>
        exact ContinuousAlternatingMap.ext (fun _ => rfl)
    _ = _ := by
      have hInt (A : InvariantForm N 4) :
          MeasureTheory.IntegrableOn
            (fun z => pullbackCoefficient N I 4 4 s A z (Pi.basisFun ℝ (Fin 4)))
            (IF01.coordinateSimplex 4) MeasureTheory.volume :=
        ContinuousOn.integrableOn_compact (IF01.coordinateSimplex_isCompact 4)
          ((pullbackCoefficient_smooth N I 4 4 s A).continuousOn.eval_const _)
      unfold coefficientIntegral
      simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply]
      exact MeasureTheory.integral_add (hInt b) (hInt d)

local instance (X : SSet.{0}) (i : ℕ) : AddCommGroup (SC20Actual.Cochain X i) :=
  inferInstanceAs (AddCommGroup (((X.chainComplex rationalCoeff).X i) ⟶ complexCoeff))

theorem additive_evaluation (I : OX04Input N) (a b d : InvariantForm N 4)
    (u v w : SC20Actual.Cochain (OX07.ordinarySSet (M := M)) 4)
    (hu : cochainPullback (nativeInclusion N) 4 u = OX07.integration N I 4 a)
    (hv : cochainPullback (nativeInclusion N) 4 v = OX07.integration N I 4 b)
    (hw : cochainPullback (nativeInclusion N) 4 w = OX07.integration N I 4 d)
    (h : ∀ i z, z ∈ N.domain i → a.coefficient i z = b.coefficient i z + d.coefficient i z) :
    ∀ t : Ch M 4, t ∈ lifted N 4 → u.hom t = v.hom t + w.hom t := by
  have hC : OX07.integration N I 4 a = OX07.integration N I 4 b + OX07.integration N I 4 d := by
    apply SC28ComplexPairing.cochain_ext_simplex _ 4
    intro s
    have hSum :
        simplexValue (nativeSSet N) 4 (OX07.integration N I 4 b + OX07.integration N I 4 d) s =
          simplexValue (nativeSSet N) 4 (OX07.integration N I 4 b) s +
            simplexValue (nativeSSet N) 4 (OX07.integration N I 4 d) s := by
      rfl
    rw [hSum, OX07.integration_generator, OX07.integration_generator, OX07.integration_generator]
    exact simplex_integral_additive I a b d h s
  intro t ht
  obtain ⟨tN, hN⟩ := ht
  have hRead (C : SC20Actual.Cochain (OX07.ordinarySSet (M := M)) 4)
      (β : InvariantForm N 4)
      (hβ : cochainPullback (nativeInclusion N) 4 C = OX07.integration N I 4 β) :
      C.hom t = (OX07.integration N I 4 β).hom tN := by
    have h := congrArg (fun F : SC20Actual.Cochain (nativeSSet N) 4 => F.hom tN) hβ
    change C.hom (((inclusion (nativeSingular N)).f 4).hom tN) =
      (OX07.integration N I 4 β).hom tN at h
    exact (congrArg C.hom hN).symm.trans h
  rw [hRead u a hu, hRead v b hv, hRead w d hw]
  have hEval := congrArg (fun F : SC20Actual.Cochain (nativeSSet N) 4 => F.hom tN) hC
  exact hEval

#print axioms additive_evaluation

end Knot036.Box
end
