import TwelvePrimal
import OutgoingRetainedBand
import TwinSquare
import OriginalPhysicalSquare
import TrivialKernel036
import SlidePoint036
import SignedWedge036
import AngularLocations036
import AbsolutePair036
import ChangeMark036
import LiftingForms036
import OneTest036
import SurfaceJoin036
import SectionPath036
import ClassEquivalence036
import ClockNormalization036
import PolarReference036
import ProjectedWedge036
import NativeChain036
import SurfaceRep036
import TestCoefficient036
import RawSquare036
import RawTest036
import TopPatch036
import TwoThom036
import ModelPairing036
import TwoLinearAction036
import PolarLifting036
import CrossInduction036
import CastTwo036
import FrameMarked036
import UnitCup036
import ChartRay036
import ChartDivergence036
import ExceptionalMatrix036
import RealTopCup036
import RationalAW036
import BallAngles036
import RatKronecker036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 340000
set_option maxRecDepth 20000

open Topology Set Function
open scoped unitInterval

namespace Knot036.Membrane

open KnotHolonomy.ContractRevision20261109.SourceCapSmallConePair

@[reducible] private def sphereTop : TopologicalSpace TauCeti.Sphere2 :=
  inferInstanceAs (TopologicalSpace ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))

attribute [local instance] sphereTop

private theorem suspension_eq_pole (t : unitInterval) (z : Circle) (k : Bool) :
    TauCeti.suspensionToSphere.toFun (t, z) = pole k ↔ t.val = if k then 0 else 1 := by
  cases k
  · change TauCeti.suspensionToSphere.toFun (t, z) = TauCeti.Sphere2.south ↔ t.val = 1
    exact (TauCeti.suspensionToSphere_eq_south_iff (t, z)).trans
      ⟨fun he => congrArg Subtype.val he, (fun h => Subtype.ext h)⟩
  · change TauCeti.suspensionToSphere.toFun (t, z) = TauCeti.Sphere2.north ↔ t.val = 0
    exact (TauCeti.suspensionToSphere_eq_north_iff (t, z)).trans
      ⟨fun he => congrArg Subtype.val he, (fun h => Subtype.ext h)⟩

theorem polar_slide (b : Bool) (F : C(unitInterval × Circle, unitInterval))
    (h0 : ∀ z, (F (0, z)).val = if b then 0 else 1)
    (hi : ∀ t z, 0 < t.val → 0 < (F (t, z)).val ∧ (F (t, z)).val < 1) :
    ∃ p : C(unitInterval × ↥ComplexUnitDisk, TauCeti.Sphere2),
      (∀ t z, p (0, polarDiskPoint t z) = TauCeti.suspensionToSphere.toFun (F (t, z), z)) ∧
      (∀ u, (p (1, u)).val = poleModel b u.val) ∧
      (∀ (s : unitInterval) (u : ↥ComplexUnitDisk) (k : Bool),
        p (s, u) = pole k ↔ u.val = 0 ∧ k = b) := by
  let mix (x : (unitInterval × Circle) × unitInterval) : ℝ :=
    (1 - x.2.val) * (F x.1).val + x.2.val * (polarTime b x.1.1).val
  have hMix (x : (unitInterval × Circle) × unitInterval) : mix x ∈ unitInterval := by
    have hLeft : 0 ≤ 1 - x.2.val := sub_nonneg.mpr x.2.property.2
    have hRight : 0 ≤ x.2.val := x.2.property.1
    refine ⟨add_nonneg (mul_nonneg hLeft (F x.1).property.1)
      (mul_nonneg hRight (polarTime b x.1.1).property.1), ?_⟩
    calc
      mix x ≤ (1 - x.2.val) * 1 + x.2.val * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (F x.1).property.2 hLeft)
          (mul_le_mul_of_nonneg_left (polarTime b x.1.1).property.2 hRight)
      _ = 1 := by ring
  let height (x : (unitInterval × Circle) × unitInterval) : unitInterval := ⟨mix x, hMix x⟩
  have hS : Continuous (fun x : (unitInterval × Circle) × unitInterval => x.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hF : Continuous (fun x : (unitInterval × Circle) × unitInterval => (F x.1).val) :=
    continuous_subtype_val.comp (F.continuous.comp continuous_fst)
  have hT : Continuous (fun x : (unitInterval × Circle) × unitInterval => (polarTime b x.1.1).val) :=
    continuous_subtype_val.comp ((polarTime_cont b).comp (continuous_fst.comp continuous_fst))
  have hHeight : Continuous height :=
    (((continuous_const.sub hS).mul hF).add (hS.mul hT)).subtype_mk _
  have hCenter (s : unitInterval) (z : Circle) :
      (height ((0, z), s)).val = if b then 0 else 1 := by
    change (1 - s.val) * (F (0, z)).val + s.val * (polarTime b 0).val = _
    rw [h0 z, polarTime_zero]
    ring
  have hFirst (t : unitInterval) (z : Circle) : height ((t, z), 0) = F (t, z) := by
    apply Subtype.ext
    change mix ((t, z), 0) = _
    simp [mix]
  have hLast (t : unitInterval) (z : Circle) : height ((t, z), 1) = polarTime b t := by
    apply Subtype.ext
    change mix ((t, z), 1) = _
    simp [mix]
  have hInside (s t : unitInterval) (z : Circle) (ht : 0 < t.val) :
      0 < (height ((t, z), s)).val ∧ (height ((t, z), s)).val < 1 := by
    have hf := hi t z ht
    have hp := polarTime_inside b t ht
    have hLeft : 0 ≤ 1 - s.val := sub_nonneg.mpr s.property.2
    change 0 < mix ((t, z), s) ∧ mix ((t, z), s) < 1
    by_cases hs : s.val = 0
    · simpa [mix, hs] using hf
    · have hs' : 0 < s.val := lt_of_le_of_ne s.property.1 (Ne.symm hs)
      refine ⟨add_pos_of_nonneg_of_pos (mul_nonneg hLeft hf.1.le) (mul_pos hs' hp.1), ?_⟩
      calc
        mix ((t, z), s) < (1 - s.val) * 1 + s.val * 1 :=
          add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hf.2.le hLeft)
            (mul_lt_mul_of_pos_left hp.2 hs')
        _ = 1 := by ring
  let G : C((unitInterval × Circle) × unitInterval, TauCeti.Sphere2) :=
    ⟨fun x => TauCeti.suspensionToSphere.toFun (height x, x.1.2),
      TauCeti.suspensionToSphere.continuous.comp
        (hHeight.prodMk (continuous_snd.comp continuous_fst))⟩
  have hCollapse (z w : Circle) : G.curry (0, z) = G.curry (0, w) := by
    apply ContinuousMap.ext
    intro s
    change TauCeti.suspensionToSphere.toFun (height ((0, z), s), z) =
      TauCeti.suspensionToSphere.toFun (height ((0, w), s), w)
    exact ((suspension_eq_pole _ z b).mpr (hCenter s z)).trans
      ((suspension_eq_pole _ w b).mpr (hCenter s w)).symm
  obtain ⟨q, hq⟩ := polar_lifting G.curry hCollapse
  let p : C(unitInterval × ↥ComplexUnitDisk, TauCeti.Sphere2) :=
    q.uncurry.comp ⟨fun x => (x.2, x.1), continuous_snd.prodMk continuous_fst⟩
  have hRead (s t : unitInterval) (z : Circle) :
      p (s, polarDiskPoint t z) = TauCeti.suspensionToSphere.toFun (height ((t, z), s), z) :=
    congrArg (fun g : C(unitInterval, TauCeti.Sphere2) => g s) (hq t z)
  refine ⟨p, ?_, ?_, ?_⟩
  · intro t z
    rw [hRead, hFirst]
  · intro u
    obtain ⟨t, z, rfl⟩ := polar_onto u
    rw [hRead, hLast]
    exact poleModel_read b t z
  · intro s u k
    obtain ⟨t, z, rfl⟩ := polar_onto u
    rw [hRead, suspension_eq_pole]
    by_cases ht : t = 0
    · subst t
      have hZero : (polarDiskPoint (0 : unitInterval) z).val = 0 := by
        change (((0 : unitInterval) : ℝ) : ℂ) * (z : ℂ) = 0
        simp
      rw [hCenter, hZero]
      cases b <;> cases k <;> norm_num
    · have hR : t.val ≠ 0 := fun h => ht (Subtype.ext h)
      have hPos : 0 < t.val := lt_of_le_of_ne t.property.1 hR.symm
      have hZ : (z : ℂ) ≠ 0 := by
        intro hz
        simpa [hz] using Circle.norm_coe z
      have hNotZero : (polarDiskPoint t z).val ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hR) hZ
      have hBounds := hInside s t z hPos
      constructor
      · intro he
        exfalso
        cases k
        · exact hBounds.2.ne he
        · exact hBounds.1.ne' he
      · intro he
        exact (hNotZero he.1).elim

#print axioms polar_slide

end Knot036.Membrane
end
