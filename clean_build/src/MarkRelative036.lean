import AddedCapsRead
import RetainedBackEnergy
import IncomingZone
import TargetMatch
import FlatTargetMatch036
import CochainOff036
import OrdinaryExtension036
import PointMultiplicity036
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 725000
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

variable {M : Type} [TopologicalSpace M] {N : NativeAtlasData M} {n : ℕ}

variable (N : NativeAtlasData M) (i : N.Chart) (b : N.Model)
    (L : IF01.Coordinates 4 →L[ℝ] N.Model)
    (hm : MapsTo (fun y => b + L y) (Icc 0 1) (N.domain i))
open DG01.RationalCap
variable [T2Space M]

theorem mark_class (e : M → OpenPartialHomeomorph M E4) (h : ∀ p, p ∈ (e p).source)
  (z : ↥(((Singular (Y:=M)).chainComplex rationalCoeff).cycles 4))
  (hmark : ∀ p, (PD06.absoluteRestriction M 4 {p}).hom ((((Singular (Y:=M)).chainComplex rationalCoeff).homologyπ 4).hom z) =
    PD05.primitivePointOrientation (X:=M) (E:=E4) 4 PD04.literalFourClass e h p)
    (p : M) :
    (((qSubsetPair {p}ᶜ).chainComplex DG01.coeff).homologyπ 4).hom
      ((HomologicalComplex.cyclesMap (qSubsetπ {p}ᶜ) 4).hom z) =
      PD05.primitivePointOrientation (X:=M) (E:=E4) 4 PD04.literalFourClass e h p := by
  have ht := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (qSubsetπ {p}ᶜ) 4) z
  have hp := hmark p
  have hh : PD06.absoluteRestriction M 4 {p} = HomologicalComplex.homologyMap (qSubsetπ {p}ᶜ) 4 :=
    P040DG06Glue.absoluteRestriction_is_quotient (TopCat.of M) 4 {p}
  rw [hh] at hp
  exact ht.symm.trans hp

theorem compare_class (e : M → OpenPartialHomeomorph M E4) (h : ∀ p, p ∈ (e p).source)
  (z : ↥(((Singular (Y:=M)).chainComplex rationalCoeff).cycles 4))
  (hmark : ∀ p, (PD06.absoluteRestriction M 4 {p}).hom ((((Singular (Y:=M)).chainComplex rationalCoeff).homologyπ 4).hom z) =
    PD05.primitivePointOrientation (X:=M) (E:=E4) 4 PD04.literalFourClass e h p)
    (p : M) (f : C(E4,M)) (hw : MapsTo f PD06.wall {p}ᶜ) (m : ℤ)
    (hj : integralRelativeHomologyMap 4 f hw PD06.wallCubeClass =
      m • (PD05.actualPhysicalChartNormalizingIso 4 (e p) p (h p)).inv.hom PD04.literalFourClass) :
    (((qSubsetPair {p}ᶜ).chainComplex DG01.coeff).homologyπ 4).hom
      (rationalImageCycle 4 f hw PD06.wallCubeCycle) =
    (((qSubsetPair {p}ᶜ).chainComplex DG01.coeff).homologyπ 4).hom
      (m • (HomologicalComplex.cyclesMap (qSubsetπ {p}ᶜ) 4).hom z) := by
  rw [rationalImageCycle_class, map_zsmul,mark_class e h z hmark p]
  change (integerToRationalRelativeH {p}ᶜ 4).hom
    (integralRelativeHomologyMap 4 f hw PD06.wallCubeClass) = _
  rw [hj, map_zsmul]
  rfl

theorem box_localized (e : M → OpenPartialHomeomorph M E4) (h : ∀ p, p ∈ (e p).source)
  (z : ↥(((Singular (Y:=M)).chainComplex rationalCoeff).cycles 4))
  (hmark : ∀ p, (PD06.absoluteRestriction M 4 {p}).hom ((((Singular (Y:=M)).chainComplex rationalCoeff).homologyπ 4).hom z) =
    PD05.primitivePointOrientation (X:=M) (E:=E4) 4 PD04.literalFourClass e h p)
    [CompactSpace M] (B : NativeAtlasLaws N) (T : isLinearAtlas N)
    (hz : (((Singular (Y:=M)).chainComplex rationalCoeff).iCycles 4).hom z ∈ lifted N 4)
    (p : M) (hw : MapsTo (boxMap N i b L hm) PD06.wall {p}ᶜ) :
    let m := jump p (e p) (h p) (boxMap N i b L hm) hw
    ∃ K, IsCompact K ∧ p ∉ K ∧ ∃ c : Ch M 5,
      boxChain N i b L hm - m • (((Singular (Y:=M)).chainComplex rationalCoeff).iCycles 4).hom z - face M 4 c ∈ onSet K 4 ∧
      boxChain N i b L hm - m • (((Singular (Y:=M)).chainComplex rationalCoeff).iCycles 4).hom z - face M 4 c ∈ lifted N 4 := by
  let m := jump p (e p) (h p) (boxMap N i b L hm) hw
  apply lift_away B T p _ _ (native_box N i b L hm)
    ((lifted N 4).toAddSubgroup.zsmul_mem hz m)
  apply lifting_relation {p}ᶜ _ _
    (compare_class e h z hmark p _ hw m (jump_value p (e p) (h p) _ hw)) _ _
    (marked_cube N i b L hm p hw)
  rw [map_zsmul,map_zsmul]
  exact congrArg (fun v => m • v) (ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (qSubsetπ {p}ᶜ) 4) z)

#print axioms mark_class
#print axioms compare_class
#print axioms box_localized
end Knot036.Box
end
