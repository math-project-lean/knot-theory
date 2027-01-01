import K036PhysicalDiagonals
import PhysicalTargetBack
import TopPatch036
import TopAdditive036
import PositiveBox036
import BoxCenter036
import TopEval036
import MarkRelative036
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
    (E : E4 ≃L[ℝ] N.Model) (I : OX04Input N) (D : OX04DRInput N I) (d4 : N.dimension = 4)
    [T2Space M] [CompactSpace M] (B : NativeAtlasLaws N) (T : isLinearAtlas N)
    (e : M → OpenPartialHomeomorph M E4) (h : ∀ p, p ∈ (e p).source)
    (z : ↥(((Singular (Y:=M)).chainComplex rationalCoeff).cycles 4))

include B T in
theorem centered_read (hmark : ∀ p, (PD06.absoluteRestriction M 4 {p}).hom ((((Singular (Y:=M)).chainComplex rationalCoeff).homologyπ 4).hom z) =
      PD05.primitivePointOrientation (X:=M) (E:=E4) 4 PD04.literalFourClass e h p)
    (hz : (((Singular (Y:=M)).chainComplex rationalCoeff).iCycles 4).hom z ∈ lifted N 4)
    (i : N.Chart) (c : E4) (hc : E c ∈ N.domain i)
    (r : ℝ) (hr : 0 < r)
    (hm : MapsTo (fun y => boxStart (N:=N) E c r + boxSlope (N:=N) E r y)
      (Icc 0 1) (N.domain i))
    (hw : MapsTo (boxMap N i (boxStart (N:=N) E c r) (boxSlope (N:=N) E r) hm)
      PD06.wall {N.projection i (E c)}ᶜ) :
    ReadBox (N:=N) E (topEval I D d4 ((((Singular (Y:=M)).chainComplex rationalCoeff).iCycles 4).hom z)) i (E c)
      (jump (N.projection i (E c)) (e _) (h _) (boxMap N i _ _ hm) hw) := by
  obtain ⟨K,hK,hp,v,hv,ht⟩ := box_localized N i _ _ hm e h z hmark B T hz _ hw
  refine ⟨Kᶜ,hK.isClosed.isOpen_compl.mem_nhds hp,?_⟩
  intro a ha hu
  have hh := topEval_multiple I D d4 ((((Singular (Y:=M)).chainComplex rationalCoeff).iCycles 4).hom z) i _ _ hm _ a K
    (fun j y hy hyy => hu j y hy (fun hnot => hnot hyy)) v hv ht
  rw [hh]
  refine ⟨box_integral_re_nonneg N i _ _ hm E r hr rfl a (ha i),?_⟩
  intro hvp
  apply box_integral_re_pos N i _ _ hm E r hr rfl a (ha i)
  obtain ⟨y,hy,hyy⟩ := center_inside (N:=N) E c r
  exact ⟨y,hy, by rw [hyy]; exact hvp⟩

include B T in
theorem all_read (hmark : ∀ p, (PD06.absoluteRestriction M 4 {p}).hom ((((Singular (Y:=M)).chainComplex rationalCoeff).homologyπ 4).hom z) =
      PD05.primitivePointOrientation (X:=M) (E:=E4) 4 PD04.literalFourClass e h p)
    (hz : (((Singular (Y:=M)).chainComplex rationalCoeff).iCycles 4).hom z ∈ lifted N 4)
    (i : N.Chart) (x : N.Model) (hx : x ∈ N.domain i) :
    ∃ m, ReadBox (N:=N) E (topEval I D d4 ((((Singular (Y:=M)).chainComplex rationalCoeff).iCycles 4).hom z)) i x m := by
  obtain ⟨c,rfl⟩ := E.surjective x
  obtain ⟨r,hr,hm,hw⟩ := small_center N i E c hx
  exact ⟨_,centered_read E I D d4 B T e h z hmark hz i c hx r hr hm hw⟩

#print axioms centered_read
#print axioms all_read
end Knot036.Box
end
