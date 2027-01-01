import AddedBridge
import CapDiagonal
import FinitePositive036
import VolumeWitness036
import CoherentSign036
import RegularRead036
import CenteredRead036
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
theorem positive_seed (hmark : ∀ p, (PD06.absoluteRestriction M 4 {p}).hom ((((Singular (Y:=M)).chainComplex rationalCoeff).homologyπ 4).hom z) =
      PD05.primitivePointOrientation (X:=M) (E:=E4) 4 PD04.literalFourClass e h p)
    (hz : (((Singular (Y:=M)).chainComplex rationalCoeff).iCycles 4).hom z ∈ lifted N 4)
    (i : N.Chart) (c : E4) (hc : E c ∈ N.domain i)
    (k : OpenPartialHomeomorph M E4) (hk : c ∈ k.target)
    (hread : ∀ᶠ y in 𝓝 c, k.symm y = N.projection i (E y))
    (hp : N.projection i (E c) ∈ k.source)
    (hs : PD05.physicalChartToZero 4 (e (N.projection i (E c))) (N.projection i (E c)) (h _) =
      PD05.physicalChartToZero 4 k (N.projection i (E c)) hp) :
    ∃ p, Good (N:=N) E (topEval I D d4 ((((Singular (Y:=M)).chainComplex rationalCoeff).iCycles 4).hom z)) p := by
  obtain ⟨r,hr,hm,hbox,hf⟩ := clamped_seed E i c hc k hk hread
  have heq : k (N.projection i (E c)) = c := by
    rw [← hread.self_of_nhds,k.right_inv hk]
  obtain ⟨hw,hh⟩ := regular_jump k _ hp (e _) (h _) hs c heq r hr hbox _ hf
  have hu := centered_read E I D d4 B T e h z hmark hz i c hc r hr hm hw
  obtain ⟨U,hU,hV⟩ := hu
  refine ⟨_,U,hU,fun a ha hb => ?_⟩
  have hv := (hV a ha hb).1
  rw [hh,Int.cast_one,one_mul] at hv
  exact hv

include B T in
theorem positive_class [PreconnectedSpace M] (G : NativeMetricData N)
    (hmark : ∀ p, (PD06.absoluteRestriction M 4 {p}).hom ((((Singular (Y:=M)).chainComplex rationalCoeff).homologyπ 4).hom z) =
      PD05.primitivePointOrientation (X:=M) (E:=E4) 4 PD04.literalFourClass e h p)
    (hz : (((Singular (Y:=M)).chainComplex rationalCoeff).iCycles 4).hom z ∈ lifted N 4)
    (i : N.Chart) (c : E4) (hc : E c ∈ N.domain i)
    (k : OpenPartialHomeomorph M E4) (hk : c ∈ k.target)
    (hread : ∀ᶠ y in 𝓝 c, k.symm y = N.projection i (E y))
    (hp : N.projection i (E c) ∈ k.source)
    (hs : PD05.physicalChartToZero 4 (e (N.projection i (E c))) (N.projection i (E c)) (h _) =
      PD05.physicalChartToZero 4 k (N.projection i (E c)) hp)
    (a : InvariantForm N 4) (ha : NN (N:=N) E a) (j : N.Chart) (y : N.Model)
    (hy : y ∈ N.domain j) (hpos : 0 < value (N:=N) E a j y) :
    0 < topEval I D d4 ((((Singular (Y:=M)).chainComplex rationalCoeff).iCycles 4).hom z) a := by
  obtain ⟨vol,hv⟩ := volume_witness B E G
  let F := topEval I D d4 ((((Singular (Y:=M)).chainComplex rationalCoeff).iCycles 4).hom z)
  have hadd (a b c : InvariantForm N 4) (he : ∀ i z, z ∈ N.domain i →
      a.coefficient i z = b.coefficient i z + c.coefficient i z) : F a = F b + F c := by
    have hsum := additive_evaluation I a b c _ _ _ (asCochain_read I D d4 a)
      (asCochain_read I D d4 b) (asCochain_read I D d4 c) he _ hz
    unfold F topEval
    rw [hsum]
    rfl
  obtain ⟨hg,hr⟩ := coherent_sign B E F vol hv (all_read E I D d4 B T e h z hmark hz)
    (positive_seed E I D d4 B T e h z hmark hz i c hc k hk hread hp hs)
  exact strict_positive B E F hadd hg a ha hr j y hy hpos

#print axioms positive_seed
#print axioms positive_class
end Knot036.Box
end
