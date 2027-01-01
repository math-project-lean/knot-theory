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
namespace Knot036.Chains
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual AD01Reentry1013 AD01Reentry1014 AD02Reentry1015 AD03Reentry1023 P009Relative

variable {M : Type} [TopologicalSpace M] {N : NativeAtlasData M} {n : ℕ}

theorem cell_fits (K : Species M) (s : Simp M n) (hs : s ∈ K.obj (Opposite.op ⦋n⦌))
    (q : ULift.{0} ℚ) : cell s q ∈ fits K n := by
  let b : K.toSSet _⦋n⦌ := ⟨s,hs⟩
  refine ⟨(K.toSSet.ιChainComplex (R:=rationalCoeff) b).hom q,?_⟩
  apply (weights M n).injective
  rw [bd_cell]
  have h := SSet.chainsLinearEquivFinsupp_chainComplexMap_f
    (V:=ULift.{0} ℚ) (k:=ℚ) K.toSSet K.ι ((K.toSSet.ιChainComplex (R:=rationalCoeff) b).hom q)
  refine h.trans ?_
  have he := SSet.chainsLinearEquivFinsupp_ιChainComplex (k:=ℚ) (V:=ULift.{0} ℚ) K.toSSet b q
  exact (congrArg (Finsupp.mapDomain (fun r : K.toSSet _⦋n⦌ => r.val)) he).trans
    Finsupp.mapDomain_single

theorem cell_decomposition (c : Ch M n) :
    ∑ s ∈ (weights M n c).support, cell s (weights M n c s) = c := by
  apply (weights M n).injective
  rw [map_sum]
  simp_rw [bd_cell]
  exact Finsupp.sum_single _

theorem fits_iff (K : Species M) (c : Ch M n) :
    c ∈ fits K n ↔ ∀ s, weights M n c s ≠ 0 → s ∈ K.obj (Opposite.op ⦋n⦌) := by
  constructor
  · rintro ⟨a,rfl⟩ s hs
    have he : weights M n (((inclusion K).f n).hom a) =
        Finsupp.mapDomain (fun b : K.toSSet _⦋n⦌ => b.val)
          (SSet.chainsLinearEquivFinsupp (k:=ℚ) K.toSSet (ULift.{0} ℚ) n a) :=
      SSet.chainsLinearEquivFinsupp_chainComplexMap_f K.toSSet K.ι a
    rw [he] at hs
    obtain ⟨b,rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero hs
    exact b.property
  · intro h
    rw [← cell_decomposition c]
    exact Submodule.sum_mem _ (fun s hs => cell_fits K s (h s (Finsupp.mem_support_iff.mp hs)) _)

theorem onSet_iff (U : Set M) (c : Ch M n) :
    c ∈ onSet U n ↔ ∀ s, weights M n c s ≠ 0 → ∀ z, spl s z ∈ U :=
  fits_iff _ _

theorem onSet_mono {U V : Set M} (h : U ⊆ V) : onSet U n ≤ onSet V n := by
  intro c hc
  exact (onSet_iff _ c).mpr fun s hs z => h ((onSet_iff _ c).mp hc s hs z)

theorem fits_map {m : ℕ} (K L : Species M) (F : Ch M n →ₗ[ℚ] Ch M m)
    (h : ∀ (s : Simp M n), s ∈ K.obj (Opposite.op ⦋n⦌) → ∀ q, F (cell s q) ∈ fits L m)
    {c : Ch M n} (hc : c ∈ fits K n) : F c ∈ fits L m := by
  rw [← cell_decomposition c,map_sum]
  exact Submodule.sum_mem _
    (fun s hs => h s ((fits_iff K c).mp hc s (Finsupp.mem_support_iff.mp hs)) _)

#print axioms cell_fits
#print axioms cell_decomposition
#print axioms fits_iff
#print axioms onSet_iff
#print axioms onSet_mono
#print axioms fits_map
end Knot036.Chains
end
