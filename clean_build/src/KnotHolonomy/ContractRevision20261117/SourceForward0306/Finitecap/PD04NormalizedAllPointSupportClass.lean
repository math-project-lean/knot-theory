import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalCompactHomology
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04RationalAllPointSupportRestriction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
open GC01 DG01 DG01.RationalCap
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
def shift (p c : E) := (Homeomorph.addRight (c-p) : E ≃ₜ E)
theorem shift_avoids (p c : E) : MapsTo (shift p c) ({p}ᶜ) ({c}ᶜ) := by
  intro x hx he
  change x + (c-p) = c at he
  apply hx
  change x = p
  calc
    x = (x+(c-p))-(c-p) := by abel
    _ = c-(c-p) := congrArg (fun z => z-(c-p)) he
    _ = p := by abel
def shiftZ (n : ℕ) (p c : E) := integralRelativeHomologyMap n (shift p c : C(E,E)) (shift_avoids p c)
def shiftQ (n : ℕ) (p c : E) := (TopPair.singularHomologyMap (subsetMap (shift p c : C(E,E)) (shift_avoids p c)) coeff n).hom
theorem supported_integer_and_rational_readback (n : ℕ) {c : E} (hc : c ∈ K) (hK : IsCompact K)
    (ζ : integralLocalHomology n c) :
    ∃ z : integralRelativeHomology n Kᶜ, ∀ p : K,
      shiftZ n p.val c (restrictZ n (singleton_subset_iff.mpr p.property) z) = ζ ∧
      shiftQ n p.val c (restrictQ n (singleton_subset_iff.mpr p.property)
        ((integerToRationalRelativeH Kᶜ n).hom z)) = (integerToRationalRelativeH ({c}ᶜ) n).hom ζ := by
  obtain ⟨r,hr⟩ := hK.isBounded.subset_closedBall c
  have rpos : 0 ≤ r := by simpa using hr hc
  obtain ⟨b,read,_⟩ := existsUnique_closedBall_class_with_normalized_local_maps n c r rpos ζ
  refine ⟨restrictZ n hr b,fun p => ?_⟩
  have h := read p.val (hr p.property)
  have hc' := LinearMap.congr_fun (restrictZ_comp n hr (singleton_subset_iff.mpr p.property)) b
  let z := restrictZ n hr b
  have hZ : shiftZ n p.val c (restrictZ n (singleton_subset_iff.mpr p.property) z) = ζ :=
    (congrArg (shiftZ n p.val c) hc').trans h
  refine ⟨hZ,?_⟩
  have map1 := actual_integral_pair_map_readback (ContinuousMap.id E)
    (show MapsTo (ContinuousMap.id E) Kᶜ ({p.val}ᶜ) from fun _ hy hh => hy ((singleton_subset_iff.mpr p.property) hh)) n z
  have map2 := actual_integral_pair_map_readback (shift p.val c : C(E,E)) (shift_avoids p.val c) n
    (restrictZ n (singleton_subset_iff.mpr p.property) z)
  exact ((congrArg (shiftQ n p.val c) map1).trans map2).trans (congrArg (integerToRationalRelativeH ({c}ᶜ) n).hom hZ)
#print axioms supported_integer_and_rational_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
