import SC221030ActualGluedNativeExteriorV2
import Mathlib.Geometry.Manifold.PartitionOfUnity
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
/-- A form smooth on a genuine open neighborhood of the closed simplex
has a global smooth extension agreeing on a neighborhood of the simplex.
Only a scalar smooth cutoff is extended, not a target-valued simplex. -/
theorem closed_simplex_smooth_cutoff {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
 (m : ℕ) (O : Set (IF01.Coordinates m)) (hO : IsOpen O)
 (hK : IF01.coordinateSimplex m ⊆ O) (a : IF01.Coordinates m → B)
 (ha : ContDiffOn ℝ ∞ a O) :
 ∃ g : IF01.Coordinates m → B, ContDiff ℝ ∞ g ∧
   g =ᶠ[nhdsSet (IF01.coordinateSimplex m)] a := by
 have hd : Disjoint Oᶜ (IF01.coordinateSimplex m) := by
   rw [Set.disjoint_left]
   intro y hy hyK
   exact hy (hK hyK)
 obtain ⟨chi,hzero,hone,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
   (n:=⊤) 𝓘(ℝ, IF01.Coordinates m) hO.isClosed_compl (IF01.coordinateSimplex_isCompact m).isClosed hd
 have hchi : ContDiff ℝ ∞ (fun y => chi y) := contMDiff_iff_contDiff.mp chi.contMDiff
 let g : IF01.Coordinates m → B := fun y => chi y • a y
 refine ⟨g,?_,?_⟩
 · apply contDiff_iff_contDiffAt.mpr
   intro y
   by_cases hy : y ∈ O
   · exact hchi.contDiffAt.smul (ha.contDiffAt (hO.mem_nhds hy))
   · have he : g =ᶠ[nhds y] (fun _ => (0:B)) := by
       filter_upwards [hzero.filter_mono (nhds_le_nhdsSet hy)] with z hz
       simp only [g,hz,zero_smul]
     exact contDiffAt_const.congr_of_eventuallyEq he
 · filter_upwards [hone] with y hy
   simp only [g,hy,one_smul]
#print axioms closed_simplex_smooth_cutoff
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
