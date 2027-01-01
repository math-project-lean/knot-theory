import SC221030AffineSimplexClosureV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Filter
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
/-- Equality on the source interior extends to every closed source face,
using only the proved geometry of the actual coordinate simplex. -/
theorem affine_closed_continuous_gluing {B : Type*} [TopologicalSpace B] [T2Space B]
 (m : ℕ) (U V : Set (IF01.Coordinates m)) (hU : IsOpen U) (hV : IsOpen V)
 (f g : IF01.Coordinates m → B)
 (hf : ContinuousOn f (IF01.coordinateSimplex m ∩ U))
 (hg : ContinuousOn g (IF01.coordinateSimplex m ∩ V))
 (he : ∀ y ∈ interior (IF01.coordinateSimplex m), y ∈ U → y ∈ V → f y = g y)
 (z : IF01.Coordinates m) (hz : z ∈ IF01.coordinateSimplex m)
 (hzU : z ∈ U) (hzV : z ∈ V) : f z = g z := by
 have hzcl : z ∈ closure (interior (IF01.coordinateSimplex m)) := by
   rwa [affine_simplex_closure_interior]
 have : NeBot (nhdsWithin z (interior (IF01.coordinateSimplex m))) :=
   mem_closure_iff_nhdsWithin_neBot.mp hzcl
 have hKU : IF01.coordinateSimplex m ∩ U ∈ nhdsWithin z (interior (IF01.coordinateSimplex m)) := by
   filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hzU)] with y hy hu
   exact ⟨interior_subset hy, hu⟩
 have hKV : IF01.coordinateSimplex m ∩ V ∈ nhdsWithin z (interior (IF01.coordinateSimplex m)) := by
   filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hzV)] with y hy hv
   exact ⟨interior_subset hy, hv⟩
 have cf := (hf z ⟨hz,hzU⟩).mono_left
   (show nhdsWithin z (interior (IF01.coordinateSimplex m)) ≤ nhdsWithin z (IF01.coordinateSimplex m ∩ U) from
     le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hKU))
 have cg := (hg z ⟨hz,hzV⟩).mono_left
   (show nhdsWithin z (interior (IF01.coordinateSimplex m)) ≤ nhdsWithin z (IF01.coordinateSimplex m ∩ V) from
     le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hKV))
 have he' : f =ᶠ[nhdsWithin z (interior (IF01.coordinateSimplex m))] g := by
   filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hzU),
    mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hzV)] with y hy hu hv
   exact he y hy hu hv
 exact tendsto_nhds_unique cf (cg.congr' he'.symm)
#print axioms affine_closed_continuous_gluing
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
