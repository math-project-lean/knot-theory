import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace Knot036.ShortIndex

open Filter
open scoped Topology InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- Moving one entry of each pairing gives the derivative under the two germ identities. -/
theorem weak_pair_deriv (a b : ℝ → H) (c d : ℝ → K) (s : ℝ) (a' : H) (d' : K)
    (ha : HasDerivAt a a' s) (hb : ContinuousAt b s) (hd : HasDerivAt d d' s)
    (he : ∀ᶠ z in 𝓝 s, ⟪a z,b z⟫_ℝ = ⟪c z,d z⟫_ℝ)
    (hm : ∀ᶠ z in 𝓝 s, ⟪a s,b z⟫_ℝ = ⟪c s,d z⟫_ℝ) :
    HasDerivAt (fun z => ⟪c z,d z⟫_ℝ) (⟪a',b s⟫_ℝ + ⟪c s,d'⟫_ℝ) s := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hNear : 𝓝[≠] s ≤ 𝓝 s := nhdsWithin_le_nhds
  have hB : Tendsto b (𝓝[≠] s) (𝓝 (b s)) := hb.tendsto.mono_left hNear
  have hC : Tendsto (fun _ : ℝ => c s) (𝓝[≠] s) (𝓝 (c s)) := tendsto_const_nhds
  have hLeft : Tendsto (fun z => ⟪slope a s z,b z⟫_ℝ) (𝓝[≠] s) (𝓝 ⟪a',b s⟫_ℝ) :=
    ha.tendsto_slope.inner hB
  have hRight : Tendsto (fun z => ⟪c s,slope d s z⟫_ℝ) (𝓝[≠] s) (𝓝 ⟪c s,d'⟫_ℝ) :=
    hC.inner hd.tendsto_slope
  refine (hLeft.add hRight).congr' ?_
  filter_upwards [he.filter_mono hNear, hm.filter_mono hNear] with z hz hmz
  change ⟪slope a s z,b z⟫_ℝ + ⟪c s,slope d s z⟫_ℝ =
    slope (fun x => ⟪c x,d x⟫_ℝ) s z
  simp only [slope_def_module, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, inner_sub_right, smul_eq_mul, hz, hmz, ← mul_add, sub_add_sub_cancel]

#print axioms weak_pair_deriv

end Knot036.ShortIndex
