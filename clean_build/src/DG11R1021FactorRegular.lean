import DG11R1021Joint
noncomputable section
set_option autoImplicit false
open Function Filter
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1021
open KnotHolonomy.Dots.SharedGeometry
/-- Full rank in an old parameterization forces full rank in a genuine new
parameterization, using the actual local factorization and chain rule. -/
theorem regular_from_source_factor
 (Hold Hnew φ:E4→E4) (a:E4)
 (hn:DifferentiableAt ℝ Hnew (φ a))
 (hp:DifferentiableAt ℝ φ a)
 (he:Hold=ᶠ[𝓝 a] (Hnew∘φ)) (hb:Bijective (fderiv ℝ Hold a)) :
 Bijective (fderiv ℝ Hnew (φ a)) := by
 have hd:fderiv ℝ Hold a=(fderiv ℝ Hnew (φ a)).comp (fderiv ℝ φ a):=by
   rw [he.fderiv_eq]
   exact fderiv_comp a hn hp
 have hs:Surjective (fderiv ℝ Hnew (φ a)):=by
   intro v
   obtain ⟨u,hu⟩:=hb.2 v
   refine ⟨fderiv ℝ φ a u,?_⟩
   rw [hd] at hu
   exact hu
 exact ⟨(LinearMap.injective_iff_surjective).mpr hs,hs⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1021
