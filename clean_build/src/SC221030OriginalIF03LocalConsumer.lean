import SC221030ClosedSimplexCutoff
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Filter Manifold MeasureTheory
open scoped ContDiff Manifold Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
/-- The actual IF03 Stokes theorem applied to source coefficients smooth
only near the closed simplex. The extension is a cutoff of the FORM. -/
theorem original_IF03_local_stokes (k : ℕ)
 (a : IF01.Coordinates (k+1) → (IF01.Coordinates (k+1)) [⋀^Fin k]→L[ℝ] ℂ)
 (b : IF01.Coordinates (k+1) → (IF01.Coordinates (k+1)) [⋀^Fin (k+1)]→L[ℝ] ℂ)
 (O : Set (IF01.Coordinates (k+1))) (hO : IsOpen O)
 (hK : IF01.coordinateSimplex (k+1) ⊆ O) (ha : ContDiffOn ℝ ∞ a O)
 (hD : ∀ z ∈ IF01.coordinateSimplex (k+1), extDerivWithin a O z = b z) :
 (∫ y in IF01.coordinateSimplex (k+1), b y (Pi.basisFun ℝ (Fin (k+1)))) =
 IF03.boundaryIntegral k a := by
 obtain ⟨g,hg,hga⟩ := closed_simplex_smooth_cutoff (k+1) O hO hK a ha
 have he (z : IF01.Coordinates (k+1)) (hz : z ∈ IF01.coordinateSimplex (k+1)) :
   g =ᶠ[nhds z] a := hga.filter_mono (nhds_le_nhdsSet hz)
 have hval (z : IF01.Coordinates (k+1)) (hz : z ∈ IF01.coordinateSimplex (k+1)) : g z = a z :=
   (he z hz).eq_of_nhds
 have hd (z : IF01.Coordinates (k+1)) (hz : z ∈ IF01.coordinateSimplex (k+1)) : extDeriv g z = b z := by
   rw [← hD z hz]
   have hfd := fderivWithin_eq_fderiv (hO.uniqueDiffOn z (hK hz))
     ((ha.contDiffAt (hO.mem_nhds (hK hz))).differentiableAt (by simp))
   unfold extDeriv extDerivWithin
   rw [hfd,(he z hz).fderiv_eq]
 calc
   _ = (∫ y in IF01.coordinateSimplex (k+1), extDeriv g y (Pi.basisFun ℝ (Fin (k+1)))) := by
     apply integral_congr_ae
     filter_upwards [ae_restrict_mem (IF01.coordinateSimplex_isCompact (k+1)).isClosed.measurableSet] with y hy
     exact congrArg (fun q => q (Pi.basisFun ℝ (Fin (k+1)))) (hd y hy).symm
   _ = IF03.boundaryIntegral k g := actualIF03Data.simplexStokes k g hg
   _ = IF03.boundaryIntegral k a := by
     unfold IF03.boundaryIntegral
     apply Finset.sum_congr rfl
     intro i _
     congr 1
     apply integral_congr_ae
     filter_upwards [ae_restrict_mem (IF01.coordinateSimplex_isCompact k).isClosed.measurableSet] with y hy
     unfold IF03.faceCoefficient
     rw [hval (IF03.coordinateFace k i y) (IF03.coordinateFace_mem k i hy)]
#print axioms original_IF03_local_stokes
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
