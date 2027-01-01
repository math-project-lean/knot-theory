import SC22AbsoluteIntegration
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22
open SC20Actual SC22R1
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

theorem absoluteIntegration_rat_smul (k : ℕ) (r : ℚ)
    (omega : SC01.OmegaF x d n hn k) :
    absoluteIntegration x d n hn k (r • omega) = r • absoluteIntegration x d n hn k omega := by
  apply SSet.chainComplex_hom_ext
  intro s
  simp only [absoluteIntegration, Linear.comp_smul, ι_cochainOfValues]
  ext q
  change q.down • simplexIntegral x d n hn k s.val s.property (r • omega) =
    r • (q.down • simplexIntegral x d n hn k s.val s.property omega)
  rw [← IsScalarTower.algebraMap_smul ℂ r omega, simplexIntegral_smul,
    IsScalarTower.algebraMap_smul]
  exact smul_comm _ _ _

/-- The actual form-to-cochain map is Q-linear, with no scalar extension
or rational-valued substitution for the complex integral. -/
def absoluteIntegrationLinear (k : ℕ) :
    SC01.OmegaF x d n hn k →ₗ[ℚ] Cochain (actualSmoothSingular x d n hn) k where
  toFun := absoluteIntegration x d n hn k
  map_add' := absoluteIntegration_add x d n hn k
  map_smul' := absoluteIntegration_rat_smul x d n hn k

#print axioms absoluteIntegrationLinear
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22
