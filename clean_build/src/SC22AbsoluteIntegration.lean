import SC22CochainAlgebra
import SC22SimplexFaces

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open CategoryTheory
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22
open SC20Actual SC22R1
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

abbrev actualSmoothSingular : SSet.{0} := filledSmoothSingular x d n hn

/-- Integration on the literal original admissible generators, extended to
the original rational chain object with complex values. -/
def absoluteIntegration (k : ℕ) (omega : SC01.OmegaF x d n hn k) :
    Cochain (actualSmoothSingular x d n hn) k :=
  cochainOfValues (actualSmoothSingular x d n hn) k
    (fun s => simplexIntegral x d n hn k s.val s.property omega)

theorem absoluteIntegration_generator (k : ℕ) (omega : SC01.OmegaF x d n hn k)
    (s : (actualSmoothSingular x d n hn) _⦋k⦌) :
    (absoluteIntegration x d n hn k omega).hom
      (((actualSmoothSingular x d n hn).ιChainComplex (R := rationalCoeff) s).hom
        (ULift.up (1 : ℚ))) = simplexIntegral x d n hn k s.val s.property omega :=
  cochainOfValues_generator _ _ _ _

/-- The alternating face differential is exactly the one in SC20. -/
theorem absoluteIntegration_stokes (k : ℕ) (omega : SC01.OmegaF x d n hn k) :
    cochainD (actualSmoothSingular x d n hn) k (absoluteIntegration x d n hn k omega) =
      absoluteIntegration x d n hn (k+1) (SC01.dFilled x d n hn k omega) := by
  apply cochainOfValues_d
  intro s
  exact simplexIntegral_stokes x d n hn k s.val s.property omega

theorem absoluteIntegration_add (k : ℕ) (omega eta : SC01.OmegaF x d n hn k) :
    absoluteIntegration x d n hn k (omega+eta) =
      absoluteIntegration x d n hn k omega + absoluteIntegration x d n hn k eta := by
  apply SSet.chainComplex_hom_ext
  intro s
  simp only [absoluteIntegration, Preadditive.comp_add, ι_cochainOfValues]
  ext q
  change q.down • simplexIntegral x d n hn k s.val s.property (omega+eta) =
    q.down • simplexIntegral x d n hn k s.val s.property omega +
      q.down • simplexIntegral x d n hn k s.val s.property eta
  rw [simplexIntegral_add, smul_add]

theorem absoluteIntegration_zero (k : ℕ) : absoluteIntegration x d n hn k 0 = 0 := by
  have h := absoluteIntegration_add x d n hn k 0 0
  simpa using (add_left_cancel (show absoluteIntegration x d n hn k 0 + 0 =
    absoluteIntegration x d n hn k 0 + absoluteIntegration x d n hn k 0 by simpa using h)).symm

#print axioms absoluteIntegration
#print axioms absoluteIntegration_stokes
#print axioms absoluteIntegration_generator
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22
