import KnotHolonomy.ContractRevision20261114.ActualComplexTopCoefficient074
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Alternating.Basic

/-!
SOURCE-FIRST / UNBUILT. EVERY actual continuous alternating4-form with
complex values is reconstructed from its value on the original E4
basis. No reconstruction/representation equation is an input.

The genuine vector-codomain Module.Basis.ext_alternating is applied to
the underlying REAL alternating maps with codomain C. Distinct basis
selections are actual permutations of Fin4, and BOTH maps acquire the
same actual permutation sign. Noninjective selections vanish in the
proved basis-ext theorem. This is the finite permutation/24-term proof,
not a false retag of scalar-only eq_smul_basis_det to arbitrary targets.
No complex-linearity in the REAL tangent arguments is asserted.

Same normed Alt4_C/coefficientTopForm/standardComplexVolume carriers.
NofiniteQrank/newSOURCEhyp/newglobalinstance. Matrix-coordinate Gram
adapter, actualpositiveframe andchartMetricDensity/all-slot transport
remain separate. No1/n/full-axis ordinaryvolume/physicalL2/PD claim.
ChildLean/import/guard/probe/PC/network/download/transfer0.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ContractRevision20261114.ActualComplexAlt4Reconstruction074
open KnotHolonomy.Dots.SharedGeometry
open ActualComplexTopCoefficient074

/-- The coordinate constructor evaluated at the SAME actual basis. -/
theorem coefficientTopForm_eval_basis (c : ℂ) :
    coefficientTopForm c (fun i : Fin 4 => EuclideanSpace.basisFun (Fin 4) ℝ i) = c := by
  let e : OrthonormalBasis (Fin 4) ℝ E4 := EuclideanSpace.basisFun (Fin 4) ℝ
  rw [coefficientTopForm_apply]
  change e.toBasis.det (fun i => e i) • c = c
  have hd : e.toBasis.det (fun i => e i) = 1 := e.toBasis.det_self
  rw [hd, one_smul]

/-- Reconstruction is DERIVED for every actual Alt4_C, not assumed.
The basis-ext theorem here genuinely allows vector codomain C. -/
theorem arbitraryAlt4_reconstruct (τ : E4 [⋀^Fin 4]→L[ℝ] ℂ) :
    coefficientTopForm
      (τ (fun i : Fin 4 => EuclideanSpace.basisFun (Fin 4) ℝ i)) = τ := by
  classical
  let e : OrthonormalBasis (Fin 4) ℝ E4 := EuclideanSpace.basisFun (Fin 4) ℝ
  have h : (coefficientTopForm (τ (fun i => e i))).toAlternatingMap =
      τ.toAlternatingMap := by
    apply e.toBasis.ext_alternating
    intro v hv
    let σ : Equiv.Perm (Fin 4) :=
      Equiv.ofBijective v (Finite.injective_iff_bijective.1 hv)
    change (coefficientTopForm (τ (fun i => e i))).toAlternatingMap (e ∘ σ) =
      τ.toAlternatingMap (e ∘ σ)
    rw [AlternatingMap.map_perm, AlternatingMap.map_perm]
    have hbase : coefficientTopForm (τ (fun i => e i)) (fun i => e i) =
        τ (fun i => e i) := coefficientTopForm_eval_basis _
    exact congrArg (fun z : ℂ => Equiv.Perm.sign σ • z) hbase
  ext v
  exact congrArg (fun a : E4 [⋀^Fin 4]→ₗ[ℝ] ℂ => a v) h

/-- Full determinant factorization for EVERY tuple, including degenerate
ones, follows from the derived reconstruction and actual constructor. -/
theorem arbitraryAlt4_apply_determinant
    (τ : E4 [⋀^Fin 4]→L[ℝ] ℂ) (v : Fin 4 → E4) :
    τ v = (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det v •
      τ (fun i : Fin 4 => EuclideanSpace.basisFun (Fin 4) ℝ i) := by
  calc
    τ v = coefficientTopForm
        (τ (fun i : Fin 4 => EuclideanSpace.basisFun (Fin 4) ℝ i)) v :=
      congrArg (fun a : E4 [⋀^Fin 4]→L[ℝ] ℂ => a v) (arbitraryAlt4_reconstruct τ).symm
    _ = _ := coefficientTopForm_apply _ v

end KnotHolonomy.ContractRevision20261114.ActualComplexAlt4Reconstruction074
