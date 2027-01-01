import KnotHolonomy.ProofPlan.W03_06.Contract

/-!
The actual scalar gauge mode at a globally diagonal original boundary.

The constant generator is placed in the unchanged smooth native section
carrier, and its derivative and full native extended Hessian are computed.
The final specialization obtains diagonality from the existing literal
`AbelianBoundary` hypothesis on the same Raw; it adds no boundary hypothesis.

The range below is a one-dimensional real subspace of the smooth Hessian
kernel. This file does not identify the full kernel, prove membership in a
closed Hilbert domain, or assign a numerical index to the four-dimensional
reference operator.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261031.ActualAbelianBoundaryGaugeMode
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open SU2Coordinates SU2HilbertTrace
open KnotHolonomy.FullContracts20261013
open EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

/-- The actual constant diagonal scalar section, in the fixed tagged physical
real Hilbert coefficient carrier. -/
def diagonalGaugeSection (K : Representative) :
    ℝ →ₗ[ℝ] ConeSmoothSection K HilbertSU2 where
  toFun r := ⟨fun _ => toActual.symm (diagonalInjection r),
    (contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mpr contMDiff_const⟩
  map_add' r s := by
    apply ContMDiffSection.ext
    intro p
    change toActual.symm (diagonalInjection (r + s)) =
      toActual.symm (diagonalInjection r) + toActual.symm (diagonalInjection s)
    simp only [map_add]
  map_smul' r s := by
    apply ContMDiffSection.ext
    intro p
    change toActual.symm (diagonalInjection (r • s)) =
      r • toActual.symm (diagonalInjection s)
    simp only [map_smul]

@[simp] theorem diagonalGaugeSection_apply (K : Representative) (r : ℝ)
    (p : Complement K) :
    diagonalGaugeSection K r p = toActual.symm (diagonalInjection r) := rfl

/-- No scalar mode is lost by passage to the native smooth carrier. -/
theorem diagonalGaugeSection_injective (K : Representative) :
    Function.Injective (diagonalGaugeSection K) := by
  intro r s hrs
  have h := congrArg (fun sigma : ConeSmoothSection K HilbertSU2 =>
    toActual (sigma (chosenPoint K))) hrs
  simp only [diagonalGaugeSection_apply, toActual.apply_symm_apply] at h
  change coordinateIsometry (r, 0) = coordinateIsometry (s, 0) at h
  exact congrArg Prod.fst (coordinateIsometry.injective h)

/-- The literal covariant derivative vanishes because the actual connection
and the constant section are multiples of the same matrix generator. -/
theorem nativeSmoothD0_diagonalGaugeSection (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hdiag : ∀ p v, ∃ t : ℝ, A p v = t • H) (r : ℝ) :
    nativeSmoothD0 (hilbertNativeAdjointConnection (𝓡 3) A hA)
      (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg)
      (diagonalGaugeSection K r) = 0 := by
  apply ContMDiffSection.ext
  intro p
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨t, ht⟩ := hdiag p v
  have hcoef : tangentFormToSU2 (𝓡 3) A hA p v = diagonalInjection t := by
    apply Subtype.val_injective
    simpa only [tangentFormToSU2_coe, diagonalInjection_coe] using ht
  have hbracket : ⁅diagonalInjection t, diagonalInjection r⁆ = 0 := by
    rw [show diagonalInjection t = t • diagonalInjection 1 by
      simpa only [smul_eq_mul, mul_one] using (map_smul diagonalInjection t (1 : ℝ)),
      show diagonalInjection r = r • diagonalInjection 1 by
      simpa only [smul_eq_mul, mul_one] using (map_smul diagonalInjection r (1 : ℝ))]
    simp only [smul_lie, lie_smul, lie_self, smul_zero]
  change hilbertNativeAdjointConnection (𝓡 3) A hA
    (fun _ => toActual.symm (diagonalInjection r)) p v = 0
  rw [hilbertNativeAdjointConnection_apply, mvfderiv_const]
  simp only [ContinuousLinearMap.zero_apply, zero_add, hcoef, adjoint_apply,
    toActual.apply_symm_apply, hbracket, map_zero]

/-- Retain the scalar row and the zero one-form row in the full original
smooth extended Hessian source. -/
def diagonalGaugeMode (K : Representative) :
    ℝ →ₗ[ℝ] (ConeSmoothSection K HilbertSU2 × ConeSmoothOneForm K HilbertSU2) :=
  (diagonalGaugeSection K).prod 0

@[simp] theorem diagonalGaugeMode_apply (K : Representative) (r : ℝ) :
    diagonalGaugeMode K r = (diagonalGaugeSection K r, 0) := rfl

theorem diagonalGaugeMode_injective (K : Representative) :
    Function.Injective (diagonalGaugeMode K) := by
  intro r s hrs
  exact diagonalGaugeSection_injective K (congrArg Prod.fst hrs)

/-- This is a dimension calculation for the explicitly constructed real
line, not a dimension claim about the full boundary kernel. -/
theorem diagonalGaugeMode_finrank (K : Representative) :
    Module.finrank ℝ (LinearMap.range (diagonalGaugeMode K)) = 1 := by
  rw [LinearMap.finrank_range_of_inj (diagonalGaugeMode_injective K)]
  exact Module.finrank_self ℝ

theorem nativeConeExtendedHessian_diagonalGaugeMode (K : Representative)
    {nu : ℝ} (hnu : nu ≠ 0) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hdiag : ∀ p v, ∃ t : ℝ, A p v = t • H) (r : ℝ) :
    nativeConeExtendedHessian K hnu z0 A hA hreg (diagonalGaugeMode K r) = 0 := by
  rw [diagonalGaugeMode_apply, nativeConeExtendedHessian_gauge,
    nativeSmoothD0_diagonalGaugeSection K A hA hreg hdiag r, neg_zero]
  rfl

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- The original AbelianBoundary hypothesis itself supplies the actual
diagonality used by the computation, in the same prescribed end frame. -/
theorem actualAbelianBoundary_gaugeMode_mem_kernel
    (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
    (side : Bool) (z0 : Circle) (r : ℝ) :
    diagonalGaugeMode (ASDGeometry.endKnot (K := K) side) r ∈
      LinearMap.ker (nativeConeExtendedHessian
        (ASDGeometry.endKnot (K := K) side)
        (Nat.cast_ne_zero.mpr hS.metric.1.ne') z0
        (S.boundary side).val (S.boundary side).property.1
        (S.boundary side).property.2) := by
  apply nativeConeExtendedHessian_diagonalGaugeMode
  intro p v
  obtain ⟨t, ht⟩ := (hAb side).2 p v
  exact ⟨t, ht⟩

#print axioms nativeSmoothD0_diagonalGaugeSection
#print axioms diagonalGaugeMode_finrank
#print axioms actualAbelianBoundary_gaugeMode_mem_kernel

end KnotHolonomy.ContractRevision20261031.ActualAbelianBoundaryGaugeMode
