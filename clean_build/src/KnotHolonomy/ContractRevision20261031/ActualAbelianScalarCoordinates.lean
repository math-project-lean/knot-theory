import KnotHolonomy.ContractRevision20261031.ActualAbelianBoundaryGaugeMode

/-!
The exact diagonal and root equations for the scalar part of the original
boundary Hessian. These are computations in the existing physical real su2
carrier, not a replacement scalar operator. The coefficient 2*i is derived
from the literal commutator. For a smooth scalar kernel element, the ordinary
diagonal derivative is zero and the root component satisfies the actual
first-order transport equation. Closed-domain regularity and the actual
meridian return condition remain separate connections; neither is a premise
of the original contract or silently inferred here.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace

namespace KnotHolonomy.ContractRevision20261031.ActualAbelianScalarCoordinates
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open SU2Coordinates SU2HilbertTrace
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

theorem diagonal_adjoint_coordinates (t : ℝ) (X : HilbertSU2) :
    (adjoint (diagonalInjection t) X).fst = 0 ∧
      (adjoint (diagonalInjection t) X).snd =
        (2 : ℂ) * Complex.I * (t : ℂ) * X.snd := by
  have ht : diagonalInjection t = toActual (WithLp.toLp 2 (t, (0 : ℂ))) := rfl
  rw [ht, adjoint_eq_bracketCoordinates]
  constructor
  · simp [bracketCoordinates]
  · simp [bracketCoordinates] <;> ring

/-- The original native derivative decomposes into the actual ordinary
diagonal derivative and the actual root transport term. -/
theorem native_scalar_coordinates (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (sigma : ConeSmoothSection K HilbertSU2) (p : Complement K)
    (v : TangentSpace (𝓡 3) p) (t : ℝ) (ht : A p v = t • H) :
    (hilbertNativeAdjointConnection (𝓡 3) A hA sigma p v).fst =
      mvfderiv (𝓡 3) (fun q => (sigma q).fst) p v ∧
    (hilbertNativeAdjointConnection (𝓡 3) A hA sigma p v).snd =
      mvfderiv (𝓡 3) (fun q => (sigma q).snd) p v +
        (2 : ℂ) * Complex.I * (t : ℂ) * (sigma p).snd := by
  have hs : MDifferentiableAt (𝓡 3) 𝓘(ℝ, HilbertSU2) sigma p :=
    (((contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mp sigma.contMDiff).mdifferentiable
      (by simp)) p
  have hd := congrArg (fun L => L v)
    (clm_mvfderiv_comp (𝓡 3) (WithLp.fstL 2 ℝ ℝ ℂ) hs)
  have hr := congrArg (fun L => L v)
    (clm_mvfderiv_comp (𝓡 3) (WithLp.sndL 2 ℝ ℝ ℂ) hs)
  change mvfderiv (𝓡 3) (fun q => (sigma q).fst) p v =
    (mvfderiv (𝓡 3) sigma p v).fst at hd
  change mvfderiv (𝓡 3) (fun q => (sigma q).snd) p v =
    (mvfderiv (𝓡 3) sigma p v).snd at hr
  have hc : tangentFormToSU2 (𝓡 3) A hA p v = diagonalInjection t := by
    apply Subtype.val_injective
    simpa only [tangentFormToSU2_coe, diagonalInjection_coe] using ht
  rw [hilbertNativeAdjointConnection_apply, hc]
  constructor
  · change (mvfderiv (𝓡 3) sigma p v).fst +
      (adjoint (diagonalInjection t) (sigma p)).fst = _
    rw [(diagonal_adjoint_coordinates t (sigma p)).1, add_zero, hd]
  · change (mvfderiv (𝓡 3) sigma p v).snd +
      (adjoint (diagonalInjection t) (sigma p)).snd = _
    rw [(diagonal_adjoint_coordinates t (sigma p)).2, hr]

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- A member of the actual smooth scalar Hessian kernel satisfies the
derived transport equations in its original physical frame. -/
theorem actualAbelian_smooth_scalar_kernel_equations
    (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (side : Bool) (z0 : Circle)
    (sigma : ConeSmoothSection (ASDGeometry.endKnot (K := K) side) HilbertSU2)
    (hk : nativeConeExtendedHessian (ASDGeometry.endKnot (K := K) side)
      (Nat.cast_ne_zero.mpr hS.metric.1.ne') z0
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
      (sigma, 0) = 0)
    (p : Complement (ASDGeometry.endKnot (K := K) side))
    (v : TangentSpace (𝓡 3) p) :
    ∃ t : ℝ, (S.boundary side).val p v = t • H ∧
      mvfderiv (𝓡 3) (fun q => (sigma q).fst) p v = 0 ∧
      mvfderiv (𝓡 3) (fun q => (sigma q).snd) p v =
        -((2 : ℂ) * Complex.I * (t : ℂ) * (sigma p).snd) := by
  obtain ⟨t, ht⟩ := (hAb side).2 p v
  have hd := congrArg Prod.snd hk
  rw [nativeConeExtendedHessian_gauge] at hd
  change -nativeSmoothD0
    (hilbertNativeAdjointConnection (𝓡 3) (S.boundary side).val (S.boundary side).property.1)
    (hilbertNativeAdjointConnection_contMDiff (𝓡 3)
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)
    sigma = 0 at hd
  have hz := neg_eq_zero.mp hd
  have hpoint := congrArg (fun a => a p v) hz
  change hilbertNativeAdjointConnection (𝓡 3) (S.boundary side).val
    (S.boundary side).property.1 sigma p v = 0 at hpoint
  have he := native_scalar_coordinates (ASDGeometry.endKnot (K := K) side)
    (S.boundary side).val (S.boundary side).property.1 sigma p v t ht
  rw [hpoint] at he
  refine ⟨t, ht, he.1.symm, ?_⟩
  exact eq_neg_of_add_eq_zero_left he.2.symm

#print axioms diagonal_adjoint_coordinates
#print axioms native_scalar_coordinates
#print axioms actualAbelian_smooth_scalar_kernel_equations

end KnotHolonomy.ContractRevision20261031.ActualAbelianScalarCoordinates
