import KnotHolonomy.Dots.Development.GaugeGeometry.GlobalCurvatureLinearization
import KnotHolonomy.Dots.Development.GaugeGeometry.AdjointFaithfulness
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeSmoothCurvature

/-!
# Literal flatness and the original connection's native deformation complex

The supplied A is the canonical actual tangent matrix form on Complement K.
Its smoothness and su2 range remain explicit. The existing native D0 and D1
form a complex exactly when the existing literal curvature vanishes. No new
closed/exact carrier or quotient is introduced, and no nonflat reference form
is asserted to define a complex.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
namespace KnotHolonomy.Dots.Development.GaugeGeometry
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

/-- Explicit access to the existing bounded-convergence Hom topology's
addition instance avoids an unrelated search through section instances. -/
local instance nativeOriginalHomContinuousAdd (K : Representative) (p : Complement K) :
    ContinuousAdd (TangentSpace (𝓡 3) p →L[ℝ] Bundle.Trivial (Complement K) su2 p) :=
  (ContinuousLinearMap.isTopologicalAddGroup (σ := RingHom.id ℝ)
    (E := TangentSpace (𝓡 3) p) (F := su2)).toContinuousAdd

variable (K : Representative)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

/-- Literal flatness of the original smooth form makes the actual native
smooth differentials a complex on their unchanged section carriers. -/
theorem nativeOriginal_smoothD1_comp_smoothD0_of_flat
    (hflat : ∀ p, complementCurvature K A p = 0) :
    (nativeSmoothD1 (nativeAdjointConnection (𝓡 3) A hA)).comp
      (nativeSmoothD0 (nativeAdjointConnection (𝓡 3) A hA)
        (nativeAdjointConnection_contMDiff (𝓡 3) A hA hreg)) = 0 := by
  apply LinearMap.ext
  intro σ
  funext p
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro w
  change nativeSmoothD1 (nativeAdjointConnection (𝓡 3) A hA)
      (nativeSmoothD0 (nativeAdjointConnection (𝓡 3) A hA)
        (nativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) σ) p u w = 0
  rw [nativeSmoothD1_D0_curvature_su2 K A hA hreg]
  have hz : (⟨complementCurvature K A p u w,
      complementCurvature_mem_su2 K A hA hreg p u w⟩ : su2) = 0 := by
    apply Subtype.ext
    exact congrArg (fun F => F u w) (hflat p)
  rw [hz, zero_lie]

/-- The genuine native complex identity detects literal flatness by testing
constant smooth su2 sections and using the proved zero Lie-algebra center. -/
theorem nativeOriginal_flat_of_smoothD1_comp_smoothD0
    (hcomplex : (nativeSmoothD1 (nativeAdjointConnection (𝓡 3) A hA)).comp
      (nativeSmoothD0 (nativeAdjointConnection (𝓡 3) A hA)
        (nativeAdjointConnection_contMDiff (𝓡 3) A hA hreg)) = 0) :
    ∀ p, complementCurvature K A p = 0 := by
  intro p
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro w
  change complementCurvature K A p u w = 0
  have hcentral : ∀ B : su2,
      ⁅(⟨complementCurvature K A p u w,
        complementCurvature_mem_su2 K A hA hreg p u w⟩ : su2), B⁆ = 0 := by
    intro B
    let σ : ContMDiffSection (𝓡 3) su2 ∞ (Bundle.Trivial (Complement K) su2) :=
      ⟨fun _ => B, (contMDiff_trivial_section_iff (𝓡 3) su2 _).mpr contMDiff_const⟩
    have he := congrArg (fun L => L σ p u w) hcomplex
    have hc := nativeSmoothD1_D0_curvature_su2 K A hA hreg σ p u w
    exact hc.symm.trans he
  exact congrArg (fun B : su2 => (B : Matrix2)) (su2_central_eq_zero _ hcentral)

/-- On the actual original connection, square-zero is equivalent to the
existing curvature equation, with all range and smoothness assumptions retained. -/
theorem nativeOriginal_smoothD1_comp_smoothD0_eq_zero_iff_flat :
    ((nativeSmoothD1 (nativeAdjointConnection (𝓡 3) A hA)).comp
      (nativeSmoothD0 (nativeAdjointConnection (𝓡 3) A hA)
        (nativeAdjointConnection_contMDiff (𝓡 3) A hA hreg)) = 0) ↔
      ∀ p, complementCurvature K A p = 0 :=
  ⟨nativeOriginal_flat_of_smoothD1_comp_smoothD0 K A hA hreg,
    nativeOriginal_smoothD1_comp_smoothD0_of_flat K A hA hreg⟩

/-- The exact native image/kernel relation holds precisely at a literally
flat original connection. This supplies the complex boundary without defining
a second quotient or making a Hessian-domain identification. -/
theorem nativeOriginal_smooth_range_le_ker_iff_flat :
    (LinearMap.range (nativeSmoothD0 (nativeAdjointConnection (𝓡 3) A hA)
        (nativeAdjointConnection_contMDiff (𝓡 3) A hA hreg)) ≤
      LinearMap.ker (nativeSmoothD1 (nativeAdjointConnection (𝓡 3) A hA))) ↔
      ∀ p, complementCurvature K A p = 0 := by
  rw [LinearMap.range_le_ker_iff]
  exact nativeOriginal_smoothD1_comp_smoothD0_eq_zero_iff_flat K A hA hreg

/-- The derived image/kernel inclusion is ready to consume at any supplied
genuine flat original A, on the already fixed native smooth carriers. -/
theorem nativeOriginal_smooth_range_le_ker
    (hflat : ∀ p, complementCurvature K A p = 0) :
    LinearMap.range (nativeSmoothD0 (nativeAdjointConnection (𝓡 3) A hA)
        (nativeAdjointConnection_contMDiff (𝓡 3) A hA hreg)) ≤
      LinearMap.ker (nativeSmoothD1 (nativeAdjointConnection (𝓡 3) A hA)) :=
  (nativeOriginal_smooth_range_le_ker_iff_flat K A hA hreg).mpr hflat

/-- At a genuinely flat original A, an actual native exact direction has
zero first variation of the literal curvature curve. This is a statement
about the actual scalar derivative, without an infinite-dimensional norm
on the smooth section carrier or an integrated Hessian identification. -/
theorem nativeOriginal_exactDirection_curvature_deriv_zero
    (hflat : ∀ p, complementCurvature K A p = 0)
    (σ : ContMDiffSection (𝓡 3) su2 ∞ (Bundle.Trivial (Complement K) su2))
    (p : Complement K) (u w : TangentSpace (𝓡 3) p) :
    deriv (fun t : ℝ => complementCurvature K
      (A + t • su2FormToMatrix (𝓡 3)
        (nativeSmoothD0 (nativeAdjointConnection (𝓡 3) A hA)
          (nativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) σ)) p u w) 0 = 0 := by
  have hc := congrArg (fun L => L σ)
    (nativeOriginal_smoothD1_comp_smoothD0_of_flat K A hA hreg hflat)
  exact (nativeSmoothD1_eq_zero_iff_curvature_deriv_eq_zero K A hA hreg _).mp hc p u w

end KnotHolonomy.Dots.Development.GaugeGeometry
