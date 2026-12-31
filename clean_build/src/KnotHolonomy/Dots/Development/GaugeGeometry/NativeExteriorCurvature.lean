import KnotHolonomy.Dots.Development.GaugeGeometry.NativeExterior
import KnotHolonomy.Dots.Development.GaugeGeometry.NativePointwiseManifoldCurvature
import KnotHolonomy.Dots.Development.ReferenceConnection.GlobalCurvature

/-!
# The actual native exterior square is the existing curvature action

Native local extensions supply arbitrary tangent values. Their genuine point-local
C1 regularity is enough for the actual manifold commutator theorem. The resulting
identity uses exactly the existing complementCurvature, with no second tensor.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Bundle Manifold FiberBundle
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
namespace KnotHolonomy.Dots.Development.GaugeGeometry
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual native derivative of a smooth section has smooth tangent
bundle evaluation into the unchanged trivial bundle total space. -/
theorem nativeAdjointDerivative_totalSpace_contMDiff
    (A : TangentMatrixForm I (M := M)) (hA : ∀ q u, A q u ∈ su2)
    (hreg : ContMDiff I.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle I M => A z.proj z.2))
    (σ : M → su2) (hσ : ContMDiff I 𝓘(ℝ, su2) ∞ σ) :
    ContMDiff I.tangent (I.prod 𝓘(ℝ, su2)) ∞
      (fun z : TangentBundle I M =>
        (⟨z.proj, nativeAdjointConnection I A hA σ z.proj z.2⟩ :
          TotalSpace su2 (Bundle.Trivial M su2))) := by
  intro z
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨(Bundle.contMDiff_proj (TangentSpace I)) z, ?_⟩
  exact (nativeAdjointConnection_evaluation_contMDiff I A hA hreg σ hσ) z

end General

/-- On every actual tangent pair, the native exterior square is the action
of the already constructed matrix curvature tensor. -/
theorem nativeCovariantExteriorDerivative_square_matrix (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ q u, A q u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (σ : Complement K → su2) (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, su2) ∞ σ)
    (p : Complement K) (u w : TangentSpace (𝓡 3) p) :
    (nativeCovariantExteriorDerivative (nativeAdjointConnection (𝓡 3) A hA)
      (nativeAdjointConnection (𝓡 3) A hA σ)
      ((nativeAdjointDerivative_totalSpace_contMDiff (𝓡 3) A hA hreg σ hσ).mdifferentiable (by simp))
      p u w : Matrix2) =
      complementCurvature K A p u w * (σ p : Matrix2) -
        (σ p : Matrix2) * complementCurvature K A p u w := by
  rw [nativeCovariantExteriorDerivative_apply_extend]
  have hc := nativeAdjointConnection_mlieBracket_curvature_of_at K A hA hreg σ hσ p
    (extend ComplementCoordinates u) (extend ComplementCoordinates w)
    (contMDiffAt_extend (𝓡 3) ComplementCoordinates u)
    (contMDiffAt_extend (𝓡 3) ComplementCoordinates w)
  simp only [FiberBundle.extend_apply_self] at hc
  convert hc using 1

/-- The same tensor identity lies in the unchanged actual su2 Lie algebra. -/
theorem nativeCovariantExteriorDerivative_square_su2 (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ q u, A q u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (σ : Complement K → su2) (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, su2) ∞ σ)
    (p : Complement K) (u w : TangentSpace (𝓡 3) p) :
    nativeCovariantExteriorDerivative (nativeAdjointConnection (𝓡 3) A hA)
      (nativeAdjointConnection (𝓡 3) A hA σ)
      ((nativeAdjointDerivative_totalSpace_contMDiff (𝓡 3) A hA hreg σ hσ).mdifferentiable (by simp))
      p u w =
      ⁅(⟨complementCurvature K A p u w, complementCurvature_mem_su2 K A hA hreg p u w⟩ : su2), σ p⁆ := by
  apply Subtype.ext
  exact nativeCovariantExteriorDerivative_square_matrix K A hA hreg σ hσ p u w

/-- Genuine vanishing of the existing curvature gives zero exterior square
as a complete continuous-bilinear tensor at that point. -/
theorem nativeCovariantExteriorDerivative_square_eq_zero_of_flat (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ q u, A q u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (σ : Complement K → su2) (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, su2) ∞ σ)
    (p : Complement K) (hflat : complementCurvature K A p = 0) :
    nativeCovariantExteriorDerivative (nativeAdjointConnection (𝓡 3) A hA)
      (nativeAdjointConnection (𝓡 3) A hA σ)
      ((nativeAdjointDerivative_totalSpace_contMDiff (𝓡 3) A hA hreg σ hσ).mdifferentiable (by simp))
      p = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro w
  apply Subtype.ext
  rw [nativeCovariantExteriorDerivative_square_matrix K A hA hreg σ hσ p u w]
  simp [hflat]

/-- Near the actual knot, the constructed reference has genuine zero native
exterior square; its geometric flatness is discharged by the existing proof. -/
theorem knotReferenceNative_exteriorSquare_near (K : Representative) (omega : ℝ)
    (σ : Complement K → su2) (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, su2) ∞ σ)
    (p : Complement K) (hp : p ∈ puncturedTube K)
    (hr : ‖(tubeInverse K p).2‖ < innerRadius K) :
    nativeCovariantExteriorDerivative (knotReferenceNativeAdjointConnection K omega)
      (knotReferenceNativeAdjointConnection K omega σ)
      ((nativeAdjointDerivative_totalSpace_contMDiff (𝓡 3) (referenceConnection K omega)
        (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega) σ hσ).mdifferentiable (by simp)) p = 0 :=
  nativeCovariantExteriorDerivative_square_eq_zero_of_flat K (referenceConnection K omega)
    (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega) σ hσ p
    (referenceCurvature_zero_near K omega hp hr)

/-- Away from the actual compact transition annulus, the same genuine
native exterior square vanishes, with no flatness input left to assume. -/
theorem knotReferenceNative_exteriorSquare_outside_annulus (K : Representative) (omega : ℝ)
    (σ : Complement K → su2) (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, su2) ∞ σ)
    (p : Complement K) (hp : p ∉ referenceAnnulus K) :
    nativeCovariantExteriorDerivative (knotReferenceNativeAdjointConnection K omega)
      (knotReferenceNativeAdjointConnection K omega σ)
      ((nativeAdjointDerivative_totalSpace_contMDiff (𝓡 3) (referenceConnection K omega)
        (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega) σ hσ).mdifferentiable (by simp)) p = 0 := by
  apply nativeCovariantExteriorDerivative_square_eq_zero_of_flat K (referenceConnection K omega)
    (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega) σ hσ p
  by_contra hn
  exact hp (referenceCurvatureSupport_subset_annulus K omega hn)

end KnotHolonomy.Dots.Development.GaugeGeometry
