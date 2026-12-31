import KnotHolonomy.Dots.Development.GaugeGeometry.NativeSmoothCurvature
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeSmoothGaugeCovariance
import KnotHolonomy.Dots.Development.GaugeGeometry.AdjointFaithfulness

/-!
# Literal gauge covariance of the existing global complement curvature

Native D0/D1 intertwining and their actual curvature square determine the bracket
action of the transformed curvature. The proved zero center of the unchanged su2
Lie algebra then determines the actual coefficient. The original global tensor
and original SU2 gauge are reused throughout, without chart covariance duplication.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
namespace KnotHolonomy.Dots.Development.GaugeGeometry
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

/-- The existing actual global curvature tensor obeys literal SU2 conjugation
under the existing actual manifold gauge transform, on every tangent pair. -/
theorem complementCurvature_manifoldGaugeTransform (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (g : Complement K → SU2)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, Matrix2) ∞ (fun p => (g p : Matrix2)))
    (p : Complement K) (u w : TangentSpace (𝓡 3) p) :
    complementCurvature K (manifoldGaugeTransform (𝓡 3) A g) p u w =
      (g p : Matrix2) * complementCurvature K A p u w * ((g p)⁻¹ : SU2) := by
  let Ag := manifoldGaugeTransform (𝓡 3) A g
  have hAg : ∀ q v, Ag q v ∈ su2 := fun q v =>
    manifoldGaugeTransform_mem_su2 (𝓡 3) A g q v (hA q v) (hg.mdifferentiable (by simp) q)
  have hregg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => Ag z.proj z.2) :=
    manifoldGaugeTransform_contMDiff (𝓡 3) A g hreg hg
  have hs : (⟨complementCurvature K Ag p u w, complementCurvature_mem_su2 K Ag hAg hregg p u w⟩ : su2) =
      adjointLinear (g p) (⟨complementCurvature K A p u w, complementCurvature_mem_su2 K A hA hreg p u w⟩ : su2) := by
    apply su2_eq_adjoint_of_lie_covariance
    intro C
    let σ : ContMDiffSection (𝓡 3) su2 ∞ (Bundle.Trivial (Complement K) su2) :=
      ⟨fun _ => C, (contMDiff_trivial_section_iff (𝓡 3) su2 (fun _ => C)).mpr contMDiff_const⟩
    have hd0 := congrArg (fun L => L σ)
      (nativeSmoothD0_manifoldGauge_covariance (𝓡 3) A hA hreg g hg)
    simp only [LinearMap.comp_apply] at hd0
    have hd1 := nativeSmoothD1_manifoldGauge_covariance (𝓡 3) A hA g hg
      (nativeSmoothD0 (nativeAdjointConnection (𝓡 3) A hA)
        (nativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) σ) p u w
    rw [← hd0] at hd1
    change nativeSmoothD1 (nativeAdjointConnection (𝓡 3) Ag hAg)
      (nativeSmoothD0 (nativeAdjointConnection (𝓡 3) Ag hAg)
        (nativeAdjointConnection_contMDiff (𝓡 3) Ag hAg hregg) (nativeSmoothGauge0 (𝓡 3) g hg σ)) p u w =
      adjointLinear (g p) (nativeSmoothD1 (nativeAdjointConnection (𝓡 3) A hA)
        (nativeSmoothD0 (nativeAdjointConnection (𝓡 3) A hA)
          (nativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) σ) p u w) at hd1
    rw [nativeSmoothD1_D0_curvature_su2 K Ag hAg hregg (nativeSmoothGauge0 (𝓡 3) g hg σ) p u w,
      nativeSmoothD1_D0_curvature_su2 K A hA hreg σ p u w] at hd1
    exact hd1
  exact congrArg (fun Z : su2 => (Z : Matrix2)) hs

/-- Genuine zero curvature of the existing tensor at a point is invariant
under actual smooth SU2 gauges, in both directions. -/
theorem complementCurvature_manifoldGaugeTransform_eq_zero_iff (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (g : Complement K → SU2)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, Matrix2) ∞ (fun p => (g p : Matrix2)))
    (p : Complement K) :
    complementCurvature K (manifoldGaugeTransform (𝓡 3) A g) p = 0 ↔
      complementCurvature K A p = 0 := by
  constructor
  · intro hz
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro w
    have ht : complementCurvature K (manifoldGaugeTransform (𝓡 3) A g) p u w = 0 :=
      congrArg (fun F => F u w) hz
    rw [complementCurvature_manifoldGaugeTransform K A hA hreg g hg p u w] at ht
    have hinv : (((g p)⁻¹ : SU2) : Matrix2) * (g p : Matrix2) = 1 := by
      change (((g p)⁻¹ * g p : SU2) : Matrix2) = 1
      simp
    have h := congrArg (fun M : Matrix2 => (((g p)⁻¹ : SU2) : Matrix2) * M * (g p : Matrix2)) ht
    have hcancel : (((g p)⁻¹ : SU2) : Matrix2) *
        ((g p : Matrix2) * complementCurvature K A p u w * ((g p)⁻¹ : SU2)) * (g p : Matrix2) =
        complementCurvature K A p u w := by
      calc
        _ = ((((g p)⁻¹ : SU2) : Matrix2) * (g p : Matrix2)) *
          complementCurvature K A p u w * ((((g p)⁻¹ : SU2) : Matrix2) * (g p : Matrix2)) := by noncomm_ring
        _ = _ := by rw [hinv]; simp
    rw [hcancel, mul_zero, zero_mul] at h
    exact h
  · intro hz
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro w
    rw [complementCurvature_manifoldGaugeTransform K A hA hreg g hg p u w]
    simp [hz]

end KnotHolonomy.Dots.Development.GaugeGeometry
