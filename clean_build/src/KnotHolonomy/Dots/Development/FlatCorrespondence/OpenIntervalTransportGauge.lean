import KnotHolonomy.Dots.Development.FlatCorrespondence.OpenIntervalTransport
import KnotHolonomy.Dots.Development.FlatCorrespondence.OpenIntervalGauge

/-! Full-SU2 endpoint covariance of the constructed temporal transport. This
derives the family overlap order, including the actual initial frame factor. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Manifold Bundle NormedSpace
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.HolonomyPerturbation
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

/-- The exact endpoint transformation law is proved from actual constructed
ODE solutions and the genuine native gauge law along the signed segment. -/
theorem openIntervalTransport_gauge (S : TopologicalSpace.Opens ℝ)
    (hS : Convex ℝ (S : Set ℝ)) (h0 : (0 : ℝ) ∈ S)
    (A C : TangentMatrixForm 𝓘(ℝ, ℝ) (M := S))
    (hA : ∀ t u, A t u ∈ su2) (hC : ∀ t u, C t u ∈ su2)
    (hregA : ContMDiff 𝓘(ℝ, ℝ).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle 𝓘(ℝ, ℝ) S => A z.proj z.2))
    (hregC : ContMDiff 𝓘(ℝ, ℝ).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle 𝓘(ℝ, ℝ) S => C z.proj z.2))
    (g : S → SU2)
    (hg : MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix2) (fun r => (g r : Matrix2)))
    (hAC : C = manifoldGaugeTransform 𝓘(ℝ, ℝ) A g)
    {t : ℝ} (ht : t ∈ S) :
    openIntervalTransport S hS h0 C hC hregC t =
      g ⟨t, ht⟩ * openIntervalTransport S hS h0 A hA hregA t * (g ⟨0, h0⟩)⁻¹ := by
  let G : ℝ → SU2 := fun r => g (openIntervalLift S ⟨0, h0⟩ (r * t))
  let f : ℝ → Matrix2 := fun r => (g (openIntervalLift S ⟨0, h0⟩ r) : Matrix2)
  let D : ℝ → Matrix2 := fun r => t • deriv f (r * t)
  have hG : ∀ r ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => (G s : Matrix2)) (D r) (Icc (0 : ℝ) 1) r := by
    intro r hr
    have hm := unitInterval_mul_mem hS h0 ht (⟨r, hr⟩ : unitInterval)
    have hd : DifferentiableAt ℝ f (r * t) :=
      ((hg _).comp (r * t)
        ((openIntervalLift_contMDiffAt S ⟨0, h0⟩ hm).mdifferentiableAt (by simp))).differentiableAt
    exact (hd.hasDerivAt.scomp r (hasDerivAt_mul_const t)).hasDerivWithinAt
  have hcoef : ∀ r ∈ Icc (0 : ℝ) 1,
      matrixTimeExtend (openIntervalTransportCoefficient S hS h0 C hregC t) r =
      (G r : Matrix2) * matrixTimeExtend (openIntervalTransportCoefficient S hS h0 A hregA t) r *
        ((G r)⁻¹ : SU2) - D r * ((G r)⁻¹ : SU2) := by
    intro r hr
    have hm := unitInterval_mul_mem hS h0 ht (⟨r, hr⟩ : unitInterval)
    have hCA := openIntervalCoefficient_gauge S ⟨0, h0⟩ A g hm (hg _)
    rw [← hAC] at hCA
    change _ = (G r : Matrix2) * _ * ((G r)⁻¹ : SU2) - D r * ((G r)⁻¹ : SU2)
    rw [show r = ((⟨r, hr⟩ : unitInterval) : ℝ) from rfl,
      matrixTimeExtend_coe, matrixTimeExtend_coe,
      openIntervalTransportCoefficient_apply S hS h0 C hregC ht,
      openIntervalTransportCoefficient_apply S hS h0 A hregA ht]
    change t • openIntervalCoefficient S ⟨0, h0⟩ C (r * t) = _
    rw [hCA]
    dsimp [G, D, f, openIntervalCoefficient]
    simp only [smul_sub, smul_mul_assoc, mul_smul_comm]
  have hh := nonflatMatrixHolonomy_gauge
    (openIntervalTransportCoefficient S hS h0 A hregA t)
    (openIntervalTransportCoefficient S hS h0 C hregC t)
    (openIntervalTransportCoefficient_mem_su2 S hS h0 A hA hregA t)
    (openIntervalTransportCoefficient_mem_su2 S hS h0 C hC hregC t) G D hG hcoef
  simpa only [openIntervalTransport, G, one_mul, zero_mul, openIntervalLift, ht, h0, ↓reduceDIte] using! hh

end KnotHolonomy.Dots.Development.FlatCorrespondence
