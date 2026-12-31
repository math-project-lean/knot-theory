import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeZeroFormL2
import KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertGauge
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeReferenceStabilizer

/-! Fresh actual value-L2 admission for the original diagonal stabilizer and
its genuine smooth full-SU2 gauge transforms. It retains the original native
parallel-section equation and the physical trace norm; Hessian graph admission
and self-adjoint domain identification remain separate. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Manifold Bundle MeasureTheory Set Filter Topology
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.SphereIntegration

namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open SU2HilbertTrace
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

/-- The unchanged original diagonal generator, expressed in the proved trace-Hilbert coordinates. -/
def referenceColor : HilbertSU2 :=
  toActual.symm (⟨KnotHolonomy.Analysis.SU2AngularConnection.H, H_mem_su2⟩ : su2)

/-- Literal normalized trace convention gives unit physical norm. -/
theorem referenceColor_norm : ‖referenceColor‖ = 1 := by
  have hs : ‖referenceColor‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪toActual.symm (⟨KnotHolonomy.Analysis.SU2AngularConnection.H, H_mem_su2⟩ : su2),
      toActual.symm (⟨KnotHolonomy.Analysis.SU2AngularConnection.H, H_mem_su2⟩ : su2)⟫_ℝ = 1
    rw [actual_inner_trace]
    norm_num [KnotHolonomy.Analysis.SU2AngularConnection.H, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  nlinarith [norm_nonneg referenceColor]

/-- Actual original full-SU2 conjugation of the fixed diagonal section. -/
def gaugedReferenceColor (K : Representative) (g : Complement K → SU2) (p : Complement K) : HilbertSU2 :=
  toActual.symm (adjointLinear (g p) (⟨KnotHolonomy.Analysis.SU2AngularConnection.H, H_mem_su2⟩ : su2))

theorem gaugedReferenceColor_eq (K : Representative) (g : Complement K → SU2) (p : Complement K) :
    gaugedReferenceColor K g p = gaugeLinear (g p) referenceColor := by
  simp only [gaugedReferenceColor, gaugeLinear_apply, referenceColor, toActual.apply_symm_apply]

/-- Physical norm is exactly constant; no invariance of the inherited max norm is asserted. -/
theorem gaugedReferenceColor_norm (K : Representative) (g : Complement K → SU2) (p : Complement K) :
    ‖gaugedReferenceColor K g p‖ = 1 := by
  rw [gaugedReferenceColor_eq, gauge_norm, referenceColor_norm]

theorem gaugedReferenceColor_contMDiff (K : Representative) (g : Complement K → SU2)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, Matrix2) ∞ (fun p => (g p : Matrix2))) :
    ContMDiff (𝓡 3) 𝓘(ℝ, HilbertSU2) ∞ (gaugedReferenceColor K g) :=
  toActual.symm.contDiff.comp_contMDiff
    (adjointLinear_contMDiff (𝓡 3) g (fun _ => (⟨KnotHolonomy.Analysis.SU2AngularConnection.H, H_mem_su2⟩ : su2))
      hg contMDiff_const)

/-- The original smooth parallel section has a genuine finite value in the actual fixed H. -/
def referenceStabilizerH (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle) : H K nu :=
  toH K nu z₀ (nativeZeroForm K (fun _ => referenceColor))
    (nativeZeroForm_memL2 K hnu z₀ continuous_const 1 (fun _ => referenceColor_norm.le))

theorem referenceStabilizerH_norm_sq (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle) :
    ‖referenceStabilizerH K hnu z₀‖ ^ 2 = (patchedConeMeasure K nu).real univ := by
  rw [referenceStabilizerH, nativeZeroForm_toH_norm_sq_of_constant_norm K hnu.ne' z₀ _ _ 1
    (fun _ => referenceColor_norm)]
  simp

theorem referenceStabilizerH_ne_zero (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (b : Complement K) : referenceStabilizerH K hnu z₀ ≠ 0 :=
  nativeZeroForm_toH_ne_zero K hnu z₀ b _ _ 1 (fun _ => referenceColor_norm) one_ne_zero

/-- Genuine variable-gauge value admission uses its proved smoothness and pointwise physical isometry. -/
theorem gaugedReference_memL2 (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (g : Complement K → SU2)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, Matrix2) ∞ (fun p => (g p : Matrix2))) :
    NativeMemL2 K nu z₀ (nativeZeroForm K (gaugedReferenceColor K g)) :=
  nativeZeroForm_memL2 K hnu z₀ (gaugedReferenceColor_contMDiff K g hg).continuous 1
    (fun p => (gaugedReferenceColor_norm K g p).le)

/-- The actual L2 class of the original smooth gauge-conjugated stabilizer. -/
def gaugedReferenceStabilizerH (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (g : Complement K → SU2)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, Matrix2) ∞ (fun p => (g p : Matrix2))) : H K nu :=
  toH K nu z₀ (nativeZeroForm K (gaugedReferenceColor K g)) (gaugedReference_memL2 K hnu z₀ g hg)

theorem gaugedReferenceStabilizerH_norm_sq (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (g : Complement K → SU2)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, Matrix2) ∞ (fun p => (g p : Matrix2))) :
    ‖gaugedReferenceStabilizerH K hnu z₀ g hg‖ ^ 2 = (patchedConeMeasure K nu).real univ := by
  rw [gaugedReferenceStabilizerH, nativeZeroForm_toH_norm_sq_of_constant_norm K hnu.ne' z₀ _ _ 1
    (gaugedReferenceColor_norm K g)]
  simp

theorem gaugedReferenceStabilizerH_ne_zero (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (b : Complement K) (g : Complement K → SU2)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, Matrix2) ∞ (fun p => (g p : Matrix2))) :
    gaugedReferenceStabilizerH K hnu z₀ g hg ≠ 0 :=
  nativeZeroForm_toH_ne_zero K hnu z₀ b _ _ 1 (gaugedReferenceColor_norm K g) one_ne_zero

/-- Transport back to the actual original bundle retains its literal native parallel-section equation. -/
theorem gaugedReferenceColor_native_parallel (K : Representative) (omega : ℝ)
    (g : Complement K → SU2)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, Matrix2) ∞ (fun p => (g p : Matrix2)))
    (p : Complement K) (u : TangentSpace (𝓡 3) p) :
    gaugedKnotReferenceNativeAdjointConnection K omega g (hg.mdifferentiable (by simp))
      (fun q => toActual (gaugedReferenceColor K g q)) p u = 0 := by
  have he : (fun q => toActual (gaugedReferenceColor K g q)) =
      (fun q => adjointLinear (g q) (⟨KnotHolonomy.Analysis.SU2AngularConnection.H, H_mem_su2⟩ : su2)) := by
    funext q
    simp only [gaugedReferenceColor, toActual.apply_symm_apply]
  rw [he]
  exact gaugedKnotReferenceNative_diagonal_parallel K omega g (hg.mdifferentiable (by simp)) p u

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
