import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWindingModel
noncomputable section
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWinding
open DifferentialGeometry.Topology
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19

def nativeDet (A : NativeNormal ≃L[ℝ] NativeNormal) : ℝ :=
  (A (WithLp.toLp 2 (![1,0] : Fin 2 → ℝ))) 0 *
    (A (WithLp.toLp 2 (![0,1] : Fin 2 → ℝ))) 1 -
  (A (WithLp.toLp 2 (![1,0] : Fin 2 → ℝ))) 1 *
    (A (WithLp.toLp 2 (![0,1] : Fin 2 → ℝ))) 0

def nativeCircleVector (r : ℝ) (z : Circle) : NativeNormal := r • complexToNative (z:ℂ)

theorem nativeComplex_circle_readback (F : NativeNormal → NativeNormal) (r : ℝ) (z : Circle) :
    nativeComplexMap F (circleVector r z)=complexToNative.symm (F (nativeCircleVector r z)) := by
  unfold nativeComplexMap circleVector nativeCircleVector
  rw [map_smul]

theorem native_basis_zero :
    WithLp.toLp 2 (![1,0] : Fin 2 → ℝ)=EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
  ext i
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

theorem native_basis_one :
    WithLp.toLp 2 (![0,1] : Fin 2 → ℝ)=EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  ext i
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

theorem nativeDet_ordered_basis (A : NativeNormal ≃L[ℝ] NativeNormal) :
    nativeDet A=(A (EuclideanSpace.basisFun (Fin 2) ℝ 0)) 0 *
      (A (EuclideanSpace.basisFun (Fin 2) ℝ 1)) 1 -
      (A (EuclideanSpace.basisFun (Fin 2) ℝ 0)) 1 *
      (A (EuclideanSpace.basisFun (Fin 2) ℝ 1)) 0 := by
  unfold nativeDet
  rw [native_basis_zero,native_basis_one]

/-- Literal original Euclidean two-normal-coordinate map. Its positive determinant
is an ordinary derivative hypothesis, never a linking or H1 certificate. -/
theorem exists_native_positive_circle (F : NativeNormal → NativeNormal) (hF0 : F 0=0)
    (A : NativeNormal ≃L[ℝ] NativeNormal) (hD : HasFDerivAt F A.toContinuousLinearMap 0)
    (hA : 0<nativeDet A) :
    ∃ δ>0, ∀ r, 0<r → r<δ →
      ∀ hc : Continuous (fun z : Circle => nativeComplexMap F (circleVector r z)),
      ∃ hn : ∀ z : Circle, nativeComplexMap F (circleVector r z)≠0,
        (∀ z : Circle, F (nativeCircleVector r z)≠0) ∧
        normalWinding (integralSingularHomologyMap 1
          (nonlinearCircle (nativeComplexMap F) r hc hn) positiveCircleClass)=1 := by
  have hp : 0<normalDet (nativeComplexDerivative A).toContinuousLinearMap := by
    rw [nativeComplexDerivative_det]
    exact hA
  obtain ⟨δ,hδ,hall⟩ := exists_small_circle_winding_one (nativeComplexMap F)
    (nativeComplexMap_zero F hF0) (nativeComplexDerivative A)
    (nativeComplexMap_deriv F A hF0 hD) hp
  refine ⟨δ,hδ,?_⟩
  intro r hr hrδ hc
  obtain ⟨hn,hw⟩ := hall r hr hrδ hc
  refine ⟨hn,?_,hw⟩
  intro z hz
  apply hn z
  rw [nativeComplex_circle_readback,hz,map_zero]

#print axioms nativeComplex_circle_readback
#print axioms exists_native_positive_circle

theorem nativeCircleVector_norm (r : ℝ) (hr : 0<r) (z : Circle) : ‖nativeCircleVector r z‖=r := by
  unfold nativeCircleVector
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  have he : ‖complexToNative (z:ℂ)‖=1 :=
    (Complex.orthonormalBasisOneI.repr.norm_map (z:ℂ)).trans (Circle.norm_coe z)
  rw [he,mul_one]

theorem native_restricted_circle_continuous (F : NativeNormal → NativeNormal) (R : ℝ)
    (hf : ContinuousOn F (Metric.ball 0 R)) (r : ℝ) (hr : 0<r) (hrR : r<R) :
    Continuous (fun z : Circle => nativeComplexMap F (circleVector r z)) := by
  have hv : Continuous (nativeCircleVector r) := by
    unfold nativeCircleVector
    exact (continuous_const : Continuous (fun _ : Circle => r)).smul
      (complexToNative.continuous.comp continuous_subtype_val)
  have hfC : Continuous (fun z : Circle => F (nativeCircleVector r z)) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have hm : nativeCircleVector r z ∈ Metric.ball 0 R := by
      simpa only [Metric.mem_ball,dist_zero_right,nativeCircleVector_norm r hr] using hrR
    exact (hf.continuousAt (Metric.isOpen_ball.mem_nhds hm)).comp (hv.continuousAt)
  have hc := complexToNative.symm.continuous.comp hfC
  have he : (fun z : Circle => nativeComplexMap F (circleVector r z))=
      (fun z : Circle => complexToNative.symm (F (nativeCircleVector r z))) :=
    funext (nativeComplex_circle_readback F r)
  rw [he]
  exact hc

#print axioms native_restricted_circle_continuous
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWinding
