import KnotHolonomy.ContractRevision20261020.NativeHodgeSignedDensity
import KnotHolonomy.ContractRevision20261020.NativeGlobalChartFields

/-! Smooth pullback coefficients of an ORIGINAL smooth orientation under
a genuine smooth parametrization. The proof uses one fixed native chart
locally and its actual derivative determinant. It does not require the
parameter map to be globally injective, nor any measurable preferred
chart selector. This will be applied to the actual adapted ambient chart
before composing its orientation SIGN with the nonsmooth-at-axis cover. -/
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeParameterOrientation
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open NativeCovariantCalculus NativeGlobalChartFields

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]

def nativeOrientationParameterTangent (f : Model 4 → M) (z : Model 4) :
    Model 4 →L[ℝ] TangentSpace (𝓡 4) (f z) :=
  (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) f z).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap

def nativeOrientationParameterCoefficient (O : SmoothOrientation (n := 4) M)
    (f : Model 4 → M) (z : Model 4) : ℝ :=
  O.topForm (f z) (fun i => nativeOrientationParameterTangent f z
    (EuclideanSpace.basisFun (Fin 4) ℝ i))

def nativeOrientationChartBasis (a q : M) (hq : q ∈ (extChartAt (𝓡 4) a).source) :
    Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q) := by
  let e := trivializationAt (Model 4) (TangentSpace (𝓡 4)) a
  have hqb : q ∈ e.baseSet := by
    simpa only [e,TangentBundle.trivializationAt_baseSet,extChartAt_source] using hq
  exact (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map
    (e.continuousLinearEquivAt ℝ q hqb).symm.toLinearEquiv

theorem nativeOrientationChartBasis_apply (a q : M)
    (hq : q ∈ (extChartAt (𝓡 4) a).source) (i : Fin 4) :
    nativeOrientationChartBasis a q hq i = nativeFixedChartField a i q := by
  unfold nativeOrientationChartBasis
  rw [Module.Basis.map_apply]
  change ((trivializationAt (Model 4) (TangentSpace (𝓡 4)) a).continuousLinearEquivAt
    ℝ q _).symm (EuclideanSpace.basisFun (Fin 4) ℝ i) = _
  rw [Trivialization.symm_continuousLinearEquivAt_eq]
  rw [Trivialization.symmL_apply _ (by
    simpa only [TangentBundle.trivializationAt_baseSet,extChartAt_source] using hq)]
  rfl

theorem nativeOrientationParameterTangent_coordinate_sum (a : M)
    (f : Model 4 → M) (z : Model 4)
    (hf : MDifferentiableAt 𝓘(ℝ,Model 4) (𝓡 4) f z)
    (hz : f z ∈ (extChartAt (𝓡 4) a).source) (v : Model 4) :
    nativeOrientationParameterTangent f z v = ∑ i : Fin 4,
      (fderiv ℝ ((extChartAt (𝓡 4) a) ∘ f) z v) i • nativeFixedChartField a i (f z) := by
  have hchart : MDifferentiableAt (𝓡 4) 𝓘(ℝ,Model 4) (extChartAt (𝓡 4) a) (f z) :=
    (contMDiffAt_extChartAt' (n := ∞) (by simpa only [extChartAt_source] using hz)).mdifferentiableAt
      (by simp)
  have h := mvfderiv_comp_apply z hchart hf
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
  rw [mvfderiv_eq_fderiv] at h
  have hc : fderiv ℝ ((extChartAt (𝓡 4) a) ∘ f) z v =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt (𝓡 4) a (f z)))
        (mfderiv (𝓡 4) 𝓘(ℝ,Model 4) (extChartAt (𝓡 4) a) (f z)
          (nativeOrientationParameterTangent f z v)) := by
    simpa only [mvfderiv,nativeOrientationParameterTangent,ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply] using h
  rw [hc]
  exact tangent_eq_sum_fixedChartFields a (f z) hz _

theorem nativeOrientation_fixedChart_coefficient (O : SmoothOrientation (n := 4) M)
    (a q : M) (hq : q ∈ (extChartAt (𝓡 4) a).source) :
    O.topForm q (fun i => nativeFixedChartField a i q) =
      O.topForm ((extChartAt (𝓡 4) a).symm (extChartAt (𝓡 4) a q))
        (chartFrame a (extChartAt (𝓡 4) a q)) := by
  have h := congrArg (fun x => O.topForm x (fun i => nativeFixedChartField a i x))
    ((extChartAt (𝓡 4) a).left_inv hq)
  simp_rw [nativeFixedChartField_on_chart a _ ((extChartAt (𝓡 4) a).map_source hq)] at h
  exact h.symm

/-- The actual determinant of one fixed native coordinate representation
is the complete change-of-variables factor for the same top form. -/
theorem nativeOrientationParameterCoefficient_fixedChart
    (O : SmoothOrientation (n := 4) M) (a : M) (f : Model 4 → M) (z : Model 4)
    (hf : MDifferentiableAt 𝓘(ℝ,Model 4) (𝓡 4) f z)
    (hz : f z ∈ (extChartAt (𝓡 4) a).source) :
    nativeOrientationParameterCoefficient O f z =
      O.topForm ((extChartAt (𝓡 4) a).symm (extChartAt (𝓡 4) a (f z)))
        (chartFrame a (extChartAt (𝓡 4) a (f z))) *
        Matrix.det (fun i j : Fin 4 => fderiv ℝ ((extChartAt (𝓡 4) a) ∘ f) z
          (EuclideanSpace.basisFun (Fin 4) ℝ j) i) := by
  let b := nativeOrientationChartBasis a (f z) hz
  let v : Fin 4 → TangentSpace (𝓡 4) (f z) := fun j =>
    nativeOrientationParameterTangent f z (EuclideanSpace.basisFun (Fin 4) ℝ j)
  let C : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
    fderiv ℝ ((extChartAt (𝓡 4) a) ∘ f) z (EuclideanSpace.basisFun (Fin 4) ℝ j) i
  have hb : (b : Fin 4 → TangentSpace (𝓡 4) (f z)) =
      fun i => nativeFixedChartField a i (f z) :=
    funext (nativeOrientationChartBasis_apply a (f z) hz)
  have hv (j : Fin 4) : v j = ∑ i : Fin 4, C i j • b i := by
    simp only [hb]
    exact nativeOrientationParameterTangent_coordinate_sum a f z hf hz _
  have hC : b.toMatrix v = C := by
    ext i j
    rw [Module.Basis.toMatrix_apply,hv j]
    exact congrFun (b.repr_sum_self (fun k => C k j)) i
  have h := congrArg (fun A : TangentSpace (𝓡 4) (f z) [⋀^Fin 4]→ₗ[ℝ] ℝ => A v)
    ((O.topForm (f z)).toAlternatingMap.eq_smul_basis_det b)
  simp only [AlternatingMap.smul_apply,ContinuousAlternatingMap.coe_toAlternatingMap,
    Module.Basis.det_apply,smul_eq_mul] at h
  rw [hC,hb,nativeOrientation_fixedChart_coefficient O a (f z) hz] at h
  exact h

theorem nativeOrientationParameterCoefficient_contDiffOn
    (O : SmoothOrientation (n := 4) M) (f : Model 4 → M)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ f U) :
    ContDiffOn ℝ ∞ (nativeOrientationParameterCoefficient O f) U := by
  intro z hz
  let a := f z
  let e := extChartAt (𝓡 4) a
  let W := U ∩ f ⁻¹' e.source
  have hW : IsOpen W := hf.continuousOn.isOpen_inter_preimage hU (isOpen_extChartAt_source a)
  have hzW : z ∈ W := ⟨hz,mem_extChartAt_source a⟩
  have hfc : ContDiffOn ℝ ∞ (e ∘ f) W := by
    intro w hw
    have he : ContMDiffAt (𝓡 4) 𝓘(ℝ,Model 4) ∞ e (f w) :=
      contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source,Set.mem_preimage] using hw.2)
    exact ((he.comp w ((hf w hw.1).contMDiffAt (hU.mem_nhds hw.1))).contDiffAt).contDiffWithinAt
  have hdf : ContDiffOn ℝ ∞ (fderiv ℝ (e ∘ f)) W := hfc.fderiv_of_isOpen hW (by simp)
  have hC (i j : Fin 4) : ContDiffOn ℝ ∞
      (fun w => fderiv ℝ (e ∘ f) w (EuclideanSpace.basisFun (Fin 4) ℝ j) i) W := by
    have h := (innerSL ℝ (EuclideanSpace.basisFun (Fin 4) ℝ i)).contDiff.comp_contDiffOn
      (hdf.clm_apply (contDiffOn_const : ContDiffOn ℝ ∞
        (fun _ : Model 4 => EuclideanSpace.basisFun (Fin 4) ℝ j) W))
    simpa only [Function.comp_def,innerSL_apply_apply,EuclideanSpace.basisFun_inner] using h
  have hdet := nativeDet_contDiffOn_of_coefficients _ W hC
  have hcoef : ContDiffOn ℝ ∞
      (fun w => O.topForm (e.symm (e (f w))) (chartFrame a (e (f w)))) W :=
    (O.coefficients_smooth a).comp hfc (fun w hw => e.map_source hw.2)
  have hR := hcoef.mul hdet
  have hEq : nativeOrientationParameterCoefficient O f =ᶠ[𝓝 z]
      (fun w => O.topForm (e.symm (e (f w))) (chartFrame a (e (f w))) *
        Matrix.det (fun i j : Fin 4 => fderiv ℝ (e ∘ f) w
          (EuclideanSpace.basisFun (Fin 4) ℝ j) i)) := by
    filter_upwards [hW.mem_nhds hzW] with w hw
    exact nativeOrientationParameterCoefficient_fixedChart O a f w
      (((hf w hw.1).contMDiffAt (hU.mem_nhds hw.1)).mdifferentiableAt (by simp)) hw.2
  exact ((hR.contDiffAt (hW.mem_nhds hzW)).congr_of_eventuallyEq hEq).contDiffWithinAt

theorem nativeOrientationParameterCoefficient_ne_zero
    (O : SmoothOrientation (n := 4) M) (f : Model 4 → M) (z : Model 4)
    (hs : Surjective (nativeOrientationParameterTangent f z)) :
    nativeOrientationParameterCoefficient O f z ≠ 0 := by
  let P := (O.topForm (f z)).compContinuousLinearMap (nativeOrientationParameterTangent f z)
  have hP : P ≠ 0 := by
    intro hzero
    apply O.nonvanishing (f z)
    apply ContinuousAlternatingMap.ext
    intro v
    choose w hw using (fun i : Fin 4 => hs (v i))
    have h := congrArg (fun A : Model 4 [⋀^Fin 4]→L[ℝ] ℝ => A w) hzero
    change O.topForm (f z) (fun i => nativeOrientationParameterTangent f z (w i)) = 0 at h
    change O.topForm (f z) v = 0
    simpa only [hw] using h
  exact nativeTopForm_basis_ne_zero (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis P hP

#print axioms nativeOrientationParameterCoefficient_fixedChart
#print axioms nativeOrientationParameterCoefficient_contDiffOn
#print axioms nativeOrientationParameterCoefficient_ne_zero

end KnotHolonomy.ContractRevision20261020.NativeParameterOrientation
