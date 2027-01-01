import KnotHolonomy.ContractRevision20261020.NativeHodgeSignedDensity
import KnotHolonomy.ContractRevision20261020.NativeGlobalChartFields

/-! Dimension-general pullback of an ORIGINAL smooth top form.
This is the same genuine fixed-chart determinant argument used for the
four-dimensional orientation, now available for the actual two-dimensional
completed surface as well. No coordinate-orientation sign is substituted
for the given top form. -/
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open NativeCovariantCalculus NativeGlobalChartFields

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]

def nativeOrientationParameterTangent (f : Model n → M) (z : Model n) :
    Model n →L[ℝ] TangentSpace (𝓡 n) (f z) :=
  (mfderiv 𝓘(ℝ,Model n) (𝓡 n) f z).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap

def nativeOrientationParameterCoefficient (O : SmoothOrientation (n := n) M)
    (f : Model n → M) (z : Model n) : ℝ :=
  O.topForm (f z) (fun i => nativeOrientationParameterTangent f z
    (EuclideanSpace.basisFun (Fin n) ℝ i))

def nativeOrientationChartBasis (a q : M) (hq : q ∈ (extChartAt (𝓡 n) a).source) :
    Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) q) := by
  let e := trivializationAt (Model n) (TangentSpace (𝓡 n)) a
  have hqb : q ∈ e.baseSet := by
    simpa only [e,TangentBundle.trivializationAt_baseSet,extChartAt_source] using hq
  exact (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map
    (e.continuousLinearEquivAt ℝ q hqb).symm.toLinearEquiv

theorem nativeOrientationChartBasis_apply (a q : M)
    (hq : q ∈ (extChartAt (𝓡 n) a).source) (i : Fin n) :
    nativeOrientationChartBasis a q hq i = nativeFixedChartField a i q := by
  unfold nativeOrientationChartBasis
  rw [Module.Basis.map_apply]
  change ((trivializationAt (Model n) (TangentSpace (𝓡 n)) a).continuousLinearEquivAt
    ℝ q _).symm (EuclideanSpace.basisFun (Fin n) ℝ i) = _
  rw [Trivialization.symm_continuousLinearEquivAt_eq]
  rw [Trivialization.symmL_apply _ (by
    simpa only [TangentBundle.trivializationAt_baseSet,extChartAt_source] using hq)]
  rfl

theorem nativeOrientationParameterTangent_coordinate_sum (a : M)
    (f : Model n → M) (z : Model n)
    (hf : MDifferentiableAt 𝓘(ℝ,Model n) (𝓡 n) f z)
    (hz : f z ∈ (extChartAt (𝓡 n) a).source) (v : Model n) :
    nativeOrientationParameterTangent f z v = ∑ i : Fin n,
      (fderiv ℝ ((extChartAt (𝓡 n) a) ∘ f) z v) i • nativeFixedChartField a i (f z) := by
  have hchart : MDifferentiableAt (𝓡 n) 𝓘(ℝ,Model n) (extChartAt (𝓡 n) a) (f z) :=
    (contMDiffAt_extChartAt' (n := ∞) (by simpa only [extChartAt_source] using hz)).mdifferentiableAt
      (by simp)
  have h := mvfderiv_comp_apply z hchart hf
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
  rw [mvfderiv_eq_fderiv] at h
  have hc : fderiv ℝ ((extChartAt (𝓡 n) a) ∘ f) z v =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt (𝓡 n) a (f z)))
        (mfderiv (𝓡 n) 𝓘(ℝ,Model n) (extChartAt (𝓡 n) a) (f z)
          (nativeOrientationParameterTangent f z v)) := by
    simpa only [mvfderiv,nativeOrientationParameterTangent,ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply] using h
  rw [hc]
  exact tangent_eq_sum_fixedChartFields a (f z) hz _

theorem nativeOrientation_fixedChart_coefficient (O : SmoothOrientation (n := n) M)
    (a q : M) (hq : q ∈ (extChartAt (𝓡 n) a).source) :
    O.topForm q (fun i => nativeFixedChartField a i q) =
      O.topForm ((extChartAt (𝓡 n) a).symm (extChartAt (𝓡 n) a q))
        (chartFrame a (extChartAt (𝓡 n) a q)) := by
  have h := congrArg (fun x => O.topForm x (fun i => nativeFixedChartField a i x))
    ((extChartAt (𝓡 n) a).left_inv hq)
  simp_rw [nativeFixedChartField_on_chart a _ ((extChartAt (𝓡 n) a).map_source hq)] at h
  exact h.symm

/-- The actual determinant of one fixed native coordinate representation
is the complete change-of-variables factor for the same top form. -/
theorem nativeOrientationParameterCoefficient_fixedChart
    (O : SmoothOrientation (n := n) M) (a : M) (f : Model n → M) (z : Model n)
    (hf : MDifferentiableAt 𝓘(ℝ,Model n) (𝓡 n) f z)
    (hz : f z ∈ (extChartAt (𝓡 n) a).source) :
    nativeOrientationParameterCoefficient O f z =
      O.topForm ((extChartAt (𝓡 n) a).symm (extChartAt (𝓡 n) a (f z)))
        (chartFrame a (extChartAt (𝓡 n) a (f z))) *
        Matrix.det (fun i j : Fin n => fderiv ℝ ((extChartAt (𝓡 n) a) ∘ f) z
          (EuclideanSpace.basisFun (Fin n) ℝ j) i) := by
  let b := nativeOrientationChartBasis a (f z) hz
  let v : Fin n → TangentSpace (𝓡 n) (f z) := fun j =>
    nativeOrientationParameterTangent f z (EuclideanSpace.basisFun (Fin n) ℝ j)
  let C : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    fderiv ℝ ((extChartAt (𝓡 n) a) ∘ f) z (EuclideanSpace.basisFun (Fin n) ℝ j) i
  have hb : (b : Fin n → TangentSpace (𝓡 n) (f z)) =
      fun i => nativeFixedChartField a i (f z) :=
    funext (nativeOrientationChartBasis_apply a (f z) hz)
  have hv (j : Fin n) : v j = ∑ i : Fin n, C i j • b i := by
    simp only [hb]
    exact nativeOrientationParameterTangent_coordinate_sum a f z hf hz _
  have hC : b.toMatrix v = C := by
    ext i j
    rw [Module.Basis.toMatrix_apply,hv j]
    exact congrFun (b.repr_sum_self (fun k => C k j)) i
  have h := congrArg (fun A : TangentSpace (𝓡 n) (f z) [⋀^Fin n]→ₗ[ℝ] ℝ => A v)
    ((O.topForm (f z)).toAlternatingMap.eq_smul_basis_det b)
  simp only [AlternatingMap.smul_apply,ContinuousAlternatingMap.coe_toAlternatingMap,
    Module.Basis.det_apply,smul_eq_mul] at h
  rw [hC,hb,nativeOrientation_fixedChart_coefficient O a (f z) hz] at h
  exact h

theorem nativeOrientationParameterCoefficient_contDiffOn
    (O : SmoothOrientation (n := n) M) (f : Model n → M)
    (U : Set (Model n)) (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ,Model n) (𝓡 n) ∞ f U) :
    ContDiffOn ℝ ∞ (nativeOrientationParameterCoefficient O f) U := by
  intro z hz
  let a := f z
  let e := extChartAt (𝓡 n) a
  let W := U ∩ f ⁻¹' e.source
  have hW : IsOpen W := hf.continuousOn.isOpen_inter_preimage hU (isOpen_extChartAt_source a)
  have hzW : z ∈ W := ⟨hz,mem_extChartAt_source a⟩
  have hfc : ContDiffOn ℝ ∞ (e ∘ f) W := by
    intro w hw
    have he : ContMDiffAt (𝓡 n) 𝓘(ℝ,Model n) ∞ e (f w) :=
      contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source,Set.mem_preimage] using hw.2)
    exact ((he.comp w ((hf w hw.1).contMDiffAt (hU.mem_nhds hw.1))).contDiffAt).contDiffWithinAt
  have hdf : ContDiffOn ℝ ∞ (fderiv ℝ (e ∘ f)) W := hfc.fderiv_of_isOpen hW (by simp)
  have hC (i j : Fin n) : ContDiffOn ℝ ∞
      (fun w => fderiv ℝ (e ∘ f) w (EuclideanSpace.basisFun (Fin n) ℝ j) i) W := by
    have h := (innerSL ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)).contDiff.comp_contDiffOn
      (hdf.clm_apply (contDiffOn_const : ContDiffOn ℝ ∞
        (fun _ : Model n => EuclideanSpace.basisFun (Fin n) ℝ j) W))
    simpa only [Function.comp_def,innerSL_apply_apply,EuclideanSpace.basisFun_inner] using h
  have hdet := nativeDet_contDiffOn_of_coefficients _ W hC
  have hcoef : ContDiffOn ℝ ∞
      (fun w => O.topForm (e.symm (e (f w))) (chartFrame a (e (f w)))) W :=
    (O.coefficients_smooth a).comp hfc (fun w hw => e.map_source hw.2)
  have hR := hcoef.mul hdet
  have hEq : nativeOrientationParameterCoefficient O f =ᶠ[𝓝 z]
      (fun w => O.topForm (e.symm (e (f w))) (chartFrame a (e (f w))) *
        Matrix.det (fun i j : Fin n => fderiv ℝ (e ∘ f) w
          (EuclideanSpace.basisFun (Fin n) ℝ j) i)) := by
    filter_upwards [hW.mem_nhds hzW] with w hw
    exact nativeOrientationParameterCoefficient_fixedChart O a f w
      (((hf w hw.1).contMDiffAt (hU.mem_nhds hw.1)).mdifferentiableAt (by simp)) hw.2
  exact ((hR.contDiffAt (hW.mem_nhds hzW)).congr_of_eventuallyEq hEq).contDiffWithinAt

theorem nativeOrientationParameterCoefficient_ne_zero
    (O : SmoothOrientation (n := n) M) (f : Model n → M) (z : Model n)
    (hs : Surjective (nativeOrientationParameterTangent f z)) :
    nativeOrientationParameterCoefficient O f z ≠ 0 := by
  let P := (O.topForm (f z)).compContinuousLinearMap (nativeOrientationParameterTangent f z)
  have hP : P ≠ 0 := by
    intro hzero
    apply O.nonvanishing (f z)
    apply ContinuousAlternatingMap.ext
    intro v
    choose w hw using (fun i : Fin n => hs (v i))
    have h := congrArg (fun A : Model n [⋀^Fin n]→L[ℝ] ℝ => A w) hzero
    change O.topForm (f z) (fun i => nativeOrientationParameterTangent f z (w i)) = 0 at h
    change O.topForm (f z) v = 0
    simpa only [hw] using h
  intro hzero
  have hz : P.toAlternatingMap = 0 :=
    (AlternatingMap.map_basis_eq_zero_iff (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      P.toAlternatingMap).mp hzero
  exact hP (ContinuousAlternatingMap.toAlternatingMap_injective hz)

#print axioms nativeOrientationParameterCoefficient_fixedChart
#print axioms nativeOrientationParameterCoefficient_contDiffOn
#print axioms nativeOrientationParameterCoefficient_ne_zero

end KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
