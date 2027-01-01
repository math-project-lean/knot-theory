import KnotHolonomy.ContractRevision20261029.ActualNegativeCollarOrientation
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! Continuous evaluation of the original smooth orientation on genuine
continuous tangent frames. This is used along the original seam, including
negative collar time and the seam itself. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualOrientationFrameContinuity
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open KnotHolonomy.ContractRevision20261020.NativeGlobalChartFields
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative

section Orientation
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]

def orientationFrameMatrix (a q : M) (v : Fin n → TangentSpace (𝓡 n) q) :
    Matrix (Fin n) (Fin n) ℝ := fun i j =>
  ((trivializationAt (Model n) (TangentSpace (𝓡 n)) a)
    (⟨q,v j⟩ : TangentBundle (𝓡 n) M)).2 i

theorem orientationFrame_fixedChart (O : SmoothOrientation (n := n) M)
    (a q : M) (hq : q ∈ (extChartAt (𝓡 n) a).source)
    (v : Fin n → TangentSpace (𝓡 n) q) :
    O.topForm q v =
      O.topForm ((extChartAt (𝓡 n) a).symm (extChartAt (𝓡 n) a q))
        (chartFrame a (extChartAt (𝓡 n) a q)) * (orientationFrameMatrix a q v).det := by
  let e := trivializationAt (Model n) (TangentSpace (𝓡 n)) a
  have hqb : q ∈ e.baseSet := by
    simpa only [e,TangentBundle.trivializationAt_baseSet,extChartAt_source] using hq
  let b := nativeOrientationChartBasis a q hq
  have hC : b.toMatrix v = orientationFrameMatrix a q v := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    change ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map
      (e.continuousLinearEquivAt ℝ q hqb).symm.toLinearEquiv).repr (v j) i = _
    simp only [Module.Basis.map_repr,LinearEquiv.trans_apply,
      ContinuousLinearEquiv.coe_toLinearEquiv,ContinuousLinearEquiv.symm_symm,
      EuclideanSpace.basisFun_repr]
    rfl
  have hb : (b : Fin n → TangentSpace (𝓡 n) q) =
      fun i => nativeFixedChartField a i q := funext (nativeOrientationChartBasis_apply a q hq)
  have h := congrArg (fun A : TangentSpace (𝓡 n) q [⋀^Fin n]→ₗ[ℝ] ℝ => A v)
    ((O.topForm q).toAlternatingMap.eq_smul_basis_det b)
  simp only [AlternatingMap.smul_apply,ContinuousAlternatingMap.coe_toAlternatingMap,
    Module.Basis.det_apply,smul_eq_mul] at h
  rw [hC,hb,nativeOrientation_fixedChart_coefficient O a q hq] at h
  exact h

theorem orientationFrame_continuousAt {X : Type*} [TopologicalSpace X]
    (O : SmoothOrientation (n := n) M) (f : X → M) (x0 : X) (hf : ContinuousAt f x0)
    (v : (x : X) → Fin n → TangentSpace (𝓡 n) (f x))
    (hv : ∀ i, ContinuousAt (fun x => (⟨f x,v x i⟩ : TangentBundle (𝓡 n) M)) x0) :
    ContinuousAt (fun x => O.topForm (f x) (v x)) x0 := by
  let a := f x0
  let e := extChartAt (𝓡 n) a
  let et := trivializationAt (Model n) (TangentSpace (𝓡 n)) a
  have hmat (i j : Fin n) : ContinuousAt (fun x => orientationFrameMatrix a (f x) (v x) i j) x0 := by
    have hqb : f x0 ∈ et.baseSet := by
      simpa only [et,TangentBundle.trivializationAt_baseSet] using mem_chart_source (Model n) a
    have hc := (et.toOpenPartialHomeomorph.continuousAt (et.mem_source.mpr hqb)).comp (hv j)
    exact (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).continuousAt.comp hc.snd
  have hmat' : ContinuousAt (fun x => orientationFrameMatrix a (f x) (v x)) x0 :=
    continuousAt_pi.mpr (fun i => continuousAt_pi.mpr (hmat i))
  have hchart : ContinuousAt (fun x => e (f x)) x0 :=
    ((continuousOn_extChartAt a).continuousAt
      ((isOpen_extChartAt_source a).mem_nhds (mem_extChartAt_source a))).comp hf
  have he : e (f x0) ∈ e.target := e.map_source (mem_extChartAt_source a)
  have hcoef : ContinuousAt (fun x => O.topForm (e.symm (e (f x)))
      (chartFrame a (e (f x)))) x0 :=
    ContinuousAt.comp (f := fun x : X => e (f x))
      ((O.coefficients_smooth a).continuousOn.continuousAt
        ((isOpen_extChartAt_target (I := 𝓡 n) a).mem_nhds he)) hchart
  apply (hcoef.mul (continuous_id.matrix_det.continuousAt.comp hmat')).congr_of_eventuallyEq
  filter_upwards [hf ((isOpen_extChartAt_source (I := 𝓡 n) a).mem_nhds
    (mem_extChartAt_source (I := 𝓡 n) a))] with x hx
  exact orientationFrame_fixedChart O a (f x) hx (v x)
end Orientation

theorem actualOpenTime_tangent_coordinates (U : TopologicalSpace.Opens ℝ) (a t : U) (v : ℝ) :
    ((trivializationAt ℝ (TangentSpace 𝓘(ℝ,ℝ)) a)
      (⟨t,v⟩ : TangentBundle 𝓘(ℝ,ℝ) U)).2 = v := by
  rw [TangentBundle.trivializationAt_apply]
  change fderivWithin ℝ (fun y : ℝ => ((chartAt ℝ t).symm y).val)
    (range 𝓘(ℝ,ℝ)) t.val v = v
  have he : (fun y : ℝ => ((chartAt ℝ t).symm y).val) =ᶠ[𝓝 t.val] id := by
    have ht := (chartAt ℝ t).map_source (mem_chart_source ℝ t)
    filter_upwards [(chartAt ℝ t).open_target.mem_nhds ht] with y hy
    exact (chartAt ℝ t).right_inv hy
  rw [show range 𝓘(ℝ,ℝ) = univ by simp,fderivWithin_univ,he.fderiv_eq,
    fderiv_id,ContinuousLinearMap.id_apply]

theorem actualOpenTime_constant_tangent_continuous (U : TopologicalSpace.Opens ℝ) (v : ℝ) :
    Continuous (fun t : U => (⟨t,v⟩ : TangentBundle 𝓘(ℝ,ℝ) U)) := by
  rw [continuous_iff_continuousAt]
  intro t
  apply (FiberBundle.continuousAt_totalSpace ℝ _).mpr
  refine ⟨continuousAt_id,?_⟩
  simpa only [actualOpenTime_tangent_coordinates] using
    (continuousAt_const : ContinuousAt (fun _ : U => v) t)

open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 Completion

theorem actualSphereOpenTime_constant_tangent_continuous
    (U : TopologicalSpace.Opens ℝ) (θ : UnitS3) (v : Model 3 × ℝ) :
    Continuous (fun t : U => (⟨(θ,t),v⟩ : TangentBundle ambientEndModel (UnitS3 × U))) := by
  have hc : Continuous (fun t : U =>
      ((⟨θ,v.1⟩ : TangentBundle (𝓡 3) UnitS3),
        (⟨t,v.2⟩ : TangentBundle 𝓘(ℝ,ℝ) U))) :=
    continuous_const.prodMk (actualOpenTime_constant_tangent_continuous U v.2)
  exact (contMDiff_equivTangentBundleProd_symm (I := 𝓡 3) (I' := 𝓘(ℝ,ℝ))
    (M := UnitS3) (M' := U) (n := ∞)).continuous.comp hc

#print axioms orientationFrame_continuousAt
#print axioms actualSphereOpenTime_constant_tangent_continuous
end KnotHolonomy.ContractRevision20261029.ActualOrientationFrameContinuity
end
