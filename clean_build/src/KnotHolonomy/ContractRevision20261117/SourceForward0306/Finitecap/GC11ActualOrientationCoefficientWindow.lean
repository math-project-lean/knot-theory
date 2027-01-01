import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03ActualClosedSmoothSurface
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP02WeightedSmoothOrientation
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11CalibratedConjugateChart
noncomputable section
set_option autoImplicit false
open Set Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC11
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open KnotHolonomy.ContractRevision20261020.NativeGlobalChartFields
local notation "V" => Model 2
local notation "I2" => 𝓡 2
def sigmaReferenceReflection : V →L[ℝ] V :=
  let J : V ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [Model,Module.finrank_prod])
  let A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))
  (J.symm.toContinuousLinearMap.comp A).comp J.toContinuousLinearMap
theorem sigmaReferenceReflection_det : sigmaReferenceReflection.det = -1 := by
  let J : V ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [Model,Module.finrank_prod])
  let A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))
  have h := LinearMap.det_conj A.toLinearMap J.symm.toLinearEquiv
  change sigmaReferenceReflection.det = A.det at h
  rw [h]
  change ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap (-(LinearMap.id : ℝ →ₗ[ℝ] ℝ))).det = -1
  rw [LinearMap.det_prodMap]; simp
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold I2 ∞ Y] [T2Space Y]
def physicalSurfaceChartCoefficient (O : SmoothOrientation (n:=2) Y) (p y : Y) :=
  let e := extChartAt I2 p
  O.topForm (e.symm (e y)) (chartFrame p (e y))
theorem actualOrientationCoefficientWindow (O : SmoothOrientation (n:=2) Y) (p : Y) :
    ∃ U : Set Y, IsOpen U ∧ p ∈ U ∧ U ⊆ (chartAt V p).source ∧
    ∃ R : V →L[ℝ] V, (R = ContinuousLinearMap.id ℝ _ ∨ R = sigmaReferenceReflection) ∧
      ∀ y ∈ U,0 < R.det * physicalSurfaceChartCoefficient O p y := by
  let e := extChartAt I2 p
  let f := fun z : V => O.topForm (e.symm z) (chartFrame p z)
  have ps : p ∈ e.source := mem_extChartAt_source _
  have nz : f (e p) ≠ 0 := by
    intro hz
    have h := nativeOrientation_fixedChart_coefficient O p p ps
    change _ = f (e p) at h
    rw [hz] at h
    let b := nativeOrientationChartBasis p p ps
    have hb : O.topForm p b = 0 := by
      change O.topForm p (fun i => b i) = 0
      simpa only [b,nativeOrientationChartBasis_apply] using h
    exact O.nonvanishing p (ContinuousAlternatingMap.toAlternatingMap_injective
      ((AlternatingMap.map_basis_eq_zero_iff b (O.topForm p).toAlternatingMap).mp hb))
  have cf : ContinuousOn f e.target := (O.coefficients_smooth p).continuousOn
  have cg : ContinuousAt (f ∘ e) p := (cf.continuousAt ((isOpen_extChartAt_target p).mem_nhds (e.map_source ps))).comp
    ((continuousOn_extChartAt (I:=I2) p).continuousAt ((isOpen_extChartAt_source p).mem_nhds ps))
  have mk (R : V →L[ℝ] V) (r : R = ContinuousLinearMap.id ℝ _ ∨ R = sigmaReferenceReflection)
      (rp : 0 < R.det * f (e p)) :
      ∃ U : Set Y, IsOpen U ∧ p ∈ U ∧ U ⊆ (chartAt V p).source ∧
        ∃ R : V →L[ℝ] V, (R = ContinuousLinearMap.id ℝ _ ∨ R = sigmaReferenceReflection) ∧
          ∀ y ∈ U,0 < R.det * physicalSurfaceChartCoefficient O p y := by
    have near : ∀ᶠ y in 𝓝 p,0 < R.det * f (e y) := (continuousAt_const.mul cg).eventually (Ioi_mem_nhds rp)
    obtain ⟨U,sub,uo,pu⟩ := mem_nhds_iff.mp near
    exact ⟨U ∩ (chartAt V p).source,uo.inter (chartAt V p).open_source,⟨pu,mem_chart_source _ _⟩,inter_subset_right,R,r,
      fun y hy => sub hy.1⟩
  rcases lt_or_gt_of_ne nz with h | h
  · exact mk _ (Or.inr rfl) (by rw [sigmaReferenceReflection_det]; linarith)
  · exact mk _ (Or.inl rfl) (by simpa [ContinuousLinearMap.det] using h)
#print axioms actualOrientationCoefficientWindow
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC11
