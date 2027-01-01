import KnotHolonomy.ContractRevision20261125.P003.BoundaryI01Full

/-! The original full-source true-speed metric in the original three-dimensional
Cartesian chart. Smoothness and positivity include the branch axis. The
punctured readback is the exact original patched metric, on its inner tube. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryFullChartMetric
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis ReferenceConnection GaugeGeometry
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open BoundaryI01Atlas

abbrev E3 := BoundaryI01Atlas.E3
abbrev E2 := KnotHolonomy.Dots.SharedGeometry.E2

def normalInner : E2 →L[ℝ] E2 →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ (coneInnerBilinear (V := E2)) 1 (by
    intro v w
    change ‖inner ℝ v w‖ ≤ 1 * ‖v‖ * ‖w‖
    simpa only [one_mul] using norm_inner_le_norm v w)

def chartVelocity (s : Circle) (x : E3) :
    E3 →L[ℝ] TangentSpace sourceModel ((fullChart s).symm x) :=
  (mfderiv 𝓘(ℝ,E3) sourceModel (fullChart s).symm x).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap

def tensor (K : Representative) (s : Circle) (x : E3) :
    E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  let z := (fullChart s).symm x
  let a : E3 →L[ℝ] ℝ := (tubeSourceLongitudeForm z).comp (chartVelocity s x)
  let b : E3 →L[ℝ] E2 := (tubeSourceNormalVelocity z).comp (chartVelocity s x)
  (tubeLongitudinalSpeed K z.1 ^ 2) • a.smulRight a +
    normalInner.bilinearComp b b

theorem tensor_apply (K : Representative) (s : Circle) (x v w : E3) :
    tensor K s x v w = nativeTubeFullSourceInner K ((fullChart s).symm x)
      (chartVelocity s x v) (chartVelocity s x w) := by
  simp [tensor, normalInner, coneInnerBilinear, nativeTubeFullSourceInner, tubeSourceLongitudeForm,
    tubeSourceNormalVelocity, ContinuousLinearMap.bilinearComp_apply,
    NormedSpace.fromTangentSpace, mul_assoc]
  rfl

theorem tensor_symmetric (K : Representative) (s : Circle) (x v w : E3) :
    tensor K s x v w = tensor K s x w v := by
  rw [tensor_apply, tensor_apply, nativeTubeFullSourceInner,
    nativeTubeFullSourceInner, real_inner_comm]
  ring

theorem chartVelocity_injective (s : Circle) (x : E3)
    (hx : x ∈ (fullChart s).target) : Injective (chartVelocity s x) := by
  have h := PartialDiffeomorph.isLocalDiffeomorphAt 𝓘(ℝ,E3) sourceModel ∞
    (fullChartPartial s).symm hx
  have hi := (h.mfderivToContinuousLinearEquiv (by simp)).injective
  exact hi.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.injective

theorem tensor_positive (K : Representative) (s : Circle) (x : E3)
    (hx : x ∈ (fullChart s).target) (v : E3) (hv : v ≠ 0) :
    0 < tensor K s x v v := by
  rw [tensor_apply]
  exact nativeTubeFullSourceInner_self_pos K _ _
    (fun he => hv (chartVelocity_injective s x hx (he.trans (map_zero _).symm)))

theorem tangentChart_smooth (s : Circle) (w : E3) :
    ContMDiffOn 𝓘(ℝ,E3) sourceModel.tangent ∞
      (fun x : E3 => (⟨(fullChart s).symm x,chartVelocity s x w⟩ :
        TangentBundle sourceModel Source)) (fullChart s).target := by
  have ht := (fullChart_symm_contMDiffOn s).contMDiffOn_tangentMapWithin
    (m := ∞) (by simp) (fullChart s).open_target.uniqueMDiffOn
  have hw : ContMDiff 𝓘(ℝ,E3) 𝓘(ℝ,E3).tangent ∞
      (fun x : E3 => (⟨x,(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w⟩ :
        TangentBundle 𝓘(ℝ,E3) E3)) := by
    apply contMDiff_vectorSpace_iff_contDiff.mpr
    exact contDiff_const
  have h := ht.comp hw.contMDiffOn (fun _ hx => hx)
  apply h.congr
  intro x hx
  dsimp only [Function.comp_apply, tangentMapWithin]
  apply Bundle.TotalSpace.ext (by rfl)
  apply heq_of_eq
  simp only [chartVelocity, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    mfderivWithin_of_isOpen (fullChart s).open_target hx]

theorem quadratic_smooth (K : Representative) (s : Circle) (v : E3) :
    ContDiffOn ℝ ∞ (fun x => tensor K s x v v) (fullChart s).target := by
  have h := ((nativeTubeFullSourceInner_quadratic_contMDiff K).comp_contMDiffOn
    (tangentChart_smooth s v)).contDiffOn
  apply h.congr
  intro x hx
  exact tensor_apply K s x v v

theorem tensor_polarization (K : Representative) (s : Circle) (x v w : E3) :
    tensor K s x v w =
      (tensor K s x (v+w) (v+w) - tensor K s x v v - tensor K s x w w) / 2 := by
  simp only [map_add, ContinuousLinearMap.add_apply]
  rw [tensor_symmetric K s x w v]
  ring

theorem evaluation_smooth (K : Representative) (s : Circle) (v w : E3) :
    ContDiffOn ℝ ∞ (fun x => tensor K s x v w) (fullChart s).target := by
  have h := (((quadratic_smooth K s (v+w)).sub (quadratic_smooth K s v)).sub
    (quadratic_smooth K s w)).div_const 2
  apply h.congr
  intro x hx
  exact tensor_polarization K s x v w

theorem tensor_smooth (K : Representative) (s : Circle) :
    ContDiffOn ℝ ∞ (tensor K s) (fullChart s).target := by
  intro x hx
  have h : ContMDiffAt 𝓘(ℝ,E3) 𝓘(ℝ,E3 →L[ℝ] E3 →L[ℝ] ℝ) ∞ (tensor K s) x := by
    apply contMDiffAt_clm_apply_iff.mpr
    intro v
    apply contMDiffAt_clm_apply_iff.mpr
    intro w
    exact ((evaluation_smooth K s v w).contDiffAt
      ((fullChart s).open_target.mem_nhds hx)).contMDiffAt
  exact h.contDiffAt.contDiffWithinAt

/-- Literal original patched-metric readback after the original n-cover;
the axis value is supplied by the proved smooth positive tensor above. -/
theorem tensor_original_pullback (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (s : Circle) (x : E3)
    (hx : (fullChart s).symm x ∈ nativeTubeSourceOpen K)
    (hr : ‖((fullChart s).symm x).2‖ ≤ innerRadius K) (v w : E3) :
    let y : nativeTubeSourceOpen K := ⟨(fullChart s).symm x,hx⟩
    patchedConeInner K (n : ℝ) (nativeTubeCoveredParam K n y)
      (mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam K n) y
        ((nativeTubeSourceDerivativeEquiv K y).symm (chartVelocity s x v)))
      (mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam K n) y
        ((nativeTubeSourceDerivativeEquiv K y).symm (chartVelocity s x w))) =
      tensor K s x v w := by
  let y : nativeTubeSourceOpen K := ⟨(fullChart s).symm x,hx⟩
  have h := nativeTubeFullSourceInner_native_pullback K hn y hr
    ((nativeTubeSourceDerivativeEquiv K y).symm (chartVelocity s x v))
    ((nativeTubeSourceDerivativeEquiv K y).symm (chartVelocity s x w))
  rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.trans (tensor_apply K s x v w).symm

#print axioms tensor_smooth
#print axioms tensor_positive
#print axioms tensor_original_pullback

end KnotHolonomy.ContractRevision20261125.P003.BoundaryFullChartMetric
