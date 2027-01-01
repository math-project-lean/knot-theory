import KnotHolonomy.ContractRevision20261125.P003.BoundaryI01Atlas
import KnotHolonomy.ContractRevision20261125.P003.BoundaryFullChartMetric
import KnotHolonomy.FullContracts20261013.CovariantSobolev

/-! The literal patched boundary metric packaged as the original SmoothMetric.
No new tensor or normalization is selected. Its regular chart expression is
the pullback by the original retained inverse-chart derivative. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryOriginalMetric
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open BoundaryI01Atlas

abbrev E3 := BoundaryI01Atlas.E3

def nativeBilinear (K : Representative) (nu : ℝ) (p : Complement K) :
    TangentSpace (𝓡 3) p →ₗ[ℝ] TangentSpace (𝓡 3) p →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (patchedConeInner K nu p)
    (patchedConeInner_add_left K nu p)
    (by intro r v w; exact patchedConeInner_smul_left K nu r p v w)
    (patchedConeInner_add_right K nu p)
    (by intro r v w; exact patchedConeInner_smul_right K nu r p v w)

def nativeTensor (K : Representative) (nu : ℝ) (p : Complement K) :
    TangentSpace (𝓡 3) p →L[ℝ] TangentSpace (𝓡 3) p →L[ℝ] ℝ :=
  (((LinearMap.toContinuousLinearMap :
      (TangentSpace (𝓡 3) p →ₗ[ℝ] ℝ) ≃ₗ[ℝ]
        TangentSpace (𝓡 3) p →L[ℝ] ℝ).toLinearMap).comp
    (nativeBilinear K nu p)).toContinuousLinearMap

theorem nativeTensor_apply (K : Representative) (nu : ℝ) (p : Complement K)
    (v w : TangentSpace (𝓡 3) p) :
    nativeTensor K nu p v w = patchedConeInner K nu p v w := rfl

def chartVelocity (K : Representative) (p : Complement K) (x : E3) :
    E3 →L[ℝ] TangentSpace (𝓡 3) ((regularChart K p).symm x) :=
  (mfderiv 𝓘(ℝ,E3) (𝓡 3) (regularChart K p).symm x).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap

def chartBilinear (K : Representative) (nu : ℝ) (p : Complement K) (x : E3) :
    E3 →ₗ[ℝ] E3 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w => patchedConeInner K nu ((regularChart K p).symm x)
    (chartVelocity K p x v) (chartVelocity K p x w))
    (by intro v w z; rw [map_add,patchedConeInner_add_left])
    (by intro r v w; rw [map_smul,patchedConeInner_smul_left]; rfl)
    (by intro v w z; rw [map_add,patchedConeInner_add_right])
    (by intro r v w; rw [map_smul,patchedConeInner_smul_right]; rfl)

def tensor (K : Representative) (nu : ℝ) (p : Complement K) (x : E3) :
    E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  (((LinearMap.toContinuousLinearMap : (E3 →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E3 →L[ℝ] ℝ).toLinearMap).comp
    (chartBilinear K nu p x)).toContinuousLinearMap

theorem tensor_apply (K : Representative) (nu : ℝ) (p : Complement K) (x v w : E3) :
    tensor K nu p x v w = patchedConeInner K nu ((regularChart K p).symm x)
      (chartVelocity K p x v) (chartVelocity K p x w) := rfl

theorem tensor_symmetric (K : Representative) (nu : ℝ) (p : Complement K)
    (x v w : E3) : tensor K nu p x v w = tensor K nu p x w v :=
  patchedConeInner_symmetric K nu _ _ _

theorem chartVelocity_injective (K : Representative) (p : Complement K) (x : E3)
    (hx : x ∈ (regularChart K p).target) : Injective (chartVelocity K p x) := by
  have h := PartialDiffeomorph.isLocalDiffeomorphAt 𝓘(ℝ,E3) (𝓡 3) ∞
    (regularChartPartial K p).symm hx
  exact (h.mfderivToContinuousLinearEquiv (by simp)).injective.comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.injective

theorem tensor_positive (K : Representative) {nu : ℝ} (hn : nu ≠ 0)
    (p : Complement K) (x : E3) (hx : x ∈ (regularChart K p).target)
    (v : E3) (hv : v ≠ 0) : 0 < tensor K nu p x v v := by
  exact patchedConeInner_self_pos K hn _ _
    (fun he => hv (chartVelocity_injective K p x hx (he.trans (map_zero _).symm)))

theorem tangentChart_smooth (K : Representative) (p : Complement K) (w : E3) :
    ContMDiffOn 𝓘(ℝ,E3) (𝓡 3).tangent ∞
      (fun x : E3 => (⟨(regularChart K p).symm x,chartVelocity K p x w⟩ :
        TangentBundle (𝓡 3) (Complement K))) (regularChart K p).target := by
  have ht := (regularChartPartial K p).contMDiffOn_invFun.contMDiffOn_tangentMapWithin
    (m := ∞) (by simp) (regularChart K p).open_target.uniqueMDiffOn
  have hw : ContMDiff 𝓘(ℝ,E3) 𝓘(ℝ,E3).tangent ∞
      (fun x : E3 => (⟨x,(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w⟩ :
        TangentBundle 𝓘(ℝ,E3) E3)) := by
    apply contMDiff_vectorSpace_iff_contDiff.mpr
    exact contDiff_const
  have h := ht.comp hw.contMDiffOn (fun _ hx => hx)
  apply h.congr
  intro x hx
  dsimp only [Function.comp_apply,tangentMapWithin]
  apply Bundle.TotalSpace.ext (by rfl)
  apply heq_of_eq
  simp only [chartVelocity, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    regularChartPartial,
    mfderivWithin_of_isOpen (regularChart K p).open_target hx]
  rfl

theorem quadratic_smooth (K : Representative) (nu : ℝ) (p : Complement K) (v : E3) :
    ContDiffOn ℝ ∞ (fun x => tensor K nu p x v v) (regularChart K p).target :=
  ((patchedConeInner_quadratic_contMDiff K nu).comp_contMDiffOn
    (tangentChart_smooth K p v)).contDiffOn

theorem tensor_polarization (K : Representative) (nu : ℝ) (p : Complement K) (x v w : E3) :
    tensor K nu p x v w =
      (tensor K nu p x (v+w) (v+w) - tensor K nu p x v v - tensor K nu p x w w) / 2 := by
  simp only [map_add, ContinuousLinearMap.add_apply]
  rw [tensor_symmetric K nu p x w v]
  ring

theorem evaluation_smooth (K : Representative) (nu : ℝ) (p : Complement K) (v w : E3) :
    ContDiffOn ℝ ∞ (fun x => tensor K nu p x v w) (regularChart K p).target := by
  apply ((((quadratic_smooth K nu p (v+w)).sub (quadratic_smooth K nu p v)).sub
    (quadratic_smooth K nu p w)).div_const 2).congr
  intro x hx
  exact tensor_polarization K nu p x v w

theorem tensor_smooth (K : Representative) (nu : ℝ) (p : Complement K) :
    ContDiffOn ℝ ∞ (tensor K nu p) (regularChart K p).target := by
  intro x hx
  have h : ContMDiffAt 𝓘(ℝ,E3) 𝓘(ℝ,E3 →L[ℝ] E3 →L[ℝ] ℝ) ∞ (tensor K nu p) x := by
    apply contMDiffAt_clm_apply_iff.mpr
    intro v
    apply contMDiffAt_clm_apply_iff.mpr
    intro w
    exact ((evaluation_smooth K nu p v w).contDiffAt
      ((regularChart K p).open_target.mem_nhds hx)).contMDiffAt
  exact h.contDiffAt.contDiffWithinAt

def originalMetric (K : Representative) {nu : ℝ} (hn : nu ≠ 0) :
    SmoothMetric (n := 3) (Complement K) where
  tensor := nativeTensor K nu
  symmetric := patchedConeInner_symmetric K nu
  positive := patchedConeInner_self_pos K hn
  coefficients_smooth p i j := by
    have he : ((extChartAt (𝓡 3) p).symm : E3 → Complement K) =
        (regularChart K p).symm := by
      rw [extChartAt_coe_symm]
      rfl
    have ht : (extChartAt (𝓡 3) p).target = (regularChart K p).target := by
      rw [extChartAt_target]
      simp [regularChart]
    rw [ht]
    convert evaluation_smooth K nu p (EuclideanSpace.basisFun (Fin 3) ℝ i)
      (EuclideanSpace.basisFun (Fin 3) ℝ j) using 1 <;> rfl

@[simp] theorem originalMetric_tensor (K : Representative) {nu : ℝ} (hn : nu ≠ 0)
    (p : Complement K) (v w : TangentSpace (𝓡 3) p) :
    (originalMetric K hn).tensor p v w = patchedConeInner K nu p v w := rfl

#print axioms originalMetric
#print axioms tensor_smooth

end KnotHolonomy.ContractRevision20261125.P003.BoundaryOriginalMetric
