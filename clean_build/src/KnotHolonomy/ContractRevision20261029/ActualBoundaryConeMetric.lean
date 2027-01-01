import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeGramRegularity
import KnotHolonomy.ContractRevision20261020.NativeFixedChartFields
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! The original native boundary patched-cone pairing is a SmoothMetric.
This only packages its already constructed actual positive pairing; the
original tangent model, tensor, cutoff and cone angle remain unchanged.
Its smoothness is proved from the original global quadratic smoothness,
so no boundary normal-form or smooth-metric premise is added to Raw. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261029.ActualBoundaryConeMetric
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

/-- Original tensor as its unique finite-dimensional continuous bilinear map. -/
def actualBoundaryConeTensor (K : Representative) (nu : ℝ) (p : Complement K) :
    TangentSpace (𝓡 3) p →L[ℝ] TangentSpace (𝓡 3) p →L[ℝ] ℝ := by
  letI : NormedAddCommGroup (TangentSpace (𝓡 3) p) :=
    inferInstanceAs (NormedAddCommGroup (Model 3))
  letI : NormedSpace ℝ (TangentSpace (𝓡 3) p) :=
    inferInstanceAs (NormedSpace ℝ (Model 3))
  exact (LinearMap.mk₂ ℝ (patchedConeInner K nu p)
    (patchedConeInner_add_left K nu p)
    (fun c u v => by simpa only [smul_eq_mul] using patchedConeInner_smul_left K nu c p u v)
    (patchedConeInner_add_right K nu p)
    (fun c u v => by simpa only [smul_eq_mul] using patchedConeInner_smul_right K nu c p u v)).toContinuousBilinearMap

theorem actualBoundaryConeTensor_apply (K : Representative) (nu : ℝ) (p : Complement K)
    (v w : TangentSpace (𝓡 3) p) :
    actualBoundaryConeTensor K nu p v w = patchedConeInner K nu p v w := rfl

/-- Direct polarization along the same smooth local tangent fields. -/
theorem actualBoundaryConePair_contMDiffAt (K : Representative) (nu : ℝ)
    (X Y : VectorField (n := 3) (M := Complement K)) (p : Complement K)
    (hX : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q,X q⟩ : TangentBundle (𝓡 3) (Complement K))) p)
    (hY : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q,Y q⟩ : TangentBundle (𝓡 3) (Complement K))) p) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ,ℝ) ∞ (fun q => patchedConeInner K nu q (X q) (Y q)) p := by
  have hq := patchedConeInner_quadratic_contMDiff K nu
  have hs := (hq _).comp p (hX.add_section hY)
  have hx := (hq _).comp p hX
  have hy := (hq _).comp p hY
  have h := ((hs.sub hx).sub hy).div_const 2
  apply h.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun q => patchedConeInner_polarization K nu q (X q) (Y q))

theorem actualBoundaryConeTensor_coefficients_smooth (K : Representative) (nu : ℝ)
    (a : Complement K) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun z : Model 3 => actualBoundaryConeTensor K nu
      ((extChartAt (𝓡 3) a).symm z) (chartFrame a z i) (chartFrame a z j))
      (extChartAt (𝓡 3) a).target := by
  let e := extChartAt (𝓡 3) a
  have he : ContMDiffOn 𝓘(ℝ,Model 3) (𝓡 3) ∞ e.symm e.target :=
    contMDiffOn_extChartAt_symm a
  have hp : ContMDiffOn (𝓡 3) 𝓘(ℝ,ℝ) ∞
      (fun q => patchedConeInner K nu q (nativeFixedChartField a i q) (nativeFixedChartField a j q))
      e.source := by
    intro q hq
    have hb : q ∈ (trivializationAt (Model 3) (TangentSpace (𝓡 3)) a).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet,extChartAt_source,e] using hq
    exact (actualBoundaryConePair_contMDiffAt K nu _ _ q
      (nativeFixedChartField_contMDiffAt a i q hb)
      (nativeFixedChartField_contMDiffAt a j q hb)).contMDiffWithinAt
  have hc : ContDiffOn ℝ ∞
      (fun z => patchedConeInner K nu (e.symm z)
        (nativeFixedChartField a i (e.symm z)) (nativeFixedChartField a j (e.symm z))) e.target :=
    (hp.comp he (fun z hz => e.map_target hz)).contDiffOn
  apply hc.congr
  intro z hz
  rw [nativeFixedChartField_on_chart a z hz i,nativeFixedChartField_on_chart a z hz j]
  rfl

/-- This is the SAME constructed original patched-cone metric. -/
def actualBoundaryConeMetric (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) :
    SmoothMetric (n := 3) (Complement K) where
  tensor := actualBoundaryConeTensor K nu
  symmetric := patchedConeInner_symmetric K nu
  positive := patchedConeInner_self_pos K hnu
  coefficients_smooth := actualBoundaryConeTensor_coefficients_smooth K nu

theorem actualBoundaryConeMetric_tensor (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (p : Complement K) (v w : TangentSpace (𝓡 3) p) :
    (actualBoundaryConeMetric K hnu).tensor p v w = patchedConeInner K nu p v w := rfl

#print axioms actualBoundaryConePair_contMDiffAt
#print axioms actualBoundaryConeTensor_coefficients_smooth
#print axioms actualBoundaryConeMetric
end KnotHolonomy.ContractRevision20261029.ActualBoundaryConeMetric
end
