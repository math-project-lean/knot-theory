import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
Only the rectangular cylinder calculation needed for the actual normal
meridian period. The scalar one-form is closed on 0<r<R; its radial
coefficient agrees at angular endpoints. The existing rectangle divergence
theorem gives equality of the two angular periods. No global cohomology,
curve trace, or monodromy assumption is involved. SOURCE_ONLY.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function MeasureTheory
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261031.FixedClosedCylinderPeriod

abbrev Plane := ℝ × ℝ

def cylinderStrip (R : ℝ) : Set Plane := {z | 0<z.1 ∧ z.1<R}

theorem cylinderStrip_isOpen (R : ℝ) : IsOpen (cylinderStrip R) :=
  (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_fst continuous_const)

/-- Exact radial invariance of the scalar angular period, proved on the
closed finite rectangle wholly inside the original punctured strip. -/
theorem closedCylinder_period_eq_of_le
    (A : Plane → Plane →L[ℝ] ℝ) (R L : ℝ) (hL : 0 ≤ L)
    (hA : ContDiffOn ℝ ∞ A (cylinderStrip R))
    (hclosed : ∀ z ∈ cylinderStrip R,
      fderiv ℝ A z (1,0) (0,1) = fderiv ℝ A z (0,1) (1,0))
    (hperiodic : ∀ r : ℝ, 0<r → r<R → A (r,L) (1,0)=A (r,0) (1,0))
    (a b : ℝ) (ha : 0<a) (hab : a≤b) (hb : b<R) :
    (∫ t in (0 : ℝ)..L, A (a,t) (0,1)) =
      ∫ t in (0 : ℝ)..L, A (b,t) (0,1) := by
  let evTheta : (Plane →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ ((0,1) : Plane)
  let evNegRadial : (Plane →L[ℝ] ℝ) →L[ℝ] ℝ :=
    -(ContinuousLinearMap.apply ℝ ℝ ((1,0) : Plane))
  let f : Plane → ℝ := fun z => evTheta (A z)
  let g : Plane → ℝ := fun z => evNegRadial (A z)
  let f' : Plane → Plane →L[ℝ] ℝ := fun z => evTheta.comp (fderiv ℝ A z)
  let g' : Plane → Plane →L[ℝ] ℝ := fun z => evNegRadial.comp (fderiv ℝ A z)
  let box : Set Plane := Icc (a,0) (b,L)
  have hsub : box ⊆ cylinderStrip R := by
    intro z hz
    exact ⟨ha.trans_le hz.1.1,hz.2.1.trans_lt hb⟩
  have hf : ContinuousOn f box :=
    (evTheta.continuous.comp_continuousOn hA.continuousOn).mono hsub
  have hg : ContinuousOn g box :=
    (evNegRadial.continuous.comp_continuousOn hA.continuousOn).mono hsub
  have hd (z : Plane) (hz : z ∈ cylinderStrip R) : DifferentiableAt ℝ A z :=
    (hA.contDiffAt ((cylinderStrip_isOpen R).mem_nhds hz)).differentiableAt (by simp)
  have hdf (z : Plane) (hz : z ∈ Ioo a b ×ˢ Ioo 0 L) : HasFDerivAt f (f' z) z :=
    evTheta.hasFDerivAt.comp z (hd z ⟨ha.trans hz.1.1,hz.1.2.trans hb⟩).hasFDerivAt
  have hdg (z : Plane) (hz : z ∈ Ioo a b ×ˢ Ioo 0 L) : HasFDerivAt g (g' z) z :=
    evNegRadial.hasFDerivAt.comp z (hd z ⟨ha.trans hz.1.1,hz.1.2.trans hb⟩).hasFDerivAt
  have hzero (z : Plane) (hz : z ∈ box) : f' z (1,0)+g' z (0,1)=0 := by
    change fderiv ℝ A z (1,0) (0,1)-fderiv ℝ A z (0,1) (1,0)=0
    exact sub_eq_zero.mpr (hclosed z (hsub hz))
  have hae : (fun z => f' z (1,0)+g' z (0,1)) =ᵐ[volume.restrict box] (fun _ => (0 : ℝ)) := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet box)] with z hz
    exact hzero z hz
  have hi : IntegrableOn (fun z => f' z (1,0)+g' z (0,1)) box :=
    (show Integrable (fun _ : Plane => (0 : ℝ)) (volume.restrict box) from
      integrable_zero Plane ℝ (volume.restrict box)).congr hae.symm
  have hs := integral_divergence_prod_Icc_of_hasFDerivAt_of_le f g f' g'
    (a,0) (b,L) ⟨hab,hL⟩ hf hg hdf hdg hi
  have hleft : (∫ z in box, f' z (1,0)+g' z (0,1))=0 := by
    rw [integral_congr_ae hae]
    simp
  have hhorizontal : (∫ r in a..b, g (r,L)) = ∫ r in a..b, g (r,0) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hab] at hr
    change -A (r,L) (1,0)= -A (r,0) (1,0)
    rw [hperiodic r (ha.trans_le hr.1) (hr.2.trans_lt hb)]
  change (∫ z in box, f' z (1,0)+g' z (0,1)) =
    (((∫ r in a..b, g (r,L))-(∫ r in a..b, g (r,0)))+
      (∫ t in (0 : ℝ)..L, A (b,t) (0,1)))-
        (∫ t in (0 : ℝ)..L, A (a,t) (0,1)) at hs
  rw [hleft,hhorizontal,sub_self,zero_add] at hs
  exact (sub_eq_zero.mp hs.symm).symm

/-- No ordering of the two positive radii is an additional input. -/
theorem closedCylinder_period_eq
    (A : Plane → Plane →L[ℝ] ℝ) (R L : ℝ) (hL : 0 ≤ L)
    (hA : ContDiffOn ℝ ∞ A (cylinderStrip R))
    (hclosed : ∀ z ∈ cylinderStrip R,
      fderiv ℝ A z (1,0) (0,1) = fderiv ℝ A z (0,1) (1,0))
    (hperiodic : ∀ r : ℝ, 0<r → r<R → A (r,L) (1,0)=A (r,0) (1,0))
    (a b : ℝ) (ha : 0<a) (haR : a<R) (hb : 0<b) (hbR : b<R) :
    (∫ t in (0 : ℝ)..L, A (a,t) (0,1)) =
      ∫ t in (0 : ℝ)..L, A (b,t) (0,1) := by
  rcases le_total a b with hab | hba
  · exact closedCylinder_period_eq_of_le A R L hL hA hclosed hperiodic a b ha hab hbR
  · exact (closedCylinder_period_eq_of_le A R L hL hA hclosed hperiodic b a hb hba haR).symm

#print axioms closedCylinder_period_eq_of_le
#print axioms closedCylinder_period_eq
end KnotHolonomy.ContractRevision20261031.FixedClosedCylinderPeriod
end
