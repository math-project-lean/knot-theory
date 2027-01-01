import SurfaceSplit036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false

open Set
open Filter
open MeasureTheory
open scoped BigOperators

namespace Knot036.Chart

theorem patch_transfer {U V : Set Axis2} {f : Axis2 → Axis2}
    {D : Axis2 → Axis2 →L[ℝ] Axis2} {g w : Axis2 → ℝ}
    (hV : MeasurableSet V) (hU : MeasurableSet U) (hsub : U ⊆ V)
    (hd : ∀ x ∈ U, HasFDerivWithinAt f (D x) U x) (hinj : Set.InjOn f U)
    (hg : Integrable g volume) (he : ∀ x ∈ U, |(D x).det| * g (f x) = w x)
    (hz : ∀ x ∈ V, x ∉ U → w x = 0) :
    MeasurableSet (f '' U) ∧ IntegrableOn w V volume ∧
      (∫ u in f '' U, g u) = ∫ x in V, w x := by
  have hDet : EqOn (fun x => |(D x).det| • g (f x)) w U := fun x hx => by
    simpa only [smul_eq_mul] using he x hx
  have hJac : IntegrableOn (fun x => |(D x).det| • g (f x)) U volume :=
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hU hd hinj g).mp
      hg.integrableOn
  have hwU : IntegrableOn w U volume := hJac.congr_fun hDet hU
  have hExt : EqOn (U.indicator w) w V := fun x hx => by
    by_cases hxU : x ∈ U
    · simp [hxU]
    · simp [hxU, hz x hx hxU]
  have hZero : ∀ x, x ∉ V → U.indicator w x = 0 := fun x hx => by
    have hxU : x ∉ U := fun hxU => hx (hsub hxU)
    simp [hxU]
  have hInd : Integrable (U.indicator w) volume := (integrable_indicator_iff hU).mpr hwU
  refine ⟨measurable_image_of_fderivWithin hU hd hinj,
    hInd.integrableOn.congr_fun hExt hV, ?_⟩
  calc
    (∫ u in f '' U, g u) = ∫ x in U, |(D x).det| • g (f x) :=
      integral_image_eq_integral_abs_det_fderiv_smul volume hU hd hinj g
    _ = ∫ x in U, w x := setIntegral_congr_fun hU hDet
    _ = ∫ x, U.indicator w x := (integral_indicator hU).symm
    _ = ∫ x in V, U.indicator w x := (setIntegral_eq_integral_of_forall_compl_eq_zero hZero).symm
    _ = ∫ x in V, w x := setIntegral_congr_fun hV hExt

theorem patch_split {U : Set Axis2} {V : Bool → Set Axis2} {g : Axis2 → ℝ}
    (hu : MeasurableSet U) (hv : ∀ s, MeasurableSet (V s)) (hd : ∀ s, Disjoint U (V s))
    (hv' : Disjoint (V false) (V true)) (hg : Integrable g volume)
    (hs : ∀ᵐ u ∂volume, g u ≠ 0 → u ∈ U ∨ ∃ s, u ∈ V s) :
    (∫ u, g u) = (∫ u in U, g u) + ∑ s : Bool, ∫ u in V s, g u := by
  have hz : ∀ᵐ u ∂volume, u ∉ U ∪ (V false ∪ V true) → g u = 0 :=
    hs.mono fun u hu' hn => by
      by_contra hg'
      rcases hu' hg' with hU | ⟨s, hV⟩
      · exact hn (Or.inl hU)
      · cases s with
        | false => exact hn (Or.inr (Or.inl hV))
        | true => exact hn (Or.inr (Or.inr hV))
  have hDisj : Disjoint U (V false ∪ V true) :=
    Set.disjoint_union_right.mpr ⟨hd false, hd true⟩
  calc
    (∫ u, g u) = ∫ u in U ∪ (V false ∪ V true), g u :=
      (setIntegral_eq_integral_of_ae_compl_eq_zero hz).symm
    _ = (∫ u in U, g u) + ∫ u in V false ∪ V true, g u :=
      setIntegral_union hDisj ((hv false).union (hv true)) hg.integrableOn hg.integrableOn
    _ = _ := by
      rw [setIntegral_union hv' (hv true) hg.integrableOn hg.integrableOn, Fintype.sum_bool,
        add_comm (∫ u in V false, g u) (∫ u in V true, g u)]

#print axioms patch_transfer
#print axioms patch_split

end Knot036.Chart
