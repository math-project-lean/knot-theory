import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04RadialComplement
noncomputable section
set_option autoImplicit false
open Set Function Metric
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
theorem compact_star_strong_retraction (hs : StarConvex ℝ 0 K) (h0 : (0:E) ∈ K)
    (hc : IsCompact K) :
    ∃ R : ℝ, 0 < R ∧ (∀ x ∈ K,‖x‖ < R) ∧
      ∃ H : C(unitInterval × ↥(Kᶜ), ↥(Kᶜ)),
        (∀ x,H (0,x) = x) ∧ (∀ x,‖(H (1,x)).val‖ = R) ∧
        (∀ t x,‖x.val‖ = R → H (t,x) = x) ∧
        ∀ t x,(H (t,x)).val = radialPath R t.val x.val := by
  obtain ⟨b,bb⟩ := hc.isBounded.subset_ball (0:E)
  let R := max 1 b
  have Rp : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have bound (x : E) (hx : x ∈ K) : ‖x‖ < R := (show ‖x‖ < b by simpa using bb hx).trans_le (le_max_right _ _)
  let f (z : unitInterval × ↥(Kᶜ)) : E := radialPath R z.1.val z.2.val
  have nz (x : ↥(Kᶜ)) : ‖x.val‖ ≠ 0 := norm_ne_zero_iff.mpr (fun e => x.property (e ▸ h0))
  have c : Continuous f := by
    have t : Continuous (fun z : unitInterval × ↥(Kᶜ) => z.1.val) := continuous_subtype_val.comp continuous_fst
    have x : Continuous (fun z : unitInterval × ↥(Kᶜ) => z.2.val) := continuous_subtype_val.comp continuous_snd
    exact ((continuous_const.sub t).add (t.mul (continuous_const.div x.norm (fun z => nz z.2)))).smul x
  let H : C(unitInterval × ↥(Kᶜ),↥(Kᶜ)) := ⟨fun z => ⟨f z,radial_stays_out hs h0 Rp bound z.2.property z.1.property⟩,c.subtype_mk _⟩
  refine ⟨R,Rp,bound,H,?_,?_,?_,fun _ _ => rfl⟩
  · intro x; apply Subtype.ext; change radialPath R 0 x.val = x.val
    simp [radialPath,radialFactor]
  · intro x; change ‖radialPath R 1 x.val‖ = R
    simp [radialPath,radialFactor,norm_smul,abs_of_nonneg (div_nonneg Rp.le (norm_nonneg _)),nz x,Real.norm_eq_abs]
    exact Rp.le
  · intro t x hx; apply Subtype.ext; change radialPath R t.val x.val = x.val
    simp [radialPath,radialFactor,hx,Rp.ne']
#print axioms compact_star_strong_retraction
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
