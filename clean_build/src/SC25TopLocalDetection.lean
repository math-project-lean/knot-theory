import SC25TopDimension

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- A genuinely nonzero local readback detects the original rational
relative top class, because its original homology has dimension one. -/
theorem rationalTopHomology_local_injective
    {W : Type} [AddCommGroup W] [Module ℚ W]
    (L : RationalTopHomology x d n hn →ₗ[ℚ] W)
    (v : RationalTopHomology x d n hn) (hLv : L v ≠ 0) : Function.Injective L := by
  have hv : v ≠ 0 := by
    intro h
    exact hLv (by rw [h,map_zero])
  intro u w h
  obtain ⟨c,hc⟩ := rationalTopHomology_spanned x d n hn v hv (u-w)
  have hz : c • L v = 0 := by
    rw [← map_smul,hc,map_sub,h,sub_self]
  have hc0 : c = 0 := (smul_eq_zero.mp hz).resolve_right hLv
  rw [hc0,zero_smul] at hc
  exact sub_eq_zero.mp hc.symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
