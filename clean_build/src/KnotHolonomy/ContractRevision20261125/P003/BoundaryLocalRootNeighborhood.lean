import KnotHolonomy.ContractRevision20261125.P003.BoundaryLocalRootLift

/-! An explicit open smoothness domain for the original fixed-centre circle root.
The domain is the inverse image of the original complex logarithm's slit plane. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryLocalRootNeighborhood
open KnotHolonomy.Dots.Development.SmoothTorusDescent
open BoundaryLocalRootLift
local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact

def rootDomain (c₀ : Circle) : Set Circle :=
  {c | (((c₀⁻¹ * c : Circle) : ℂ)) ∈ Complex.slitPlane}

theorem ratio_contMDiff (c₀ : Circle) :
    ContMDiff (𝓡 1) 𝓘(ℝ,ℂ) ∞
      (fun c : Circle => (((c₀⁻¹ * c : Circle) : ℂ))) := by
  have hm : ContDiff ℝ ∞ (fun z : ℂ => (c₀ : ℂ)⁻¹ * z) :=
    contDiff_const.mul contDiff_id
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ,ℂ) ∞ (fun c : Circle => (c : ℂ)) :=
    contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞)
  simpa only [Circle.coe_mul, Circle.coe_inv, Function.comp_def] using
    hm.contMDiff.comp hc

theorem rootDomain_isOpen (c₀ : Circle) : IsOpen (rootDomain c₀) :=
  Complex.isOpen_slitPlane.preimage (ratio_contMDiff c₀).continuous

theorem rootDomain_center (c₀ : Circle) : c₀ ∈ rootDomain c₀ := by
  simpa only [rootDomain, mem_setOf_eq, inv_mul_cancel, Circle.coe_one] using
    Complex.one_mem_slitPlane

theorem localRoot_contMDiffAt_on (n : ℕ) (c₀ c : Circle)
    (hc : c ∈ rootDomain c₀) :
    ContMDiffAt (𝓡 1) (𝓡 1) ∞ (localRoot n c₀) c := by
  have hlog : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ Complex.log
      (((c₀⁻¹ * c : Circle) : ℂ)) :=
    ((Complex.contDiffAt_log hc).restrict_scalars ℝ).contMDiffAt
  have him := Complex.imCLM.contMDiff.contMDiffAt.comp c
    (hlog.comp c (ratio_contMDiff c₀ c))
  have ha : ContMDiffAt (𝓡 1) 𝓘(ℝ,ℝ) ∞
      (fun _ : Circle => Complex.arg (c₀ : ℂ)) c := contMDiffAt_const
  have hl : ContMDiffAt (𝓡 1) 𝓘(ℝ,ℝ) ∞
      (circleLocalLift (Complex.arg (c₀ : ℂ))) c := by
    convert ha.add him using 1
    funext z
    simp [circleLocalLift, Complex.log_im, Circle.exp_arg]
  have hd : ContMDiffAt (𝓡 1) 𝓘(ℝ,ℝ) ∞
      (fun z => circleLocalLift (Complex.arg (c₀ : ℂ)) z / (n : ℝ)) c := by
    convert hl.mul (contMDiffAt_const (c := (n : ℝ)⁻¹)) using 1
    funext z
    exact div_eq_mul_inv _ _
  exact contMDiff_circleExp.contMDiffAt.comp c hd

theorem localRoot_contMDiffOn (n : ℕ) (c₀ : Circle) :
    ContMDiffOn (𝓡 1) (𝓡 1) ∞ (localRoot n c₀) (rootDomain c₀) :=
  fun c hc => (localRoot_contMDiffAt_on n c₀ c hc).contMDiffWithinAt

theorem exists_open_localRoot (n : ℕ) (c₀ : Circle) :
    ∃ V : Set Circle, IsOpen V ∧ c₀ ∈ V ∧
      ContMDiffOn (𝓡 1) (𝓡 1) ∞ (localRoot n c₀) V :=
  ⟨rootDomain c₀, rootDomain_isOpen c₀, rootDomain_center c₀,
    localRoot_contMDiffOn n c₀⟩

#print axioms exists_open_localRoot

end KnotHolonomy.ContractRevision20261125.P003.BoundaryLocalRootNeighborhood
