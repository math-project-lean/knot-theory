import SC25BoundaryClockGerm

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set CategoryTheory DifferentialGeometry.Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25

def boundaryAffine (b : Fin 3 → ℝ) (r : ℝ) (hr : r ≠ 0) :
    PD04.V 3 ≃ₜ (Fin 3 → ℝ) where
  toFun y := b + r • y.ofLp
  invFun z := WithLp.toLp 2 (r⁻¹ • (z-b))
  left_inv := by
    intro y
    ext i
    dsimp
    field_simp
    ring
  right_inv := by
    intro z
    ext i
    dsimp
    field_simp
    ring
  continuous_toFun := continuous_const.add
    ((PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).const_smul r)
  continuous_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    ((continuous_id.sub continuous_const).const_smul r⁻¹)

@[simp] theorem boundaryAffine_zero (b : Fin 3 → ℝ) (r : ℝ) (hr : r ≠ 0) :
    boundaryAffine b r hr 0 = b := by
  ext i
  simp [boundaryAffine]

theorem boundaryAffine_avoids (b : Fin 3 → ℝ) (r : ℝ) (hr : r ≠ 0) :
    MapsTo (⇑(boundaryAffine b r hr)) {0}ᶜ {b}ᶜ := by
  intro y hy he
  have h := mem_singleton_iff.mp he
  exact hy ((boundaryAffine b r hr).injective
    (h.trans (boundaryAffine_zero b r hr).symm))

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
