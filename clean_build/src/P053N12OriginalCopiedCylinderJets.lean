import P053N12OriginalSignedCylinderProfile
import P043N01CompactJetBounds
/-! The actual C22a scalar input: both original cylinder atlases, their
literal raw signed clocks, all copied finite native jets of psi and its
reciprocal, and compact transition estimates. No modal/Fredholm conclusion
owned by P067 is assumed or asserted. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
open Set Function Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043N01

section CopiedJets
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem copied_signedCylinder_upper_jets {gamma : ℝ} (hgamma : 0<gamma)
    (delta mu : ℝ) (T : E → ℝ) {z : E} (hT : ContinuousAt T z)
    (hz : 2+gamma/4<T z) (m : ℕ) :
    iteratedFDeriv ℝ m (fun y => signedCylinderValue gamma delta mu (T y)) z=
      iteratedFDeriv ℝ m (fun y => Real.exp (-delta*T y)) z := by
  have he : (fun y => signedCylinderValue gamma delta mu (T y)) =ᶠ[𝓝 z]
      (fun y => Real.exp (-delta*T y)) := by
    filter_upwards [hT.preimage_mem_nhds (isOpen_Ioi.mem_nhds hz)] with y hy
    exact signedCylinderValue_upper hgamma delta mu hy.le
  exact (he.iteratedFDeriv ℝ m).eq_of_nhds

theorem copied_signedCylinder_upper_reciprocal_jets {gamma : ℝ} (hgamma : 0<gamma)
    (delta mu : ℝ) (T : E → ℝ) {z : E} (hT : ContinuousAt T z)
    (hz : 2+gamma/4<T z) (m : ℕ) :
    iteratedFDeriv ℝ m (fun y => (signedCylinderValue gamma delta mu (T y))⁻¹) z=
      iteratedFDeriv ℝ m (fun y => Real.exp (delta*T y)) z := by
  have he : (fun y => (signedCylinderValue gamma delta mu (T y))⁻¹) =ᶠ[𝓝 z]
      (fun y => Real.exp (delta*T y)) := by
    filter_upwards [hT.preimage_mem_nhds (isOpen_Ioi.mem_nhds hz)] with y hy
    rw [signedCylinderValue_upper hgamma delta mu hy.le,←Real.exp_neg]
    congr 1
    ring
  exact (he.iteratedFDeriv ℝ m).eq_of_nhds

theorem copied_signedCylinder_lower_jets {gamma : ℝ} (hgamma : 0<gamma)
    (delta mu : ℝ) (T : E → ℝ) {z : E} (hT : ContinuousAt T z)
    (hz : T z<2+gamma/12) (m : ℕ) :
    iteratedFDeriv ℝ m (fun y => signedCylinderValue gamma delta mu (T y)) z=
      iteratedFDeriv ℝ m (fun y => Real.exp (mu*(T y-2))) z := by
  have he : (fun y => signedCylinderValue gamma delta mu (T y)) =ᶠ[𝓝 z]
      (fun y => Real.exp (mu*(T y-2))) := by
    filter_upwards [hT.preimage_mem_nhds (isOpen_Iio.mem_nhds hz)] with y hy
    exact signedCylinderValue_lower hgamma delta mu hy.le
  exact (he.iteratedFDeriv ℝ m).eq_of_nhds

theorem copied_signedCylinder_lower_reciprocal_jets {gamma : ℝ} (hgamma : 0<gamma)
    (delta mu : ℝ) (T : E → ℝ) {z : E} (hT : ContinuousAt T z)
    (hz : T z<2+gamma/12) (m : ℕ) :
    iteratedFDeriv ℝ m (fun y => (signedCylinderValue gamma delta mu (T y))⁻¹) z=
      iteratedFDeriv ℝ m (fun y => Real.exp (-mu*(T y-2))) z := by
  have he : (fun y => (signedCylinderValue gamma delta mu (T y))⁻¹) =ᶠ[𝓝 z]
      (fun y => Real.exp (-mu*(T y-2))) := by
    filter_upwards [hT.preimage_mem_nhds (isOpen_Iio.mem_nhds hz)] with y hy
    rw [signedCylinderValue_lower hgamma delta mu hy.le,←Real.exp_neg]
    congr 1
    ring
  exact (he.iteratedFDeriv ℝ m).eq_of_nhds
end CopiedJets

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043N01

