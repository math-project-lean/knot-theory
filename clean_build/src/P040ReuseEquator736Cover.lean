import P040ReuseEquator736Actual
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Equator736
open KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator
open KnotHolonomy.ContractRevision20261109.SourceSphereMembraneCycle001
open Rotation734

theorem cyclicSphere_injective : Function.Injective cyclicSphere := by
  intro x y h
  apply Subtype.ext
  apply cyclicIsometry.injective
  exact congrArg Subtype.val h

/-- The actual rotated north membrane lies in the ORIGINAL south-pole complement. -/
theorem rotated_north_avoids_south (q : unitInterval × unitInterval) :
    cyclicSphere (sphereNorthSquare q) ≠ -standardNorthPoleZ := by
  intro h
  have he := cyclicSphere_injective (h.trans cyclicSphere_south.symm)
  have ht := (TauCeti.suspensionToSphere_eq_south_iff _).mp he
  have hv := congrArg Subtype.val ht
  change (q.1:ℝ)/2 = 1 at hv
  linarith [q.1.2.2]

theorem rotated_south_avoids_north (q : unitInterval × unitInterval) :
    cyclicSphere (sphereSouthSquare q) ≠ standardNorthPoleZ := by
  intro h
  have he := cyclicSphere_injective (h.trans cyclicSphere_north.symm)
  have ht := (TauCeti.suspensionToSphere_eq_north_iff _).mp he
  have hv := congrArg Subtype.val ht
  change 1-(q.1:ℝ)/2 = 0 at hv
  linarith [q.1.2.2]

def rotatedNorthCoverSquare : C(unitInterval × unitInterval,
    ({-standardNorthPoleZ}ᶜ : Set TauCeti.Sphere2)) :=
  ⟨fun q => ⟨cyclicSphere (sphereNorthSquare q),rotated_north_avoids_south q⟩,
    (cyclicSphere.continuous.comp sphereNorthSquare.continuous).subtype_mk _⟩

def rotatedSouthCoverSquare : C(unitInterval × unitInterval,
    ({standardNorthPoleZ}ᶜ : Set TauCeti.Sphere2)) :=
  ⟨fun q => ⟨cyclicSphere (sphereSouthSquare q),rotated_south_avoids_north q⟩,
    (cyclicSphere.continuous.comp sphereSouthSquare.continuous).subtype_mk _⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Equator736
