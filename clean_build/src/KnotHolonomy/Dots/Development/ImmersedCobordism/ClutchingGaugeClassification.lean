import KnotHolonomy.Dots.Development.ImmersedCobordism.CircleDegreeDiskExtension

/-! # All continuous unitary clutchings classified by actual cap gauges

The equivalence is defined by actual continuous Circle-valued gauge maps on
both closed caps. Its definition contains no degree equality. The forward
proof computes their genuine zero boundary degrees; the reverse proof
constructs a cap gauge by the proved disk-extension theorem for the actual
ratio of the two transitions. Every clutching therefore has the unique
integer power representative corresponding to its actual lifted winding.

The complete gates below passed the serialized type check before these proofs
were developed. This local classification does not assert classification of
all relative line bundles on GlobalBlowup or of admissible reducibles.
-/
noncomputable section
open Set Function Topology
open scoped Topology
set_option autoImplicit false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ChernSimonsFunctional

def CircleClutchingDiskGaugeEquivalent (f g : C(Circle, Circle)) : Prop :=
  ∃ aN aS : C(ClutchingClosedDisk, Circle),
    g = clutchingDiskTrace aS * f * (clutchingDiskTrace aN)⁻¹

#check (∀ (f g : C(Circle, Circle)),
  CircleClutchingDiskGaugeEquivalent f g ↔ circleTraceWinding f = circleTraceWinding g)

#check (Equivalence CircleClutchingDiskGaugeEquivalent)

#check (∀ f : C(Circle, Circle),
  CircleClutchingDiskGaugeEquivalent f ((ContinuousMap.id Circle) ^ circleTraceWinding f))

#check (∀ (f : C(Circle, Circle)) (n : ℤ),
  CircleClutchingDiskGaugeEquivalent f ((ContinuousMap.id Circle) ^ n) ↔ circleTraceWinding f = n)

#check (∀ (m n : ℤ),
  CircleClutchingDiskGaugeEquivalent ((ContinuousMap.id Circle) ^ m)
    ((ContinuousMap.id Circle) ^ n) ↔ m = n)

/-- Actual disk gauge equivalence is characterized by the lifted winding. -/
theorem circleClutchingDiskGaugeEquivalent_iff (f g : C(Circle, Circle)) :
    CircleClutchingDiskGaugeEquivalent f g ↔ circleTraceWinding f = circleTraceWinding g := by
  constructor
  · rintro ⟨aN, aS, rfl⟩
    simp only [circleTraceWinding_mul, actualClutchingWinding_inv,
      clutchingDiskTrace_degree_zero, zero_add, neg_zero, add_zero]
  · intro h
    have hzero : circleTraceWinding (g * f⁻¹) = 0 := by
      rw [circleTraceWinding_mul, actualClutchingWinding_inv, h]
      exact add_neg_cancel _
    obtain ⟨aS, haS⟩ := (circleDegree_zero_iff_disk_extension (g * f⁻¹)).mp hzero
    refine ⟨1, aS, ?_⟩
    change clutchingDiskTrace aS = g * f⁻¹ at haS
    have hN : clutchingDiskTrace (1 : C(ClutchingClosedDisk, Circle)) = 1 := by
      apply ContinuousMap.ext
      intro z
      rfl
    rw [haS, hN]
    simp only [inv_one, mul_one, mul_assoc, inv_mul_cancel]

/-- The relation is an actual equivalence relation on arbitrary unitary clutchings. -/
theorem circleClutchingDiskGaugeEquivalent_equivalence :
    Equivalence CircleClutchingDiskGaugeEquivalent := by
  refine ⟨?_, ?_, ?_⟩
  · intro f
    exact (circleClutchingDiskGaugeEquivalent_iff f f).mpr rfl
  · intro f g h
    exact (circleClutchingDiskGaugeEquivalent_iff g f).mpr
      ((circleClutchingDiskGaugeEquivalent_iff f g).mp h).symm
  · intro f g h hfg hgh
    exact (circleClutchingDiskGaugeEquivalent_iff f h).mpr
      (((circleClutchingDiskGaugeEquivalent_iff f g).mp hfg).trans
        ((circleClutchingDiskGaugeEquivalent_iff g h).mp hgh))

/-- Every actual clutching is transformed to its integer power by genuine cap gauges. -/
theorem circleClutchingDiskGaugeEquivalent_canonical (f : C(Circle, Circle)) :
    CircleClutchingDiskGaugeEquivalent f ((ContinuousMap.id Circle) ^ circleTraceWinding f) := by
  apply (circleClutchingDiskGaugeEquivalent_iff _ _).mpr
  rw [circleTraceWinding_zpow, circleTraceWinding_id, mul_one]

/-- The integer power representative is determined by the actual winding. -/
theorem circleClutchingDiskGaugeEquivalent_power_iff (f : C(Circle, Circle)) (n : ℤ) :
    CircleClutchingDiskGaugeEquivalent f ((ContinuousMap.id Circle) ^ n) ↔
      circleTraceWinding f = n := by
  rw [circleClutchingDiskGaugeEquivalent_iff, circleTraceWinding_zpow,
    circleTraceWinding_id, mul_one]

/-- Distinct integer powers cannot be related by actual cap gauges. -/
theorem circleClutchingDiskGaugeEquivalent_powers_iff (m n : ℤ) :
    CircleClutchingDiskGaugeEquivalent ((ContinuousMap.id Circle) ^ m)
      ((ContinuousMap.id Circle) ^ n) ↔ m = n := by
  rw [circleClutchingDiskGaugeEquivalent_power_iff, circleTraceWinding_zpow,
    circleTraceWinding_id, mul_one]

end KnotHolonomy.Dots.Development.ImmersedCobordism
