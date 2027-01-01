import CT01OriginalOutgoingPositiveLoopCollar
namespace CT01NativeMidEdgeSign
/-- In an oriented strip, the outward-first tangent induces opposite clock
directions on the two free sides. The tangent is constrained to the chart side. -/
theorem opposed_strip_clock_of_outward_first
    (U L p q : ℝ) (hu : 0 < U) (hl : L < 0)
    (hp : 0 < -(U * p)) (hq : 0 < -(L * q)) :
    p < 0 ∧ 0 < q := by
  constructor
  · by_contra! h
    exact (not_lt_of_ge (mul_nonneg hu.le h)) (neg_pos.mp hp)
  · by_contra! h
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hl.le h)) (neg_pos.mp hq)
#print axioms opposed_strip_clock_of_outward_first
end CT01NativeMidEdgeSign
