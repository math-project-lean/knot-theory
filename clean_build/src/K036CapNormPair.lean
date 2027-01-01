import K036CapTargetEnergyIdentity

namespace Knot036.CompactNormEstimates

theorem norm_by_cap_pair {a b c C A B D : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hC : 0 ≤ C) (h : a^2 = A)
    (hi : b^2 = B) (ho : c^2 = D) (he : A ≤ C^2 * (B+D)) : a ≤ C * (b+c) := by
  apply (sq_le_sq₀ ha (mul_nonneg hC (add_nonneg hb hc))).mp
  rw [mul_pow,h]
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg C))
  rw [← hi, ← ho]
  nlinarith [mul_nonneg hb hc]

end Knot036.CompactNormEstimates
