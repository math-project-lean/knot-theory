import KnotHolonomy.ContractRevision20261020.NativeBesselOrdersAndDerivatives

/-! Norm-decreasing inclusions between actual Bessel orders. The
underlying tempered distribution is unchanged, and composition of the
inclusions is verified using that exact distribution. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter FourierTransform TemperedDistribution
open scoped Topology ContDiff ENNReal SchwartzMap BesselPotentialSpace BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeFourierRegularity

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

def nativeBesselInclusionSymbol (s t : ℝ) : V → ℂ :=
  fun x => ((1+‖x‖^2)^((t-s)/2) : ℝ)

theorem nativeBesselInclusionSymbol_temperate (s t : ℝ) :
    (nativeBesselInclusionSymbol (V := V) s t).HasTemperateGrowth := by
  unfold nativeBesselInclusionSymbol
  fun_prop

theorem nativeBesselInclusionSymbol_norm_le (s t : ℝ) (hts : t ≤ s) (x : V) :
    ‖nativeBesselInclusionSymbol s t x‖ ≤ 1 := by
  unfold nativeBesselInclusionSymbol
  rw [Complex.norm_real, Real.norm_eq_abs, abs_eq_self.mpr (by positivity)]
  exact Real.rpow_le_one_of_one_le_of_nonpos
    (by nlinarith [sq_nonneg ‖x‖]) (by linarith)

/-- The original H^s→H^t inclusion, for t≤s, as a continuous linear map. -/
def nativeBesselInclusion (s t : ℝ) (hts : t ≤ s) :
    H^{s}(V,W) →L[ℂ] H^{t}(V,W) :=
  (nativeBesselOrderEquiv (W := W) s t).toContinuousLinearEquiv.toContinuousLinearMap
    ∘L nativeBesselFourierOperator s (nativeBesselInclusionSymbol s t)
      (nativeBesselInclusionSymbol_temperate s t) 1 zero_le_one
      (nativeBesselInclusionSymbol_norm_le s t hts)

@[simp]
theorem nativeBesselInclusion_toDistr (s t : ℝ) (hts : t ≤ s) (u : H^{s}(V,W)) :
    (nativeBesselInclusion s t hts u).toDistr = u.toDistr := by
  change besselPotential V W (s-t)
    (besselPotential V W (t-s) u.toDistr) = u.toDistr
  rw [besselPotential_besselPotential_apply]
  have hz : (t-s)+(s-t) = 0 := by ring
  rw [hz, besselPotential_zero]
  rfl

theorem nativeBesselInclusion_norm_le (s t : ℝ) (hts : t ≤ s) (u : H^{s}(V,W)) :
    ‖nativeBesselInclusion s t hts u‖ ≤ ‖u‖ := by
  change ‖nativeBesselOrderValue s t (nativeBesselFourierValue s
    (nativeBesselInclusionSymbol s t) (nativeBesselInclusionSymbol_temperate s t)
      1 (nativeBesselInclusionSymbol_norm_le s t hts) u)‖ ≤ ‖u‖
  rw [nativeBesselOrderValue_norm]
  simpa only [one_mul] using nativeBesselFourierValue_norm_le s
    (nativeBesselInclusionSymbol s t) (nativeBesselInclusionSymbol_temperate s t)
      1 zero_le_one (nativeBesselInclusionSymbol_norm_le s t hts) u

theorem nativeBesselInclusion_injective (s t : ℝ) (hts : t ≤ s) :
    Injective (nativeBesselInclusion (V := V) (W := W) s t hts) := by
  intro u v huv
  apply BesselPotentialSpace.ext
  simpa only [nativeBesselInclusion_toDistr] using
    congrArg BesselPotentialSpace.toDistr huv

theorem nativeBesselInclusion_comp (s t r : ℝ) (hts : t ≤ s) (hrt : r ≤ t)
    (u : H^{s}(V,W)) :
    nativeBesselInclusion t r hrt (nativeBesselInclusion s t hts u) =
      nativeBesselInclusion s r (hrt.trans hts) u := by
  apply BesselPotentialSpace.ext
  simp only [nativeBesselInclusion_toDistr]

/-- Finite sums retain their original distribution exactly. -/
theorem nativeBessel_toDistr_sum {ι : Type*} (s : ℝ) (t : Finset ι)
    (u : ι → H^{s}(V,W)) :
    (∑ i ∈ t, u i).toDistr = ∑ i ∈ t, (u i).toDistr :=
  map_sum (BesselPotentialSpace.coeAddMonoidHom V W s 2) u t

/-- Equality at a lower order determines the same object at the higher
order. This will identify the regular inverse with the original weak one. -/
theorem nativeBessel_eq_of_toDistr_eq {s t : ℝ}
    (u : H^{s}(V,W)) (v : H^{t}(V,W)) (hts : t ≤ s)
    (h : u.toDistr = v.toDistr) : nativeBesselInclusion s t hts u = v := by
  apply BesselPotentialSpace.ext
  simpa only [nativeBesselInclusion_toDistr] using h

end KnotHolonomy.ContractRevision20261020.NativeFourierRegularity
