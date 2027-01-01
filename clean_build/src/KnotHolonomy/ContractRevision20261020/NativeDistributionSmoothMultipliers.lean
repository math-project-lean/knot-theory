import KnotHolonomy.ContractRevision20261020.NativeBesselFourierOperators

/-! Actual distributional multiplication and its differentiated product
formula. The bounded H⁰ operator is multiplication in physical variables,
as distinct from the Fourier multiplier used for the resolvent. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter FourierTransform TemperedDistribution
open scoped Topology ContDiff ENNReal SchwartzMap BesselPotentialSpace LineDeriv

namespace KnotHolonomy.ContractRevision20261020.NativeFourierRegularity

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- Differentiation preserves the actual temperate-growth hypothesis. -/
theorem nativeTemperate_fderiv (g : V → ℂ) (hg : g.HasTemperateGrowth) :
    (fderiv ℝ g).HasTemperateGrowth := by
  refine ⟨hg.1.fderiv_right (by simp),?_⟩
  intro n
  obtain ⟨k,C,hbound⟩ := hg.2 (n+1)
  refine ⟨k,C,?_⟩
  simpa only [norm_iteratedFDeriv_fderiv] using hbound

theorem nativeTemperate_directional (g : V → ℂ) (hg : g.HasTemperateGrowth) (m : V) :
    (fun x => fderiv ℝ g x m).HasTemperateGrowth := by
  exact (ContinuousLinearMap.apply ℝ ℂ m).hasTemperateGrowth.comp
    (nativeTemperate_fderiv g hg)

/-- Product differentiation in Schwartz space uses the same literal
scalar derivative of the multiplier. -/
theorem nativeSchwartz_smulLeft_directional (g : V → ℂ)
    (hg : g.HasTemperateGrowth) (m : V) (test : 𝓢(V,ℂ)) :
    ∂_{m} (SchwartzMap.smulLeftCLM ℂ g test) =
      SchwartzMap.smulLeftCLM ℂ (fun x => fderiv ℝ g x m) test +
        SchwartzMap.smulLeftCLM ℂ g (∂_{m} test) := by
  ext x
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have heq : (SchwartzMap.smulLeftCLM ℂ g test : V → ℂ) =
      fun x => g x * test x := by
    funext x
    simp only [SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul]
  rw [heq, fderiv_fun_mul ((hg.1.differentiable (by simp)) x) test.differentiableAt]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    SchwartzMap.add_apply, SchwartzMap.smulLeftCLM_apply_apply hg,
    SchwartzMap.smulLeftCLM_apply_apply (nativeTemperate_directional g hg m),
    SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_eq_mul]
  ring

/-- The actual weak product rule for any tempered distribution. It is
proved by differentiating the Schwartz test, with both terms retained. -/
theorem nativeDistribution_smulLeft_directional (g : V → ℂ)
    (hg : g.HasTemperateGrowth) (m : V) (u : 𝓢'(V,W)) :
    ∂_{m} (smulLeftCLM W g u) =
      smulLeftCLM W g (∂_{m} u) +
        smulLeftCLM W (fun x => fderiv ℝ g x m) u := by
  ext test
  change u (SchwartzMap.smulLeftCLM ℂ g (-∂_{m} test)) =
    u (-∂_{m} (SchwartzMap.smulLeftCLM ℂ g test)) +
      u (SchwartzMap.smulLeftCLM ℂ (fun x => fderiv ℝ g x m) test)
  simp only [map_neg, nativeSchwartz_smulLeft_directional g hg m, map_add]
  abel

/-- Multiplication by the bounded original g in H⁰, storing its literal
physical-variable product as distribution and its actual L² product. -/
def nativeBesselPhysicalValueZero (g : V → ℂ) (hg : g.HasTemperateGrowth)
    (C : ℝ) (hbound : ∀ x, ‖g x‖ ≤ C) (u : H^{0}(V,W)) : H^{0}(V,W) where
  toDistr := smulLeftCLM W g u.toDistr
  toLp := ((nativeBoundedSymbol_memLp g hg C hbound).toLp g) • u.toLp
  bessel_toDistr_eq_toLp := by
    rw [besselPotential_zero, ContinuousLinearMap.id_apply]
    have hu : u.toDistr = (u.toLp : 𝓢'(V,W)) := by
      simpa only [besselPotential_zero, ContinuousLinearMap.id_apply] using
        u.bessel_toDistr_eq_toLp
    rw [hu, ← Lp.toTemperedDistribution_smul_eq (p := ⊤) (q := 2) (r := 2) hg
      (nativeBoundedSymbol_memLp g hg C hbound) u.toLp]

@[simp]
theorem nativeBesselPhysicalValueZero_toDistr (g : V → ℂ) (hg : g.HasTemperateGrowth)
    (C : ℝ) (hbound : ∀ x, ‖g x‖ ≤ C) (u : H^{0}(V,W)) :
    (nativeBesselPhysicalValueZero g hg C hbound u).toDistr =
      smulLeftCLM W g u.toDistr := rfl

theorem nativeBesselPhysicalValueZero_norm_le (g : V → ℂ) (hg : g.HasTemperateGrowth)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ x, ‖g x‖ ≤ C) (u : H^{0}(V,W)) :
    ‖nativeBesselPhysicalValueZero g hg C hbound u‖ ≤ C * ‖u‖ := by
  change ‖((nativeBoundedSymbol_memLp g hg C hbound).toLp g) • u.toLp‖ ≤ C * ‖u‖
  calc
    _ ≤ ‖(nativeBoundedSymbol_memLp g hg C hbound).toLp g‖ * ‖u.toLp‖ :=
      Lp.norm_smul_le _ _
    _ ≤ C * ‖u‖ := by
      rw [BesselPotentialSpace.norm_toLp_eq]
      exact mul_le_mul_of_nonneg_right
        (nativeBoundedSymbol_toLp_norm_le g hg C hC hbound) (norm_nonneg u)

def nativeBesselPhysicalLinearZero (g : V → ℂ) (hg : g.HasTemperateGrowth)
    (C : ℝ) (hbound : ∀ x, ‖g x‖ ≤ C) : H^{0}(V,W) →ₗ[ℂ] H^{0}(V,W) where
  toFun := nativeBesselPhysicalValueZero g hg C hbound
  map_add' u v := by
    apply BesselPotentialSpace.ext
    exact (smulLeftCLM W g).map_add u.toDistr v.toDistr
  map_smul' c u := by
    apply BesselPotentialSpace.ext
    exact (smulLeftCLM W g).map_smul c u.toDistr

def nativeBesselPhysicalOperatorZero (g : V → ℂ) (hg : g.HasTemperateGrowth)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ x, ‖g x‖ ≤ C) :
    H^{0}(V,W) →L[ℂ] H^{0}(V,W) :=
  (nativeBesselPhysicalLinearZero g hg C hbound).mkContinuous C
    (nativeBesselPhysicalValueZero_norm_le g hg C hC hbound)

@[simp]
theorem nativeBesselPhysicalOperatorZero_toDistr (g : V → ℂ) (hg : g.HasTemperateGrowth)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ x, ‖g x‖ ≤ C) (u : H^{0}(V,W)) :
    (nativeBesselPhysicalOperatorZero g hg C hC hbound u).toDistr =
      smulLeftCLM W g u.toDistr := rfl

end KnotHolonomy.ContractRevision20261020.NativeFourierRegularity
