import Pro002Resume.ProductL2Profile

noncomputable section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 600000

namespace Pro002Resume.ProductL2LinearRead

variable {B T E : Type*} [MeasurableSpace B] [MeasurableSpace T]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace.SeparableSpace E]
  {μ : Measure B} {τ : Measure T} [SFinite μ] [SFinite τ] [IsSeparable μ]

/-- The same literal product coefficients, now regarded as the original
boundary Hilbert space at almost every time. -/
def read (f : Lp E 2 (μ.prod τ)) : Lp (Lp E 2 μ) 2 τ :=
  (ProductL2Profile.literal_product_L2_has_its_same_boundary_profile
    (Lp.memLp f)).1.toLp (ProductL2Profile.boundaryProfile μ f)

theorem read_coefficients (f : Lp E 2 (μ.prod τ)) :
    ∀ᵐ t ∂τ, ∀ᵐ b ∂μ, read f t b = f (b, t) := by
  let h := ProductL2Profile.literal_product_L2_has_its_same_boundary_profile (Lp.memLp f)
  filter_upwards [h.1.coeFn_toLp, h.2.1] with t ht hslice
  change read f t = ProductL2Profile.boundaryProfile μ f t at ht
  rw [ht]
  exact hslice

theorem read_norm (f : Lp E 2 (μ.prod τ)) : ‖read f‖ = ‖f‖ := by
  let h := ProductL2Profile.literal_product_L2_has_its_same_boundary_profile (Lp.memLp f)
  have hread := ProductL2Profile.toLp_norm_sq h.1
  have hsource := ProductL2Profile.toLp_norm_sq (Lp.memLp f)
  rw [Lp.toLp_coeFn] at hsource
  change ‖read f‖ ^ 2 = _ at hread
  have henergy := h.2.2
  nlinarith [norm_nonneg (read f), norm_nonneg f]

theorem read_add (f g : Lp E 2 (μ.prod τ)) : read (f + g) = read f + read g := by
  have hprod : ∀ᵐ t ∂τ, ∀ᵐ b ∂μ, (f + g) (b, t) = f (b, t) + g (b, t) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := τ) (ν := μ)).quasiMeasurePreserving.ae
        (Lp.coeFn_add f g))
  apply Lp.ext
  filter_upwards [read_coefficients (f + g), read_coefficients f,
    read_coefficients g, Lp.coeFn_add (read f) (read g), hprod] with t hs hf hg ht hp
  change read (f + g) t = (read f + read g) t
  rw [ht]
  apply Lp.ext
  filter_upwards [hs, hf, hg, hp, Lp.coeFn_add (read f t) (read g t)] with b hs hf hg hp hb
  calc
    read (f + g) t b = (f + g) (b, t) := hs
    _ = f (b, t) + g (b, t) := hp
    _ = read f t b + read g t b := by rw [hf, hg]
    _ = (read f t + read g t) b := hb.symm

theorem read_smul (c : ℝ) (f : Lp E 2 (μ.prod τ)) : read (c • f) = c • read f := by
  have hprod : ∀ᵐ t ∂τ, ∀ᵐ b ∂μ, (c • f) (b, t) = c • f (b, t) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := τ) (ν := μ)).quasiMeasurePreserving.ae
        (Lp.coeFn_smul c f))
  apply Lp.ext
  filter_upwards [read_coefficients (c • f), read_coefficients f,
    Lp.coeFn_smul c (read f), hprod] with t hs hf ht hp
  change read (c • f) t = (c • read f) t
  rw [ht]
  apply Lp.ext
  filter_upwards [hs, hf, hp, Lp.coeFn_smul c (read f t)] with b hs hf hp hb
  calc
    read (c • f) t b = (c • f) (b, t) := hs
    _ = c • f (b, t) := hp
    _ = c • read f t b := by rw [hf]
    _ = (c • read f t) b := hb.symm

/-- A bounded linear read into precisely the original boundary L2 space,
with no change of coefficient representative or measure. This asserts no
native weak-derivative domain or inverse-output admission. -/
def linearRead : Lp E 2 (μ.prod τ) →ₗᵢ[ℝ] Lp (Lp E 2 μ) 2 τ where
  toFun := read
  map_add' := read_add
  map_smul' := read_smul
  norm_map' := read_norm

end Pro002Resume.ProductL2LinearRead
