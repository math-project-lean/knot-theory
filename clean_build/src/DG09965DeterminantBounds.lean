import DG09965CriticalImages
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG09965
/-- Actual determinant flattening estimate: for a singular derivative, any
positive image-measure factor works on sufficiently close linear pieces.
This invokes the proven Jacobian approximation estimate, not a Sard axiom. -/
theorem singular_flattening {d : ℕ} (A : Coord d →L[ℝ] Coord d) (hA : A.det=0)
    (m : ℝ≥0) (hm : 0<m) :
    ∀ᶠ δ : ℝ≥0 in 𝓝[Set.Ioi 0] 0,
      ∀ (s : Set (Coord d)) (f : Coord d → Coord d),
        ApproximatesLinearOn f A s δ → volume (f '' s) ≤ (m:ℝ≥0∞) * volume s := by
  apply addHaar_image_le_mul_of_det_lt volume A
  simpa [hA] using (show (0:ℝ≥0∞)<(m:ℝ≥0∞) from by exact_mod_cast hm)
/-- The actual bounded-piece critical image estimate used before passage
to measure zero. This retains every epsilon and the original radius. -/
theorem bounded_critical_image {d : ℕ} (f : Coord d → Coord d) (s : Set (Coord d))
    (hf : ∀x∈s, DifferentiableAt ℝ f x) (R : ℝ)
    (hs : s ⊆ Metric.closedBall 0 R) (ε : ℝ≥0) (hε : 0<ε)
    (hz : ∀x∈s, (fderiv ℝ f x).det=0) :
    volume (f '' s) ≤ (ε:ℝ≥0∞) * volume (Metric.closedBall (0:Coord d) R) :=
  addHaar_image_eq_zero_of_det_fderivWithin_eq_zero_aux volume
    (fun x hx => (hf x hx).hasFDerivAt.hasFDerivWithinAt) R hs ε hε hz
/-- Equal-dimensional nonzero determinant means a genuine regular
parameter derivative, not just a scalar determinant label. -/
theorem det_ne_zero_bijective {d : ℕ} (A : Coord d →L[ℝ] Coord d) (hA : A.det≠0) :
    Function.Bijective A := by
  have hk : A.toLinearMap.ker = ⊥ := by
    by_contra h
    exact hA (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h)
  have hi : Function.Injective A := LinearMap.ker_eq_bot.mp hk
  exact ⟨hi, (LinearMap.injective_iff_surjective).mp hi⟩
theorem finite_c1_small_regular {d : ℕ} {ι : Type*} [Fintype ι]
    (f : ι → Coord d → Coord d) (U : ι → Set (Coord d))
    (hU : ∀ j, IsOpen (U j)) (hf : ∀ j, ContDiffOn ℝ 1 (f j) (U j))
    (c : Coord d) (ε : ℝ) (hε : 0<ε) :
    ∃ y ∈ Metric.ball c ε, ∀ j x, x ∈ U j → f j x = y →
      Function.Bijective (fderiv ℝ (f j) x) := by
  obtain ⟨y,hy,hreg⟩ := finite_small_regular f U
    (fun j x hx => ((hf j).contDiffAt ((hU j).mem_nhds hx)).differentiableAt (by norm_num)) c ε hε
  exact ⟨y,hy,fun j x hx hxy => det_ne_zero_bijective _ (hreg j x hx hxy)⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG09965
