import GG39bSmoothClockClamp

/-! A smooth literal collar clock. Its image stays strictly inside the same
accepted gamma, it is exactly the raw clock on the original comparison band,
and its two tails stay respectively below/above that band. -/
noncomputable section
set_option autoImplicit false
open Set Function
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bClockClamp

def bounded (γ u : ℝ) : ℝ := -clock (-5*γ/6) (γ/6) (-clock (γ/6) (γ/6) u)

theorem bounded_smooth (γ : ℝ) : ContDiff ℝ ∞ (bounded γ) := by
  unfold bounded
  exact ((smooth (-5*γ/6) (γ/6)).comp (smooth (γ/6) (γ/6)).neg).neg

theorem bounded_upper (γ u : ℝ) (hγ : 0<γ) : bounded γ u≤5*γ/6 := by
  have h := lower (-5*γ/6) (γ/6) (-clock (γ/6) (γ/6) u) (by linarith)
  unfold bounded
  linarith

theorem bounded_lower (γ u : ℝ) (hγ : 0<γ) : γ/6≤bounded γ u := by
  have hδ : 0<γ/6 := by linarith
  by_cases h : clock (γ/6) (γ/6) u≤2*γ/3
  · have hh := high (-5*γ/6) (γ/6) (-clock (γ/6) (γ/6) u) hδ (by linarith)
    simp only [bounded,hh,neg_neg]
    exact lower (γ/6) (γ/6) u hδ
  · have hh := below_threshold (-5*γ/6) (γ/6) (-clock (γ/6) (γ/6) u) hδ (by linarith)
    unfold bounded
    linarith

theorem bounded_mem (γ u : ℝ) (hγ : 0<γ) : bounded γ u∈Ioo 0 γ := by
  exact ⟨lt_of_lt_of_le (by linarith) (bounded_lower γ u hγ),
    lt_of_le_of_lt (bounded_upper γ u hγ) (by linarith)⟩

theorem bounded_low (γ u : ℝ) (hγ : 0<γ) (hu : u≤γ/3) : bounded γ u≤γ/3 := by
  have hδ : 0<γ/6 := by linarith
  have hl := below_threshold (γ/6) (γ/6) u hδ (by linarith)
  have hh := high (-5*γ/6) (γ/6) (-clock (γ/6) (γ/6) u) hδ (by linarith)
  simp only [bounded,hh,neg_neg]
  linarith

theorem bounded_high (γ u : ℝ) (hγ : 0<γ) (hu : 2*γ/3≤u) : 2*γ/3≤bounded γ u := by
  have hδ : 0<γ/6 := by linarith
  have hl := high (γ/6) (γ/6) u hδ (by linarith)
  have hh := below_threshold (-5*γ/6) (γ/6) (-u) hδ (by linarith)
  simp only [bounded,hl]
  linarith

theorem bounded_identity (γ u : ℝ) (hγ : 0<γ) (hu : u∈Icc (γ/3) (2*γ/3)) : bounded γ u=u := by
  have hδ : 0<γ/6 := by linarith
  have hl := high (γ/6) (γ/6) u hδ (by linarith [hu.1])
  have hh := high (-5*γ/6) (γ/6) (-u) hδ (by linarith [hu.2])
  simp only [bounded,hl,hh,neg_neg]

#print axioms bounded_identity
#print axioms bounded_mem
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bClockClamp
