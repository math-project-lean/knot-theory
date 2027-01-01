import FourierOperatorJetEnergy
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 500000
open Set Function Filter
open scoped ContDiff Topology BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2
namespace P038.DiffeoJetBound

/-- The exact finite Leibniz and Faà di Bruno row budget used below. -/
def rowBudget (n : ℕ) (B D : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * B * ((n-j).factorial * D^(n-j))

theorem rowBudget_nonneg (n : ℕ) {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) :
    0 ≤ rowBudget n B D := by
  unfold rowBudget
  positivity

variable {d r t m : ℕ} {U K : Set (NativeE d)}
  (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
  (A : NativeE d → NativeE r →L[ℝ] NativeE t) (g : NativeE d → NativeE d)
  (hA : ContDiffOn ℝ ∞ A U) (hg : ContDiffOn ℝ ∞ g U)

include hU hKU hA hg in
theorem derivative_bound {B D : ℝ} (hB : 0 ≤ B) (hD : 1 ≤ D)
    (hAb : ∀ n ≤ m, ∀ x ∈ K, ‖iteratedFDeriv ℝ n A x‖ ≤ B)
    (hgb : ∀ n ≤ m, ∀ x ∈ K, ‖iteratedFDeriv ℝ n g x‖ ≤ D)
    (f : NativeE d → NativeE r) (hf : ContDiff ℝ ∞ f)
    (x : NativeE d) (hx : x ∈ K) (n : ℕ) (hn : n ≤ m) :
    ‖iteratedFDeriv ℝ n (fun y => A y (f (g y))) x‖ ≤
      rowBudget n B D * Real.sqrt (OperatorJetEnergy.energy d r m f (g x)) := by
  have hcomp : ContDiffOn ℝ ∞ (f ∘ g) U := hf.comp_contDiffOn hg
  have hchain (j : ℕ) (hj : j ≤ m) :
      ‖iteratedFDeriv ℝ j (f ∘ g) x‖ ≤
        j.factorial * Real.sqrt (OperatorJetEnergy.energy d r m f (g x)) * D^j := by
    have h := norm_iteratedFDerivWithin_comp_le (𝕜:=ℝ)
      (s:=U) (t:=Set.univ) hf.contDiffOn hg (by simp : (j:ℕ∞ω) ≤ ∞)
      uniqueDiffOn_univ hU.uniqueDiffOn (fun _ _ => Set.mem_univ _) (hKU hx)
      (fun i hi => by
        rw [iteratedFDerivWithin_univ]
        exact OperatorJetEnergy.derivative_le_sqrt_energy d r m f (g x) i (hi.trans hj))
      (fun i hi him => by
        rw [iteratedFDerivWithin_of_isOpen i hU (hKU hx)]
        exact (hgb i (him.trans hj) x hx).trans (le_self_pow₀ hD (by omega)))
    rwa [iteratedFDerivWithin_of_isOpen j hU (hKU hx)] at h
  have hprod := norm_iteratedFDerivWithin_clm_apply hA hcomp hU.uniqueDiffOn
    (hKU hx) (by simp : (n:ℕ∞ω) ≤ ∞)
  simp_rw [iteratedFDerivWithin_of_isOpen _ hU (hKU hx)] at hprod
  refine hprod.trans ?_
  rw [rowBudget,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
  have hAj := hAb j (hjn.trans hn) x hx
  have hgj := hchain (n-j) ((Nat.sub_le _ _).trans hn)
  calc
    _ ≤ (n.choose j : ℝ) * B *
        ((n-j).factorial * Real.sqrt (OperatorJetEnergy.energy d r m f (g x)) * D^(n-j)) := by
      gcongr
    _ = _ := by ring

include hU hK hKU hA hg in
/-- Every finite-order composition has an explicit finite row-sum budget;
there is no input-dependent or closed-graph-only bound. -/
theorem compact_energy_bound : ∃ C : ℝ, 0 < C ∧
    ∀ f : NativeE d → NativeE r, ContDiff ℝ ∞ f → ∀ x ∈ K,
      OperatorJetEnergy.energy d t m (fun y => A y (f (g y))) x ≤
        C * OperatorJetEnergy.energy d r m f (g x) := by
  obtain ⟨B,hB,hAb⟩ := P038Geometry.smooth_compact_finiteJetBound hU hK hKU hA m
  obtain ⟨D₀,hD₀,hgb⟩ := P038Geometry.smooth_compact_finiteJetBound hU hK hKU hg m
  let D := max D₀ 1
  have hD : 1 ≤ D := le_max_right _ _
  have hgD : ∀ n ≤ m, ∀ x ∈ K, ‖iteratedFDeriv ℝ n g x‖ ≤ D :=
    fun n hn x hx => (hgb n hn x hx).trans (le_max_left _ _)
  let C := ∑ n : Fin (m+1), (rowBudget n.val B D)^2
  have hC : 0 ≤ C := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  refine ⟨1+C,by linarith,?_⟩
  intro f hf x hx
  have hE := OperatorJetEnergy.energy_nonneg d r m f (g x)
  calc
    _ ≤ ∑ n : Fin (m+1), (rowBudget n.val B D)^2 * OperatorJetEnergy.energy d r m f (g x) := by
      apply Finset.sum_le_sum
      intro n hn
      have hb := derivative_bound hU hKU A g hA hg hB hD hAb hgD f hf x hx n.val (Nat.le_of_lt_succ n.isLt)
      have hs := pow_le_pow_left₀ (norm_nonneg _) hb 2
      rwa [mul_pow,Real.sq_sqrt hE] at hs
    _ = C * OperatorJetEnergy.energy d r m f (g x) := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hE
end P038.DiffeoJetBound
