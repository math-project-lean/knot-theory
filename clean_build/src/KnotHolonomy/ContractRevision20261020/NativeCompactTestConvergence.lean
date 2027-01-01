import KnotHolonomy.ContractRevision20261020.NativeLocalL2ProductLimits

/-! Integrable compact-test convergence for the identical scalar
functions. This records exactly the weak pairings needed to pass actual
curvature polynomials to a same-family L2 limit, after Jacobi has removed
the cubic term. It does not assert L4 convergence or replace the limit. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter
open scoped Topology ContDiff BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev

variable {n : ℕ}

def nativeCompactTestConvergence (U : Set (Model n))
    (fN : ℕ → Model n → ℝ) (f : Model n → ℝ) : Prop :=
  ∀ (C : Set (Model n)), IsCompact C → C ⊆ U →
    ∀ (test : Model n → ℝ), ContinuousOn test C → (∀ z, z ∉ C → test z = 0) →
      (∀ N, Integrable (fun z => fN N z*test z)) ∧ Integrable (fun z => f z*test z) ∧
        Tendsto (fun N => ∫ z, fN N z*test z) atTop (𝓝 (∫ z, f z*test z))

theorem nativeCompactTestConvergence_of_L2
    (U : Set (Model n)) (fN : ℕ → Model n → ℝ) (f : Model n → ℝ)
    (hfN : ∀ N, LocallyL2 U (fN N)) (hf : LocallyL2 U f)
    (hconv : ∀ C : Set (Model n), IsCompact C → C ⊆ U →
      Tendsto (fun N => eLpNorm (fN N-f) 2 (volume.restrict C)) atTop (𝓝 0)) :
    nativeCompactTestConvergence U fN f := by
  intro C hC hCU test ht hs
  exact ⟨fun N => nativeLocalL2_testPairing_integrable U (fN N) (hfN N) C hC hCU test ht hs,
    nativeLocalL2_testPairing_integrable U f hf C hC hCU test ht hs,
    nativeLocalL2_testPairing_tendsto U fN f hfN hf hconv C hC hCU test ht hs⟩

theorem nativeCompactTestConvergence_product_of_L2
    (U : Set (Model n)) (fN gN : ℕ → Model n → ℝ) (f g : Model n → ℝ)
    (hfN : ∀ N, LocallyL2 U (fN N)) (hgN : ∀ N, LocallyL2 U (gN N))
    (hf : LocallyL2 U f) (hg : LocallyL2 U g)
    (hconvF : ∀ C : Set (Model n), IsCompact C → C ⊆ U →
      Tendsto (fun N => eLpNorm (fN N-f) 2 (volume.restrict C)) atTop (𝓝 0))
    (hconvG : ∀ C : Set (Model n), IsCompact C → C ⊆ U →
      Tendsto (fun N => eLpNorm (gN N-g) 2 (volume.restrict C)) atTop (𝓝 0)) :
    nativeCompactTestConvergence U (fun N z => fN N z*gN N z) (fun z => f z*g z) := by
  intro C hC hCU test ht hs
  exact ⟨fun N => nativeLocalL2_product_test_integrable U (fN N) (gN N) (hfN N) (hgN N)
      C hC hCU test ht hs,
    nativeLocalL2_product_test_integrable U f g hf hg C hC hCU test ht hs,
    nativeLocalL2_product_test_tendsto U fN gN f g hfN hgN hf hg hconvF hconvG C hC hCU test ht hs⟩

theorem nativeCompactTestConvergence_const (U : Set (Model n))
    (f : Model n → ℝ) (hf : LocallyL2 U f) :
    nativeCompactTestConvergence U (fun _ => f) f := by
  intro C hC hCU test ht hs
  have hI := nativeLocalL2_testPairing_integrable U f hf C hC hCU test ht hs
  exact ⟨fun _ => hI,hI,tendsto_const_nhds⟩

theorem nativeCompactTestConvergence_zero (U : Set (Model n)) :
    nativeCompactTestConvergence U (fun _ _ => 0) (fun _ => 0) := by
  intro C hC hCU test ht hs
  simpa only [zero_mul] using
    (show (∀ N : ℕ, Integrable (fun _ : Model n => (0 : ℝ))) ∧
      Integrable (fun _ : Model n => (0 : ℝ)) ∧
      Tendsto (fun _ : ℕ => ∫ z : Model n, (0 : ℝ)) atTop (𝓝 (∫ z : Model n, (0 : ℝ))) from
      ⟨fun _ => integrable_zero (Model n) ℝ volume,
        integrable_zero (Model n) ℝ volume,tendsto_const_nhds⟩)

theorem nativeCompactTestConvergence_congr
    {U : Set (Model n)} {fN gN : ℕ → Model n → ℝ} {f g : Model n → ℝ}
    (hf : nativeCompactTestConvergence U fN f)
    (hN : ∀ N z, fN N z = gN N z) (h0 : ∀ z, f z = g z) :
    nativeCompactTestConvergence U gN g := by
  have hN' : fN = gN := funext (fun N => funext (hN N))
  have h0' : f = g := funext h0
  rwa [hN',h0'] at hf

theorem nativeCompactTestConvergence_add
    {U : Set (Model n)} {fN gN : ℕ → Model n → ℝ} {f g : Model n → ℝ}
    (hf : nativeCompactTestConvergence U fN f) (hg : nativeCompactTestConvergence U gN g) :
    nativeCompactTestConvergence U (fun N z => fN N z+gN N z) (fun z => f z+g z) := by
  intro C hC hCU test ht hs
  obtain ⟨hNI,hI,hconv⟩ := hf C hC hCU test ht hs
  obtain ⟨kNI,kI,kconv⟩ := hg C hC hCU test ht hs
  refine ⟨?_,?_,?_⟩
  · intro N
    have heq : (fun z => (fN N z+gN N z)*test z) =
        ((fun z => fN N z*test z)+(fun z => gN N z*test z)) := by
      funext z
      exact add_mul _ _ _
    rw [heq]
    exact (hNI N).add (kNI N)
  · have heq : (fun z => (f z+g z)*test z) =
        ((fun z => f z*test z)+(fun z => g z*test z)) := by
      funext z
      exact add_mul _ _ _
    rw [heq]
    exact hI.add kI
  · have hN : (fun N => ∫ z, (fN N z+gN N z)*test z) =
        (fun N => (∫ z, fN N z*test z)+(∫ z, gN N z*test z)) := by
      funext N
      simp only [add_mul]
      exact integral_add (hNI N) (kNI N)
    have h0 : (∫ z, (f z+g z)*test z) = (∫ z, f z*test z)+(∫ z, g z*test z) := by
      simp only [add_mul]
      exact integral_add hI kI
    rw [hN,h0]
    exact hconv.add kconv

theorem nativeCompactTestConvergence_neg
    {U : Set (Model n)} {fN : ℕ → Model n → ℝ} {f : Model n → ℝ}
    (hf : nativeCompactTestConvergence U fN f) :
    nativeCompactTestConvergence U (fun N z => -fN N z) (fun z => -f z) := by
  intro C hC hCU test ht hs
  obtain ⟨hNI,hI,hconv⟩ := hf C hC hCU test ht hs
  refine ⟨?_,?_,?_⟩
  · intro N
    have heq : (fun z => (-fN N z)*test z) = -(fun z => fN N z*test z) := by
      funext z
      exact neg_mul _ _
    rw [heq]
    exact (hNI N).neg
  · have heq : (fun z => (-f z)*test z) = -(fun z => f z*test z) := by
      funext z
      exact neg_mul _ _
    rw [heq]
    exact hI.neg
  · simpa only [neg_mul,integral_neg] using hconv.neg

theorem nativeCompactTestConvergence_sub
    {U : Set (Model n)} {fN gN : ℕ → Model n → ℝ} {f g : Model n → ℝ}
    (hf : nativeCompactTestConvergence U fN f) (hg : nativeCompactTestConvergence U gN g) :
    nativeCompactTestConvergence U (fun N z => fN N z-gN N z) (fun z => f z-g z) := by
  simpa only [sub_eq_add_neg] using nativeCompactTestConvergence_add hf
    (nativeCompactTestConvergence_neg hg)

/-- A fixed actual continuous local coefficient can be moved into the
same compact test. No smoothness outside U is used. -/
theorem nativeCompactTestConvergence_mul_continuousOn
    {U : Set (Model n)} {fN : ℕ → Model n → ℝ} {f : Model n → ℝ}
    (hf : nativeCompactTestConvergence U fN f) (a : Model n → ℝ) (ha : ContinuousOn a U) :
    nativeCompactTestConvergence U (fun N z => a z*fN N z) (fun z => a z*f z) := by
  intro C hC hCU test ht hs
  have h := hf C hC hCU (fun z => a z*test z) ((ha.mono hCU).mul ht)
    (fun z hz => by rw [hs z hz,mul_zero])
  simpa only [mul_assoc,mul_left_comm] using h

theorem nativeCompactTestConvergence_finsetSum {ι : Type*}
    (s : Finset ι) (U : Set (Model n))
    (fN : ι → ℕ → Model n → ℝ) (f : ι → Model n → ℝ)
    (hf : ∀ i ∈ s, nativeCompactTestConvergence U (fN i) (f i)) :
    nativeCompactTestConvergence U (fun N z => ∑ i ∈ s, fN i N z) (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using nativeCompactTestConvergence_zero U
  | @insert i s his ih =>
      have h1 := hf i (Finset.mem_insert_self i s)
      have h2 := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      simpa only [Finset.sum_insert his] using nativeCompactTestConvergence_add h1 h2

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
