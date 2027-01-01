import KnotHolonomy.ContractRevision20261029.NativeStrongLpOperations

/-! The standard strong Lp closure rules used for the actual curvature
and relative Chern--Simons coefficients. All three fields are conclusions
about the same supplied functions, not replacement representatives. -/
noncomputable section
set_option autoImplicit false
open Function MeasureTheory Filter
open scoped Topology ENNReal

namespace KnotHolonomy.ContractRevision20261029.NativeStrongLpAlgebra
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261029.NativeStrongLpOperations

structure LpConvergence {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (p : ℝ≥0∞) (f : ℕ → X → E) (g : X → E) : Prop where
  seq_memLp : ∀ N, MemLp (f N) p μ
  limit_memLp : MemLp g p μ
  norm_tendsto : Tendsto (fun N => eLpNorm (f N-g) p μ) atTop (𝓝 0)

namespace LpConvergence
variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  {μ : Measure X} {p : ℝ≥0∞} {f h : ℕ → X → E} {g k : X → E}

theorem const (g : X → E) (hg : MemLp g p μ) : LpConvergence μ p (fun _ => g) g := by
  refine ⟨fun _ => hg, hg, ?_⟩
  simpa only [sub_self, eLpNorm_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))

theorem add (hf : LpConvergence μ p f g) (hh : LpConvergence μ p h k)
    (hp : 1 ≤ p) : LpConvergence μ p (fun N x => f N x+h N x) (fun x => g x+k x) := by
  refine ⟨fun N => (hf.seq_memLp N).add (hh.seq_memLp N), hf.limit_memLp.add hh.limit_memLp, ?_⟩
  have hc : Tendsto (fun N => eLpNorm (f N-g) p μ+eLpNorm (h N-k) p μ) atTop (𝓝 0) := by
    simpa only [add_zero] using hf.norm_tendsto.add hh.norm_tendsto
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ => bot_le)
  intro N
  dsimp only
  rw [show ((fun x => f N x+h N x)-(fun x => g x+k x)) =
      (f N-g)+(h N-k) by ext x; simp only [Pi.add_apply, Pi.sub_apply]; abel]
  exact eLpNorm_add_le hp

theorem sub (hf : LpConvergence μ p f g) (hh : LpConvergence μ p h k)
    (hp : 1 ≤ p) : LpConvergence μ p (fun N x => f N x-h N x) (fun x => g x-k x) := by
  refine ⟨fun N => (hf.seq_memLp N).sub (hh.seq_memLp N), hf.limit_memLp.sub hh.limit_memLp, ?_⟩
  have hc : Tendsto (fun N => eLpNorm (f N-g) p μ+eLpNorm (h N-k) p μ) atTop (𝓝 0) := by
    simpa only [add_zero] using hf.norm_tendsto.add hh.norm_tendsto
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ => bot_le)
  intro N
  dsimp only
  rw [show ((fun x => f N x-h N x)-(fun x => g x-k x)) =
      (f N-g)-(h N-k) by ext x; simp only [Pi.sub_apply]; abel]
  exact eLpNorm_sub_le hp

theorem smul [NormedSpace ℝ E] (hf : LpConvergence μ p f g) (c : ℝ) :
    LpConvergence μ p (fun N x => c • f N x) (fun x => c • g x) := by
  refine ⟨fun N => (hf.seq_memLp N).const_smul c, hf.limit_memLp.const_smul c, ?_⟩
  exact nativeContinuousLinearMap_Lp_tendsto μ p (c • ContinuousLinearMap.id ℝ E) atTop _ _
    (fun N => (hf.seq_memLp N).aestronglyMeasurable) hf.limit_memLp.aestronglyMeasurable hf.norm_tendsto

theorem bilinear {F G : Type*} [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    {h : ℕ → X → F} {k : X → F}
    (B : E →L[ℝ] F →L[ℝ] G)
    (hf : LpConvergence μ p f g) (hh : LpConvergence μ q h k) :
    LpConvergence μ r (fun N x => B (f N x) (h N x)) (fun x => B (g x) (k x)) :=
  ⟨fun N => B.memLp_of_bilin r (hf.seq_memLp N) (hh.seq_memLp N),
    B.memLp_of_bilin r hf.limit_memLp hh.limit_memLp,
    bilinear_tendsto_eLpNorm μ p q r B atTop f h g k hf.seq_memLp hh.seq_memLp
      hf.limit_memLp hh.limit_memLp hf.norm_tendsto hh.norm_tendsto⟩

end LpConvergence
#print axioms LpConvergence.bilinear
end KnotHolonomy.ContractRevision20261029.NativeStrongLpAlgebra
