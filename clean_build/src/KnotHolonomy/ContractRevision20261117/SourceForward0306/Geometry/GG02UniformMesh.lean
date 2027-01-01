import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02ChordLimit
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

def meshLeft (n : ℕ) (t : ℝ) : ℝ := (⌊t*((n:ℝ)+1)⌋ : ℝ)/((n:ℝ)+1)
def meshRight (n : ℕ) (t : ℝ) : ℝ := ((⌊t*((n:ℝ)+1)⌋ : ℝ)+1)/((n:ℝ)+1)

theorem actualMesh_bounds (n : ℕ) (t : ℝ) (ht : t∈Ico (0:ℝ) 1) :
    0≤meshLeft n t ∧ meshLeft n t≤t ∧ t<meshRight n t ∧ meshRight n t≤1 := by
  have hp : (0:ℝ)<(n:ℝ)+1 := by positivity
  have hk0 : (0:ℤ)≤⌊t*((n:ℝ)+1)⌋ := Int.floor_nonneg.mpr (mul_nonneg ht.1 hp.le)
  have hk0r : (0:ℝ)≤(⌊t*((n:ℝ)+1)⌋ : ℝ) := by exact_mod_cast hk0
  have hki : ⌊t*((n:ℝ)+1)⌋ < (n:ℤ)+1 := Int.floor_lt.mpr (by push_cast; nlinarith [ht.2])
  have hkn : ⌊t*((n:ℝ)+1)⌋ ≤ (n:ℤ) := by omega
  have hknr : (⌊t*((n:ℝ)+1)⌋ : ℝ)≤(n:ℝ) := by exact_mod_cast hkn
  refine ⟨div_nonneg hk0r hp.le,?_,?_,?_⟩
  · exact (div_le_iff₀ hp).mpr (Int.floor_le _)
  · exact (lt_div_iff₀ hp).mpr (Int.lt_floor_add_one _)
  · exact (div_le_iff₀ hp).mpr (by nlinarith)

theorem actualMesh_width (n : ℕ) (t : ℝ) :
    meshRight n t-meshLeft n t=1/((n:ℝ)+1) := by
  unfold meshRight meshLeft
  ring

theorem actualMesh_dist_bounds (n : ℕ) (t : ℝ) (ht : t∈Ico (0:ℝ) 1) :
    dist (meshLeft n t) t≤1/((n:ℝ)+1) ∧ dist (meshRight n t) t≤1/((n:ℝ)+1) := by
  obtain ⟨h0,hl,hr,h1⟩ := actualMesh_bounds n t ht
  have hw := actualMesh_width n t
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hl),abs_of_nonneg (sub_nonneg.mpr hr.le)]
  constructor <;> linarith

private theorem tendsto_of_dist_le_mesh (s : ℕ → ℝ) (t : ℝ)
    (h : ∀n,dist (s n) t≤1/((n:ℝ)+1)) : Tendsto s atTop (𝓝 t) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  refine ⟨N,?_⟩
  intro n hn
  have hnreal : (N:ℝ)≤(n:ℝ) := by exact_mod_cast hn
  have hNmul : 1<(N:ℝ)*ε := (div_lt_iff₀ hε).mp hN
  have hsmall : 1/((n:ℝ)+1)<ε := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
  exact (h n).trans_lt hsmall

theorem actualMesh_left_tendsto (t : ℝ) (ht : t∈Ico (0:ℝ) 1) :
    Tendsto (fun n=>meshLeft n t) atTop (𝓝 t) :=
  tendsto_of_dist_le_mesh _ t (fun n=>(actualMesh_dist_bounds n t ht).1)
theorem actualMesh_right_tendsto (t : ℝ) (ht : t∈Ico (0:ℝ) 1) :
    Tendsto (fun n=>meshRight n t) atTop (𝓝 t) :=
  tendsto_of_dist_le_mesh _ t (fun n=>(actualMesh_dist_bounds n t ht).2)

/-- The actual uniform subdivision, with all cell/domain premises produced,
not a supplied mesh or a supplied velocity-convergence conclusion. -/
theorem actualUniformMesh_chordVelocity_tendsto (f v : ℝ → Model 4)
    (hf : ∀s∈Icc (0:ℝ) 1,HasDerivAt f (v s) s) (t : ℝ)
    (hv : ContinuousAt v t) (ht : t∈Ico (0:ℝ) 1) :
    Tendsto (fun n=>actualChordVelocity f (meshLeft n t) (meshRight n t)) atTop (𝓝 (v t)) :=
  actualChordVelocity_tendsto f v t 0 1 hf hv _ _
    (fun n=>lt_of_le_of_lt (actualMesh_bounds n t ht).2.1 (actualMesh_bounds n t ht).2.2.1)
    (fun n=>(actualMesh_bounds n t ht).1) (fun n=>(actualMesh_bounds n t ht).2.2.2)
    (actualMesh_left_tendsto t ht) (actualMesh_right_tendsto t ht)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.actualMesh_bounds
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.actualUniformMesh_chordVelocity_tendsto
