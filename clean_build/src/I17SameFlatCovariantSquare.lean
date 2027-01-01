import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I01
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-! Partner of the frozen I17 compact-core entry. The flat GG43 supplier must
prove the real local readback for its own covariant derivative. This companion
does not invent it or alter the already-constructed derivative. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false

open Set Filter ContinuousAlternatingMap
open scoped ContDiff Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I17FlatCapCoreInternal
universe u v

variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)
variable (V : A.Chart → Type v)
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
variable {B : NativeAdjointData A V}
variable (R : ∀ k : ℕ, NativeAlternatingTensorData A V B k)

abbrev EntireDegreeCore (k : ℕ) :=
  NativeCompactCore.Core A (fun i => NativeAlternating A.dimension k (V i))
    (R k).toNativeLinearTransport

abbrev NativeCovariantD := ∀ k : ℕ,
  EntireDegreeCore A V R k →ₗ[ℝ] EntireDegreeCore A V R (k+1)

/-- Readback target to be proved from the actual fixed flat reference in
its parallel gauges, not a claim about the compact curved reference. -/
def InActualParallelGauge (D : NativeCovariantD A V R) : Prop :=
  ∀ (k : ℕ) (s : EntireDegreeCore A V R k) (i : A.Chart) (z : A.Model),
    z ∈ A.domain i → (D k s).val i z = extDeriv (s.val i) z

theorem suppliedCovariantD_unique_of_parallelReadback
    (D₁ D₂ : NativeCovariantD A V R)
    (h₁ : InActualParallelGauge A V R D₁) (h₂ : InActualParallelGauge A V R D₂) :
    D₁ = D₂ := by
  funext k
  apply LinearMap.ext
  intro s
  apply NativeCompactCore.ext_on
  intro i z hz
  exact (h₁ k s i z hz).trans (h₂ k s i z hz).symm

theorem suppliedCovariantD_square_zero_of_parallelReadback
    (D : NativeCovariantD A V R) (hD : InActualParallelGauge A V R D)
    (k : ℕ) (s : EntireDegreeCore A V R k) :
    D (k+1) (D k s) = 0 := by
  apply NativeCompactCore.ext_on
  intro i z hz
  have hs : ContDiffAt ℝ ∞ (s.val i) z :=
    (s.property.1 i).contDiffAt ((A.domain_open i).mem_nhds hz)
  have hg : (D k s).val i =ᶠ[𝓝 z] extDeriv (s.val i) := by
    filter_upwards [(A.domain_open i).eventually_mem hz] with y hy
    exact hD k s i y hy
  change (D (k+1) (D k s)).val i z = 0
  rw [hD (k+1) (D k s) i z hz, hg.extDeriv_eq]
  exact extDeriv_extDeriv_apply hs (by simp)

theorem suppliedCovariantD_comp_zero_of_parallelReadback
    (D : NativeCovariantD A V R) (hD : InActualParallelGauge A V R D) (k : ℕ) :
    (D (k+1)).comp (D k) = 0 := by
  apply LinearMap.ext
  intro s
  exact suppliedCovariantD_square_zero_of_parallelReadback A V R D hD k s

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I17FlatCapCoreInternal

set_option pp.universes true
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.I17FlatCapCoreInternal.EntireDegreeCore
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.I17FlatCapCoreInternal.NativeCovariantD
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.I17FlatCapCoreInternal.InActualParallelGauge
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.I17FlatCapCoreInternal.suppliedCovariantD_unique_of_parallelReadback
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.I17FlatCapCoreInternal.suppliedCovariantD_square_zero_of_parallelReadback
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.I17FlatCapCoreInternal.suppliedCovariantD_comp_zero_of_parallelReadback
