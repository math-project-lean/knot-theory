import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01NativeComplex
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
open SC01
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
variable (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

theorem nativeD_zero_off_closed (k : ℕ) (a : NativeSmooth (M:=M) I k)
    (K : Set M) (hK : IsClosed K) (hA : ∀ p ∉ K, a.val p = 0)
    (p : M) (hp : p ∉ K) : (nativeD I k a).val p = 0 := by
  let e := extChartAt I p
  let z := e p
  have hps := mem_extChartAt_source (I := I) p
  have hz : z ∈ e.target := e.map_source hps
  have hp' : e.symm z = p := e.left_inv hps
  have hN : ∀ᶠ u in 𝓝[e.target] z, e.symm u ∉ K := by
    have hC : ContinuousWithinAt e.symm e.target z := continuousOn_extChartAt_symm p z hz
    have hn : Kᶜ ∈ 𝓝 (e.symm z) := hp'.symm ▸ hK.isOpen_compl.mem_nhds hp
    exact hC.eventually hn
  have hzero (u : E) (hu : e.symm u ∉ K) : nativeCoordinate I k a.val p u = 0 := by
    unfold nativeCoordinate
    change (a.val (e.symm u)).compContinuousLinearMap _ = 0
    rw [hA (e.symm u) hu]
    ext v
    rfl
  have hEq : nativeCoordinate I k a.val p =ᶠ[𝓝[e.target] z]
      (fun _ => (0 : E [⋀^Fin k]→L[ℝ] ℂ)) := by
    filter_upwards [hN] with u hu using hzero u hu
  have h0 : HasFDerivWithinAt (fun _ : E => (0 : E [⋀^Fin k]→L[ℝ] ℂ))
      (0 : E →L[ℝ] E [⋀^Fin k]→L[ℝ] ℂ) e.target z := hasFDerivWithinAt_const _ _ _
  have hd := (h0.congr_of_eventuallyEq hEq (hzero z (hp'.symm ▸ hp))).fderivWithin
    (uniqueDiffOn_extChartAt_target p z hz)
  apply nativeCoordinate_center_injective I (k+1) p
  change nativeCoordinate I (k+1) (nativeRawD I k a.val) p z =
    nativeCoordinate I (k+1) 0 p z
  rw [nativeCoordinate_nativeRawD I k a p z hz,nativeCoordinate_zero,Pi.zero_apply]
  unfold extDerivWithin
  rw [hd]
  exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ (n := k))

#print axioms nativeD_zero_off_closed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
