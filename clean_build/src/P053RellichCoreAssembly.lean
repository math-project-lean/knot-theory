import RellichCompactTransport
import GeometryLocalizedCompletion
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I03

/-! Finite synthesis of physical I03 completions from compact native chart
stages. This is the assembly lemma; actual native Rellich proofs and the
literal I12/I13 localization/reconstruction readbacks are supplied by the
original receiving ports, without assuming a compact global operator. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxErrors 1
set_option maxHeartbeats 400000
open Set Function Filter
open scoped Topology BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeSobolevCompletion P038.LocalizedCompletion

namespace P053.RellichCoreAssembly
universe u v w x y
variable {W : Type u} [AddCommGroup W] [Module ℝ W]
  (F0 F1 : PreInnerProductSpace.Core ℝ W)
  {ι : Type v} [Fintype ι]
  {Wj : ι → Type w} [∀ j, AddCommGroup (Wj j)] [∀ j, Module ℝ (Wj j)]
  {H0 : ι → Type x} [∀ j, NormedAddCommGroup (H0 j)] [∀ j, NormedSpace ℝ (H0 j)]
  {H1 : ι → Type y} [∀ j, NormedAddCommGroup (H1 j)] [∀ j, NormedSpace ℝ (H1 j)]
  (J0 : ∀ j, Wj j →ₗ[ℝ] H0 j) (J1 : ∀ j, Wj j →ₗ[ℝ] H1 j)
  (D : ∀ j, closedStage (J1 j) →L[ℝ] closedStage (J0 j))
  (L : completedCore F1 →L[ℝ] (j : ι) → closedStage (J1 j))
  (R : ((j : ι) → closedStage (J0 j)) →L[ℝ] completedCore F0)

/- Actual finite product of the local physical order maps. -/
def finiteDrop : ((j : ι) → closedStage (J1 j)) →L[ℝ]
    ((j : ι) → closedStage (J0 j)) :=
  ContinuousLinearMap.pi fun j => (D j).comp (ContinuousLinearMap.proj j)

@[simp] theorem finiteDrop_apply (a : (j : ι) → closedStage (J1 j)) (j : ι) :
    finiteDrop J0 J1 D a j = D j (a j) := rfl

include D in
theorem finiteDrop_compact (hD : ∀ j, IsCompactOperator (D j)) :
    IsCompactOperator (finiteDrop J0 J1 D) := by
  apply P038.RellichCompactTransport.compact_pi
  intro j
  exact (hD j).comp_clm
    (ContinuousLinearMap.proj j : ((a : ι) → closedStage (J1 a)) →L[ℝ] closedStage (J1 j))

/- The same fixed-compact local drop, followed by the supplied original
finite reconstruction. L and R are the I12/I13 bounded maps. -/
def assembled : completedCore F1 →L[ℝ] completedCore F0 :=
  R.comp ((finiteDrop J0 J1 D).comp L)

theorem assembled_compact (hD : ∀ j, IsCompactOperator (D j)) :
    IsCompactOperator (assembled F0 F1 J0 J1 D L R) :=
  ((finiteDrop_compact J0 J1 D hD).comp_clm L).clm_comp R

variable (localCore : W →ₗ[ℝ] (j : ι) → Wj j)
  (reconstructCore : ((j : ι) → Wj j) →ₗ[ℝ] W)
  (hDcore : ∀ j a, D j (stageInsertion (J1 j) a) = stageInsertion (J0 j) a)
  (hL : ∀ a, L (coreInsertion F1 a) = fun j => stageInsertion (J1 j) (localCore a j))
  (hR : ∀ a : (j : ι) → Wj j,
    R (fun j => stageInsertion (J0 j) (a j)) = coreInsertion F0 (reconstructCore a))

include hDcore hL hR in
theorem assembled_core (a : W) :
    assembled F0 F1 J0 J1 D L R (coreInsertion F1 a) =
      coreInsertion F0 (reconstructCore (localCore a)) := by
  change R (fun j => D j (L (coreInsertion F1 a) j)) = _
  rw [hL]
  simp_rw [hDcore]
  exact hR (localCore a)

/- On a closed original object, the partition readback identifies this
compact map with its original I10 order inclusion by the same dense core. -/
include hDcore hL hR in
theorem equals_original_inclusion
    (I : completedCore F1 →L[ℝ] completedCore F0)
    (hI : ∀ a, I (coreInsertion F1 a) = coreInsertion F0 a)
    (hpartition : ∀ a, reconstructCore (localCore a) = a) :
    assembled F0 F1 J0 J1 D L R = I := by
  apply DFunLike.coe_injective
  exact (coreInsertion_denseRange F1).equalizer
    (assembled F0 F1 J0 J1 D L R).continuous I.continuous (by
      funext a
      simp only [Function.comp_apply]
      rw [assembled_core F0 F1 J0 J1 D L R localCore reconstructCore hDcore hL hR,hpartition,hI])

/- A bounded finite invariant projection preserves this same compact map. -/
theorem projected_compact (hD : ∀ j, IsCompactOperator (D j))
    (P : completedCore F0 →L[ℝ] completedCore F0) :
    IsCompactOperator (P.comp (assembled F0 F1 J0 J1 D L R)) :=
  (assembled_compact F0 F1 J0 J1 D L R hD).clm_comp P

theorem compact_closed_ball (hD : ∀ j, IsCompactOperator (D j)) (r : ℝ) :
    IsCompact (closure ((assembled F0 F1 J0 J1 D L R) '' Metric.closedBall 0 r)) :=
  (assembled_compact F0 F1 J0 J1 D L R hD).isCompact_closure_image_closedBall
    (f := (assembled F0 F1 J0 J1 D L R).toLinearMap) r

/- The compact-K sequence output used in the original C03/C09/N12 ports.
The domain is the original completed physical core, and the fixed compact
band is built into the supplied local stages. -/
theorem subsequence (hD : ∀ j, IsCompactOperator (D j))
    (u : ℕ → completedCore F1) (r : ℝ) (hu : ∀ n, ‖u n‖ ≤ r) :
    ∃ v : completedCore F0, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => assembled F0 F1 J0 J1 D L R (u (φ n))) atTop (𝓝 v) := by
  have hc := compact_closed_ball F0 F1 J0 J1 D L R hD r
  have hm (n : ℕ) : assembled F0 F1 J0 J1 D L R (u n) ∈
      closure ((assembled F0 F1 J0 J1 D L R) '' Metric.closedBall 0 r) :=
    subset_closure ⟨u n,by simpa only [Metric.mem_closedBall,dist_zero_right] using hu n,rfl⟩
  obtain ⟨v,_hv,φ,hφ,ht⟩ := hc.isSeqCompact hm
  exact ⟨v,φ,hφ,ht⟩

end P053.RellichCoreAssembly
