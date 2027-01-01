import P036OriginalSmoothingProjection

/-! Fixed compact-stage support bookkeeping for the original local
smoothing construction. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalStageSupport
open P036OriginalSmoothingProjection
universe u v
variable {M : Type u} [TopologicalSpace M]
  {A : NativeAtlasData M} {F : A.Chart → Type v}
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]

theorem stage_mono (R : NativeLinearTransport A F) (i : A.Chart)
    {K Q : Set A.Model} (hKQ : K ⊆ Q) :
    NativeCompactTestStages.nativeChartStage R i K ≤
      NativeCompactTestStages.nativeChartStage R i Q := by
  intro a ha
  constructor
  · intro x hx
    exact ha.1 x (fun h => hx (hKQ h))
  · intro j y hy hp
    exact ha.2 j y hy (fun h => hp (Set.image_mono hKQ h))

/-- The actual tensor is unchanged when its already proved compact support
is enlarged to the one common support for all approximants. -/
def liftStage (R : NativeLinearTransport A F) (i : A.Chart)
    {K Q : Set A.Model} (hKQ : K ⊆ Q)
    (a : NativeCompactTestStages.nativeChartStage R i K) :
    NativeCompactTestStages.nativeChartStage R i Q :=
  ⟨a.val, stage_mono R i hKQ a.property⟩

@[simp] theorem liftStage_value (R : NativeLinearTransport A F) (i : A.Chart)
    {K Q : Set A.Model} (hKQ : K ⊆ Q)
    (a : NativeCompactTestStages.nativeChartStage R i K) :
    (liftStage R i hKQ a).val = a.val := rfl

theorem subset_deckOrbitSupport (i : A.Chart) (C : Set A.Model)
    (hCU : C ⊆ A.domain i) : C ⊆ deckOrbitSupport A i C := by
  intro x hx
  exact Set.mem_iUnion.mpr ⟨0,x,hx,A.deck_zero i x (hCU hx)⟩

theorem one_region_subset_tsupport (rho : A.Model → ℝ) (K : Set A.Model)
    (hone : ∀ x ∈ K, rho x = 1) : K ⊆ tsupport rho := by
  intro x hx
  apply subset_closure
  change rho x ≠ 0
  rw [hone x hx]
  exact one_ne_zero

theorem source_subset_common_orbit (i : A.Chart) (rho : A.Model → ℝ)
    (K : Set A.Model) (hone : ∀ x ∈ K, rho x = 1)
    (hrhoU : tsupport rho ⊆ A.domain i) :
    K ⊆ deckOrbitSupport A i (tsupport rho) :=
  (one_region_subset_tsupport rho K hone).trans
    (subset_deckOrbitSupport i (tsupport rho) hrhoU)

/-- The difference of a new smoothed stage and the original source lies in
this SAME fixed compact stage; no approximation-dependent support bound is
introduced in the global norm estimate. -/
def differenceStage (R : NativeLinearTransport A F) (i : A.Chart)
    {K Q : Set A.Model} (hKQ : K ⊆ Q)
    (a : NativeCompactTestStages.nativeChartStage R i K)
    (b : NativeCompactTestStages.nativeChartStage R i Q) :
    NativeCompactTestStages.nativeChartStage R i Q :=
  b - liftStage R i hKQ a

@[simp] theorem differenceStage_value (R : NativeLinearTransport A F) (i : A.Chart)
    {K Q : Set A.Model} (hKQ : K ⊆ Q)
    (a : NativeCompactTestStages.nativeChartStage R i K)
    (b : NativeCompactTestStages.nativeChartStage R i Q) :
    (differenceStage R i hKQ a b).val = b.val - a.val := rfl

#print axioms stage_mono
#print axioms source_subset_common_orbit
#print axioms differenceStage
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalStageSupport
