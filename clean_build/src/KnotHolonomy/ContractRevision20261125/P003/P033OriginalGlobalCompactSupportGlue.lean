import KnotHolonomy.ContractRevision20261125.P003.P033OriginalGlobalOrderedEnergyRoot

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 80000

open Set Function Filter MeasureTheory
open scoped Topology ENNReal ContDiff BigOperators InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeTargetJets NativeExteriorJets

open KnotHolonomy.ContractRevision20261125.P003.P033OriginalGlobalOrderedEnergyRoot

namespace KnotHolonomy.ContractRevision20261125.P003.P033OriginalGlobalCompactSupportGlue

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

attribute [local instance] originalAmbientMeasurableSpace originalAmbientBorelSpace
  originalComplementMeasurableSpace originalComplementBorelSpace

private theorem projectedPatch_at
    (S : ASDSetup.Raw.{u} d nu omega) (y : Completion.Ambient d) :
    ∃ (i : (originalNativeAtlas S).Chart) (Q : Set (NativeE 4))
        (W : Set (Completion.Ambient d)),
      IsCompact Q ∧ Q ⊆ (originalNativeAtlas S).domain i ∧ IsOpen W ∧
        y ∈ W ∧ W ⊆ (originalNativeAtlas S).projection i '' Q := by
  let A := originalNativeAtlas S
  obtain ⟨i, x, hx, hxy⟩ := A.covers y
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (A.domain_open i) x hx
  let Q : Set (NativeE 4) := Metric.closedBall x (r / 2)
  let B : Set (NativeE 4) := Metric.ball x (r / 2)
  have hQ : IsCompact Q := isCompact_closedBall x (r / 2)
  have hBQ : B ⊆ Q := Metric.ball_subset_closedBall
  have hQU : Q ⊆ A.domain i := by
    intro t ht
    apply hball
    change dist t x < r
    change dist t x ≤ r / 2 at ht
    linarith
  have hyB : x ∈ B := Metric.mem_ball_self (by linarith)
  have hOpen : IsOpen (A.projection i '' B) :=
    A.projection_open i B Metric.isOpen_ball (hBQ.trans hQU)
  refine ⟨i, Q, A.projection i '' B, hQ, hQU, hOpen, ?_, Set.image_mono hBQ⟩
  exact ⟨x, hyB, hxy⟩

private theorem ae_zero_on_original_compact
    (S : ASDSetup.Raw.{u} d nu omega) (z : Lp ℝ 2 (originalFullMeasure S))
    (hLocal : ∀ (i : (originalNativeAtlas S).Chart) (Q : Set (NativeE 4)),
      IsCompact Q → Q ⊆ (originalNativeAtlas S).domain i →
        ∀ᵐ y ∂((originalFullMeasure S).restrict ((originalNativeAtlas S).projection i '' Q)),
          z y = 0)
    (T : Set (Completion.Ambient d)) (hT : IsCompact T) :
    ∀ᵐ y ∂(originalFullMeasure S), y ∈ T → z y = 0 := by
  classical
  letI : T2Space (Completion.Ambient d) := S.completion.ambientT2
  let A := originalNativeAtlas S
  let μ := originalFullMeasure S
  choose i Q W hQ hQU hW hpoint hsub using fun x : T =>
    projectedPatch_at S (x : Completion.Ambient d)
  let J (x : T) : Set (Completion.Ambient d) := A.projection (i x) '' Q x
  have hOne (x : T) : ∀ᵐ y ∂μ, y ∈ J x → z y = 0 := by
    have hJ : IsCompact (J x) :=
      (hQ x).image_of_continuousOn ((A.projection_continuous (i x)).mono (hQU x))
    exact (ae_restrict_iff' hJ.isClosed.measurableSet).mp (hLocal (i x) (Q x) (hQ x) (hQU x))
  obtain ⟨t, ht⟩ := hT.elim_finite_subcover W hW (by
    intro y hy
    exact Set.mem_iUnion.2 ⟨⟨y, hy⟩, hpoint ⟨y, hy⟩⟩)
  have hFin (b : Finset T) : ∀ᵐ y ∂μ, ∀ x ∈ b, y ∈ J x → z y = 0 := by
    induction b using Finset.induction_on with
    | empty => simp
    | @insert x b hx ih =>
      filter_upwards [hOne x, ih] with y hxy hby
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hxy
      · exact hby a ha
  filter_upwards [hFin t] with y hy hyT
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (ht hyT)
  obtain ⟨hxt, hxy⟩ := Set.mem_iUnion.mp hx
  exact hy x hxt (hsub x hxy)


theorem originalOrderedEnergyRootLp_limit_eq_zero_of_chartCompact
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (L : NativeAtlasLaws (originalNativeAtlas S)) (q m : ℕ)
    (Rq : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) q)
    (s : ℕ → NativeCompactCore.Core (originalNativeAtlas S)
      (fun k => NativeOrdered 4 q (OriginalNativeColour S k)) Rq.toNativeLinearTransport)
    (σ : ℕ → ℕ) (z : Lp ℝ 2 (originalFullMeasure S))
    (hAE : ∀ᵐ y ∂(originalFullMeasure S),
      Tendsto (fun N => originalOrderedEnergyRoot S hS L q m Rq (s (σ N)) y) atTop (𝓝 (z y)))
    (hLocal : ∀ (i : (originalNativeAtlas S).Chart) (Q : Set (NativeE 4)),
      IsCompact Q → Q ⊆ (originalNativeAtlas S).domain i →
        ∀ᵐ y ∂((originalFullMeasure S).restrict ((originalNativeAtlas S).projection i '' Q)),
          z y = 0) :
    z = 0 := by
  classical
  let μ := originalFullMeasure S
  let D (N : ℕ) := originalOrderedEnergyRoot S hS L q m Rq (s (σ N))
  let T (N : ℕ) : Set (Completion.Ambient d) := tsupport (D N)
  have hT (N : ℕ) : IsCompact (T N) :=
    (originalOrderedEnergyRoot_memLp_normSq S hS L q m Rq (s (σ N))).2.1
  have hTc (N : ℕ) : ∀ᵐ y ∂μ, y ∈ T N → z y = 0 :=
    ae_zero_on_original_compact S z hLocal (T N) (hT N)
  have hAll : ∀ᵐ y ∂μ, ∀ N : ℕ, y ∈ T N → z y = 0 := ae_all_iff.mpr hTc
  have h0 : ∀ᵐ y ∂μ, z y = 0 := by
    filter_upwards [hAE, hAll] with y hyLim hyAll
    by_cases hy : ∃ N : ℕ, y ∈ T N
    · obtain ⟨N, hN⟩ := hy
      exact hyAll N hN
    · have hOutside (N : ℕ) : D N y = 0 := by
        by_contra hne
        exact hy ⟨N, subset_tsupport (D N) (show y ∈ Function.support (D N) from hne)⟩
      have hy0 : Tendsto (fun N => D N y) atTop (𝓝 (0 : ℝ)) := by
        rw [show (fun N => D N y) = (fun _ : ℕ => (0 : ℝ)) from funext hOutside]
        exact tendsto_const_nhds
      exact tendsto_nhds_unique hyLim hy0
  have hZero : (fun y => (0 : Lp ℝ 2 μ) y) =ᵐ[μ] (fun _ => (0 : ℝ)) := by
    first
    | exact Lp.coeFn_zero
    | exact Lp.coeFn_zero _ _ _
    | exact Lp.coeFn_zero _ _
    | exact Lp.coeFn_zero _
  apply Lp.ext
  filter_upwards [h0, hZero] with y hy hz
  exact hy.trans hz.symm



end KnotHolonomy.ContractRevision20261125.P003.P033OriginalGlobalCompactSupportGlue

#check KnotHolonomy.ContractRevision20261125.P003.P033OriginalGlobalCompactSupportGlue.originalOrderedEnergyRootLp_limit_eq_zero_of_chartCompact
#print axioms KnotHolonomy.ContractRevision20261125.P003.P033OriginalGlobalCompactSupportGlue.originalOrderedEnergyRootLp_limit_eq_zero_of_chartCompact
