import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryGermsFixTheActualSpecialUnitaryActionOnEveryFiber
import KnotHolonomy.ProofExecution20261113.OriginalContinuousMatrixInAnAdjointWindowGivesBothContinuousActionsOnTheActualTotalSpace

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open scoped Matrix Matrix.Norms.Elementwise Classical
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
set_option maxHeartbeats 57000000
set_option synthInstance.maxHeartbeats 1500000
open OriginalWeightedGaugeNormalizesByTheActualDeterminantOnItsOwnFiber
set_option maxHeartbeats 84000000
open scoped MatrixOrder
open OriginalOrdinaryGermsFixTheActualSpecialUnitaryActionOnEveryFiber OriginalContinuousMatrixInAnAdjointWindowGivesBothContinuousActionsOnTheActualTotalSpace
set_option maxHeartbeats 99000000

namespace KnotHolonomy.ProofExecution20261113.OriginalCoherentOrdinaryGermsGiveBothContinuousActionsOnTheCoveredOpenSet

universe u

/-- Restriction of a chart to the inverse image of the matrix domain. -/
private theorem pullback_matrix
    {P : Type u} [TopologicalSpace P]
    (a : P) (s : Set P) (c : P → Model 4)
    (D : Set (Model 4)) (M : Model 4 → Matrix2)
    (hs : IsOpen s) (ha : a ∈ s)
    (hc : ContinuousOn c s) (hD : IsOpen D) (haD : c a ∈ D)
    (hM : ContinuousOn M D) :
    let W := s ∩ c ⁻¹' D
    IsOpen W ∧ a ∈ W ∧ ContinuousOn (M ∘ c) W := by
  intro W
  have hsource : W ⊆ s := inter_subset_left
  have htarget : MapsTo c W D := fun _ hx => hx.2
  exact ⟨hc.isOpen_inter_preimage hs hD, ⟨ha, haD⟩,
    hM.comp (hc.mono hsource) htarget⟩

/-- Transport a statement involving both a point and its matrix.
Using the chart left inverse here also transports any dependent
fiber arguments occurring inside the predicate. -/
private theorem pullback_reading
    {P : Type u}
    (s : Set P) (c : P → Model 4) (d : Model 4 → P)
    (D : Set (Model 4)) (M : Model 4 → Matrix2)
    (C : P → Matrix2 → Prop)
    (hleft : ∀ q ∈ s, d (c q) = q)
    (hC : ∀ z ∈ D, C (d z) (M z)) :
    ∀ q ∈ s ∩ c ⁻¹' D, C q ((M ∘ c) q) := by
  intro q hq
  have h := hC (c q) hq.2
  rw [hleft q hq.1] at h
  exact h

/-- Local continuity on the preimages of open base neighborhoods
gives continuity of both maps on the preimage of their union. -/
private theorem glue_two_actions
    {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    (p : X → P) (hp : Continuous p) (O : Set P) (F H : X → X)
    (h : ∀ a ∈ O, ∃ W : Set P,
      IsOpen W ∧ a ∈ W ∧ W ⊆ O ∧
      ContinuousOn F (p ⁻¹' W) ∧ ContinuousOn H (p ⁻¹' W)) :
    IsOpen O ∧ ContinuousOn F (p ⁻¹' O) ∧ ContinuousOn H (p ⁻¹' O) := by
  have hopen : IsOpen O := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro a ha
    obtain ⟨W, hw, haW, hsub, _, _⟩ := h a ha
    exact mem_of_superset (hw.mem_nhds haW) hsub
  have both (x : X) (hx : x ∈ p ⁻¹' O) :
      ContinuousAt F x ∧ ContinuousAt H x := by
    obtain ⟨W, hw, hxW, _, hF, hH⟩ := h (p x) hx
    have hn : p ⁻¹' W ∈ 𝓝 x := (hw.preimage hp).mem_nhds hxW
    exact ⟨hF.continuousAt hn, hH.continuousAt hn⟩
  exact ⟨hopen, fun x hx => (both x hx).1.continuousWithinAt,
    fun x hx => (both x hx).2.continuousWithinAt⟩

theorem the_same_form_preserving_comparison_has_continuous_forward_and_inverse_actions_on_the_whole_prescribed_open_set :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    let X := ASDWeightedGauge.OriginalTotal E
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let Reads := fun (q : P) (A : E.Fiber q ≃ₗᵢ[ℂ] SU2Model)
      (Y : Matrix2) (f : E.Fiber q ≃L[ℂ] E.Fiber q) => ∀ v, op Y (A v) = A (f v)
    ∀ (R : ∀ q : P, (E.Fiber q ≃ₗᵢ[ℂ] SU2Model) → Matrix2 → Prop)
      (g : ∀ q : P, E.Fiber q ≃L[ℂ] E.Fiber q),
      let O := {q : P | ∃ A Y, R q A Y}
      let U := (fun z : X => z.proj) ⁻¹' O
      (∀ a A Y, R a A Y →
        Y ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
        ∃ (D : Set (Model 4)) (M : Model 4 → Matrix2),
          IsOpen D ∧ χ a a ∈ D ∧ D ⊆ (χ a).target ∧
          (∀ z ∈ D, (χ a).symm z ∈ (T a).baseSet) ∧ ContinuousOn M D ∧
          (∀ᵐ z ∂(volume : Measure (Model 4)).restrict D,
            let q := (χ a).symm z
            ∀ h : q ∈ (T a).baseSet, Reads q (J.unitaryFrame a q h) (M z) (g q)) ∧
          (∀ h : a ∈ (T a).baseSet, ∀ f, Reads a A Y f ↔
            Reads a (J.unitaryFrame a a h) (M (χ a a)) f) ∧
          (∀ z ∈ D, M z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
            let q := (χ a).symm z
            ∃ B Z, R q B Z ∧
              ∀ h : q ∈ (T a).baseSet, ∀ f, Reads q B Z f ↔
                Reads q (J.unitaryFrame a q h) (M z) f)) →
      ∃ f : ∀ q : P, E.Fiber q ≃L[ℂ] E.Fiber q,
        (∀ q v w, E.Hermitian q (f q v) (f q w) = E.Hermitian q v w) ∧
        (∀ q v w, E.Determinant q (f q v) (f q w) = E.Determinant q v w) ∧
        (∀ q A Y, R q A Y → Reads q A Y (f q)) ∧
        IsOpen O ∧
        ContinuousOn (fun z : X => (⟨z.proj, f z.proj z.snd⟩ : X)) U ∧
        ContinuousOn (fun z : X => (⟨z.proj, (f z.proj).symm z.snd⟩ : X)) U := by
  intro K disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P X op χ T Reads R g O U hR
  have centers (a : P) (A : E.Fiber a ≃ₗᵢ[ℂ] SU2Model)
      (Y : Matrix2) (ha : R a A Y) :
      Y ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      ∃ (D : Set (Model 4)) (M : Model 4 → Matrix2),
        IsOpen D ∧ χ a a ∈ D ∧ D ⊆ (χ a).target ∧
        (∀ z ∈ D, (χ a).symm z ∈ (T a).baseSet) ∧ ContinuousOn M D ∧
        (∀ᵐ z ∂(volume : Measure (Model 4)).restrict D,
          let q := (χ a).symm z
          ∀ h : q ∈ (T a).baseSet, Reads q (J.unitaryFrame a q h) (M z) (g q)) ∧
        (∀ h : a ∈ (T a).baseSet, ∀ f, Reads a A Y f ↔
          Reads a (J.unitaryFrame a a h) (M (χ a a)) f) := by
    obtain ⟨hy, D, M, hd, hc, ht, hb, hm, hae, he, _⟩ := hR a A Y ha
    exact ⟨hy, D, M, hd, hc, ht, hb, hm, hae, he⟩
  obtain ⟨f, hherm, hdet, hreads⟩ :=
    a_continuous_ordinary_reading_of_the_same_almost_everywhere_action_fixes_every_prescribed_value_at_its_center
      S R g centers
  refine ⟨f, hherm, hdet, hreads, ?_⟩
  let p : X → P := fun z => z.proj
  have hp : Continuous p := FiberBundle.continuous_proj SU2Model E.Fiber
  let F : X → X := fun z => ⟨z.proj, f z.proj z.snd⟩
  let H : X → X := fun z => ⟨z.proj, (f z.proj).symm z.snd⟩
  apply glue_two_actions p hp O F H
  intro a ha
  obtain ⟨A, Y, hAY⟩ := ha
  obtain ⟨_, D, M, hd, hc, _, hb, hm, _, _, hpatch⟩ := hR a A Y hAY
  let W := (χ a).source ∩ (χ a) ⁻¹' D
  let N : P → Matrix2 := M ∘ (χ a)
  have hχ : ContinuousOn (χ a) (χ a).source := continuousOn_extChartAt a
  have hsource : IsOpen (χ a).source := isOpen_extChartAt_source a
  have haχ : a ∈ (χ a).source := mem_extChartAt_source a
  obtain ⟨hw, haw, hn⟩ : IsOpen W ∧ a ∈ W ∧ ContinuousOn N W :=
    pullback_matrix a (χ a).source (χ a) D M hsource haχ hχ hd hc hm
  let C := fun (q : P) (Z : Matrix2) =>
    q ∈ (T a).baseSet ∧ q ∈ O ∧
    Z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
    ∀ h : q ∈ (T a).baseSet, Reads q (J.unitaryFrame a q h) Z (f q)
  have hC : ∀ z ∈ D, C ((χ a).symm z) (M z) := by
    intro z hz
    let q := (χ a).symm z
    obtain ⟨hsu, B, Z, hBZ, he⟩ := hpatch z hz
    have hq : q ∈ O := ⟨B, Z, hBZ⟩
    refine ⟨hb z hz, hq, hsu, ?_⟩
    intro h
    exact (he h (f q)).mp (hreads q B Z hBZ)
  have hrecovered : ∀ q ∈ W, C q (N q) :=
    pullback_reading (χ a).source (χ a) (χ a).symm D M C
      (fun _ hq => (χ a).left_inv hq) hC
  have hbase : W ⊆ (T a).baseSet := fun q hq => (hrecovered q hq).1
  have hcovered : W ⊆ O := fun q hq => (hrecovered q hq).2.1
  have hspecial : ∀ q ∈ W, N q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    fun q hq => (hrecovered q hq).2.2.1
  have hframe : ∀ q, ∀ hq : q ∈ W,
      Reads q (J.unitaryFrame a q (hbase hq)) (N q) (f q) :=
    fun q hq => (hrecovered q hq).2.2.2 (hbase hq)
  refine ⟨W, hw, haw, hcovered, ?_⟩
  exact a_continuous_special_unitary_matrix_in_one_ordinary_adjoint_window_gives_two_continuous_fiber_actions
    S a W N f hw hbase hn hspecial hframe

end KnotHolonomy.ProofExecution20261113.OriginalCoherentOrdinaryGermsGiveBothContinuousActionsOnTheCoveredOpenSet
