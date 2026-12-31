import KnotHolonomy.ProofExecution20261113.OriginalTheSameConjugatedDeckActsOnEverySmallRegularPhysicalWindow
import KnotHolonomy.ProofExecution20261113.OriginalSmallCenteredChartsKeepTheirActualDeckDomains

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators Matrix

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 24000
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 950000
set_option synthInstance.maxSize 8100

open KnotHolonomy.Analysis.SU2AngularConnection
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck)

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameScaledCenterPreservesTheAxisAndTheActualRegularDomain

universe u

private theorem axis_iff_fixed (ν : ℕ) (hν : 1 < ν) (x : Model 4) :
    ASDGeometry.normalProjection x = 0 ↔ ∀ k : ℤ, integerDeck ν k x = x := by
  let _ : NeZero ν := ⟨(Nat.zero_lt_of_lt hν).ne'⟩
  let _ : Fact (1 < ν) := ⟨hν⟩
  obtain ⟨r, hr, _, hfix, hsep⟩ :=
    OriginalSmallCenteredChartsKeepTheirActualDeckDomains.the_actual_local_radius_separates_the_original_off_axis_deck_windows
      ν x 1 one_pos
  refine ⟨hfix, ?_⟩
  intro hall
  by_contra hne
  -- Use disjoint windows, without any formula for a generator of the action.
  let orbit := fun γ : ZMod ν => integerDeck ν (Int.ofNat γ.val) x
  have hdisj : Disjoint (Metric.closedBall (orbit 0) r)
      (Metric.closedBall (orbit 1) r) := (hsep hne).1 0 1 zero_ne_one
  have hmem (γ : ZMod ν) :
      x ∈ Metric.closedBall (integerDeck ν (Int.ofNat γ.val) x) r := by
    rw [hall]
    exact Metric.mem_closedBall_self hr.le
  have hzero : x ∈ Metric.closedBall (orbit 0) r := hmem 0
  have hone : x ∈ Metric.closedBall (orbit 1) r := hmem 1
  exact Set.disjoint_left.mp hdisj hzero hone

private theorem linear_axis_iff (ν : ℕ) (hν : 1 < ν)
    (P : Model 4 ≃L[ℝ] Model 4)
    (hcomm : ∀ k z, P (integerDeck ν k z) = integerDeck ν k (P z))
    (z : Model 4) :
    ASDGeometry.normalProjection (P z) = 0 ↔ ASDGeometry.normalProjection z = 0 := by
  rw [axis_iff_fixed ν hν (P z), axis_iff_fixed ν hν z]
  constructor
  · intro h k
    apply P.injective
    exact (hcomm k z).trans (h k)
  · intro h k
    rw [← hcomm, h k]

private theorem translated_axis_iff (ν : ℕ) (hν : 1 < ν)
    (c : Model 4) (hc : ASDGeometry.normalProjection c = 0)
    (P : Model 4 ≃L[ℝ] Model 4)
    (hcomm : ∀ k z, P (integerDeck ν k z) = integerDeck ν k (P z))
    (α : Model 4 ≃ₜ Model 4) (ha : α = actualAffineCoordinateEquiv c P)
    (z : Model 4) :
    ASDGeometry.normalProjection (α z) = 0 ↔ ASDGeometry.normalProjection z = 0 := by
  rw [ha, actualAffineCoordinateEquiv_apply, map_add, hc, zero_add]
  exact linear_axis_iff ν hν P hcomm z

private theorem scaled_linear_part (c : Model 4)
    (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ) (ht : 0 < t)
    (α : Model 4 ≃ₜ Model 4) (ha : ∀ z, α z = L (L.symm c + t • z)) :
    ∃ P : Model 4 ≃L[ℝ] Model 4,
      (∀ z, P z = t • L z) ∧ α = actualAffineCoordinateEquiv c P ∧
      (∀ z, HasFDerivAt α P.toContinuousLinearMap z) ∧
      (∀ a j : Fin 4, (P (S4StereographicMetric.basis j)).ofLp a =
        t * (L (S4StereographicMetric.basis j)).ofLp a) := by
  let scale : Model 4 ≃L[ℝ] Model 4 :=
    (LinearEquiv.smulOfNeZero ℝ (Model 4) t ht.ne').toContinuousLinearEquiv
  let P := scale.trans L
  have hP (z : Model 4) : P z = t • L z := map_smul L t z
  have heq : α = actualAffineCoordinateEquiv c P := by
    apply Homeomorph.ext
    intro z
    rw [ha, map_add, L.apply_symm_apply, map_smul, actualAffineCoordinateEquiv_apply, hP]
  refine ⟨P, hP, heq, ?_, ?_⟩
  · intro z
    rw [heq]
    exact P.toContinuousLinearMap.hasFDerivAt.const_add c
  · intro a j
    exact congrArg (fun v : Model 4 => v.ofLp a) (hP (S4StereographicMetric.basis j))

private theorem centered_deck_linear_part (n : ℕ)
    (c : Model 4) (P : Model 4 ≃L[ℝ] Model 4)
    (α : Model 4 ≃ₜ Model 4) (ha : α = actualAffineCoordinateEquiv c P)
    (hd : ∀ k z, α (integerDeck n k z) = c + integerDeck n k (α z - c)) :
    ∀ k z, P (integerDeck n k z) = integerDeck n k (P z) := by
  intro k z
  have h := hd k z
  rw [ha, actualAffineCoordinateEquiv_apply, actualAffineCoordinateEquiv_apply,
    add_sub_cancel_left] at h
  exact add_left_cancel h

private theorem regular_domain_transport
    {A B : Type*} (i : A ⊕ B)
    (V D Z U : Set (Model 4)) (α : Model 4 ≃ₜ Model 4)
    (hvalid : ∀ z ∈ U, α z ∈ V)
    (ho : ∀ a, i = .inl a → V ⊆ D)
    (hb : ∀ s, i = .inr s → D = V \ Z)
    (haxis : ∀ s, i = .inr s → ∀ z, α z ∈ Z ↔ z ∈ Z) :
    (∀ z ∈ U, α z ∈ D ↔ ((∃ a, i = .inl a) ∨ z ∉ Z)) ∧
    α '' (U \ Z) ⊆ D := by
  have hregular (z : Model 4) (hz : z ∈ U) :
      α z ∈ D ↔ ((∃ a, i = .inl a) ∨ z ∉ Z) := by
    cases i with
    | inl a =>
      have hmem := ho a rfl (hvalid z hz)
      exact ⟨fun _ => Or.inl ⟨a, rfl⟩, fun _ => hmem⟩
    | inr s =>
      rw [hb s rfl]
      constructor
      · intro h
        exact Or.inr fun hZ => h.2 ((haxis s rfl z).mpr hZ)
      · rintro (⟨a, ha⟩ | hn)
        · cases ha
        · exact ⟨hvalid z hz, fun hZ => hn ((haxis s rfl z).mp hZ)⟩
  refine ⟨hregular, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (hregular z hz.1).mpr (Or.inr hz.2)

theorem the_same_scaled_center_preserves_the_axis_and_the_actual_regular_domain :
    ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
        (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      let P₀ := ASDGeometry.Complement G
      letI := G.ambientT2
      letI := G.ambientCharts
      letI := G.ambientManifold
      letI := S.adjoint.fiberBundle
      letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      letI : MeasurableSpace P₀ := borel P₀
      ∀ (_hG : S.GeometryConditions), 1 < ν →
      ∀ (i : P₀ ⊕ Completion.Surface disk) (R : ℝ),
        let charts := fun s => S.atlas.charts s
        let X := fun a : P₀ => extChartAt (𝓡 4) a
        let T := fun a : P₀ => trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
        let ctr := fun j : P₀ ⊕ Completion.Surface disk => Sum.elim
          (fun a : P₀ => X a a)
          (fun s => (charts s).chart.chart.symm (Completion.surfaceMap disk s)) j
        let valid := fun j : P₀ ⊕ Completion.Surface disk => Sum.elim
          (fun a : P₀ => (X a).target ∩ ((X a).symm ⁻¹' (T a).baseSet))
          (fun s => ASDGeometry.uniformizingSource G ν (charts s).chart) j
        let c := ctr i
        let Ω := Metric.ball c R
        let D := Sum.elim (fun a : P₀ => (X a).target)
          (fun s => ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart) i
        let ord := fun j : P₀ ⊕ Completion.Surface disk => Sum.elim (fun _ => 1) (fun _ => ν) j
        let above := fun (j : P₀ ⊕ Completion.Surface disk) (z : Model 4) (q : P₀) =>
          Sum.elim (fun a : P₀ => (X a).symm z = q)
            (fun s => ∃ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart,
              ASDAdjoint.coverPoint ν (charts s).chart ⟨z, hz⟩ = q) j
        0 < R → Metric.closedBall c R ⊆ valid i →
        (∀ s, i = .inr s → ASDGeometry.normalProjection c = 0) →
        ∀ (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ), 0 < t →
        ∀ α : Model 4 ≃ₜ Model 4,
        (∀ z, α z = L (L.symm c + t • z)) →
        (∀ k z, α (integerDeck (ord i) k z) = c + integerDeck (ord i) k (α z - c)) →
        ∀ U : Set (Model 4), α '' U ⊆ Ω →
        let Z := {z : Model 4 | ASDGeometry.normalProjection z = 0}
        let e₄ := S4StereographicMetric.basis
        ∃ P : Model 4 ≃L[ℝ] Model 4,
          (∀ z, P z = t • L z) ∧
          α = actualAffineCoordinateEquiv c P ∧
          (∀ z, HasFDerivAt α P.toContinuousLinearMap z) ∧
          (∀ a j : Fin 4, (P (e₄ j)).ofLp a = t * (L (e₄ j)).ofLp a) ∧
          (∀ k z, P (integerDeck (ord i) k z) = integerDeck (ord i) k (P z)) ∧
          (∀ z ∈ U, α z ∈ valid i) ∧
          (∀ s, i = .inr s → ∀ z, α z ∈ Z ↔ z ∈ Z) ∧
          (∀ z ∈ U, α z ∈ D ↔ ((∃ a, i = .inl a) ∨ z ∉ Z)) ∧
          α '' (U \ Z) ⊆ D ∧
          (∀ z ∈ U \ Z, ∃ q : P₀, above i (α z) q) := by
  classical
  intro K disk ν omega S G P₀
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P₀ := borel P₀
  intro hG hν i R charts X T ctr valid c Ω D ord above hR hvalid hc
    L t ht α ha hd U hU Z e₄
  obtain ⟨P, hP, heq, hder, hentries⟩ := scaled_linear_part c L t ht α ha
  -- The same linear part gives the differential and the conjugacy on the cover.
  have hcomm := centered_deck_linear_part (ord i) c P α heq hd
  have hinside (z : Model 4) (hz : z ∈ U) : α z ∈ valid i := by
    have hball : α z ∈ Ω := hU ⟨z, hz, rfl⟩
    exact hvalid (Metric.ball_subset_closedBall hball)
  have haxis (s : Completion.Surface disk) (hi : i = .inr s) :
      ∀ z, α z ∈ Z ↔ z ∈ Z := by
    have hn : ord i = ν := congrArg ord hi
    have hcommν : ∀ k z, P (integerDeck ν k z) = integerDeck ν k (P z) := by
      rw [← hn]
      exact hcomm
    exact translated_axis_iff ν hν c (hc s hi) P hcommν α heq
  let domains := fun j : P₀ ⊕ Completion.Surface disk =>
    Sum.elim (fun a : P₀ => (X a).target)
      (fun s => ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart) j
  have ho (a : P₀) (hi : i = .inl a) : valid i ⊆ domains i := by
    rw [hi]
    intro y hy
    have hdom : y ∈ (X a).target ∩ ((X a).symm ⁻¹' (T a).baseSet) := hy
    exact hdom.1
  have hb (s : Completion.Surface disk) (hi : i = .inr s) :
      domains i = valid i \ Z := by
    have hK : Metric.closedBall (ctr i) R ⊆ valid i := hvalid
    rw [hi] at hK
    rw [hi]
    obtain ⟨hD, _⟩ :=
      OriginalTheSameConjugatedDeckActsOnEverySmallRegularPhysicalWindow.the_same_conjugated_deck_acts_on_every_small_regular_physical_window
        S hG s R (Nat.zero_lt_of_lt hν) hR hK
    exact hD
  -- Only a branched chart drops the fixed locus from its regular source.
  obtain ⟨hreg, himage⟩ := regular_domain_transport i (valid i) D Z U α
    hinside ho hb haxis
  have hasPoint (j : P₀ ⊕ Completion.Surface disk) (y : Model 4)
      (hy : y ∈ domains j) : ∃ q : P₀, above j y q := by
    cases j with
    | inl a =>
      exact ⟨(X a).symm y, rfl⟩
    | inr s =>
      let z : ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart := ⟨y, hy⟩
      refine ⟨ASDAdjoint.coverPoint ν (charts s).chart z, ?_⟩
      change ∃ hy' : y ∈ ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart,
        ASDAdjoint.coverPoint ν (charts s).chart ⟨y, hy'⟩ = ASDAdjoint.coverPoint ν (charts s).chart z
      exact ⟨hy, rfl⟩
  refine ⟨P, hP, heq, hder, hentries, hcomm, hinside, haxis, hreg, himage, ?_⟩
  intro z hz
  exact hasPoint i (α z) (himage ⟨z, hz, rfl⟩)

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
        (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      let P₀ := ASDGeometry.Complement G
      letI := G.ambientT2
      letI := G.ambientCharts
      letI := G.ambientManifold
      letI := S.adjoint.fiberBundle
      letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      letI : MeasurableSpace P₀ := borel P₀
      ∀ (_hG : S.GeometryConditions), 1 < ν →
      ∀ (i : P₀ ⊕ Completion.Surface disk) (R : ℝ),
        let charts := fun s => S.atlas.charts s
        let X := fun a : P₀ => extChartAt (𝓡 4) a
        let T := fun a : P₀ => trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
        let ctr := fun j : P₀ ⊕ Completion.Surface disk => Sum.elim
          (fun a : P₀ => X a a)
          (fun s => (charts s).chart.chart.symm (Completion.surfaceMap disk s)) j
        let valid := fun j : P₀ ⊕ Completion.Surface disk => Sum.elim
          (fun a : P₀ => (X a).target ∩ ((X a).symm ⁻¹' (T a).baseSet))
          (fun s => ASDGeometry.uniformizingSource G ν (charts s).chart) j
        let c := ctr i
        let Ω := Metric.ball c R
        let D := Sum.elim (fun a : P₀ => (X a).target)
          (fun s => ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart) i
        let ord := fun j : P₀ ⊕ Completion.Surface disk => Sum.elim (fun _ => 1) (fun _ => ν) j
        let above := fun (j : P₀ ⊕ Completion.Surface disk) (z : Model 4) (q : P₀) =>
          Sum.elim (fun a : P₀ => (X a).symm z = q)
            (fun s => ∃ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart,
              ASDAdjoint.coverPoint ν (charts s).chart ⟨z, hz⟩ = q) j
        0 < R → Metric.closedBall c R ⊆ valid i →
        (∀ s, i = .inr s → ASDGeometry.normalProjection c = 0) →
        ∀ (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ), 0 < t →
        ∀ α : Model 4 ≃ₜ Model 4,
        (∀ z, α z = L (L.symm c + t • z)) →
        (∀ k z, α (integerDeck (ord i) k z) = c + integerDeck (ord i) k (α z - c)) →
        ∀ U : Set (Model 4), α '' U ⊆ Ω →
        let Z := {z : Model 4 | ASDGeometry.normalProjection z = 0}
        let e₄ := S4StereographicMetric.basis
        ∃ P : Model 4 ≃L[ℝ] Model 4,
          (∀ z, P z = t • L z) ∧
          α = actualAffineCoordinateEquiv c P ∧
          (∀ z, HasFDerivAt α P.toContinuousLinearMap z) ∧
          (∀ a j : Fin 4, (P (e₄ j)).ofLp a = t * (L (e₄ j)).ofLp a) ∧
          (∀ k z, P (integerDeck (ord i) k z) = integerDeck (ord i) k (P z)) ∧
          (∀ z ∈ U, α z ∈ valid i) ∧
          (∀ s, i = .inr s → ∀ z, α z ∈ Z ↔ z ∈ Z) ∧
          (∀ z ∈ U, α z ∈ D ↔ ((∃ a, i = .inl a) ∨ z ∉ Z)) ∧
          α '' (U \ Z) ⊆ D ∧
          (∀ z ∈ U \ Z, ∃ q : P₀, above i (α z) q) := the_same_scaled_center_preserves_the_axis_and_the_actual_regular_domain.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameScaledCenterPreservesTheAxisAndTheActualRegularDomain
