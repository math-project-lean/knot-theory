import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence

noncomputable section
open Set Filter Function MeasureTheory ContinuousLinearMap
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open scoped Topology ContDiff ENNReal InnerProductSpace BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

open private wordGraph_mem bodyFc_apply wordFrequency emptyWord from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAdjointAndHigherBodyGraph

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryRestrictedPeriodicRead

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

abbrev OrdinaryWindowL2 (O : Set (Model 4)) :=
  Lp BodyValue 2 ((volume : Measure (Model 4)).restrict O)

/-- The exact compact-test first derivative identity on the same physical
window. All twelve components and all four directions are retained. -/
def ActualOrdinaryWindowWeak (O : Set (Model 4))
    (J : OrdinaryWindowL2 O) (D : Fin 4 → OrdinaryWindowL2 O) : Prop :=
  ∀ (i : Fin 4) (φ : Model 4 → BodyValue),
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      (∫ z : Model 4, inner ℝ (D i z) (φ z)
        ∂(volume : Measure (Model 4)).restrict O) =
      -(∫ z : Model 4, inner ℝ (J z)
        (fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ)))
        ∂(volume : Measure (Model 4)).restrict O)

def ordinaryWindowJets {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (O : Set (Model 4)) (J : X →L[ℝ] OrdinaryWindowL2 O)
    (D : Fin 4 → X →L[ℝ] OrdinaryWindowL2 O) :
    List (Fin 4) → X →L[ℝ] OrdinaryWindowL2 O
  | [] => J
  | i :: _ => D i

/-- Existing native source reads need no fresh native return. Their original
window weak equations and compact support put them in the pinned ordered
Fourier graph, with the same physical reader and exact measure scale. -/
theorem same_restricted_ordinary_weak_read_enters_the_original_periodic_graph
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (O K : Set (Model 4)) (hO : IsOpen O) (hOBox : O ⊆ physicalOpenBox)
    (hK : IsCompact K) (hKO : K ⊆ O)
    (J : X →L[ℝ] OrdinaryWindowL2 O)
    (D : Fin 4 → X →L[ℝ] OrdinaryWindowL2 O)
    (hw : ∀ x, ActualOrdinaryWindowWeak O (J x) (fun i => D i x))
    (hs : ∀ x, ∀ᵐ z ∂(volume : Measure (Model 4)).restrict O,
      z ∉ K → J x z = 0 ∧ ∀ i, D i x z = 0) :
    ∃ periodize : OrdinaryWindowL2 O →L[ℝ] PeriodicBodyL2,
    ∃ restrictBody : PeriodicBodyL2 →L[ℝ] OrdinaryWindowL2 O,
    ∃ B : X →L[ℝ] actualPeriodicBodyGraph 1,
      (∀ f, (fun z => periodize f z) =ᵐ[volume]
        fun z => O.indicator (fun q => f q) (physicalBoxRead z)) ∧
      (∀ u, (fun q => restrictBody u q) =ᵐ[(volume : Measure (Model 4)).restrict O]
        fun q => u (physicalToTorus q)) ∧
      restrictBody.comp periodize = ContinuousLinearMap.id ℝ _ ∧
      (∀ f, ‖periodize f‖ ^ 2 = ((2 * Real.pi) ^ 4)⁻¹ * ‖f‖ ^ 2) ∧
      (∀ x (a : BodyWords 1), (B x : PeriodicWordSpace 1).ofLp a =
        periodize (ordinaryWindowJets O J D (List.ofFn a.2) x)) ∧
      (∀ x, ‖B x‖ ^ 2 = ((2 * Real.pi) ^ 4)⁻¹ *
        ∑ a : BodyWords 1, ‖ordinaryWindowJets O J D (List.ofFn a.2) x‖ ^ 2) ∧
      (∀ x, restrictBody (actualPeriodicBodyValue 1 (B x)) = J x) := by
  classical
  have hS (r : ℕ) (z : PeriodicWordSpace r) : z ∈ actualPeriodicBodyGraph r ↔
      ∀ (a : BodyWords r) (i : Fin 3 × Fin 4) (k : Fin 4 → ℤ),
        UnitAddTorus.mFourierCoeff (fun t : PeriodicBodyTorus => ((z.ofLp a t).ofLp i : ℂ)) k =
          (∏ j : Fin a.1.val, Complex.I * (k (a.2 j) : ℂ)) *
            UnitAddTorus.mFourierCoeff
              (fun t : PeriodicBodyTorus => ((z.ofLp (emptyWord r) t).ofLp i : ℂ)) k := by
    simpa only [bodyFc_apply, wordFrequency] using wordGraph_mem r z
  have hBase :=
    FourTorusPhysicalChartScalingAndFourier.original_four_torus_physical_box_scaled_fourier_measure
  obtain ⟨periodize, restrictBody, hP, hR, hLeft, hNorm, hRight, hTransport⟩ :=
    OriginalASDBodyWeakJetsAreTheSamePeriodicFourierGraph.the_same_supported_body_weak_jets_and_periodic_fourier_graph_are_exactly_equivalent
      hBase.2.1 hBase.2.2.2.1 actualPeriodicBodyGraph hS O hO hOBox
  have hInput (x : X) : ∃ u : actualPeriodicBodyGraph 1,
      (∀ a : BodyWords 1, (u : PeriodicWordSpace 1).ofLp a =
        periodize (ordinaryWindowJets O J D (List.ofFn a.2) x)) ∧
      ‖u‖ ^ 2 = ((2 * Real.pi) ^ 4)⁻¹ *
        ∑ a : BodyWords 1, ‖ordinaryWindowJets O J D (List.ofFn a.2) x‖ ^ 2 := by
    apply (hTransport 1 K hK hKO).1 (fun word => ordinaryWindowJets O J D word x)
    · intro word i hword φ hφ hc hφO
      have hnil : word = [] := by
        cases word with
        | nil => rfl
        | cons a word =>
            simp only [List.length_cons] at hword
            omega
      subst word
      exact hw x i φ hφ hc hφO
    · intro word _
      cases word with
      | nil =>
          filter_upwards [hs x] with z hz
          exact fun hn => (hz hn).1
      | cons i word =>
          filter_upwards [hs x] with z hz
          exact fun hn => (hz hn).2 i
  let slots : X →L[ℝ] PeriodicWordSpace 1 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : BodyWords 1 => PeriodicBodyL2)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi (fun a => periodize.comp (ordinaryWindowJets O J D (List.ofFn a.2))))
  have hslots (x : X) (a : BodyWords 1) : (slots x).ofLp a =
      periodize (ordinaryWindowJets O J D (List.ofFn a.2) x) := rfl
  have hmem (x : X) : slots x ∈ actualPeriodicBodyGraph 1 := by
    obtain ⟨u, hu, _⟩ := hInput x
    have he : slots x = u.val := by
      apply WithLp.ofLp_injective 2
      funext a
      exact (hslots x a).trans (hu a).symm
    rw [he]
    exact u.property
  let B : X →L[ℝ] actualPeriodicBodyGraph 1 :=
    slots.codRestrict (actualPeriodicBodyGraph 1) hmem
  refine ⟨periodize, restrictBody, B, hP, hR, hLeft, hNorm, hslots, ?_, ?_⟩
  · intro x
    obtain ⟨u, hu, hn⟩ := hInput x
    have he : B x = u := by
      apply Subtype.ext
      apply WithLp.ofLp_injective 2
      funext a
      exact (hslots x a).trans (hu a).symm
    rw [he]
    exact hn
  · intro x
    have hz := hslots x (emptyWord 1)
    have he : List.ofFn (emptyWord 1).2 = [] := List.ofFn_zero
    change actualPeriodicBodyValue 1 (B x) =
      periodize (ordinaryWindowJets O J D (List.ofFn (emptyWord 1).2) x) at hz
    rw [he] at hz
    rw [hz]
    exact DFunLike.congr_fun hLeft (J x)

/-- The same supported physical reads enter the original Riesz graph used by
the primal estimate. No alternative graph or native source inverse is chosen. -/
theorem same_restricted_ordinary_read_enters_the_original_riesz_first_graph
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (O K : Set (Model 4)) (hO : IsOpen O) (hOBox : O ⊆ physicalOpenBox)
    (hK : IsCompact K) (hKO : K ⊆ O)
    (J : X →L[ℝ] OrdinaryWindowL2 O)
    (D : Fin 4 → X →L[ℝ] OrdinaryWindowL2 O)
    (hw : ∀ x, ActualOrdinaryWindowWeak O (J x) (fun i => D i x))
    (hs : ∀ x, ∀ᵐ z ∂(volume : Measure (Model 4)).restrict O,
      z ∉ K → J x z = 0 ∧ ∀ i, D i x z = 0) :
    ∃ periodize : OrdinaryWindowL2 O →L[ℝ] PeriodicBodyL2,
    ∃ restrictBody : PeriodicBodyL2 →L[ℝ] OrdinaryWindowL2 O,
    ∃ B : X →L[ℝ] actualRieszFirstBodyGraph,
      (∀ f, (fun z => periodize f z) =ᵐ[volume]
        fun z => O.indicator (fun q => f q) (physicalBoxRead z)) ∧
      (∀ u, (fun q => restrictBody u q) =ᵐ[(volume : Measure (Model 4)).restrict O]
        fun q => u (physicalToTorus q)) ∧
      restrictBody.comp periodize = ContinuousLinearMap.id ℝ _ ∧
      (∀ x, actualRieszFirstBodyValue (B x) = periodize (J x)) ∧
      (∀ x (i : Fin 4), (B x : ActualFirstBodySpace).ofLp (some i) = periodize (D i x)) ∧
      (∀ x, restrictBody (actualRieszFirstBodyValue (B x)) = J x) ∧
      (IsCompactOperator J → IsCompactOperator (actualRieszFirstBodyValue.comp B)) := by
  classical
  obtain ⟨P, R, Bw, hP, hR, hLeft, hScale, hSlots, hNorm, hReturn⟩ :=
    same_restricted_ordinary_weak_read_enters_the_original_periodic_graph
      O K hO hOBox hK hKO J D hw hs
  let B : X →L[ℝ] actualRieszFirstBodyGraph :=
    actualFirstBodyGraphEquiv.toContinuousLinearMap.comp Bw
  have hZero (x : X) : actualRieszFirstBodyValue (B x) = P (J x) := by
    change actualRieszFirstBodyValue (actualWordToFirstBody (Bw x)) = P (J x)
    rw [actualWordToFirstBody_zero]
    have h := hSlots x (emptyWord 1)
    have he : List.ofFn (emptyWord 1).2 = [] := List.ofFn_zero
    rw [he] at h
    exact h
  refine ⟨P, R, B, hP, hR, hLeft, hZero, ?_, ?_, ?_⟩
  · intro x i
    change (actualWordToFirstBody (Bw x) : ActualFirstBodySpace).ofLp (some i) = P (D i x)
    rw [actualWordToFirstBody_derivative]
    have h := hSlots x (actualBodyFirstWord i)
    have he : List.ofFn (actualBodyFirstWord i).2 = [i] := by
      rfl
    rw [he] at h
    exact h
  · intro x
    rw [hZero]
    exact DFunLike.congr_fun hLeft (J x)
  · intro hJ
    have he : actualRieszFirstBodyValue.comp B = P.comp J := by
      ext x : 1
      exact hZero x
    rw [he]
    exact hJ.clm_comp P

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryRestrictedPeriodicRead
