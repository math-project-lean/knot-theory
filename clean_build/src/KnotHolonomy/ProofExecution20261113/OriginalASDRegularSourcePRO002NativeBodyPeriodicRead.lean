import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodySupportAndWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDBodyWeakJetsAreTheSamePeriodicFourierGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAdjointAndHigherBodyGraph

noncomputable section
open Set Filter Function MeasureTheory ContinuousLinearMap
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodySupportAndWeakJets
open scoped Topology ContDiff ENNReal InnerProductSpace BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open private wordGraph wordGraph_mem wordGraph_closed wordRead wordRead_value
  wordRead_injective bodyFc bodyFc_apply wordFrequency emptyWord from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAdjointAndHigherBodyGraph

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyPeriodicRead

universe u v

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

abbrev PeriodicBodyTorus := UnitAddTorus (Fin 4)
abbrev PeriodicBodyL2 := Lp BodyValue 2 (volume : Measure PeriodicBodyTorus)
abbrev BodyWords (r : ℕ) := Σ k : Fin (r + 1), Fin k.val → Fin 4
abbrev PeriodicWordSpace (r : ℕ) := PiLp 2 (fun _ : BodyWords r => PeriodicBodyL2)

/-- This is the fixed parent's actual ordered Fourier graph, not a new graph
chosen to fit the source read. -/
abbrev actualPeriodicBodyGraph (r : ℕ) : Submodule ℝ (PeriodicWordSpace r) := wordGraph r

abbrev actualPeriodicBodyValue (r : ℕ) : actualPeriodicBodyGraph r →L[ℝ] PeriodicBodyL2 :=
  wordRead r

def physicalOpenBox : Set (Model 4) :=
  {x | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi}

def physicalBoxRead (z : PeriodicBodyTorus) : Model 4 :=
  WithLp.toLp 2 ((2 * Real.pi) • (UnitAddTorus.measurableEquivPiIoc
    (fun _ : Fin 4 => -(1 / 2 : ℝ)) z).1)

def physicalToTorus (x : Model 4) : PeriodicBodyTorus :=
  fun i => ((x.ofLp i / (2 * Real.pi) : ℝ) : UnitAddCircle)

/-- The exact fixed box reader and physical measure transport put the same
real full-rank weak first jets in the original periodic Fourier graph. -/
theorem same_supported_full_body_weak_jets_enter_the_original_periodic_graph
    (O : Set (Model 4)) (hO : IsOpen O) (hOBox : O ⊆ physicalOpenBox) :
    ∃ periodize : Lp BodyValue 2 ((volume : Measure (Model 4)).restrict O) →L[ℝ] PeriodicBodyL2,
    ∃ restrictBody : PeriodicBodyL2 →L[ℝ] Lp BodyValue 2 ((volume : Measure (Model 4)).restrict O),
      (∀ f, (fun z => periodize f z) =ᵐ[volume]
        fun z => O.indicator (fun q => f q) (physicalBoxRead z)) ∧
      (∀ u, (fun q => restrictBody u q) =ᵐ[(volume : Measure (Model 4)).restrict O]
        fun q => u (physicalToTorus q)) ∧
      restrictBody.comp periodize = ContinuousLinearMap.id ℝ _ ∧
      (∀ f, ‖periodize f‖ ^ 2 = ((2 * Real.pi) ^ 4)⁻¹ * ‖f‖ ^ 2) ∧
      ∀ (K : Set (Model 4)), IsCompact K → K ⊆ O →
      ∀ (J : Lp BodyValue 2 (volume : Measure (Model 4)))
        (D : Fin 4 → Lp BodyValue 2 (volume : Measure (Model 4))),
        FullBodyWeak J D →
        (∀ᵐ q ∂(volume : Measure (Model 4)), q ∉ K → J q = 0 ∧ ∀ i, D i q = 0) →
        ∃ u : actualPeriodicBodyGraph 1,
          (∀ a : BodyWords 1,
            (u : PeriodicWordSpace 1).ofLp a =
              periodize (firstBodyJets O J D (List.ofFn a.2))) ∧
          ‖u‖ ^ 2 = ((2 * Real.pi) ^ 4)⁻¹ *
            ∑ a : BodyWords 1, ‖firstBodyJets O J D (List.ofFn a.2)‖ ^ 2 := by
  classical
  have hS (r : ℕ) (z : PeriodicWordSpace r) : z ∈ actualPeriodicBodyGraph r ↔
      ∀ (a : BodyWords r) (i : Fin 3 × Fin 4) (k : Fin 4 → ℤ),
        UnitAddTorus.mFourierCoeff (fun t : PeriodicBodyTorus => ((z.ofLp a t).ofLp i : ℂ)) k =
          (∏ j : Fin a.1.val, Complex.I * (k (a.2 j) : ℂ)) *
            UnitAddTorus.mFourierCoeff
              (fun t : PeriodicBodyTorus => ((z.ofLp (emptyWord r) t).ofLp i : ℂ)) k := by
    simpa only [bodyFc_apply,wordFrequency] using wordGraph_mem r z
  have hBase :=
    FourTorusPhysicalChartScalingAndFourier.original_four_torus_physical_box_scaled_fourier_measure
  obtain ⟨periodize,restrictBody,hP,hR,hLeft,hNorm,hRight,hTransport⟩ :=
    OriginalASDBodyWeakJetsAreTheSamePeriodicFourierGraph.the_same_supported_body_weak_jets_and_periodic_fourier_graph_are_exactly_equivalent
      hBase.2.1 hBase.2.2.2.1 actualPeriodicBodyGraph hS O hO hOBox
  refine ⟨periodize,restrictBody,hP,hR,hLeft,hNorm,?_⟩
  intro K hK hKO J D hw hs
  have hj := same_full_body_reads_supply_the_exact_order_one_weak_jet_input O K J D hw hs
  exact (hTransport 1 K hK hKO).1 (firstBodyJets O J D) hj.1 (fun w _ => hj.2 w)

private def sourceJetRead {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (O : Set (Model 4))
    (J : X →L[ℝ] Lp BodyValue 2 (volume : Measure (Model 4)))
    (D : Fin 4 → X →L[ℝ] Lp BodyValue 2 (volume : Measure (Model 4))) :
    List (Fin 4) → X →L[ℝ] Lp BodyValue 2 ((volume : Measure (Model 4)).restrict O)
  | [] => (restrictBodyL2 O).comp J
  | i :: _ => (restrictBodyL2 O).comp (D i)

private theorem sourceJetRead_value {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (O : Set (Model 4))
    (J : X →L[ℝ] Lp BodyValue 2 (volume : Measure (Model 4)))
    (D : Fin 4 → X →L[ℝ] Lp BodyValue 2 (volume : Measure (Model 4)))
    (w : List (Fin 4)) (x : X) :
    sourceJetRead O J D w x = firstBodyJets O (J x) (fun i => D i x) w := by
  cases w <;> rfl

/-- The completed source read is a bounded map into the very same fixed
periodic graph. Every ordered slot, the physical return, and the norm scale
are exact. This does not assert native admission of an arbitrary inverse output. -/
theorem same_completed_full_body_read_is_bounded_into_the_original_periodic_graph
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (O K : Set (Model 4)) (hO : IsOpen O) (hOBox : O ⊆ physicalOpenBox)
    (hK : IsCompact K) (hKO : K ⊆ O)
    (J : X →L[ℝ] Lp BodyValue 2 (volume : Measure (Model 4)))
    (D : Fin 4 → X →L[ℝ] Lp BodyValue 2 (volume : Measure (Model 4)))
    (hw : ∀ x, FullBodyWeak (J x) (fun i => D i x))
    (hs : ∀ x, ∀ᵐ q ∂(volume : Measure (Model 4)), q ∉ K →
      J x q = 0 ∧ ∀ i, D i x q = 0) :
    ∃ periodize : Lp BodyValue 2 ((volume : Measure (Model 4)).restrict O) →L[ℝ] PeriodicBodyL2,
    ∃ restrictBody : PeriodicBodyL2 →L[ℝ] Lp BodyValue 2 ((volume : Measure (Model 4)).restrict O),
    ∃ B : X →L[ℝ] actualPeriodicBodyGraph 1,
      (∀ f, (fun z => periodize f z) =ᵐ[volume]
        fun z => O.indicator (fun q => f q) (physicalBoxRead z)) ∧
      (∀ u, (fun q => restrictBody u q) =ᵐ[(volume : Measure (Model 4)).restrict O]
        fun q => u (physicalToTorus q)) ∧
      restrictBody.comp periodize = ContinuousLinearMap.id ℝ _ ∧
      (∀ x (a : BodyWords 1),
        (B x : PeriodicWordSpace 1).ofLp a =
          periodize (firstBodyJets O (J x) (fun i => D i x) (List.ofFn a.2))) ∧
      (∀ x, ‖B x‖ ^ 2 = ((2 * Real.pi) ^ 4)⁻¹ *
        ∑ a : BodyWords 1, ‖firstBodyJets O (J x) (fun i => D i x) (List.ofFn a.2)‖ ^ 2) ∧
      (∀ x, restrictBody (actualPeriodicBodyValue 1 (B x)) = restrictBodyL2 O (J x)) := by
  classical
  obtain ⟨periodize,restrictBody,hP,hR,hLeft,hNorm,hTransport⟩ :=
    same_supported_full_body_weak_jets_enter_the_original_periodic_graph O hO hOBox
  let slots : X →L[ℝ] PeriodicWordSpace 1 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : BodyWords 1 => PeriodicBodyL2)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi (fun a => periodize.comp (sourceJetRead O J D (List.ofFn a.2))))
  have hslots (x : X) (a : BodyWords 1) :
      (slots x).ofLp a = periodize (firstBodyJets O (J x) (fun i => D i x) (List.ofFn a.2)) :=
    congrArg periodize (sourceJetRead_value O J D (List.ofFn a.2) x)
  have hmem (x : X) : slots x ∈ actualPeriodicBodyGraph 1 := by
    obtain ⟨u,hu,hn⟩ := hTransport K hK hKO (J x) (fun i => D i x) (hw x) (hs x)
    have he : slots x = u.val := by
      apply WithLp.ofLp_injective 2
      funext a
      exact (hslots x a).trans (hu a).symm
    rw [he]
    exact u.property
  let B : X →L[ℝ] actualPeriodicBodyGraph 1 := slots.codRestrict (actualPeriodicBodyGraph 1) hmem
  refine ⟨periodize,restrictBody,B,hP,hR,hLeft,hslots,?_,?_⟩
  · intro x
    obtain ⟨u,hu,hn⟩ := hTransport K hK hKO (J x) (fun i => D i x) (hw x) (hs x)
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
      periodize (firstBodyJets O (J x) (fun i => D i x) (List.ofFn (emptyWord 1).2)) at hz
    rw [he] at hz
    rw [hz]
    exact DFunLike.congr_fun hLeft (restrictBodyL2 O (J x))

/-- Direct original-source call: the actual full-axis cutoff, its native
completion, all twelve components, and the pinned periodic graph stay fixed. -/
theorem same_original_source_full_axis_cutoff_has_its_actual_periodic_graph_read
    {Knot : Representative} {disk : ImmersedDisk Knot} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (k : ℕ) (hk : 1 ≤ k)
    (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure k))
    (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure k)) =
      ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint k)
    (hGeom : S.GeometryConditions) (hP : Nonempty (ASDGeometry.Complement S.completion))
    (s : Completion.Surface disk) (L : Set (Model 4)) (hL : IsCompact L)
    (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] (IX : X ≃L[ℝ] SX)
    (χ : Model 4 → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχL : tsupport χ ⊆ L)
    (O : Set (Model 4)) (hO : IsOpen O) (hOBox : O ⊆ physicalOpenBox) (hLO : L ⊆ O) :
    ∃ J : X →L[ℝ] Lp BodyValue 2 (volume : Measure (Model 4)),
    ∃ D : Fin 4 → X →L[ℝ] Lp BodyValue 2 (volume : Measure (Model 4)),
    ∃ periodize : Lp BodyValue 2 ((volume : Measure (Model 4)).restrict O) →L[ℝ] PeriodicBodyL2,
    ∃ restrictBody : PeriodicBodyL2 →L[ℝ] Lp BodyValue 2 ((volume : Measure (Model 4)).restrict O),
    ∃ B : X →L[ℝ] actualPeriodicBodyGraph 1,
      IsCompactOperator (J : X → Lp BodyValue 2 (volume : Measure (Model 4))) ∧
      (∀ x, FullBodyWeak (J x) (fun i => D i x)) ∧
      (∀ f, (fun z => periodize f z) =ᵐ[volume]
        fun z => O.indicator (fun q => f q) (physicalBoxRead z)) ∧
      (∀ u, (fun q => restrictBody u q) =ᵐ[(volume : Measure (Model 4)).restrict O]
        fun q => u (physicalToTorus q)) ∧
      restrictBody.comp periodize = ContinuousLinearMap.id ℝ _ ∧
      (∀ x (a : BodyWords 1),
        (B x : PeriodicWordSpace 1).ofLp a =
          periodize (firstBodyJets O (J x) (fun i => D i x) (List.ofFn a.2))) ∧
      (∀ x, ‖B x‖ ^ 2 = ((2 * Real.pi) ^ 4)⁻¹ *
        ∑ a : BodyWords 1, ‖firstBodyJets O (J x) (fun i => D i x) (List.ofFn a.2)‖ ^ 2) ∧
      (∀ x, restrictBody (actualPeriodicBodyValue 1 (B x)) = restrictBodyL2 O (J x)) := by
  obtain ⟨J,D,hJ,hw,hs⟩ := same_original_body_source_has_full_supported_weak_reads
    S k hk SX hSX hGeom hP s L hL hLU X IX χ hχ hχL
  obtain ⟨P,R,B,hPv,hRv,hLeft,hSlots,hNorm,hReturn⟩ :=
    same_completed_full_body_read_is_bounded_into_the_original_periodic_graph
      O L hO hOBox hL hLO J D hw hs
  exact ⟨J,D,P,R,B,hJ,hw,hPv,hRv,hLeft,hSlots,hNorm,hReturn⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
