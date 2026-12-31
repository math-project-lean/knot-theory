import KnotHolonomy.ProofExecution20261113.OriginalASDIndexKeepsItsSameMeasuredBackground
import KnotHolonomy.ProofExecution20261113.OriginalASDZeroJetHasItsExactPhysicalRepresentative

noncomputable section
open Set Filter MeasureTheory Bundle Manifold
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped _root_.Topology Manifold ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDBackgroundHasItsUniqueActualClosedGraphIndex
universe u

def ExpectedOriginalASDBackgroundHasItsUniqueActualClosedGraphIndex : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let E := S.bundle
    let J := S.adjoint
    let g := S.metricData.metric
    let μ := S.measure
    let A := S.reference
    let D := S.nativeAdjoint
    let m := S.order
    let φ := S.weight
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    let X := ASDLinearization.SourceSpace μ m
    let Y := ASDLinearization.TargetSpace μ m
    ∀ a : S.Configuration,
      (∀ (r t : ASDAdjoint.CovariantTensor E 1)
        (P P' : Submodule ℝ X) (Q Q' : Submodule ℝ Y)
        (L : P →L[ℝ] Q) (L' : P' →L[ℝ] Q'),
        ASDLinearization.RepresentsBackground E J S.atlas g μ A D m a r →
        ASDLinearization.RepresentsBackground E J S.atlas g μ A D m a t →
        ASDLinearization.Realizes E J S.atlas g μ A D m φ r P Q L →
        ASDLinearization.Realizes E J S.atlas g μ A D m φ t P' Q' L' →
        P = P' ∧ Q = Q' ∧ HEq L L') ∧
      (∀ i j : ℤ, S.IndexRelation a i → S.IndexRelation a j → i = j) ∧
      ((∃! i : ℤ, S.IndexRelation a i) ↔
        ASDLinearization.CompletedFredholmGoal E J S.atlas g μ A D m φ a) ∧
      (∀ (r : ASDAdjoint.CovariantTensor E 1) (P : Submodule ℝ X) (Q : Submodule ℝ Y)
        (L : P →L[ℝ] Q),
        ASDLinearization.RepresentsBackground E J S.atlas g μ A D m a r →
        ASDLinearization.Realizes E J S.atlas g μ A D m φ r P Q L →
        L.IsFredholm →
        S.IndexRelation a L.index ∧
        ∀ i : ℤ, S.IndexRelation a i ↔ i = L.index)


/-- Equal ambient graphs over the same carriers determine the actual map and its index. -/
private theorem sameActualOperatorOfAmbientRange
    {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {P P' : Submodule ℝ X} {Q Q' : Submodule ℝ Y}
    (L : P →L[ℝ] Q) (L' : P' →L[ℝ] Q') (hP : P = P') (hQ : Q = Q')
    (hGraph : range (fun x : P => ((x : X), ((L x : Q) : Y))) =
      range (fun x : P' => ((x : X), ((L' x : Q') : Y)))) :
    HEq L L' ∧ L.index = L'.index := by
  subst P'
  subst Q'
  have hMap : L = L' := by
    apply ContinuousLinearMap.ext
    intro x
    have hx : ((x : X), ((L x : Q) : Y)) ∈ range (fun y : P => ((y : X), ((L' y : Q) : Y))) :=
      hGraph ▸ Set.mem_range_self x
    obtain ⟨y, hy⟩ := hx
    have hyx : y = x := Subtype.ext (congrArg Prod.fst hy)
    apply Subtype.ext
    simpa only [hyx] using (congrArg Prod.snd hy).symm
  exact ⟨heq_of_eq hMap, congrArg (fun T : P →L[ℝ] Q => T.index) hMap⟩

set_option Elab.async false in
private theorem uniqueActualGraphIndexOfActualSuppliers
    (hActualMeasured :
      OriginalASDIndexKeepsItsSameMeasuredBackground.ExpectedOriginalASDIndexKeepsItsSameMeasuredBackground.{u})
    (hActualPhysical :
      OriginalASDZeroJetHasItsExactPhysicalRepresentative.ExpectedOriginalASDZeroJetHasItsExactPhysicalRepresentative.{u}) :
    ExpectedOriginalASDBackgroundHasItsUniqueActualClosedGraphIndex.{u} := by
  intro K disk ν omega S
  dsimp only
  let G := S.completion
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let μ := S.measure
  let A := S.reference
  let D := S.nativeAdjoint
  let m := S.order
  let φ := S.weight
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  let X := ASDLinearization.SourceSpace μ m
  let Y := ASDLinearization.TargetSpace μ m
  intro a
  have hMeasured := hActualMeasured S
  have hPhysical := hActualPhysical S
  obtain ⟨s, hs, hRepUnique⟩ := hPhysical.2.1 a
  have hClosedRow := (hMeasured.2.1 m φ).2
  have hSame
      (r t : ASDAdjoint.CovariantTensor E 1) (P P' : Submodule ℝ X) (Q Q' : Submodule ℝ Y)
      (L : P →L[ℝ] Q) (L' : P' →L[ℝ] Q')
      (hr : ASDLinearization.RepresentsBackground E J S.atlas g μ A D m a r)
      (ht : ASDLinearization.RepresentsBackground E J S.atlas g μ A D m a t)
      (hL : ASDLinearization.Realizes E J S.atlas g μ A D m φ r P Q L)
      (hL' : ASDLinearization.Realizes E J S.atlas g μ A D m φ t P' Q' L') :
      P = P' ∧ Q = Q' ∧ HEq L L' ∧ L.index = L'.index := by
    have hP : P = P' := SetLike.coe_injective (hL.1.trans hL'.1.symm)
    have hQ : Q = Q' := SetLike.coe_injective (hL.2.1.trans hL'.2.1.symm)
    have hAE : ∀ᵐ q ∂μ, r q = t q := by
      filter_upwards [hRepUnique r hr, hRepUnique t ht] with q hrq htq
      exact hrq.symm.trans htq
    have hClosed := hClosedRow r t hAE
    have hGraph := hL.2.2.2.2.trans (hClosed.trans hL'.2.2.2.2.symm)
    exact ⟨hP, hQ, sameActualOperatorOfAmbientRange L L' hP hQ hGraph⟩
  have hIndexUnique (i j : ℤ) (hi : S.IndexRelation a i) (hj : S.IndexRelation a j) : i = j := by
    obtain ⟨P, Q, L, hL, _, hIndexL⟩ := hi.2 s hs
    obtain ⟨P', Q', L', hL', _, hIndexL'⟩ := hj.2 s hs
    have hEqual := (hSame s s P P' Q Q' L L' hs hs hL hL').2.2.2
    exact hIndexL.symm.trans (hEqual.trans hIndexL')
  refine ⟨?_, hIndexUnique, ?_, ?_⟩
  · intro r t P P' Q Q' L L' hr ht hL hL'
    have h := hSame r t P P' Q Q' L L' hr ht hL hL'
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · constructor
    · rintro ⟨i, hi, _⟩
      obtain ⟨P, Q, L, hL, hFredholm, _⟩ := hi.2 s hs
      have hFredholmTransport := (hMeasured.2.2 a s hs).1
      exact hFredholmTransport ⟨P, Q, L, hL, hFredholm⟩
    · intro hCompleted
      obtain ⟨P, Q, L, hL, hFredholm⟩ := hCompleted.2 s hs
      have hIndexTransport := (hMeasured.2.2 a s hs).2
      have hi : S.IndexRelation a L.index :=
        hIndexTransport L.index ⟨P, Q, L, hL, hFredholm, rfl⟩
      exact ⟨L.index, hi, fun i hj => hIndexUnique i L.index hj hi⟩
  · intro r P Q L hr hL hFredholm
    have hIndexTransport := (hMeasured.2.2 a r hr).2
    have hi : S.IndexRelation a L.index :=
      hIndexTransport L.index ⟨P, Q, L, hL, hFredholm, rfl⟩
    refine ⟨hi, fun i => ⟨fun hj => hIndexUnique i L.index hj hi, ?_⟩⟩
    intro hEq
    rw [hEq]
    exact hi

/-- The same completed background determines the actual graph realization and its index. -/
theorem the_original_asd_background_has_its_unique_actual_closed_graph_index :
    ExpectedOriginalASDBackgroundHasItsUniqueActualClosedGraphIndex.{u} :=
  uniqueActualGraphIndexOfActualSuppliers
    OriginalASDIndexKeepsItsSameMeasuredBackground.original_asd_index_keeps_its_same_measured_background.{u}
    OriginalASDZeroJetHasItsExactPhysicalRepresentative.the_original_asd_zero_jet_has_its_exact_physical_representative.{u}

end KnotHolonomy.ProofExecution20261113.OriginalASDBackgroundHasItsUniqueActualClosedGraphIndex
