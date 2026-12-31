import KnotHolonomy.ProofExecution20261113.OriginalNativeCoverRowsIntertwineTheirActualDeckActions
import KnotHolonomy.ProofExecution20261113.OriginalASDNestedChartWindowsHaveTheirActualPhysicalMeasures
import KnotHolonomy.ProofExecution20261113.OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature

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
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm

open scoped Matrix Matrix.Norms.Elementwise Classical
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 21000
set_option maxHeartbeats 37000000
set_option synthInstance.maxHeartbeats 1500000
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (Ball ClosedBall)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (μ)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd the_original_adjoint_rows_read_the_same_unitary_matrix)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerLift)
open OriginalASDNormalUniformizerIsTheSameOpenDeckQuotient
open OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter
open private chart_actions read_same_section from
  KnotHolonomy.ProofExecution20261113.OriginalNativeCoverRowsIntertwineTheirActualDeckActions

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalizedPhysicalLiftsShareOneDeckComparisonForAllSamples

universe u

private theorem compare_ordered_pairs
    (U : ℕ → Model 4 → SU2) (y z : Model 4) (D : SU2)
    (h : ∀ n, U n y = D * U n z * D⁻¹) :
    ∀ m n, (U m y)⁻¹ * U n y = D * ((U m z)⁻¹ * U n z) * D⁻¹ := by
  intro m n
  have hinv : (U m y)⁻¹ = D * (U m z)⁻¹ * D⁻¹ := by
    calc
      (U m y)⁻¹ = (D * U m z * D⁻¹)⁻¹ := congrArg Inv.inv (h m)
      _ = (D⁻¹)⁻¹ * (D * U m z)⁻¹ := mul_inv_rev _ _
      _ = D * ((U m z)⁻¹ * D⁻¹) := by rw [inv_inv, mul_inv_rev]
      _ = D * (U m z)⁻¹ * D⁻¹ := (mul_assoc _ _ _).symm
  calc
    (U m y)⁻¹ * U n y =
        (D * (U m z)⁻¹ * D⁻¹) * (D * U n z * D⁻¹) := by
      rw [hinv, h n]
    _ = D * ((U m z)⁻¹ * U n z) * D⁻¹ := by
      simp only [mul_assoc, inv_mul_cancel_left]

private theorem matrix_of_isotropy
    (D : SU2) (A B : V) (h : A = actualAd D B) :
    matrixRead A = (D : Matrix2) * matrixRead B * star (D : Matrix2) := by
  have hleft : (↑(D⁻¹ : SU2) : Matrix2) * (D : Matrix2) = 1 := by
    change ((D⁻¹ * D : SU2) : Matrix2) = 1
    exact congrArg (fun U : SU2 => (U : Matrix2)) (inv_mul_cancel D)
  have hright : (D : Matrix2) * star (D : Matrix2) = 1 :=
    Unitary.mul_star_self_of_mem D.property.1
  have hinv : (↑(D⁻¹ : SU2) : Matrix2) = star (D : Matrix2) := by
    calc
      (↑(D⁻¹ : SU2) : Matrix2) =
          (↑(D⁻¹ : SU2) : Matrix2) * 1 := (mul_one _).symm
      _ = (↑(D⁻¹ : SU2) : Matrix2) * ((D : Matrix2) * star (D : Matrix2)) :=
        congrArg ((↑(D⁻¹ : SU2) : Matrix2) * ·) hright.symm
      _ = star (D : Matrix2) := by
        rw [← mul_assoc, hleft, one_mul]
  obtain ⟨_, _, _, _, hread⟩ :=
    the_original_adjoint_rows_read_the_same_unitary_matrix
  calc
    matrixRead A = matrixRead (actualAd D B) := congrArg matrixRead h
    _ = (D : Matrix2) * matrixRead B * (↑(D⁻¹ : SU2) : Matrix2) := hread D B
    _ = (D : Matrix2) * matrixRead B * star (D : Matrix2) := by rw [hinv]

private theorem physical_orbit_with_fixed_center
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (s : Completion.Surface disk)
    (hν : 0 < ν) (x w : Model 4) :
    let G := S.completion
    let C := S.atlas.charts s
    let c := C.chart.chart.symm (Completion.surfaceMap disk s)
    let Φ := ASDGeometry.uniformizingMap G ν C.chart
    let W := ASDGeometry.uniformizingSource G ν C.chart
    x ∈ W → w ∈ W → Φ w = Φ x →
      ∃ k : ℤ, w = integerDeck ν k x ∧ integerDeck ν k c = c := by
  intro G C c Φ W hx hw he
  let F := ASDGeometry.normalUniformizingCoordinates ν
  have hfx : F x ∈ C.chart.chart.source := hx
  have hfw : F w ∈ C.chart.chart.source := hw
  have hsame : C.chart.chart (F w) = C.chart.chart (F x) := he
  have heq : F w = F x :=
    C.chart.chart.injOn hfw hfx hsame
  have hquot :=
    the_actual_radius_preserving_normal_uniformizer_is_the_same_open_integer_deck_quotient
      ν hν
  have hfiber : F w = F x ↔ ∃ k : ℤ, w = ASDAdjoint.deckCoordinates ν k x :=
    hquot.2.2.2.1 x w
  obtain ⟨k, hk⟩ := hfiber.mp heq
  have hchart :=
    same_original_axis_chart_has_its_actual_finite_free_punctured_deck S s
  obtain ⟨Γ, _, _, hrepresentation, hcenter, _⟩ := hchart.2.2.2
  obtain ⟨g, hg, _⟩ := hrepresentation k
  have hfix : integerDeck ν k c = c := by
    calc
      integerDeck ν k c = g.val.1 c := (hg c).symm
      _ = c := (hcenter g).1
  exact ⟨k, hk, hfix⟩

private theorem pull_back_deck_word
    {ν : ℕ} (k : ℤ) (R : Model 4 ≃ₗᵢ[ℝ] Model 4)
    (hR : ∀ x, R x = integerDeck ν k x)
    (α : Model 4 ≃ₜ Model 4) (c y z : Model 4)
    (hfix : integerDeck ν k c = c)
    (hα : α (integerDeck ν k z) = c + integerDeck ν k (α z - c))
    (hphys : α y = integerDeck ν k (α z)) :
    y = integerDeck ν k z := by
  have hc : R c = c := (hR c).trans hfix
  have hlin : integerDeck ν k (α z - c) = integerDeck ν k (α z) - c := by
    calc
      integerDeck ν k (α z - c) = R (α z - c) := (hR _).symm
      _ = R (α z) - R c := map_sub R _ _
      _ = integerDeck ν k (α z) - c := by rw [hR (α z), hc]
  apply α.injective
  calc
    α y = integerDeck ν k (α z) := hphys
    _ = c + (integerDeck ν k (α z) - c) := by
      rw [add_comm c, sub_add_cancel]
    _ = c + integerDeck ν k (α z - c) := congrArg (c + ·) hlin.symm
    _ = α (integerDeck ν k z) := hα.symm

private theorem compare_off_axis_sections
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    {G : Completion.Geometry disk} {E : ASDSectors.FramedSU2Bundle.{u} disk G}
    (C : ASDAdjoint.OrbifoldChart E ν omega)
    (k : ℤ) (D : SU2)
    (hact : ∀ A : V, C.isotropy k A = actualAd D A)
    (x w : Model 4)
    (hx : x ∈ ASDGeometry.uniformizingSource G ν C.chart)
    (hw : w ∈ ASDGeometry.uniformizingSource G ν C.chart)
    (hoff : ASDGeometry.uniformizingMap G ν C.chart x ∉ range (Completion.surfaceMap disk))
    (he : ASDGeometry.uniformizingMap G ν C.chart w =
      ASDGeometry.uniformizingMap G ν C.chart x)
    (hdeck : w = integerDeck ν k x) :
    let obs := fun (v : ASDAdjoint.Section E) (a : Model 4) =>
      if h : a ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart then
        C.fiberIsometry ⟨a,h⟩ (v (ASDAdjoint.coverPoint ν C.chart ⟨a,h⟩)) else 0
    ∀ γ, matrixRead (obs γ w) =
      (D : Matrix2) * matrixRead (obs γ x) * star (D : Matrix2) := by
  intro obs γ
  let W := ASDAdjoint.OffAxisSource (G := G) ν C.chart
  have hx' : x ∈ W := ⟨hx, hoff⟩
  have hoffw : ASDGeometry.uniformizingMap G ν C.chart w ∉
      range (Completion.surfaceMap disk) := by
    rw [he]
    exact hoff
  have hw' : w ∈ W := ⟨hw, hoffw⟩
  let X : ↥W := ⟨x, hx'⟩
  let Y : ↥W := ⟨w, hw'⟩
  have hp : ASDAdjoint.coverPoint ν C.chart Y = ASDAdjoint.coverPoint ν C.chart X := by
    apply Subtype.ext
    exact he
  have hval : Y.val = integerDeck ν k X.val := hdeck
  have read (a : ↥W) :
      obs γ a.val = C.fiberIsometry a (γ (ASDAdjoint.coverPoint ν C.chart a)) :=
    dite_eq_left a.property
  apply matrix_of_isotropy
  calc
    obs γ w = C.fiberIsometry Y (γ (ASDAdjoint.coverPoint ν C.chart Y)) :=
      read Y
    _ = C.isotropy k (C.fiberIsometry X (γ (ASDAdjoint.coverPoint ν C.chart X))) :=
      read_same_section C k X Y hval hp γ
    _ = C.isotropy k (obs γ x) :=
      congrArg (fun A : V => C.isotropy k A) (read X).symm
    _ = actualAd D (obs γ x) := hact _

theorem any_two_actual_lifts_of_the_same_off_axis_point_differ_by_one_deck_word_in_the_section_and_all_gauges :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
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
    letI : MeasurableSpace P := borel _
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let valid := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let ord := fun i : I => Sum.elim (fun _ => 1) (fun _ => ν) i
    let ell := fun i : I => Sum.elim (fun _ => 0) (fun s => (C s).ell) i
    0 < ν →
    ∀ (i : I) (α : Model 4 ≃ₜ Model 4) (U : ℕ → Model 4 → SU2),
      let B := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
      α '' B ⊆ valid i →
      (∀ s, i = .inr s → ASDGeometry.normalProjection (ctr i) = 0) →
      (∀ (k : ℤ) z, α (integerDeck (ord i) k z) =
        ctr i + integerDeck (ord i) k (α z - ctr i)) →
      ∀ z ∈ B, proj i (α z) ∉ range (Completion.surfaceMap disk) →
        (∀ n (k : ℤ), U n (integerDeck (ord i) k z) =
          integerLift (ord i) (ell i) k * U n z * (integerLift (ord i) (ell i) k)⁻¹) →
        ∀ y ∈ B, proj i (α y) = proj i (α z) →
          ∃ D : SU2,
            (∀ γ, matrixRead (obs i γ (α y)) =
              (D : Matrix2) * matrixRead (obs i γ (α z)) * star (D : Matrix2)) ∧
            (∀ n, U n y = D * U n z * D⁻¹) ∧
            ∀ m n, (U m y)⁻¹ * U n y = D * ((U m z)⁻¹ * U n z) * D⁻¹ := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  letI : MeasurableSpace P := borel _
  intro I C χ T ctr proj obs valid ord ell
  intro hν i α U B hwindow _ hnormalize z hz hoff hU y hy he
  have hx : α z ∈ valid i := hwindow ⟨z, hz, rfl⟩
  have hw : α y ∈ valid i := hwindow ⟨y, hy, rfl⟩
  cases i with
  | inl a =>
    have hx' : α z ∈ (χ a).target := hx
    have hw' : α y ∈ (χ a).target := hw
    have hp : (χ a).symm (α y) = (χ a).symm (α z) := by
      apply Subtype.ext
      exact he
    have heq : α y = α z :=
      (χ a).symm.injOn hw' hx' hp
    have hyz : y = z := α.injective heq
    have hvalues : ∀ n, U n y = (1 : SU2) * U n z * (1 : SU2)⁻¹ := by
      intro n
      calc
        U n y = U n z := congrArg (U n) hyz
        _ = (1 : SU2) * U n z * (1 : SU2)⁻¹ := by
          rw [one_mul, inv_one, mul_one]
    refine ⟨1, ?_, hvalues, compare_ordered_pairs U y z 1 hvalues⟩
    intro γ
    change matrixRead (obs (.inl a) γ (α y)) =
      (1 : Matrix2) * matrixRead (obs (.inl a) γ (α z)) * star (1 : Matrix2)
    let A := matrixRead (obs (.inl a) γ (α z))
    have hid : (1 : Matrix2) * A * star (1 : Matrix2) = A := by
      rw [one_mul, star_one, mul_one]
    calc
      matrixRead (obs (.inl a) γ (α y)) = A :=
        congrArg (fun t => matrixRead (obs (.inl a) γ t)) heq
      _ = (1 : Matrix2) * A * star (1 : Matrix2) := hid.symm
  | inr s =>
    let c := (C s).chart.chart.symm (Completion.surfaceMap disk s)
    let Φ := ASDGeometry.uniformizingMap G ν (C s).chart
    let W := ASDGeometry.uniformizingSource G ν (C s).chart
    have hx' : α z ∈ W := hx
    have hw' : α y ∈ W := hw
    have hp : Φ (α y) = Φ (α z) := he
    have hbase : Φ (α z) ∉ range (Completion.surfaceMap disk) := hoff
    obtain ⟨k, hphysical, hfixed⟩ :=
      physical_orbit_with_fixed_center S s hν (α z) (α y) hx' hw' hp
    obtain ⟨⟨R, hR⟩, hact, _⟩ := chart_actions (C s) k
    have hnorm : α (integerDeck ν k z) =
        c + integerDeck ν k (α z - c) :=
      hnormalize k z
    have hword : y = integerDeck ν k z :=
      pull_back_deck_word k R hR α c y z hfixed hnorm hphysical
    let D := integerLift ν (C s).ell k
    have hvalues : ∀ n, U n y = D * U n z * D⁻¹ := by
      intro n
      calc
        U n y = U n (integerDeck ν k z) := congrArg (U n) hword
        _ = D * U n z * D⁻¹ := hU n k
    have hsections : ∀ γ, matrixRead (obs (.inr s) γ (α y)) =
        (D : Matrix2) * matrixRead (obs (.inr s) γ (α z)) * star (D : Matrix2) :=
      compare_off_axis_sections (C s) k D hact (α z) (α y)
        hx' hw' hbase hp hphysical
    have hpairs : ∀ m n,
        (U m y)⁻¹ * U n y = D * ((U m z)⁻¹ * U n z) * D⁻¹ :=
      compare_ordered_pairs U y z D hvalues
    exact ⟨D, hsections, hvalues, hpairs⟩

end KnotHolonomy.ProofExecution20261113.OriginalNormalizedPhysicalLiftsShareOneDeckComparisonForAllSamples
