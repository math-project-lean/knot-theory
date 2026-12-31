import KnotHolonomy.ProofExecution20261113.OriginalPointwiseLinearGermsGlueOnEveryPhysicalWindowIncludingItsAxis
import KnotHolonomy.ProofExecution20261113.OriginalTheUncutUnitRowForcesSpecialUnitarityOnTheWholeChosenWindow
import KnotHolonomy.ProofExecution20261113.OriginalOneSmallPhysicalWindowRetainsAllNormalizedLiftsAfterEveryFurtherRestriction
import KnotHolonomy.ProofExecution20261113.OriginalEveryActualOverlapTransportsTheNormalizedEndActionInAllFrames

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 176000
set_option maxHeartbeats 1060000000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 6000

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff Classical Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (V)
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open Function Bundle Manifold
open scoped Manifold BigOperators InnerProductSpace EuclideanSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration SingularAnalysis ManifoldConnections
open KnotHolonomy.FullContracts20261013 CovariantSobolev ASDSectors CobordismPerturbations
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalPointwiseLinearGermsGlueOnEveryPhysicalWindowIncludingItsAxis
open OriginalTheUncutUnitRowForcesSpecialUnitarityOnTheWholeChosenWindow

open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (ClosedBall)
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
set_option linter.style.haveILetI false

open KnotHolonomy.ProofExecution20261113.OriginalEveryActualOverlapTransportsTheNormalizedEndActionInAllFrames

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalLiftGluesTheEntireTargetSequenceWithItsRecoveredCoefficients

universe u

private theorem recover_coefficient (A d b Q : Matrix2)
    (hu : Q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (he : d + b * Q = Q * A) : b = (Q * A - d) * star Q := by
  have hx : Q * A - d = b * Q := by
    rw [← he, add_comm, add_sub_cancel_right]
  rw [hx, mul_assoc, Unitary.mul_star_self_of_mem hu.1, mul_one]

private theorem coefficient_acts (A d Q : Matrix2)
    (hu : Q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    d + (Q * A - d) * star Q * Q = Q * A := by
  rw [mul_assoc (Q*A-d), Unitary.star_mul_self_of_mem hu.1, mul_one]
  abel

/-- Use a single choice of the input A on the entire target window. The
coefficient itself is recovered after gluing the gauge with B5753M. -/
private theorem fixed_input_glues_all_the_late_rows
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let E := S.bundle
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let h := fun p : P => actualCompletedHeight disk p.val
    let U := fun e => nativeEndRegion G e
    S.GeometryConditions →
    ∀ (ρ : Quaternion ℝ →L[ℝ] Matrix2),
      (∀ q : Quaternion ℝ,
        ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) →
    ∀ ψ : Matrix2 →L[ℝ] Quaternion ℝ,
      (∀ A : Matrix2, ψ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    ∀ O : Set V, IsOpen O → O ⊆ Metric.ball (0 : V) 1 →
    ∀ (Base : V → P → Prop)
      (Frame : V → ∀ p : P, (E.Fiber p ≃ₗᵢ[ℂ] SU2Model) → Prop),
    let Rel := fun z p F => Base z p ∧ Frame z p F
    (∀ᵐ z ∂(volume : Measure V).restrict O, ∃ p F, Rel z p F) →
    ∀ (a : ℕ) (w : Bool → ℕ → P → Quaternion ℝ) (A : Fin 4 → ℕ → V → Matrix2),
      let W := fun e n p => ‖w e n p‖⁻¹ • w e n p
      let Actual := fun n z (Q : Matrix2) =>
        ∀ p, Base z p →
          ∃ e, p ∈ U e ∧ (a : ℝ)+1 ≤ h p ∧ 0 < ‖w e n p‖ ∧
          ∀ F, Frame z p F → ∀ s,
            ASDReference.endCoefficient E e p (F.symm (op Q (F s))) =
              op (ρ (W e n p)) (ASDReference.endCoefficient E e p s)
      let Patch := fun (D : Set V) (Z : ℕ → V → Matrix2) (c : Fin 4 → ℕ → V → Matrix2) =>
        (∀ n, ∀ x ∈ D, StrongWithRowsAt 3 x (fun _ => Z n)) ∧
        (∀ x ∈ D, ∀ i, StrongReadAt 3 x (c i)) ∧
        (∀ n, ∀ z ∈ D, ∀ i, fderiv ℝ (Z n) z (EuclideanSpace.single i (1 : ℝ)) +
          c i n z * Z n z = Z n z * A i n z) ∧
        (∀ n, ∀ z ∈ D, Actual n z (Z n z))
      (∀ x ∈ O, ∃ D : Set V, IsOpen D ∧ x ∈ D ∧ D ⊆ O ∧ ∃ Z c, Patch D Z c) →
      ∃ Z c, Patch O Z c := by
  intro G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P E op h U hG ρ hρ ψ hψ O ho hb Base Frame Rel hae a w A W Actual Patch hpatch
  let Good := fun n z (Q : Matrix2) =>
    ∀ p F, Rel z p F →
      ∃ e, p ∈ U e ∧ (a : ℝ) + 1 ≤ h p ∧
        ∀ s, ASDReference.endCoefficient E e p (F.symm (op Q (F s))) =
          op (ρ (W e n p)) (ASDReference.endCoefficient E e p s)
  have good {n z Q} (hQ : Actual n z Q) : Good n z Q := by
    intro p F hf
    obtain ⟨e, he, hh, _, hact⟩ := hQ p hf.1
    exact ⟨e, he, hh, hact F hf.2⟩
  have hgerm : ∀ n, ∀ x ∈ O, ∃ D : Set V, IsOpen D ∧ x ∈ D ∧ D ⊆ O ∧
      ∃ Y : V → Matrix2, (∀ z ∈ D, StrongWithRowsAt 3 z (fun _ => Y)) ∧
        ∀ z ∈ D, Good n z (Y z) := by
    intro n x hx
    obtain ⟨D, hd, hxd, hdo, Y, c, hy, _, _, ha⟩ := hpatch x hx
    exact ⟨D, hd, hxd, hdo, Y n, hy n, fun z hz => good (ha n z hz)⟩
  choose Z hZ _hgood hagree using
    pointwise_linear_germs_glue_on_every_physical_window_including_its_axis
      S hG ρ O ho hb Rel hae a W hgerm
  have eq {D Y c} (hd : IsOpen D) (hdo : D ⊆ O) (hp : Patch D Y c) (n : ℕ) :
      EqOn (Z n) (Y n) D :=
    hagree n D hd hdo (Y n) (hp.1 n) (fun z hz => good (hp.2.2.2 n z hz))
  have ha (n) (x) (hx : x ∈ O) : Actual n x (Z n x) := by
    obtain ⟨D, hd, hxd, hdo, Y, c, hp⟩ := hpatch x hx
    rw [eq hd hdo hp n hxd]
    exact hp.2.2.2 n x hxd
  have hu (n) : ∀ z ∈ O, Z n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    refine the_uncut_unit_row_forces_special_unitarity_on_the_whole_chosen_window
      S hG ρ hρ ψ hψ O ho hb (Z n) (hZ n) Rel hae a (fun e p => w e n p) ?_
    intro z hz p F hf
    obtain ⟨e, he, hh, hn, hact⟩ := ha n z hz p hf.1
    exact ⟨e, he, hh, hn, hact F hf.2⟩
  let C := fun i n z =>
    (Z n z * A i n z - fderiv ℝ (Z n) z (EuclideanSpace.single i (1 : ℝ))) * star (Z n z)
  refine ⟨Z, C, hZ, ?_, fun n z hz i => coefficient_acts _ _ _ (hu n z hz), ha⟩
  intro x hx i
  obtain ⟨D, hd, hxd, hdo, Y, c, hp⟩ := hpatch x hx
  refine (local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
    3 x (hb hx)).1 (c i) (C i) (hp.2.1 x hxd i) ?_
  filter_upwards [hd.mem_nhds hxd] with z hz
  intro n
  have hzy : Z n =ᶠ[𝓝 z] Y n := by
    filter_upwards [hd.mem_nhds hz] with y hy
    exact eq hd hdo hp n hy
  refine recover_coefficient (A i n z) (fderiv ℝ (Z n) z (EuclideanSpace.single i (1 : ℝ)))
    (c i n z) (Z n z) (hu n z (hdo hz)) ?_
  rw [hzy.fderiv_eq (𝕜 := ℝ), hzy.eq_of_nhds]
  exact hp.2.2.1 n z hz i

/-- One simultaneous compact-cut witness gives a lift in the actual
normalized open set. The ambient point need not be off the surface. -/
private theorem one_actual_lift.{v,w} {M : Type v} {X : Type w} [TopologicalSpace M] [TopologicalSpace X]
    (q : X → M) (V O : Set X) (D : Set M)
    (hcomp : ∀ Z : Set M, IsCompact Z → Z ⊆ D →
      let Z₀ := V ∩ q ⁻¹' Z
      IsCompact Z₀ ∧ q '' Z₀ = Z ∧ Z₀ ⊆ O)
    (p : M) (hp : p ∈ D) :
    ∃ z ∈ O, z ∈ V ∧ q z = p := by
  obtain ⟨_, hsurj, hsub⟩ :=
    hcomp {p} isCompact_singleton (Set.singleton_subset_iff.mpr hp)
  have ht : p ∈ q '' (V ∩ q ⁻¹' ({p} : Set M)) := by rw [hsurj]; exact Set.mem_singleton p
  obtain ⟨z,hz,he⟩ := ht
  exact ⟨z, hsub hz, hz.1, he⟩

/-- For use with B5779N at color = surface membership and the first
normalized chart j centered over the physical point base j.
In the raw application p := proj i (α z) and the color equality is rfl
after choosing the center over p. -/
private theorem one_sided_overlap_orientation
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let I := P ⊕ Completion.Surface disk
    let C := fun s => (S.atlas.charts s).chart
    let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
    let M := Completion.Ambient disk
    let X := Model 4
    let proj := fun i : I => Sum.elim (fun (a : P) (z : X) => ((extChartAt (𝓡 4) a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s)) i
    let color := fun p : M => if p ∈ Set.range (Completion.surfaceMap disk) then true else false
    ∀ (i j : I) (p : M) (z : X), proj i z = p → color p = color (base j) →
      ∀ a : P, i = .inl a → ∃ b : P, j = .inl b := by
  intro G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P I C base M X proj color i j p z he hc a ha
  subst i
  cases j with
  | inl b => exact ⟨b, rfl⟩
  | inr s =>
    have hp : p ∉ Set.range (Completion.surfaceMap disk) := by
      rw [← he]
      exact ((extChartAt (𝓡 4) a).symm z).property
    have hs : base (.inr s) ∈ Set.range (Completion.surfaceMap disk) := ⟨s, rfl⟩
    unfold color at hc
    rw [ite_eq_right hp, ite_eq_left hs] at hc
    cases hc

theorem one_physical_lift_glues_the_entire_target_sequence_with_its_recovered_coefficients :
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
    let Tr := fun a : P => trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (Tr a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Q := Metric.closedBall (0 : Model 4) (1/4 : ℝ)
    let e := S4StereographicMetric.basis
    let M := Completion.Ambient disk
    let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
    let color := fun p : M => if p ∈ Set.range (Completion.surfaceMap disk) then true else false
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (i j : I) (R R' : ℝ) (A B : ℕ → Fin 4 → Model 4 → ASDAdjoint.AdjointModel),
      SameOriginalChartRows S x i R A → SameOriginalChartRows S x j R' B →
    ∀ (L L' : Model 4 ≃L[ℝ] Model 4) (t t' : ℝ) (α β : Model 4 ≃ₜ Model 4),
    let A₀ := fun (n : ℕ) (i : Fin 4) z => t • ∑ k : Fin 4, (L (e i)).ofLp k • A n k (α z)
    let B₀ := fun (n : ℕ) (i : Fin 4) z => t' • ∑ k : Fin 4, (L' (e i)).ofLp k • B n k (β z)
    0 < t → 0 < t' →
    (∀ z, α z = L (L.symm (ctr i) + t • z)) →
    (∀ z, β z = L' (L'.symm (ctr j) + t' • z)) →
    α '' ClosedBall ⊆ Metric.ball (ctr i) R →
    β '' ClosedBall ⊆ Metric.ball (ctr j) R' →
    ∀ f g : ℕ → Fin 4 → Model 4 → ASDAdjoint.AdjointModel,
      (∀ n, (∀ k, ContinuousOn (f n k) Q) ∧
        ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Q, ∀ k, f n k z = A₀ n k z) →
      (∀ n, (∀ k, ContinuousOn (g n k) Q) ∧
        ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Q, ∀ k, g n k z = B₀ n k z) →
    ∀ (ρ : Quaternion ℝ →L[ℝ] Matrix2),
      (∀ q : Quaternion ℝ,
        ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) →
    ∀ ψ : Matrix2 →L[ℝ] Quaternion ℝ,
      (∀ A : Matrix2, ψ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    ∀ O T : Set (Model 4), IsOpen O → O ⊆ B₂ → IsOpen T → T ⊆ B₂ →
    (∃ z, color (proj i (α z)) = color (base j)) →
    (∀ z ∈ O, ∃ y ∈ T, proj i (α z) = proj j (β y)) →
    ∀ (Y : ℕ → Model 4 → Matrix2) (c : Fin 4 → ℕ → Model 4 → Matrix2),
      (∀ n, ∀ y ∈ T, StrongWithRowsAt 3 y (fun _ => Y n)) →
      (∀ y ∈ T, ∀ l, StrongReadAt 3 y (c l)) →
      (∀ n, ∀ y ∈ T, ∀ l, fderiv ℝ (Y n) y (EuclideanSpace.single l (1 : ℝ)) +
        c l n y * Y n y = Y n y * matrixRead (g n l y)) →
    ∀ (a : ℕ) (w : Bool → ℕ → P → Quaternion ℝ),
      let h := fun p : P => actualCompletedHeight disk p.val
      let U := fun e => nativeEndRegion G e
      let normW := fun e n p => ‖w e n p‖⁻¹ • w e n p
      let Actual := fun (l : I) (y : Model 4) (n : ℕ) (M : Matrix2) =>
        ∀ p : P, proj l y = p.val →
          ∃ e, p ∈ U e ∧ (a : ℝ)+1 ≤ h p ∧ 0 < ‖w e n p‖ ∧
          ∀ D : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame l y p D → ∀ s,
            ASDReference.endCoefficient E e p (D.symm (op M (D s))) =
              op (ρ (normW e n p)) (ASDReference.endCoefficient E e p s)
      (∀ n, ∀ y ∈ T, Actual j (β y) n (Y n y)) →
      ∃ (Z : ℕ → Model 4 → Matrix2) (d : Fin 4 → ℕ → Model 4 → Matrix2),
          (∀ n, ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Z n)) ∧
          (∀ z ∈ O, ∀ k, StrongReadAt 3 z (d k)) ∧
          (∀ n, ∀ z ∈ O, ∀ k, fderiv ℝ (Z n) z (EuclideanSpace.single k (1 : ℝ)) +
            d k n z * Z n z = Z n z * matrixRead (f n k z)) ∧
          (∀ n, ∀ z ∈ O, Actual i (α z) n (Z n z)) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro P
  let _ : MeasurableSpace P := borel _
  intro I C χ Tr ctr proj obs B₂ Frame
    op Q e M base color hG x i j R R' A B ha hb L L' t t' α β A₀ B₀ ht ht' hα hβ hball hball'
    f g hf hg ρ hρ ψ hψ
    O T ho hob htO htb hcolor hcover Y c hY hc hEq a w h U normW Actual hActual
  obtain ⟨z, hz⟩ := hcolor
  have hor : ∀ a : P, i = .inl a → ∃ b : P, j = .inl b :=
    one_sided_overlap_orientation S i j (proj i (α z)) (α z) rfl hz
  have localRows (x₀ : Model 4) (hx : x₀ ∈ O) :
      (∀ᵐ z ∂(volume : Measure (Model 4)).restrict O,
        ∃ p : P, ∃ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model,
          proj i (α z) = p.val ∧ Frame i (α z) p F) ∧
      ∃ D : Set (Model 4), IsOpen D ∧ x₀ ∈ D ∧ D ⊆ O ∧
        ∃ (Z : ℕ → Model 4 → Matrix2) (d : Fin 4 → ℕ → Model 4 → Matrix2),
          (∀ n, ∀ z ∈ D, StrongWithRowsAt 3 z (fun _ => Z n)) ∧
          (∀ z ∈ D, ∀ k, StrongReadAt 3 z (d k)) ∧
          (∀ n, ∀ z ∈ D, ∀ k, fderiv ℝ (Z n) z (EuclideanSpace.single k (1 : ℝ)) +
            d k n z * Z n z = Z n z * matrixRead (f n k z)) ∧
          (∀ n, ∀ z ∈ D, Actual i (α z) n (Z n z)) := by
    obtain ⟨y₀, hy, he⟩ := hcover x₀ hx
    obtain ⟨F, O', W, _, hx', ho', _, _, _, hae, d, hZ, hd, hrow, hact⟩ :=
      every_actual_overlap_transports_the_normalized_end_action_in_all_frames
        S hG x i j R R' A B ha hb hor L L' t t' α β ht ht' hα hβ hball hball'
        f g hf hg x₀ (hob hx) y₀ (htb hy) he T htO hy Y c hY hc hEq ρ a w hActual
    constructor
    · filter_upwards [hae O ho hob] with z₁ hz₁
      obtain ⟨p, hp, D, hD⟩ := hz₁
      exact ⟨p, D, hp, hD⟩
    · exact ⟨O ∩ O', ho.inter ho', ⟨hx, hx'⟩, inter_subset_left,
        fun n z₁ => W z₁ (Y n (F z₁)), d, fun n z₁ h₁ => hZ n z₁ h₁.2,
        fun z₁ h₁ => hd z₁ h₁.2, fun n z₁ h₁ => hrow n z₁ h₁.2,
        fun n z₁ h₁ => hact n z₁ h₁.2⟩
  have hb₁ : O ⊆ Metric.ball (0 : Model 4) 1 :=
    hob.trans (Metric.ball_subset_ball (by norm_num))
  refine fixed_input_glues_all_the_late_rows S hG ρ hρ ψ hψ O ho hb₁
    (fun z₁ p => proj i (α z₁) = p.val) (fun z₁ => Frame i (α z₁)) ?_
    a w (fun k n z₁ => matrixRead (f n k z₁)) (fun x₀ hx => (localRows x₀ hx).2)
  rcases O.eq_empty_or_nonempty with h₀ | ⟨x₀, hx⟩
  · simp [h₀]
  · exact (localRows x₀ hx).1

private theorem checkedExpected :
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
    let Tr := fun a : P => trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (Tr a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Q := Metric.closedBall (0 : Model 4) (1/4 : ℝ)
    let e := S4StereographicMetric.basis
    let M := Completion.Ambient disk
    let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
    let color := fun p : M => if p ∈ Set.range (Completion.surfaceMap disk) then true else false
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (i j : I) (R R' : ℝ) (A B : ℕ → Fin 4 → Model 4 → ASDAdjoint.AdjointModel),
      SameOriginalChartRows S x i R A → SameOriginalChartRows S x j R' B →
    ∀ (L L' : Model 4 ≃L[ℝ] Model 4) (t t' : ℝ) (α β : Model 4 ≃ₜ Model 4),
    let A₀ := fun (n : ℕ) (i : Fin 4) z => t • ∑ k : Fin 4, (L (e i)).ofLp k • A n k (α z)
    let B₀ := fun (n : ℕ) (i : Fin 4) z => t' • ∑ k : Fin 4, (L' (e i)).ofLp k • B n k (β z)
    0 < t → 0 < t' →
    (∀ z, α z = L (L.symm (ctr i) + t • z)) →
    (∀ z, β z = L' (L'.symm (ctr j) + t' • z)) →
    α '' ClosedBall ⊆ Metric.ball (ctr i) R →
    β '' ClosedBall ⊆ Metric.ball (ctr j) R' →
    ∀ f g : ℕ → Fin 4 → Model 4 → ASDAdjoint.AdjointModel,
      (∀ n, (∀ k, ContinuousOn (f n k) Q) ∧
        ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Q, ∀ k, f n k z = A₀ n k z) →
      (∀ n, (∀ k, ContinuousOn (g n k) Q) ∧
        ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Q, ∀ k, g n k z = B₀ n k z) →
    ∀ (ρ : Quaternion ℝ →L[ℝ] Matrix2),
      (∀ q : Quaternion ℝ,
        ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) →
    ∀ ψ : Matrix2 →L[ℝ] Quaternion ℝ,
      (∀ A : Matrix2, ψ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    ∀ O T : Set (Model 4), IsOpen O → O ⊆ B₂ → IsOpen T → T ⊆ B₂ →
    (∃ z, color (proj i (α z)) = color (base j)) →
    (∀ z ∈ O, ∃ y ∈ T, proj i (α z) = proj j (β y)) →
    ∀ (Y : ℕ → Model 4 → Matrix2) (c : Fin 4 → ℕ → Model 4 → Matrix2),
      (∀ n, ∀ y ∈ T, StrongWithRowsAt 3 y (fun _ => Y n)) →
      (∀ y ∈ T, ∀ l, StrongReadAt 3 y (c l)) →
      (∀ n, ∀ y ∈ T, ∀ l, fderiv ℝ (Y n) y (EuclideanSpace.single l (1 : ℝ)) +
        c l n y * Y n y = Y n y * matrixRead (g n l y)) →
    ∀ (a : ℕ) (w : Bool → ℕ → P → Quaternion ℝ),
      let h := fun p : P => actualCompletedHeight disk p.val
      let U := fun e => nativeEndRegion G e
      let normW := fun e n p => ‖w e n p‖⁻¹ • w e n p
      let Actual := fun (l : I) (y : Model 4) (n : ℕ) (M : Matrix2) =>
        ∀ p : P, proj l y = p.val →
          ∃ e, p ∈ U e ∧ (a : ℝ)+1 ≤ h p ∧ 0 < ‖w e n p‖ ∧
          ∀ D : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame l y p D → ∀ s,
            ASDReference.endCoefficient E e p (D.symm (op M (D s))) =
              op (ρ (normW e n p)) (ASDReference.endCoefficient E e p s)
      (∀ n, ∀ y ∈ T, Actual j (β y) n (Y n y)) →
      ∃ (Z : ℕ → Model 4 → Matrix2) (d : Fin 4 → ℕ → Model 4 → Matrix2),
          (∀ n, ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Z n)) ∧
          (∀ z ∈ O, ∀ k, StrongReadAt 3 z (d k)) ∧
          (∀ n, ∀ z ∈ O, ∀ k, fderiv ℝ (Z n) z (EuclideanSpace.single k (1 : ℝ)) +
            d k n z * Z n z = Z n z * matrixRead (f n k z)) ∧
          (∀ n, ∀ z ∈ O, Actual i (α z) n (Z n z)) := one_physical_lift_glues_the_entire_target_sequence_with_its_recovered_coefficients.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalLiftGluesTheEntireTargetSequenceWithItsRecoveredCoefficients
