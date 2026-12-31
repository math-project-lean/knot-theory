import KnotHolonomy.ProofExecution20261113.OriginalEveryCompatibleEndCoefficientSeesThatSameStrongRamp
import KnotHolonomy.ProofExecution20261113.OriginalTheSameCoreMapAndBothHighUnitRowsHaveOneFiberAction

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
open OriginalTheEndReadingIsOntoInTheSameUnitaryFrameAndEveryActualDirection
open private actual_open_end_ranges_disjoint from
  KnotHolonomy.ProofExecution20261113.OriginalASDHasItsActualSignedPhysicalEndCoordinates

namespace KnotHolonomy.ProofExecution20261113.OriginalPointwiseLinearGermsGlueOnEveryPhysicalWindowIncludingItsAxis

universe u

private theorem continuous_matrix_on_patch
    {D : Set V} {Z : V → Matrix2}
    (hZ : ∀ q ∈ D, StrongWithRowsAt 3 q (fun _ => Z)) :
    ContinuousOn Z D := by
  intro q hq
  obtain ⟨W, hw, hqw, hwZ⟩ := (hZ q hq).1
  exact ((hwZ 0).continuousOn.continuousAt (hw.mem_nhds hqw)).continuousWithinAt

private theorem agreement_on_overlap
    {O : Set V} {Good : V → Matrix2 → Prop}
    (hu : ∀ᵐ z ∂(volume : Measure V).restrict O,
      ∀ A B, Good z A → Good z B → A = B)
    {D T : Set V} (hd : IsOpen D) (hdO : D ⊆ O) (ht : IsOpen T)
    {Z Y : V → Matrix2}
    (hz : ∀ q ∈ D, StrongWithRowsAt 3 q (fun _ => Z))
    (hgz : ∀ q ∈ D, Good q (Z q))
    (hy : ∀ q ∈ T, StrongWithRowsAt 3 q (fun _ => Y))
    (hgy : ∀ q ∈ T, Good q (Y q)) :
    EqOn Z Y (D ∩ T) := by
  have hs : D ∩ T ⊆ O := fun _ hq => hdO hq.1
  have hopen := hd.inter ht
  have heq : Z =ᵐ[(volume : Measure V).restrict (D ∩ T)] Y := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hs hu,
      ae_restrict_mem hopen.measurableSet] with q huniq hq
    exact huniq (Z q) (Y q) (hgz q hq.1) (hgy q hq.2)
  exact Measure.eqOn_open_of_ae_eq heq hopen
    ((continuous_matrix_on_patch hz).mono inter_subset_left)
    ((continuous_matrix_on_patch hy).mono inter_subset_right)

private theorem glue_one_sample
    (O : Set V) (hb : O ⊆ Metric.ball (0 : V) 1)
    (Good : V → Matrix2 → Prop)
    (hu : ∀ᵐ z ∂(volume : Measure V).restrict O,
      ∀ A B, Good z A → Good z B → A = B)
    (hgerm : ∀ z ∈ O, ∃ D : Set V, IsOpen D ∧ z ∈ D ∧ D ⊆ O ∧
      ∃ Z : V → Matrix2, (∀ q ∈ D, StrongWithRowsAt 3 q (fun _ => Z)) ∧
        ∀ q ∈ D, Good q (Z q)) :
    ∃ Z : V → Matrix2, (∀ q ∈ O, StrongWithRowsAt 3 q (fun _ => Z)) ∧
      (∀ q ∈ O, Good q (Z q)) ∧
      ∀ D : Set V, IsOpen D → D ⊆ O → ∀ Y : V → Matrix2,
        (∀ q ∈ D, StrongWithRowsAt 3 q (fun _ => Y)) →
        (∀ q ∈ D, Good q (Y q)) → EqOn Z Y D := by
  have atPoint (z : V) :
      ∃ A : Matrix2, ∀ D : Set V, IsOpen D → z ∈ D → D ⊆ O →
        ∀ Y : V → Matrix2, (∀ q ∈ D, StrongWithRowsAt 3 q (fun _ => Y)) →
        (∀ q ∈ D, Good q (Y q)) → A = Y z := by
    by_cases hz : z ∈ O
    · obtain ⟨T, ht, hzt, htO, Z, hs, hg⟩ := hgerm z hz
      refine ⟨Z z, ?_⟩
      intro D hd hzd _ Y hy hgy
      exact agreement_on_overlap hu ht htO hd hs hg hy hgy ⟨hzt, hzd⟩
    · refine ⟨0, ?_⟩
      intro D _ hzd hdO
      exact (hz (hdO hzd)).elim
  let Z : V → Matrix2 := fun z => Classical.choose (atPoint z)
  have agree (D : Set V) (hd : IsOpen D) (hdO : D ⊆ O) (Y : V → Matrix2)
      (hy : ∀ q ∈ D, StrongWithRowsAt 3 q (fun _ => Y))
      (hgy : ∀ q ∈ D, Good q (Y q)) :
      EqOn Z Y D := by
    intro z hz
    exact Classical.choose_spec (atPoint z) D hd hz hdO Y hy hgy
  refine ⟨Z, ?_, ?_, agree⟩
  · intro z hz
    obtain ⟨D, hd, hzd, hdO, Y, hy, hgy⟩ := hgerm z hz
    have hsame := agree D hd hdO Y hy hgy
    refine (the_actual_classical_rows_keep_their_strong_order_under_sums_products_and_inverse_square_root
      3 z (hb hz)).1 (fun _ => Y) (fun _ => Z) (hy z hzd) ?_
    filter_upwards [hd.mem_nhds hzd] with q hq
    exact fun _ => (hsame hq).symm
  · intro z hz
    obtain ⟨D, hd, hzd, hdO, Y, hy, hgy⟩ := hgerm z hz
    rw [agree D hd hdO Y hy hgy hzd]
    exact hgy z hzd

theorem pointwise_linear_germs_glue_on_every_physical_window_including_its_axis :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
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
    ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2),
    ∀ O : Set V, IsOpen O → O ⊆ Metric.ball (0 : V) 1 →
    ∀ Rel : V → ∀ p : P, (E.Fiber p ≃ₗᵢ[ℂ] SU2Model) → Prop,
    (∀ᵐ z ∂(volume : Measure V).restrict O, ∃ p F, Rel z p F) →
    ∀ (aBase : ℕ) (w : Bool → ℕ → P → Quaternion ℝ),
    let Good := fun (j : ℕ) (z : V) (Z : Matrix2) =>
      ∀ p F, Rel z p F →
        ∃ e, p ∈ U e ∧ (aBase : ℝ) + 1 ≤ h p ∧
          ∀ s, ASDReference.endCoefficient E e p (F.symm (op Z (F s))) =
            op (ρ₀ (w e j p)) (ASDReference.endCoefficient E e p s)
    (∀ j, ∀ z ∈ O, ∃ D : Set V, IsOpen D ∧ z ∈ D ∧ D ⊆ O ∧
      ∃ Z : V → Matrix2, (∀ q ∈ D, StrongWithRowsAt 3 q (fun _ => Z)) ∧
        ∀ q ∈ D, Good j q (Z q)) →
    ∀ j, ∃ Z : V → Matrix2, (∀ q ∈ O, StrongWithRowsAt 3 q (fun _ => Z)) ∧
      (∀ q ∈ O, Good j q (Z q)) ∧
      ∀ D : Set V, IsOpen D → D ⊆ O → ∀ Y : V → Matrix2,
        (∀ q ∈ D, StrongWithRowsAt 3 q (fun _ => Y)) →
        (∀ q ∈ D, Good j q (Y q)) → EqOn Z Y D := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P E op h U hG ρ₀ O _ hb Rel hae aBase w Good hgerm j
  have separate (p : P) (hf : p ∈ U false) : p ∉ U true := by
    intro ht
    obtain ⟨z, _, hz⟩ := hf
    obtain ⟨w, _, hw⟩ := ht
    have hd : Disjoint (Set.range (ASDGeometry.openEndMap (d := disk) false))
        (Set.range (ASDGeometry.openEndMap (d := disk) true)) :=
      actual_open_end_ranges_disjoint disk
    have hz' : p.val ∈ Set.range (ASDGeometry.openEndMap (d := disk) false) := ⟨z, hz⟩
    exact Set.disjoint_left.mp hd hz' ⟨w, hw⟩
  have uniqueEnd (p : P) (e f : Bool) (he : p ∈ U e) (hf : p ∈ U f) : e = f := by
    cases e <;> cases f
    · rfl
    · exact (separate p he hf).elim
    · exact (separate p hf he).elim
    · rfl
  have frame (e : Bool) (p : P) (hp : p ∈ U e) :
      ∃ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, ∀ s, A s = ASDReference.endCoefficient E e p s := by
    obtain ⟨y, hy, he⟩ := hp
    have hoff : ASDGeometry.openEndMap (d := disk) e y ∉ Set.range (Completion.surfaceMap disk) := by
      rw [he]
      exact p.property
    have heq : ASDGeometry.endPoint G e y hoff = p := Subtype.ext he
    obtain ⟨A, hA, _⟩ :=
      (the_end_reading_is_onto_in_the_same_unitary_frame_and_every_actual_direction
        S hG e y hy hoff).2.2
    rw [← heq]
    exact ⟨A, hA⟩
  have uniqueMatrix (z : V) (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model)
      (hf : Rel z p F) (A B : Matrix2) (ha : Good j z A) (hb' : Good j z B) :
      A = B := by
    obtain ⟨e, he, _, hA⟩ := ha p F hf
    obtain ⟨f, hpf, _, hB⟩ := hb' p F hf
    have hef := uniqueEnd p e f he hpf
    subst f
    obtain ⟨T, hT⟩ := frame e p he
    apply op.injective
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨s, rfl⟩ := F.surjective v
    apply F.symm.injective
    apply T.injective
    rw [hT, hT]
    exact (hA s).trans (hB s).symm
  refine glue_one_sample O hb (Good j) ?_ (hgerm j)
  filter_upwards [hae] with z hz
  obtain ⟨p, F, hf⟩ := hz
  exact uniqueMatrix z p F hf

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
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
    ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2),
    ∀ O : Set V, IsOpen O → O ⊆ Metric.ball (0 : V) 1 →
    ∀ Rel : V → ∀ p : P, (E.Fiber p ≃ₗᵢ[ℂ] SU2Model) → Prop,
    (∀ᵐ z ∂(volume : Measure V).restrict O, ∃ p F, Rel z p F) →
    ∀ (aBase : ℕ) (w : Bool → ℕ → P → Quaternion ℝ),
    let Good := fun (j : ℕ) (z : V) (Z : Matrix2) =>
      ∀ p F, Rel z p F →
        ∃ e, p ∈ U e ∧ (aBase : ℝ) + 1 ≤ h p ∧
          ∀ s, ASDReference.endCoefficient E e p (F.symm (op Z (F s))) =
            op (ρ₀ (w e j p)) (ASDReference.endCoefficient E e p s)
    (∀ j, ∀ z ∈ O, ∃ D : Set V, IsOpen D ∧ z ∈ D ∧ D ⊆ O ∧
      ∃ Z : V → Matrix2, (∀ q ∈ D, StrongWithRowsAt 3 q (fun _ => Z)) ∧
        ∀ q ∈ D, Good j q (Z q)) →
    ∀ j, ∃ Z : V → Matrix2, (∀ q ∈ O, StrongWithRowsAt 3 q (fun _ => Z)) ∧
      (∀ q ∈ O, Good j q (Z q)) ∧
      ∀ D : Set V, IsOpen D → D ⊆ O → ∀ Y : V → Matrix2,
        (∀ q ∈ D, StrongWithRowsAt 3 q (fun _ => Y)) →
        (∀ q ∈ D, Good j q (Y q)) → EqOn Z Y D := pointwise_linear_germs_glue_on_every_physical_window_including_its_axis.{u}

end KnotHolonomy.ProofExecution20261113.OriginalPointwiseLinearGermsGlueOnEveryPhysicalWindowIncludingItsAxis
