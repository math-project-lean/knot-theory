import KnotHolonomy.ProofExecution20261113.OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalOrbifoldChangesSupplyTheirActualUnitaryAndAffineRows
import KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationCenteredNativeWeakRowsSupport
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import KnotHolonomy.ProofExecution20261113.OriginalASDOrbifoldOverlapCarriesItsActualFullEndTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (E4 V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead actualAd unitaryFrame the_original_adjoint_rows_read_the_same_unitary_matrix)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
set_option maxHeartbeats 23000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open ASDSectors (SU2Model)
open OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows.MeasureSupport
open AdjointTensorRealization CFCMetricReadout
open KnotHolonomy.Dots.Development.SingularAnalysis
open scoped Matrix Matrix.Norms.Elementwise
set_option maxHeartbeats 26000000
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover
open OriginalPhysicalOrbifoldChangesSupplyTheirActualUnitaryAndAffineRows
set_option maxRecDepth 22000
set_option maxHeartbeats 35000000

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoCenteredChartsHaveTheSameActualAffineShiftForTheWholeSequence

universe u

/- Smoothness only uses the two reference connections. The transition
   is differentiated on its open source before any restriction to W. -/
private theorem smooth_reference_difference
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    {G : Completion.Geometry disk} {E : ASDSectors.FramedSU2Bundle.{u} disk G}
    {C C' : ASDAdjoint.OrbifoldChart E ν omega}
    (F : ASDAdjoint.OrbifoldTransition E C C')
    (B B' : Model 4 → Model 4 →L[ℝ] V →L[ℝ] V)
    (L L' : (V →L[ℝ] V) →L[ℝ] V)
    (hB : ContDiffOn ℝ ∞ B (ASDGeometry.uniformizingSource G ν C.chart))
    (hB' : ContDiffOn ℝ ∞ B' (ASDGeometry.uniformizingSource G ν C'.chart)) :
    let e := S4StereographicMetric.basis
    let τ := fun z => (F.linear z).symm
    let P := fun (i j : Fin 4) z => (fderiv ℝ (fun y => F.change y) z (e i)).ofLp j
    ∀ i, ContDiffOn ℝ ∞ (fun z =>
      L (B z (e i)) - τ z (∑ j, P i j z • L' (B' (F.change z) (e j)))) F.change.source := by
  intro e τ P i
  let U := F.change.source
  let d := fderiv ℝ (fun y => F.change y)
  have hd : ContDiffOn ℝ ∞ d U :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen F.change.open_source).mp F.smooth).2
  have hdv : ContDiffOn ℝ ∞ (fun z => d z (e i)) U :=
    hd.clm_apply contDiffOn_const
  have hP (j : Fin 4) : ContDiffOn ℝ ∞ (P i j) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn hdv
  have hsource : ContDiffOn ℝ ∞ B U := hB.mono F.source_subset
  have htarget : ContDiffOn ℝ ∞ (fun z => B' (F.change z)) U :=
    hB'.comp F.smooth (fun _ hz => F.target_subset (F.change.map_source hz))
  have hfirst : ContDiffOn ℝ ∞ (fun z => L (B z (e i))) U :=
    L.contDiff.comp_contDiffOn (hsource.clm_apply contDiffOn_const)
  have hsecond (j : Fin 4) :
      ContDiffOn ℝ ∞ (fun z => L' (B' (F.change z) (e j))) U :=
    L'.contDiff.comp_contDiffOn (htarget.clm_apply contDiffOn_const)
  have hsum : ContDiffOn ℝ ∞
      (fun z => ∑ j, P i j z • L' (B' (F.change z) (e j))) U := by
    apply ContDiffOn.sum
    intro j _
    exact (hP j).smul (hsecond j)
  exact hfirst.sub (F.linear_inverse_smooth.clm_apply hsum)

/- Read the actual one-slot tensor at an off-axis point. Allow a
   different representative b with the same value at this one point. -/
private theorem read_at_physical_value
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (C : ASDAdjoint.OrbifoldChart E ν omega)
    (a b : ASDAdjoint.CovariantTensor E 1)
    (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart)
    (h : a (ASDAdjoint.coverPoint ν C.chart z) = b (ASDAdjoint.coverPoint ν C.chart z))
    (v : Model 4) :
    originalActualOffAxisCoverTensor E J C 1 a z.val ![v] =
      C.fiberIsometry z (b (ASDAdjoint.coverPoint ν C.chart z)
        ![ASDAdjoint.coverTangent ν C.chart z v]) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  have args : (fun l : Fin 1 => ASDAdjoint.coverTangent ν C.chart z (![v] l)) =
      ![ASDAdjoint.coverTangent ν C.chart z v] := by
    funext l
    have hl : l = 0 := Subsingleton.elim _ _
    subst l
    rfl
  have hv := original_actual_off_axis_cover_tensor_full_value E J C 1 a z ![v]
  rw [args, h] at hv
  exact hv

/- Choose the row witnesses once for the whole chart and replace just
   their reference parts by the zeroth witness. The physical tensors
   still represent their respective completed configurations. -/
private theorem rows_with_one_reference :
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
      letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
      let e := S4StereographicMetric.basis
      ∀ (hG : S.GeometryConditions) (s : Completion.Surface disk)
        (c : Model 4) (R : ℝ) (x : ℕ → S.Configuration)
        (A : ℕ → Fin 4 → Model 4 → V),
        let C := S.atlas.charts s
        let Ω := Metric.ball c R
        let U := ASDAdjoint.OffAxisSource (G := G) ν C.chart
        let realizes := fun (n : ℕ) (a : ASDAdjoint.CovariantTensor E 1) =>
          ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) (x n) a
        ASDGeometry.normalProjection c = 0 → 0 < R →
        Metric.closedBall c R ⊆ ASDGeometry.uniformizingSource G ν C.chart →
        (∀ n, ∃ (a : ASDAdjoint.CovariantTensor E 1)
          (B : Model 4 → Model 4 →L[ℝ] V →L[ℝ] V) (L : (V →L[ℝ] V) →L[ℝ] V),
          realizes n a ∧
          ASDAdjoint.CoverConnectionCondition E C J S.reference.val.val S.nativeAdjoint B ∧
          Function.LeftInverse L bracket ∧
          (∀ i z, z ∈ Ω → bracket (L (B z (e i))) = B z (e i)) ∧
          A n = fun i z => L (B z (e i)) + originalActualOffAxisCoverTensor E J C 1 a z ![e i]) →
        ∃ (a : ℕ → ASDAdjoint.CovariantTensor E 1)
          (B : Model 4 → Model 4 →L[ℝ] V →L[ℝ] V) (L : (V →L[ℝ] V) →L[ℝ] V),
          (∀ n, realizes n (a n)) ∧
          ASDAdjoint.CoverConnectionCondition E C J S.reference.val.val S.nativeAdjoint B ∧
          (∀ i z, z ∈ Ω → bracket (L (B z (e i))) = B z (e i)) ∧
          ∀ (z : ↥U), z.val ∈ Ω → ∀ n i, A n i z.val =
            L (B z.val (e i)) + originalActualOffAxisCoverTensor E J C 1 (a n) z.val ![e i] := by
  classical
  intro K disk ν omega S G
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro E J
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro e hG s c R x A C Ω U realizes hc hR hclosed hrows
  choose a B L h using hrows
  have href :=
    (the_same_completed_configuration_and_reference_determine_the_physical_cover_coefficients_almost_everywhere
      S hG s c R hc hR hclosed).1
  refine ⟨a,B 0,L 0,fun n => (h n).1,(h 0).2.1,(h 0).2.2.2.1,?_⟩
  intro z hz n i
  have hsame := (href (B 0) (B n) (L 0) (L n)
    (h 0).2.1 (h n).2.1 (h 0).2.2.1 (h n).2.2.2.1 z).2 hz i
  have hrow := (h n).2.2.2.2
  rw [hrow]
  exact congrArg (fun v => v + originalActualOffAxisCoverTensor E J C 1 (a n) z.val ![e i])
    hsame.symm

/- The event on the first chart is sufficient. Its witness gives the
   actual base point; the second chart will be evaluated over that same
   point by the transition. No image of a null set has to be compared. -/
private theorem simultaneous_values_on_the_source :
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
      letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
      ∀ (hG : S.GeometryConditions) (s : Completion.Surface disk)
        (c : Model 4) (R : ℝ) (x : ℕ → S.Configuration)
        (a a' : ℕ → ASDAdjoint.CovariantTensor E 1),
        let C := S.atlas.charts s
        let U := ASDAdjoint.OffAxisSource (G := G) ν C.chart
        let p := ASDAdjoint.coverPoint ν C.chart
        let realizes := fun (n : ℕ) (b : ASDAdjoint.CovariantTensor E 1) =>
          ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) (x n) b
        ASDGeometry.normalProjection c = 0 → 0 < R →
        Metric.closedBall c R ⊆ ASDGeometry.uniformizingSource G ν C.chart →
        (∀ n, realizes n (a n)) → (∀ n, realizes n (a' n)) →
        ∀ᵐ z ∂(volume : Measure (Model 4)).restrict (Metric.ball c R),
          ∃ hz : z ∈ U, ∀ n, a n (p ⟨z,hz⟩) = a' n (p ⟨z,hz⟩) := by
  intro K disk ν omega S G
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro E J
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro eG s c R x a a' C U p realizes hc hR hclosed ha ha'
  have hrep :=
    (the_same_completed_configuration_and_reference_determine_the_physical_cover_coefficients_almost_everywhere
      S eG s c R hc hR hclosed).2
  have heach (n : ℕ) : ∀ᵐ z ∂(volume : Measure (Model 4)).restrict (Metric.ball c R),
      ∃ hz : z ∈ U, a n (p ⟨z,hz⟩) = a' n (p ⟨z,hz⟩) :=
    (hrep (x n) (a n) (a' n) (ha n) (ha' n)).2
  filter_upwards [ae_all_iff.mpr heach] with z hz
  obtain ⟨hoff,_⟩ := hz 0
  refine ⟨hoff, ?_⟩
  intro n
  obtain ⟨_,hn⟩ := hz n
  exact hn

theorem one_smooth_reference_shift_and_the_same_physical_isometry_work_for_the_entire_sequence_on_each_overlap :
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
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    let e := S4StereographicMetric.basis
    ∀ (hG : S.GeometryConditions) (s t : Completion.Surface disk)
      (c c' : Model 4) (R R' : ℝ) (x : ℕ → S.Configuration)
      (A A' : ℕ → Fin 4 → Model 4 → V),
      let C := S.atlas.charts s
      let C' := S.atlas.charts t
      let Ω := Metric.ball c R
      let Ω' := Metric.ball c' R'
      let rows := fun (C₀ : ASDAdjoint.OrbifoldChart E ν omega) (Ω₀ : Set (Model 4))
        (A₀ : ℕ → Fin 4 → Model 4 → V) =>
      ∀ n, ∃ (a : ASDAdjoint.CovariantTensor E 1)
        (B : Model 4 → Model 4 →L[ℝ] V →L[ℝ] V) (L : (V →L[ℝ] V) →L[ℝ] V),
        ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) (x n) a ∧
        ASDAdjoint.CoverConnectionCondition E C₀ J S.reference.val.val S.nativeAdjoint B ∧
        Function.LeftInverse L bracket ∧
        (∀ i z, z ∈ Ω₀ → bracket (L (B z (e i))) = B z (e i)) ∧
        A₀ n = fun i z => L (B z (e i)) + originalActualOffAxisCoverTensor E J C₀ 1 a z ![e i]
      ASDGeometry.normalProjection c = 0 → 0 < R →
      Metric.closedBall c R ⊆ ASDGeometry.uniformizingSource G ν C.chart →
      ASDGeometry.normalProjection c' = 0 → 0 < R' →
      Metric.closedBall c' R' ⊆ ASDGeometry.uniformizingSource G ν C'.chart →
      rows C Ω A → rows C' Ω' A' →
      ∀ (F : ASDAdjoint.OrbifoldTransition E C C'),
        let τ := fun z => (F.linear z).symm
        let T := fun z => (τ z).toContinuousLinearEquiv.toContinuousLinearMap
        let P := fun (i j : Fin 4) z => (fderiv ℝ (fun y => F.change y) z (e i)).ofLp j
        ∃ r : Fin 4 → Model 4 → V, (∀ i, ContDiffOn ℝ ∞ (r i) F.change.source) ∧
          ∀ (W : Set (Model 4)), MeasurableSet W → W ⊆ Ω → W ⊆ F.change.source →
            F.change '' W ⊆ Ω' →
            ∀ᵐ z ∂(volume : Measure (Model 4)).restrict W,
              (∃ D : Matrix2, star D * D = 1 ∧ D * star D = 1 ∧
                ∀ a : V, matrixRead (τ z a) = D * matrixRead a * star D) ∧
              (∀ i a, (fderiv ℝ T z (e i)) a = bracket (τ z a) (r i z)) ∧
              ∀ n i, A n i z = τ z (∑ j, P i j z • A' n j (F.change z)) + r i z := by
  classical
  intro K disk ν omega S G
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro E J
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro e hG s t c c' R R' x A A' C C' Ω Ω' rows
  intro hc hR hclosed hc' hR' hclosed' hrows hrows' F τ T P
  obtain ⟨a,B,L,ha,hB,hrec,hA⟩ :=
    rows_with_one_reference S hG s c R x A hc hR hclosed hrows
  obtain ⟨a',B',L',ha',hB',hrec',hA'⟩ :=
    rows_with_one_reference S hG t c' R' x A' hc' hR' hclosed' hrows'
  let b := fun i z => L (B z (e i))
  let b' := fun j z => L' (B' z (e j))
  let r := fun i z => b i z - τ z (∑ j, P i j z • b' j (F.change z))
  have hsmooth : ∀ i, ContDiffOn ℝ ∞ (r i) F.change.source :=
    smooth_reference_difference F B B' L L' hB.1 hB'.1
  refine ⟨r,hsmooth,?_⟩
  intro W hW hΩ hsource htarget
  let U := ASDAdjoint.OffAxisSource (G := G) ν C.chart
  let p := ASDAdjoint.coverPoint ν C.chart
  have hvalues : ∀ᵐ z ∂(volume : Measure (Model 4)).restrict W,
      ∃ hz : z ∈ U, ∀ n, a n (p ⟨z,hz⟩) = a' n (p ⟨z,hz⟩) :=
    ae_mono (Measure.restrict_mono hΩ le_rfl)
      (simultaneous_values_on_the_source S hG s c R x a a' hc hR hclosed ha ha')
  filter_upwards [hvalues,ae_restrict_mem hW] with z hz hzW
  obtain ⟨hoff,hphysical⟩ := hz
  let y : ↥U := ⟨z,hoff⟩
  have hy : y.val ∈ F.change.source := hsource hzW
  have hyΩ : y.val ∈ Ω := hΩ hzW
  have hchange : F.change y.val ∈ Ω' := htarget ⟨z,hzW,rfl⟩
  obtain ⟨w,hw,_hbase,hunit,hframe⟩ :=
    the_actual_unitary_implements_the_inverse_frame_with_the_same_affine_difference_and_signed_derivative
      S C C' F B B' hB hB' y hy
  have hwΩ : w.val ∈ Ω' := hw.symm ▸ hchange
  let u := fun i => b i y.val
  let v := fun j => b' j (F.change y.val)
  have hu : ∀ i, bracket (u i) = B y.val (e i) :=
    fun i => hrec i y.val hyΩ
  have hv : ∀ j, bracket (v j) = B' w.val (e j) := by
    intro j
    rw [hw]
    exact hrec' j (F.change y.val) hchange
  obtain ⟨hderiv,haffine⟩ := hframe u v hu hv
  refine ⟨hunit,hderiv,?_⟩
  intro n i
  have hleft :
      A n i y.val =
        u i + C.fiberIsometry y (a' n (p y) ![ASDAdjoint.coverTangent ν C.chart y (e i)]) := by
    rw [hA y hyΩ n i]
    exact congrArg (fun q => u i + q)
      (read_at_physical_value E J C (a n) (a' n) y (hphysical n) (e i))
  have hright (j : Fin 4) :
      A' n j (F.change y.val) =
        v j + C'.fiberIsometry w (a' n (ASDAdjoint.coverPoint ν C'.chart w)
          ![ASDAdjoint.coverTangent ν C'.chart w (e j)]) := by
    have hreference : L' (B' w.val (e j)) = v j := by
      exact congrArg (fun t => L' (B' t (e j))) hw
    calc
      _ = A' n j w.val := congrArg (A' n j) hw.symm
      _ = _ := (hA' w hwΩ n j).trans (congrArg₂ (· + ·) hreference
        (read_at_physical_value E J C' (a' n) (a' n) w rfl (e j)))
  have hsum :
      (∑ j, P i j y.val • A' n j (F.change y.val)) =
      (∑ j, P i j y.val • (v j + C'.fiberIsometry w
        (a' n (ASDAdjoint.coverPoint ν C'.chart w)
          ![ASDAdjoint.coverTangent ν C'.chart w (e j)]))) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hright j]
  exact (hleft.trans (haffine (a' n) i)).trans
    (congrArg (fun q => τ y.val q + r i y.val) hsum.symm)

end KnotHolonomy.ProofExecution20261113.OriginalTwoCenteredChartsHaveTheSameActualAffineShiftForTheWholeSequence
