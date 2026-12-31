import Pro002V004.EndTimeSplit20261204V001.U01ActualScalarJetBounds
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy

/- Uncompiled EndTime split candidate; canonical source SHA cc0ddebea1a8eb09c2c57bbd113f91508bdb5865497fb62d546e33cb498ba9d4.
   Literal body lines 255--470; declarations and proofs below are unchanged. -/
noncomputable section
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold BigOperators
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
open Pro002V004.OriginalEndActualScalarJetBounds
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

open private scalar_jets_pullback from
  KnotHolonomy.ProofExecution20261113.OriginalASDCompactBodyWeightHasAllItsNormalizedPhysicalJetBounds
open private end_strip_reference_point deep_end_strip_cutoff_value_eq_its_reference from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy

namespace Pro002V004.OriginalEndScalarStripGeometry
universe u v

/-- The bound is transported through the actual metric differential. The
original scalar jets are read on all unit physical vectors, so no chosen
preferred frame is required to be smooth. -/
theorem same_actual_scalar_jet_unit_bound_is_preserved_by_a_local_metric_isometry
    {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    (g : SmoothMetric (n := 4) M) (phi psi : M → ℝ)
    (hphi : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ phi)
    (hpsi : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ psi)
    (f : M → M) (U : Set M) (hU : IsOpen U)
    (hf : ∀ q ∈ U, ContMDiffAt (𝓡 4) (𝓡 4) ∞ f q)
    (hMetric : ∀ q ∈ U, ∀ v w : TangentSpace (𝓡 4) q,
      g.tensor q v w = g.tensor (f q)
        (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q w))
    (hValue : EqOn psi (phi ∘ f) U)
    (j : ℕ) (q : M) (hq : q ∈ U) (D : ℝ)
    (hBound : ∀ v : Fin (CovariantSobolev.tensorRank 0 j) → TangentSpace (𝓡 4) q,
      (∀ i, g.tensor q (v i) (v i) ≤ 1) →
      ‖originalRealScalarJet g psi hpsi j q v‖ ≤ D) :
    ∀ v : Fin (CovariantSobolev.tensorRank 0 j) → TangentSpace (𝓡 4) (f q),
      (∀ i, g.tensor (f q) (v i) (v i) ≤ 1) →
      ‖originalRealScalarJet g phi hphi j (f q) v‖ ≤ D := by
  classical
  have hInv (x : M) (hx : x ∈ U) :
      (mfderiv (𝓡 4) (𝓡 4) f x).IsInvertible :=
    original_native_metric_isometry_invertible g g x (f x)
      (mfderiv (𝓡 4) (𝓡 4) f x) (hMetric x hx)
  obtain ⟨L,hL⟩ := hInv q hq
  intro v hv
  let v0 := fun i => L.symm (v i)
  have hVectors (i : Fin (CovariantSobolev.tensorRank 0 j)) :
      mfderiv (𝓡 4) (𝓡 4) f q (v0 i) = v i := by
    rw [← hL]
    exact L.apply_symm_apply (v i)
  have hUnit (i : Fin (CovariantSobolev.tensorRank 0 j)) :
      g.tensor q (v0 i) (v0 i) ≤ 1 := by
    rw [hMetric q hq,hVectors]
    exact hv i
  have hJet := scalar_jets_pullback g g f U hU hf hInv hMetric
    phi hphi psi hpsi hValue j q hq v0
  have hTuple : (fun i => mfderiv (𝓡 4) (𝓡 4) f q (v0 i)) = v :=
    funext hVectors
  rw [hTuple] at hJet
  rw [← hJet]
  exact hBound v0 hUnit

/-- Every literal physical strip cutoff has one bound at each order before
the strip index is chosen. Only the first three physical compact strips are
estimated separately. All later strips use the same reference cutoff and
the original whole-end time isometry. -/
theorem same_literal_physical_strip_family_has_uniform_original_scalar_jet_bounds
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let Time := ↥Completion.PositiveTime
    let cut := fun t : ℝ => Real.sin ((Real.pi/2)*Real.smoothTransition (t-2))
    let step := fun t : ℝ => Real.smoothTransition (2*(t-3/2))
    let c := fun (p : Fin 2) (n : ℕ) (t : ℝ) =>
      cut t ^ (p.val+1) * (step (t-(n:ℝ))-step (t-(n+1:ℕ)))
    ∀ (side : Bool) (power : Fin 2)
      (region : Set P) (hOpen : IsOpen region),
      (∀ q : P, q ∈ region ↔
        ∃ (z : ImmersedCobordism.UnitS3 × Time)
          (hz : ASDGeometry.openEndMap (d := disk) side z ∉
            Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G side z hz = q) →
    ∀ (w : ℕ → Completion.Ambient disk → ℝ)
      (hw : ∀ n, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => w n q.val)),
      (∀ n q, 0 ≤ w n q ∧ w n q ≤ 1) →
      (∀ (n : ℕ) (s : Completion.Surface disk),
        ∃ F : Model 4 → ℝ,
          ContDiffOn ℝ ∞ F (ASDGeometry.uniformizingSource G nu (S.atlas.charts s).chart) ∧
          (∀ z : ASDAdjoint.OffAxisSource nu (S.atlas.charts s).chart,
            F z.val = w n (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z).val) ∧
          ∀ z ∈ ASDGeometry.uniformizingSource G nu (S.atlas.charts s).chart, 0 ≤ F z) →
      (∀ n (z : ImmersedCobordism.UnitS3 × Time),
        w n (ASDGeometry.openEndMap (d := disk) side z) = c power n z.2.val) →
      (∀ (n : ℕ), IsCompact ((ASDGeometry.openEndMap (d := disk) side) ''
        {z : ImmersedCobordism.UnitS3 × Time | z.2.val ∈ Set.Icc (3/2+(n:ℝ)) (3+n)})) →
      (∀ (n : ℕ) q, q ∉ (ASDGeometry.openEndMap (d := disk) side) ''
        {z : ImmersedCobordism.UnitS3 × Time | z.2.val ∈ Set.Icc (3/2+(n:ℝ)) (3+n)} →
          w n q = 0) →
    ∀ j : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ (n : ℕ) (q : P),
      ∀ v : Fin (CovariantSobolev.tensorRank 0 j) → TangentSpace (𝓡 4) q,
        (∀ i, S.metricData.metric.tensor q (v i) (v i) ≤ 1) →
        ‖originalRealScalarJet S.metricData.metric (fun q : P => w n q.val)
          (hw n) j q v‖ ≤ D := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  intro Time cut step c side power region hOpen hRegion w hw hRange hLift hValue hCompact hZero j
  let phi := fun n (q : P) => w n q.val
  let A := fun n : ℕ => (ASDGeometry.openEndMap (d := disk) side) ''
    {z : ImmersedCobordism.UnitS3 × Time | z.2.val ∈ Set.Icc (3/2+(n:ℝ)) (3+n)}
  have hFinite : ∀ i : Fin 3, ∃ D : ℝ, 0 < D ∧
      ∀ (q : P), q.val ∈ originalCompletionCompactBody disk 5 →
      ∀ v : Fin (CovariantSobolev.tensorRank 0 j) → TangentSpace (𝓡 4) q,
        (∀ l, S.metricData.metric.tensor q (v l) (v l) ≤ 1) →
        ‖originalRealScalarJet S.metricData.metric (phi i.val) (hw i.val) j q v‖ ≤ D := by
    intro i
    exact same_bounded_nonnegative_actual_atlas_scalar_has_all_body_jet_bounds
      S hGeom (phi i.val) (hw i.val) (fun q => hRange i.val q.val) (hLift i.val) 5 j
  choose D hD hFiniteBound using hFinite
  let C := 1 + ∑ i : Fin 3, D i
  have hC : 0 < C := by
    dsimp [C]
    linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => (hD i).le)]
  have hDC (i : Fin 3) : D i ≤ C := by
    have := Finset.single_le_sum (fun l (_ : l ∈ Finset.univ) => (hD l).le)
      (Finset.mem_univ i)
    dsimp [C]
    linarith
  refine ⟨C,hC,?_⟩
  intro n q v hv
  by_cases hqA : q.val ∈ A n
  · obtain ⟨z,hzBounds,hzVal⟩ := hqA
    have hz : ASDGeometry.openEndMap (d := disk) side z ∉
        Set.range (Completion.surfaceMap disk) := by
      rw [hzVal]
      exact q.property
    have hq : ASDGeometry.endPoint G side z hz = q := Subtype.ext hzVal
    by_cases hn : n < 2
    · have hHeight : q.val ∈ originalCompletionCompactBody disk 5 := by
        rw [← hq]
        apply original_actual_endPoint_mem_compact_body_of_time_le G side z hz 5
        have hnReal : (n:ℝ) < 2 := by exact_mod_cast hn
        linarith [hzBounds.2]
      exact (hFiniteBound ⟨n,by omega⟩ q hHeight v hv).trans (hDC _)
    · have hn : 2 ≤ n := by omega
      obtain ⟨z0,hz0,ht0,hShift⟩ := end_strip_reference_point G side n hn z hz hzBounds.1
      let shift : ℝ := (n-2:ℕ)
      have hShiftNonneg : 0 ≤ shift := Nat.cast_nonneg _
      let q0 := ASDGeometry.endPoint G side z0 hz0
      have hq0 : q0 ∈ region := (hRegion q0).2 ⟨z0,hz0,ht0,rfl⟩
      have hTime : z0.2.val + shift = z.2.val := by
        have h := congrArg (fun z : ImmersedCobordism.UnitS3 × Time => z.2.val) hShift
        exact h
      have hShiftReal : shift = (n:ℝ)-2 := by
        dsimp [shift]
        rw [Nat.cast_sub hn]
        norm_num
      have hq0Height : q0.val ∈ originalCompletionCompactBody disk 5 := by
        apply original_actual_endPoint_mem_compact_body_of_time_le G side z0 hz0 5
        rw [hShiftReal] at hTime
        linarith [hzBounds.2]
      obtain ⟨f,hSource,hMaps,hSmooth,hSmoothInv,hMetric,hForward,hBackward⟩ :=
        original_actual_whole_end_has_smooth_partial_time_isometry G nu S.metricData
          hGeom.metric side region hOpen hRegion z0 hz0 shift hShiftNonneg
      have hFq : f q0 = q := by
        rw [hForward z0 ht0 hz0]
        apply Subtype.ext
        change ASDGeometry.openEndMap (d := disk) side
          (originalCylinderTimeShift shift hShiftNonneg z0) = q.val
        rw [hShift]
        exact hzVal
      have hSmoothAt (x : P) (hx : x ∈ region) :
          ContMDiffAt (𝓡 4) (𝓡 4) ∞ f x := by
        have hxSource : x ∈ f.source := hSource.symm ▸ hx
        exact (hSmooth x hxSource).contMDiffAt (f.open_source.mem_nhds hxSource)
      have hScalarValue : EqOn (phi 2) ((phi n) ∘ f) region := by
        intro x hx
        obtain ⟨z1,hz1,ht1,hx1⟩ := (hRegion x).1 hx
        subst x
        rw [Function.comp_apply,hForward z1 ht1 hz1]
        exact (deep_end_strip_cutoff_value_eq_its_reference side power w hValue n hn
          z1 (originalCylinderTimeShift shift hShiftNonneg z1) rfl).symm
      have hAt : ∀ vv : Fin (CovariantSobolev.tensorRank 0 j) → TangentSpace (𝓡 4) (f q0),
          (∀ i, S.metricData.metric.tensor (f q0) (vv i) (vv i) ≤ 1) →
          ‖originalRealScalarJet S.metricData.metric (phi n) (hw n) j (f q0) vv‖ ≤ D 2 :=
        same_actual_scalar_jet_unit_bound_is_preserved_by_a_local_metric_isometry
          S.metricData.metric (phi n) (phi 2) (hw n) (hw 2) f region hOpen hSmoothAt
          hMetric hScalarValue j q0 hq0 (D 2) (hFiniteBound 2 q0 hq0Height)
      rw [hFq] at hAt
      exact (hAt v hv).trans (hDC 2)
  · have hClosed : IsClosed {x : P | x.val ∈ A n} :=
      (hCompact n).isClosed.preimage continuous_subtype_val
    have hZeroJet := same_original_real_scalar_jets_vanish_off_closed_support
      S.metricData.metric (phi n) (hw n) {x : P | x.val ∈ A n} hClosed
      (fun x hx => hZero n x.val hx) j q hqA v
    rw [hZeroJet,norm_zero]
    exact hC.le

end Pro002V004.OriginalEndScalarStripGeometry
end

