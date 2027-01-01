import KnotHolonomy.ContractRevision20261020.NativeNormalCoverSections
import KnotHolonomy.ContractRevision20261021.ScalarNormalCoverBounds
import KnotHolonomy.ContractRevision20261021.ScalarMetricCoordinates

/-!
UNVERIFIED DRAFT. Finite-cover bounds on a compact subset of the ORIGINAL
ambient completion. The ordinary complement and the axis-inclusive full
normal covers are used separately and then glued. No compactness assertion
is made for an ambient compact set with its divisor deleted.

The abstract local-bound gluing lemma is immediately supplied below by the
actual normalized jets of each originally regular weight. Its local bound
premises are not new Raw fields or new 03.06 input conditions.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Topology
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.AmbientScalarCompactBounds
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverSections
open ScalarNativeJets ScalarMetricCoordinates ScalarNormalCoverBounds

theorem compact_bound_of_ambient_local_bounds
    {X Y : Type*} [TopologicalSpace Y] (embed : X → Y)
    (K : Set Y) (hK : IsCompact K) (N : X → ℝ)
    (hlocal : ∀ y ∈ K, ∃ (V : Set Y) (B : ℝ),
      IsOpen V ∧ y ∈ V ∧ 0 ≤ B ∧ ∀ x, embed x ∈ V → N x ≤ B) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, embed x ∈ K → N x ≤ B := by
  classical
  choose V C hVo hmem hC hbound using (fun y : K => hlocal y.val y.property)
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover V hVo (by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,hmem ⟨y,hy⟩⟩)
  refine ⟨∑ y ∈ s, C y,Finset.sum_nonneg (fun y _ => hC y),?_⟩
  intro x hx
  obtain ⟨y,hys,hy⟩ := mem_iUnion₂.mp (hs hx)
  exact (hbound y x hy).trans (Finset.single_le_sum (fun z _ => hC z) hys)

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

include hS in
/-- A compact full-cover preimage supplies a genuine open ambient
neighborhood bound, including every sheet over its off-axis points. -/
theorem actualNormalCover_ambient_pointwise_bound
    (N : ASDGeometry.Complement S.completion → ℝ)
    (s : Completion.Surface d)
    (hcover : ∀ (P : Set (Model 4)), IsCompact P →
      P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart →
      ∃ B : ℝ, 0 ≤ B ∧
        ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
          z.val ∈ P → N (coverPoint nu (S.atlas.charts s).chart z) ≤ B)
    (p : Completion.Ambient d) (hp : p ∈ (S.atlas.charts s).chart.chart.target) :
    ∃ (V : Set (Completion.Ambient d)) (B : ℝ),
      IsOpen V ∧ p ∈ V ∧ 0 ≤ B ∧
        ∀ q : ASDGeometry.Complement S.completion, q.val ∈ V → N q ≤ B := by
  let C := (S.atlas.charts s).chart
  let y := C.chart.symm p
  have hy : y ∈ C.chart.source := C.chart.map_target hp
  obtain ⟨Q,hQ,hyQ,hQsource⟩ := exists_compact_between isCompact_singleton
    C.chart.open_source (singleton_subset_iff.mpr hy)
  let P := ASDGeometry.normalUniformizingCoordinates nu ⁻¹' Q
  have hP : IsCompact P := actualNormalUniformizingCoordinates_preimage_isCompact nu Q hQ
  have hPsource : P ⊆ ASDGeometry.uniformizingSource S.completion nu C :=
    preimage_mono hQsource
  obtain ⟨B,hB,hbound⟩ := hcover P hP hPsource
  refine ⟨C.chart '' interior Q,B,
    C.chart.isOpen_image_of_subset_source isOpen_interior
      (interior_subset.trans hQsource),
    ⟨y,hyQ (mem_singleton y),C.chart.right_inv hp⟩,hB,?_⟩
  intro q hq
  obtain ⟨w,hw,he⟩ := hq
  let z := actualNormalCoverSection nu w
  have hc : ASDGeometry.normalUniformizingCoordinates nu z = w :=
    actualNormalCoverSection_covers nu hS.metric.1 w
  have hzP : z ∈ P := by
    change ASDGeometry.normalUniformizingCoordinates nu z ∈ Q
    rw [hc]
    exact interior_subset hw
  have hzs : z ∈ ASDGeometry.uniformizingSource S.completion nu C := hPsource hzP
  have hzo : ASDGeometry.uniformizingMap S.completion nu C z ∉
      range (Completion.surfaceMap d) := by
    change C.chart (ASDGeometry.normalUniformizingCoordinates nu z) ∉ _
    rw [hc,he]
    exact q.property
  let zz : OffAxisSource (G := S.completion) nu C := ⟨z,hzs,hzo⟩
  have hpoint : coverPoint nu C zz = q := by
    apply Subtype.ext
    change C.chart (ASDGeometry.normalUniformizingCoordinates nu z) = q.val
    rw [hc,he]
  exact hpoint ▸ hbound zz hzP

include hS in
/-- Continuous ordinary values and genuine full-normal bounds glue over
every ambient compact set. The atlas used is the Raw's actual atlas. -/
theorem actualAmbientCompact_bound_of_fullCover_bounds
    (N : ASDGeometry.Complement S.completion → ℝ) (hN : Continuous N)
    (hcover : ∀ (s : Completion.Surface d) (P : Set (Model 4)), IsCompact P →
      P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart →
      ∃ B : ℝ, 0 ≤ B ∧
        ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
          z.val ∈ P → N (coverPoint nu (S.atlas.charts s).chart z) ≤ B)
    (A : Set (Completion.Ambient d)) (hA : IsCompact A) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ q : ASDGeometry.Complement S.completion, q.val ∈ A → N q ≤ B := by
  classical
  apply compact_bound_of_ambient_local_bounds Subtype.val A hA N
  intro p hp
  by_cases hsurface : p ∈ range (Completion.surfaceMap d)
  · obtain ⟨s,rfl⟩ := hsurface
    have hs : Completion.surfaceMap d s ∈ (S.atlas.charts s).chart.chart.target := by
      rw [hS.atlasReduction.1 s]
      exact hS.metric.2.1.1 s
    exact actualNormalCover_ambient_pointwise_bound S hS N s (hcover s) _ hs
  · let q : ASDGeometry.Complement S.completion := ⟨p,hsurface⟩
    let V : Set (ASDGeometry.Complement S.completion) := {x | N x < N q+1}
    have hV : IsOpen V := isOpen_lt hN continuous_const
    have hqV : q ∈ V := by dsimp [V]; linarith
    refine ⟨Subtype.val '' V,max 0 (N q+1),
      S.completion.complementOpen.isOpen.isOpenEmbedding_subtypeVal.isOpenMap V hV,
      ⟨q,hqV,rfl⟩,le_max_left _ _,?_⟩
    intro x hx
    obtain ⟨z,hz,hzx⟩ := hx
    have he : z = x := Subtype.ext hzx
    subst z
    exact (show N x < N q+1 from hz).le.trans (le_max_right _ _)

include hS in
/-- Full scalar lifts give actual, unnormalized jet bounds on compact
ambient sets. Positivity is unnecessary for this unnormalized statement. -/
theorem actualOrbifoldScalar_ambientCompact_allOrders_bound
    (chi : ASDGeometry.Complement S.completion → ℝ)
    (hfull : KnotHolonomy.FullContracts20261013.ASDDomains.OrbifoldScalar
      S.bundle S.atlas chi)
    (A : Set (Completion.Ambient d)) (hA : IsCompact A) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ∀ (hchi : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ chi) (j : ℕ),
      ∃ B : ℝ, 0 ≤ B ∧ ∀ q : ASDGeometry.Complement S.completion,
        q.val ∈ A → scalarJetNorm S.metricData.metric chi hchi j q ≤ B := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro hchi j
  classical
  by_cases hne : Nonempty (ASDGeometry.Complement S.completion)
  · obtain ⟨q₀⟩ := hne
    apply actualAmbientCompact_bound_of_fullCover_bounds S hS
      (scalarJetNorm S.metricData.metric chi hchi j)
      (scalarJetNorm_continuous S.metricData.metric chi hchi j) ?_ A hA
    intro s P hP hsub
    obtain ⟨f,hf,hmatch,hdeck⟩ := hfull s
    exact actualScalarCoverJet_compact_native_norm_bound S hS s q₀
      P hP hsub f hf chi hchi hmatch j
  · letI : IsEmpty (ASDGeometry.Complement S.completion) := not_nonempty_iff.mp hne
    exact ⟨0,le_refl 0,fun q => isEmptyElim q⟩

include hS in
/-- Positive full scalar lifts also give normalized jet bounds. This
supplies reciprocal weights without pretending that they obey phi ≤ 1. -/
theorem actualPositiveScalar_ambientCompact_allOrders_bound
    (chi : ASDGeometry.Complement S.completion → ℝ)
    (hfull : KnotHolonomy.ContractRevision20261020.ASDDomains.PositiveOrbifoldScalar
      S.bundle S.atlas chi) (hpos : ∀ q, 0 < chi q)
    (A : Set (Completion.Ambient d)) (hA : IsCompact A) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ∀ (hchi : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ chi) (j : ℕ),
      ∃ B : ℝ, 0 ≤ B ∧ ∀ q : ASDGeometry.Complement S.completion,
        q.val ∈ A → (chi q)⁻¹ * scalarJetNorm S.metricData.metric chi hchi j q ≤ B := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro hchi j
  classical
  have hN : Continuous (fun q => (chi q)⁻¹ * scalarJetNorm S.metricData.metric chi hchi j q) :=
    (hchi.continuous.inv₀ (fun q => (hpos q).ne')).mul
      (scalarJetNorm_continuous S.metricData.metric chi hchi j)
  by_cases hne : Nonempty (ASDGeometry.Complement S.completion)
  · obtain ⟨q₀⟩ := hne
    apply actualAmbientCompact_bound_of_fullCover_bounds S hS
      (fun q => (chi q)⁻¹ * scalarJetNorm S.metricData.metric chi hchi j q) hN ?_ A hA
    intro s P hP hsub
    exact actualPositiveScalarJet_normalCover_bound S hS chi hfull
      s q₀ P hP hsub hchi j
  · letI : IsEmpty (ASDGeometry.Complement S.completion) := not_nonempty_iff.mp hne
    exact ⟨0,le_refl 0,fun q => isEmptyElim q⟩

variable {reducible : Bool → Prop} {delta : Bool → ℝ}
  {phi : ASDGeometry.Complement S.completion → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta phi)

/-- The literal normalized scalar native jet of the SAME regular weight. -/
def actualNormalizedWeightJet (j : ℕ) (q : ASDGeometry.Complement S.completion) : ℝ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  exact (phi q)⁻¹ * scalarJetNorm S.metricData.metric phi hphi.1.1 j q

theorem actualNormalizedWeightJet_continuous (j : ℕ) :
    Continuous (actualNormalizedWeightJet S hphi j) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  exact (hphi.1.1.continuous.inv₀ (fun q => (hphi.1.2.1 q).1.ne')).mul
    (scalarJetNorm_continuous S.metricData.metric phi hphi.1.1 j)

include hS in
/-- Every originally regular weight supplies all finite normalized-jet
bounds on every ambient compact set, with no new boundedness hypothesis. -/
theorem actualRegularWeight_ambientCompact_allOrders_bound
    (A : Set (Completion.Ambient d)) (hA : IsCompact A) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q : ASDGeometry.Complement S.completion,
      q.val ∈ A → actualNormalizedWeightJet S hphi j q ≤ B := by
  classical
  by_cases hne : Nonempty (ASDGeometry.Complement S.completion)
  · obtain ⟨q₀⟩ := hne
    apply actualAmbientCompact_bound_of_fullCover_bounds S hS
      (actualNormalizedWeightJet S hphi j) (actualNormalizedWeightJet_continuous S hphi j)
      ?_ A hA
    intro s P hP hsub
    exact actualRegularScalarJet_normalCover_bound S hS reducible delta phi hphi
      s q₀ P hP hsub j
  · letI : IsEmpty (ASDGeometry.Complement S.completion) := not_nonempty_iff.mp hne
    exact ⟨0,le_refl 0,fun q => isEmptyElim q⟩

#print axioms compact_bound_of_ambient_local_bounds
#print axioms actualNormalCover_ambient_pointwise_bound
#print axioms actualAmbientCompact_bound_of_fullCover_bounds
#print axioms actualOrbifoldScalar_ambientCompact_allOrders_bound
#print axioms actualPositiveScalar_ambientCompact_allOrders_bound
#print axioms actualNormalizedWeightJet_continuous
#print axioms actualRegularWeight_ambientCompact_allOrders_bound

end KnotHolonomy.ContractRevision20261021.AmbientScalarCompactBounds
