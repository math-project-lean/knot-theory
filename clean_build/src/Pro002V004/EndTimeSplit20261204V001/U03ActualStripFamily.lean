import Pro002V004.EndTimeSplit20261204V001.U02ScalarStripGeometry

/- Uncompiled EndTime split candidate; canonical source SHA cc0ddebea1a8eb09c2c57bbd113f91508bdb5865497fb62d546e33cb498ba9d4.
   Literal body lines 475--621; declarations and proofs below are unchanged. -/
noncomputable section
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold BigOperators
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
open Pro002V004.OriginalEndScalarStripGeometry
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

namespace Pro002V004.OriginalEndActualStripFamily
universe u

/-- This chooses the actual physical strip family once. Its linear sum is
the original squared end cutoff when `power=1`. The same functions carry
their smooth axis lifts, orbifold admission, closed/open support, and one
all-order physical scalar-jet bound before the strip index is chosen. -/
theorem same_actual_end_strip_family_retains_its_native_scalar_geometry
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let Time := ↥Completion.PositiveTime
    let E := fun side : Bool => ASDGeometry.openEndMap (d := disk) side
    let A := fun side (n : ℕ) => (E side) ''
      {z : ImmersedCobordism.UnitS3 × Time | z.2.val ∈ Set.Icc (3/2+(n:ℝ)) (3+n)}
    let B := fun side (n : ℕ) => (E side) ''
      {z : ImmersedCobordism.UnitS3 × Time | z.2.val ∈ Set.Ioo (5/4+(n:ℝ)) (13/4+n)}
    let cut := fun t : ℝ => Real.sin ((Real.pi/2)*Real.smoothTransition (t-2))
    let step := fun t : ℝ => Real.smoothTransition (2*(t-3/2))
    let c := fun (p : Fin 2) (n : ℕ) (t : ℝ) =>
      cut t ^ (p.val+1) * (step (t-(n:ℝ))-step (t-(n+1:ℕ)))
    ∀ (region : Bool → Set P), (∀ side, IsOpen (region side)) →
      (∀ side q, q ∈ region side ↔
        ∃ (z : ImmersedCobordism.UnitS3 × Time)
          (hz : E side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G side z hz = q) →
    ∃ (endWeight : Bool → Completion.Ambient disk → ℝ)
      (bodyWeight : Completion.Ambient disk → ℝ)
      (localCut : Bool → Fin 2 → ℕ → Completion.Ambient disk → ℝ),
      (∀ side n, IsCompact (A side n) ∧ IsOpen (B side n) ∧ A side n ⊆ B side n) ∧
      (∀ side (z : ImmersedCobordism.UnitS3 × Time),
        endWeight side (E side z) = cut z.2.val ∧
        endWeight (!side) (E side z) = 0) ∧
      (∀ q, q ∉ Set.range (E false) ∪ Set.range (E true) →
        ∀ side, endWeight side q = 0) ∧
      (∀ side p n,
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => localCut side p n q.val) ∧
        ASDDomains.OrbifoldScalar S.bundle S.atlas (fun q : P => localCut side p n q.val) ∧
        (∀ q, 0 ≤ localCut side p n q ∧ localCut side p n q ≤ 1) ∧
        (∀ z : ImmersedCobordism.UnitS3 × Time, localCut side p n (E side z) = c p n z.2.val) ∧
        (∀ q, q ∉ A side n → localCut side p n q = 0)) ∧
      (∀ side p q, HasSum (fun n => localCut side p n q) (endWeight side q ^ (p.val+1))) ∧
      (∀ q, bodyWeight q ^ 2 + endWeight false q ^ 2 + endWeight true q ^ 2 = 1) ∧
      ∀ side p k, ∃ C : ℝ, 0 < C ∧
        ∀ n, ∃ hSmooth : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => localCut side p n q.val),
          ∀ j, j ≤ k → ∀ (q : P)
            (v : Fin (CovariantSobolev.tensorRank 0 j) → TangentSpace (𝓡 4) q),
            (∀ i, S.metricData.metric.tensor q (v i) (v i) ≤ 1) →
            ‖originalRealScalarJet S.metricData.metric
              (fun q : P => localCut side p n q.val) hSmooth j q v‖ ≤ C := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  intro Time E A B cut step c region hOpen hRegion
  obtain ⟨hStrips,endWeight,bodyWeight,localCut,hEndSmooth,hBodySmooth,hBodyCompact,
    hEndRead,hOff,hLocal,hSum,hTotal,hAxis⟩ :=
    OriginalASDPhysicalEndStripsHaveTheirLiteralSmoothCutoffs.the_same_original_end_strip_profiles_have_actual_full_axis_cutoffs_and_sum_to_the_original_weights
        S hGeom
  have hSmooth (side : Bool) (p : Fin 2) (n : ℕ) :
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => localCut side p n q.val) :=
    (hLocal side p n).1.comp
      (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen) (n := ∞))
  have hOrb (side : Bool) (p : Fin 2) (n : ℕ) :
      ASDDomains.OrbifoldScalar S.bundle S.atlas (fun q : P => localCut side p n q.val) := by
    intro s
    let F := ASDGeometry.uniformizingMap G nu (S.atlas.charts s).chart
    refine ⟨(localCut side p n) ∘ F,(hAxis s side p n).2.2.1,?_,?_⟩
    · intro z
      rfl
    · intro d z hz
      exact (hAxis s side p n).2.2.2.2.2 d hz
  have hLifts (side : Bool) (p : Fin 2) (n : ℕ) (s : Completion.Surface disk) :
      ∃ F : Model 4 → ℝ,
        ContDiffOn ℝ ∞ F (ASDGeometry.uniformizingSource G nu (S.atlas.charts s).chart) ∧
        (∀ z : ASDAdjoint.OffAxisSource nu (S.atlas.charts s).chart,
          F z.val = localCut side p n (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z).val) ∧
        ∀ z ∈ ASDGeometry.uniformizingSource G nu (S.atlas.charts s).chart, 0 ≤ F z := by
    let F := ASDGeometry.uniformizingMap G nu (S.atlas.charts s).chart
    refine ⟨(localCut side p n) ∘ F,(hAxis s side p n).2.2.1,fun _ => rfl,?_⟩
    intro z _
    exact ((hLocal side p n).2.2.2.1 (F z)).1
  refine ⟨endWeight,bodyWeight,localCut,hStrips,?_,?_,?_,hSum,?_,?_⟩
  · intro side z
    exact ⟨(hEndRead side z).1,(hEndRead side z).2.1⟩
  · intro q hq side
    exact (hOff q hq).2 side
  · intro side p n
    exact ⟨hSmooth side p n,hOrb side p n,(hLocal side p n).2.2.2.1,
      (hLocal side p n).2.2.2.2.1,(hLocal side p n).2.2.2.2.2⟩
  · intro q
    have hFalse := (hSum false (1 : Fin 2) q).tsum_eq
    have hTrue := (hSum true (1 : Fin 2) q).tsum_eq
    simpa [hFalse,hTrue] using hTotal q
  · intro side p k
    have hEach (j : Fin (k+1)) : ∃ D : ℝ, 0 < D ∧
        ∀ (n : ℕ) (q : P)
          (v : Fin (CovariantSobolev.tensorRank 0 j.val) → TangentSpace (𝓡 4) q),
          (∀ i, S.metricData.metric.tensor q (v i) (v i) ≤ 1) →
          ‖originalRealScalarJet S.metricData.metric (fun q : P => localCut side p n q.val)
            (hSmooth side p n) j.val q v‖ ≤ D :=
      same_literal_physical_strip_family_has_uniform_original_scalar_jet_bounds S hGeom
        side p (region side) (hOpen side) (hRegion side) (localCut side p) (hSmooth side p)
        (fun n => (hLocal side p n).2.2.2.1) (hLifts side p)
        (fun n => (hLocal side p n).2.2.2.2.1)
        (fun n => (hStrips side n).1) (fun n => (hLocal side p n).2.2.2.2.2) j.val
    choose D hD hBound using hEach
    let C := 1 + ∑ j : Fin (k+1), D j
    have hC : 0 < C := by
      dsimp [C]
      linarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => (hD j).le)]
    refine ⟨C,hC,?_⟩
    intro n
    refine ⟨hSmooth side p n,?_⟩
    intro j hj q v hv
    have hDC : D ⟨j,by omega⟩ ≤ C := by
      have hOne := Finset.single_le_sum (fun l (_ : l ∈ Finset.univ) => (hD l).le)
        (Finset.mem_univ (⟨j,by omega⟩ : Fin (k+1)))
      dsimp [C]
      linarith
    exact (hBound ⟨j,by omega⟩ n q v hv).trans hDC

end Pro002V004.OriginalEndActualStripFamily
end

