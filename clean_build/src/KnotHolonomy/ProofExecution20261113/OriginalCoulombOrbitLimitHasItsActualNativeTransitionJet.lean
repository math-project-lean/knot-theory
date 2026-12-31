import KnotHolonomy.ProofExecution20261113.OriginalOrbitOverlapLimitsSupplyTheirActualNativeRows
import KnotHolonomy.ProofExecution20261113.OriginalExhaustedCoulombOverlapKeepsItsActualWeakJet

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 26000000

namespace KnotHolonomy.ProofExecution20261113.OriginalCoulombOrbitLimitHasItsActualNativeTransitionJet

universe u
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup actualFiniteDeckLift)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombLimit NativeCoulombLimitOf)
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
  (nativeLimitValue nativeLimitOrderedJet actualStageNativeValue)
open OriginalRelativeGaugeKeepsItsActualOrthogonalJets (rotatedNativeForm rotatedNativeOrderedJet)
open OriginalExpandedOrbitOverlapLimitsKeepTheirActualDeckCocycle
  (OrbitIndex orbitStageChart orbitStageBack orbitStageOverlap orbitStageRelativeValue)
open OriginalCoulombOverlapHasItsActualRelativeGauge (overlapRelativeRow overlapRelativeSecondRow overlapRelativeW26)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit (MatrixOverlapJet)
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence (OverlapWindowLimit)
open OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits
  (IsActualOverlapCompactExhaustion ExhaustedOverlapRowsOf)

private def ExpectedActualCommonCoulombNativeLimitSuppliesItsExactBaseTransitionJet : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν] (I : Type u)
    (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4) (c : I → E4) (r : I → ℝ)
    (K W₀ P : Set E4) (m : ℕ) (basis : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (stage : I → ℕ → NativeCoulombStage X)
    (L : I → NativeCoulombLimit K m) (σ : ℕ → ℕ),
    let U := Metric.ball (0 : E4) (1 / 8)
    let τ := actualFiniteDeckLift ν ell
    let chart := orbitStageChart O c r
    let back := orbitStageBack O c r
    let W := orbitStageOverlap O c r
    let T := fun i j => back j ∘ chart i
    let V' := fun i => chart i '' U
    let h := fun n => orbitStageRelativeValue O τ c r (fun i => (stage i (σ n)).aGauge)
    let a := fun n (i : OrbitIndex ν I) =>
      rotatedNativeForm 0 (O i.1).symm (τ i.1) (actualStageNativeValue (stage i.2) (σ n))
    let jstage := fun n (i : OrbitIndex ν I) =>
      rotatedNativeOrderedJet 0 (O i.1).symm (τ i.1) (fun l k x => ((stage i.2 (σ n)).a k).val.2 l x)
    let b := fun n (i j : OrbitIndex ν I) k x => (r i.2 / r j.2) • a n j k (T i j x)
    let kstage := fun n (i j : OrbitIndex ν I) l k x => (r i.2 / r j.2)^2 • jstage n j l k (T i j x)
    let D := fun n i j => overlapRelativeRow (h n i j) (a n i) (b n i j)
    let A := fun i : OrbitIndex ν I =>
      rotatedNativeForm 0 (O i.1).symm (τ i.1) (nativeLimitValue basis (L i.2))
    let J := fun i : OrbitIndex ν I =>
      rotatedNativeOrderedJet 0 (O i.1).symm (τ i.1) (nativeLimitOrderedJet basis (L i.2))
    let B := fun (i j : OrbitIndex ν I) k x => (r i.2 / r j.2) • A j k (T i j x)
    let JB := fun (i j : OrbitIndex ν I) l k x => (r i.2 / r j.2)^2 • J j l k (T i j x)
    let A₀ := fun (i : OrbitIndex ν I) k x => (r i.2)⁻¹ • A i k (back i x)
    let J₀ := fun (i : OrbitIndex ν I) l k x => ((r i.2)⁻¹)^2 • J i l k (back i x)
    IsCompact K → IsOpen W₀ → U ⊆ W₀ → W₀ ⊆ K →
    (∀ i, NativeCoulombLimitOf W₀ P basis (stage i) (L i)) →
    (∀ i, 0 < r i) → StrictMono σ →
    (∀ n i j, overlapRelativeW26 (W i j) (h n i j) (a n i) (b n i j) (jstage n i) (kstage n i j)) →
    ∀ (Kex : OrbitIndex ν I × OrbitIndex ν I → ℕ → Set E4)
      (G : (q : OrbitIndex ν I × OrbitIndex ν I) → (n : ℕ) → OverlapWindowLimit (Kex q n))
      (H : OrbitIndex ν I × OrbitIndex ν I → E4 → Matrix2)
      (DL : OrbitIndex ν I × OrbitIndex ν I → Fin 4 → E4 → Matrix2)
      (hbase : OrbitIndex ν I → OrbitIndex ν I → E4 → SU2),
      (∀ i j, IsActualOverlapCompactExhaustion (W i j) (Kex (i,j))) →
      ExhaustedOverlapRowsOf (fun q => W q.1 q.2) Kex
        (fun q n => h n q.1 q.2) (fun q n => D n q.1 q.2) G H DL →
      (∀ i j x, x ∈ V' i → x ∈ V' j → (hbase i j x : Matrix2) = H (i,j) (back i x)) →
      ∀ i j : OrbitIndex ν I,
        let Hb := fun x => (hbase i j x : Matrix2)
        let Db := fun k x => (r i.2)⁻¹ • DL (i,j) k (back i x)
        let Qb := fun l k x => ((r i.2)⁻¹)^2 •
          overlapRelativeSecondRow (H (i,j)) (A i) (B i j) (J i) (JB i j) l k (back i x)
        (∀ k x, x ∈ W i j → DL (i,j) k x = overlapRelativeRow (H (i,j)) (A i) (B i j) k x) ∧
        MatrixOverlapJet (V' i ∩ V' j) Hb Db Qb ∧
        overlapRelativeW26 (V' i ∩ V' j) Hb (A₀ i) (A₀ j) (J₀ i) (J₀ j)


open OriginalAxisCoulombCoverKeepsItsActualFundamentalDeck (orbitCoverGauge)
open OriginalOrbitOverlapLimitsSupplyTheirActualNativeRows
  (the_same_actual_atlas_overlap_limits_supply_both_native_reads_and_ordered_rows)
open OriginalExhaustedCoulombOverlapKeepsItsActualWeakJet
  (the_same_actual_exhausted_overlap_has_its_identical_physical_weak_second_jet)
open OriginalOrbitOverlapWeakJetsReturnToTheirActualBaseGauge
  (the_actual_orbit_overlap_and_base_domains_are_the_same_affine_windows
    the_actual_orbit_overlap_weak_jets_return_to_their_identical_base_gauge
    the_actual_base_gauge_uses_its_two_native_connection_reads)

theorem the_same_actual_coulomb_orbit_limit_has_its_native_transition_jet :
    ExpectedActualCommonCoulombNativeLimitSuppliesItsExactBaseTransitionJet.{u} := by
  intro ν ell _ I O c r K W₀ P m basis X stage L σ U τ chart back W T V' h a jstage b
    kstage D A J B JB A₀ J₀ hK hW₀ hUW₀ hW₀K hL hr hσ hStage
    Kex G H DL hbase hExhaustion hExhausted hRead
  have hNative := the_same_actual_atlas_overlap_limits_supply_both_native_reads_and_ordered_rows
    ν ell I O c r K W₀ P m basis X stage L σ hK hW₀ hUW₀ hW₀K hL hr hσ
  have hDomain i j :=
    the_actual_orbit_overlap_and_base_domains_are_the_same_affine_windows ν I O c r i j hr
  have hSU (q : OrbitIndex ν I × OrbitIndex ν I) (x : E4) (hx : x ∈ W q.1 q.2) :
      H q x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    obtain ⟨_, _, hImage, _, hInverse, _⟩ := hDomain q.1 q.2
    have hxBase : chart q.1 x ∈ V' q.1 ∩ V' q.2 := by
      rw [← hImage]
      exact ⟨x, hx, rfl⟩
    have hBack : back q.1 (chart q.1 x) = x := hInverse x
    have hEq : (hbase q.1 q.2 (chart q.1 x) : Matrix2) = H q x := by
      simpa only [hBack] using hRead q.1 q.2 (chart q.1 x) hxBase.1 hxBase.2
    rw [← hEq]
    exact (hbase q.1 q.2 (chart q.1 x)).property
  let gauge n := orbitCoverGauge O τ (fun i => (stage i (σ n)).aGauge)
  have hJet := the_same_actual_exhausted_overlap_has_its_identical_physical_weak_second_jet
    (OrbitIndex ν I × OrbitIndex ν I) (fun q => W q.1 q.2) Kex
    (fun q n => gauge n q.1) (fun q n => gauge n q.2 ∘ T q.1 q.2)
    (fun q n => a n q.1) (fun q n => b n q.1 q.2)
    (fun q => A q.1) (fun q => B q.1 q.2) (fun q => J q.1) (fun q => JB q.1 q.2)
    G H DL
    (fun q => ⟨(hNative q.1 q.2).1, (hNative q.1 q.2).2.1, hExhaustion q.1 q.2⟩)
    hExhausted (fun q n k => ((hStage n q.1 q.2).2.1 k).2)
    hSU (fun q => (hNative q.1 q.2).2.2.1) (fun q => (hNative q.1 q.2).2.2.2.1)
    (fun q => (hNative q.1 q.2).2.2.2.2)
  intro i j Hb Db Qb
  have hReadBase (x : E4) (hx : x ∈ V' i ∩ V' j) :
      Hb x = H (i,j) (back i x) := hRead i j x hx.1 hx.2
  obtain ⟨hFirst, hRows, hNativeJet⟩ := hJet (i,j)
  refine ⟨hFirst, ?_, ?_⟩
  · exact the_actual_orbit_overlap_weak_jets_return_to_their_identical_base_gauge
      ν I O c r i j (hbase i j) (H (i,j)) (DL (i,j))
      (overlapRelativeSecondRow (H (i,j)) (A i) (B i j) (J i) (JB i j))
      hr hReadBase hNativeJet
  · exact (the_actual_base_gauge_uses_its_two_native_connection_reads
      ν I O c r i j (hbase i j) (H (i,j)) A J hr hReadBase hRows).1

end KnotHolonomy.ProofExecution20261113.OriginalCoulombOrbitLimitHasItsActualNativeTransitionJet
