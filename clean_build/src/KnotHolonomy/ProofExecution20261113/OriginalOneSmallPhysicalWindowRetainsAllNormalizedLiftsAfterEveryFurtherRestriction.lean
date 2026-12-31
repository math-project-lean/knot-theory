import KnotHolonomy.ProofExecution20261113.OriginalAnArbitrarilySmallPhysicalBallRetainsAllBranchedLiftsAndEverySupportedSmoothWeight
import KnotHolonomy.ProofExecution20261113.OriginalCountableCoreCoverHasItsCompactNormalizedOverlapFibers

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
open OriginalAxisCenteredWindowsKeepTheirActualPhysicalCoverMeasure
open KnotHolonomy.Dots.Development.SingularAnalysis
set_option maxRecDepth 13000
set_option synthInstance.maxHeartbeats 700000
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
open private physical_projection_domains from
  KnotHolonomy.ProofExecution20261113.OriginalCountableCoreCoverHasItsCompactNormalizedOverlapFibers
open OriginalAnArbitrarilySmallPhysicalBallRetainsAllBranchedLiftsAndEverySupportedSmoothWeight

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSmallPhysicalWindowRetainsAllNormalizedLiftsAfterEveryFurtherRestriction

universe u

-- Use continuity only on the valid domain. Points off that domain have
-- no bearing on the closed condition imposed by the compact physical cut.
private theorem compact_cuts_of_a_surjective_window
    {M : Type} [TopologicalSpace M] [T2Space M]
    (D O : Set (Model 4)) (q : Model 4 → M) (Z : Set M)
    (hq : ContinuousOn q D)
    (hcompact : IsCompact (D ∩ q ⁻¹' Z))
    (himage : q '' (D ∩ q ⁻¹' Z) = Z)
    (hsmall : D ∩ q ⁻¹' Z ⊆ O) :
    ∀ K : Set M, IsCompact K → K ⊆ Z →
      IsCompact (D ∩ q ⁻¹' K) ∧ q '' (D ∩ q ⁻¹' K) = K ∧ D ∩ q ⁻¹' K ⊆ O := by
  intro K hK hKZ
  let T := D ∩ q ⁻¹' Z
  have hsub : D ∩ q ⁻¹' K ⊆ T :=
    fun _ hx => ⟨hx.1, hKZ hx.2⟩
  have hqT : ContinuousOn q T :=
    hq.mono (fun _ hx => hx.1)
  obtain ⟨A, hA, hcut⟩ := continuousOn_iff_isClosed.mp hqT K hK.isClosed
  have heq : D ∩ q ⁻¹' K = T ∩ A := by
    calc
      D ∩ q ⁻¹' K = q ⁻¹' K ∩ T := by
        exact Set.Subset.antisymm (fun _ hx => ⟨hx.2, hsub hx⟩)
          (fun _ hx => ⟨hx.2.1, hx.1⟩)
      _ = A ∩ T := hcut
      _ = T ∩ A := Set.inter_comm _ _
  refine ⟨?_, Set.Subset.antisymm ?_ ?_, hsub.trans hsmall⟩
  · rw [heq]
    exact hcompact.inter_right hA
  · rintro _ ⟨z, hz, rfl⟩
    exact hz.2
  · intro p hp
    have hpZ : p ∈ q '' T := by
      rw [show q '' T = Z from himage]
      exact hKZ hp
    obtain ⟨z, hz, hzp⟩ := hpZ
    have hzK : q z ∈ K := hzp.symm ▸ hp
    exact ⟨z, ⟨hz.1, hzK⟩, hzp⟩

private theorem smaller_physical_neighborhood
    {M : Type} [TopologicalSpace M] [RegularSpace M]
    (b : M) (Z V : Set M) (hb : b ∈ interior Z) (hZ : IsCompact Z)
    (hV : IsOpen V) (hbV : b ∈ V) :
    ∃ W : Set M, IsOpen W ∧ b ∈ W ∧ IsCompact (closure W) ∧
      closure W ⊆ interior Z ∩ V := by
  have hnb : interior Z ∩ V ∈ 𝓝 b :=
    (isOpen_interior.inter hV).mem_nhds ⟨hb, hbV⟩
  obtain ⟨W, ⟨hbW, hW⟩, hcl⟩ := (hasBasis_opens_closure b).mem_iff.mp hnb
  have hsub : closure W ⊆ Z := fun _ hx => interior_subset (hcl hx).1
  exact ⟨W, hW, hbW, hZ.of_isClosed_subset isClosed_closure hsub, hcl⟩

theorem one_small_physical_window_retains_all_normalized_lifts_after_every_further_restriction :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let I := P ⊕ Completion.Surface disk
    let C := fun s => (S.atlas.charts s).chart
    let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
    let ctr := fun i : I => Sum.elim (fun a : P => extChartAt (𝓡 4) a a)
      (fun s => (C s).chart.symm (Completion.surfaceMap disk s)) i
    let valid := fun i : I => Sum.elim (fun a : P => (extChartAt (𝓡 4) a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((extChartAt (𝓡 4) a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s)) i
    let M := Completion.Ambient disk
    let X := Model 4
    S.GeometryConditions → 0 < ν →
    ∀ (i : I) (L : X ≃L[ℝ] X) (t R : ℝ) (α : X ≃ₜ X) (O : Set X),
      (∀ s, i = .inr s → ASDGeometry.normalProjection (ctr i) = 0) →
      Metric.closedBall (ctr i) R ⊆ valid i →
      0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) →
      α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball (ctr i) R →
      IsOpen O → 0 ∈ O → O ⊆ Metric.ball (0 : X) (1 / 8) →
      let q := proj i ∘ α
      let lifts := fun K : Set M => (α ⁻¹' valid i) ∩ q ⁻¹' K
      ∃ Z : Set M, base i ∈ interior Z ∧ IsCompact Z ∧
        (∀ U : Set M, IsOpen U → IsOpen (lifts U)) ∧
        (∀ K : Set M, IsCompact K → K ⊆ Z →
          IsCompact (lifts K) ∧ q '' lifts K = K ∧ lifts K ⊆ O) ∧
        ∀ V : Set M, IsOpen V → base i ∈ V →
          ∃ W : Set M, IsOpen W ∧ base i ∈ W ∧ IsCompact (closure W) ∧
            closure W ⊆ interior Z ∩ V ∧
            ∀ K : Set M, IsCompact K → K ⊆ closure W →
              IsCompact (lifts K) ∧ q '' lifts K = K ∧ lifts K ⊆ O := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P I C base ctr valid proj M X hG hν i L t R α O haxis hvalid ht hα
    hball hO hzero hsmall q lifts
  let scale : X ≃L[ℝ] X :=
    (LinearEquiv.smulOfNeZero ℝ X t ht.ne').toContinuousLinearEquiv
  let A := scale.trans L
  have hlin : ∀ z, α z = ctr i + A z := by
    intro z
    rw [hα, map_add, L.apply_symm_apply]
    rfl
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.mp hO 0 hzero
  have hin : α '' Metric.ball (0 : X) ε ⊆ valid i := by
    rintro _ ⟨z, hz, rfl⟩
    have hzsmall : z ∈ Metric.ball (0 : X) (1 / 8) := hsmall (hεO hz)
    have hzunit : z ∈ Metric.closedBall (0 : X) 1 :=
      Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) / 8 ≤ 1)
        (Metric.ball_subset_closedBall hzsmall)
    exact hvalid (Metric.ball_subset_closedBall (hball ⟨z, hzunit, rfl⟩))
  obtain ⟨Z, hbZ, hZ, hT, himage, hinside, _⟩ :=
    the_actual_compact_window_lifts_wholly_inside_the_requested_normalized_ball_and_its_weight_extends_by_zero_smoothly
      S hG hν i α A ε haxis hlin hε hin
  obtain ⟨hu, hp⟩ := physical_projection_domains S i
  let D := α ⁻¹' valid i
  have hD : IsOpen D := hu.preimage α.continuous
  have hmaps : MapsTo α D (valid i) := fun _ hx => hx
  have hq : ContinuousOn q D := hp.comp α.continuous.continuousOn hmaps
  have hcuts := compact_cuts_of_a_surjective_window D O q Z hq hT himage
    (hinside.trans hεO)
  refine ⟨Z, hbZ, hZ, fun _ hU => hq.isOpen_inter_preimage hD hU, hcuts, ?_⟩
  intro V hV hbV
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Model 4) M
  obtain ⟨W, hW, hbW, hcW, hsub⟩ :=
    smaller_physical_neighborhood (base i) Z V hbZ hZ hV hbV
  refine ⟨W, hW, hbW, hcW, hsub, ?_⟩
  intro K hK hKW
  exact hcuts K hK (fun _ hx => interior_subset (hsub (hKW hx)).1)

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let I := P ⊕ Completion.Surface disk
    let C := fun s => (S.atlas.charts s).chart
    let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
    let ctr := fun i : I => Sum.elim (fun a : P => extChartAt (𝓡 4) a a)
      (fun s => (C s).chart.symm (Completion.surfaceMap disk s)) i
    let valid := fun i : I => Sum.elim (fun a : P => (extChartAt (𝓡 4) a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((extChartAt (𝓡 4) a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s)) i
    let M := Completion.Ambient disk
    let X := Model 4
    S.GeometryConditions → 0 < ν →
    ∀ (i : I) (L : X ≃L[ℝ] X) (t R : ℝ) (α : X ≃ₜ X) (O : Set X),
      (∀ s, i = .inr s → ASDGeometry.normalProjection (ctr i) = 0) →
      Metric.closedBall (ctr i) R ⊆ valid i →
      0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) →
      α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball (ctr i) R →
      IsOpen O → 0 ∈ O → O ⊆ Metric.ball (0 : X) (1 / 8) →
      let q := proj i ∘ α
      let lifts := fun K : Set M => (α ⁻¹' valid i) ∩ q ⁻¹' K
      ∃ Z : Set M, base i ∈ interior Z ∧ IsCompact Z ∧
        (∀ U : Set M, IsOpen U → IsOpen (lifts U)) ∧
        (∀ K : Set M, IsCompact K → K ⊆ Z →
          IsCompact (lifts K) ∧ q '' lifts K = K ∧ lifts K ⊆ O) ∧
        ∀ V : Set M, IsOpen V → base i ∈ V →
          ∃ W : Set M, IsOpen W ∧ base i ∈ W ∧ IsCompact (closure W) ∧
            closure W ⊆ interior Z ∩ V ∧
            ∀ K : Set M, IsCompact K → K ⊆ closure W →
              IsCompact (lifts K) ∧ q '' lifts K = K ∧ lifts K ⊆ O := one_small_physical_window_retains_all_normalized_lifts_after_every_further_restriction.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneSmallPhysicalWindowRetainsAllNormalizedLiftsAfterEveryFurtherRestriction
