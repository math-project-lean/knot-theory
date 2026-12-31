import KnotHolonomy.ProofExecution20261113.OriginalEveryLiftOfOneMovingRegularPointConvergesToTheSameCenter
import KnotHolonomy.ProofExecution20261113.OriginalOneSmallPhysicalWindowRetainsAllNormalizedLiftsAfterEveryFurtherRestriction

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
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 8100
open OriginalEveryLiftOfOneMovingRegularPointConvergesToTheSameCenter
open OriginalOneSmallPhysicalWindowRetainsAllNormalizedLiftsAfterEveryFurtherRestriction

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalLiftCoversAllMovingPointsAndEveryTranslatedRead

universe u

theorem one_physical_lift_covers_all_moving_points_and_every_translated_read :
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
    let _proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((extChartAt (𝓡 4) a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s)) i
    let M := Completion.Ambient disk
    let X := Model 4
    S.GeometryConditions → 0 < ν →
    ∀ (i : I) (L : X ≃L[ℝ] X) (t R : ℝ) (α : X ≃ₜ X),
      (∀ s, i = .inr s → ASDGeometry.normalProjection (ctr i) = 0) →
      Metric.closedBall (ctr i) R ⊆ valid i →
      0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) →
      α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball (ctr i) R →
      let D := Sum.elim (fun a : P => (extChartAt (𝓡 4) a).target)
        (fun s => ASDAdjoint.OffAxisSource (G := G) ν (C s)) i
      ∀ q₀ q : X → P,
        (Sum.elim (fun a : P => q₀ = (extChartAt (𝓡 4) a).symm)
          (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (C s),
            q₀ z.val = ASDAdjoint.coverPoint ν (C s) z) i) →
        Set.EqOn q q₀ D →
        (∀ (Y : Type) [TopologicalSpace Y] (X₀ : Type) (ι : X₀ → Y)
          (m : Y → M) (p : Y), m p = base i → ContinuousAt m p →
          ∀ u : X₀ → P, (∀ x, (u x).val = m (ι x)) →
          ∀ F : ℕ → P → Model 4,
            let χ := fun n => F n ∘ q ∘ α
            let proj₀' := fun n => F n ∘ u
            ∀ ρ : ℝ, 0 < ρ →
              let V := Metric.ball (0 : X) ρ ∩ α ⁻¹' D
              IsOpen V ∧ α '' V ⊆ D ∧
              (∃ H : Set Y, IsOpen H ∧ p ∈ H ∧
                ∀ x, ι x ∈ H →
                  ∃ z ∈ V, q (α z) = u x ∧ ∀ n, proj₀' n x = χ n z) ∧
              ∀ x : ℕ → X₀, Tendsto (ι ∘ x) atTop (𝓝 p) →
                ∃ z : ℕ → X, Tendsto z atTop (𝓝 0) ∧
                  ∀ᶠ n in atTop, z n ∈ V ∧ q (α (z n)) = u (x n) ∧
                    ∀ k, proj₀' k (x n) = χ k (z n)) ∧
        ∀ W : Set M, IsOpen W → base i ∈ W →
          ∃ δ : ℝ, 0 < δ ∧
            ∀ z ∈ Metric.ball (0 : X) δ ∩ α ⁻¹' D, (q (α z)).val ∈ W := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P I C base ctr valid proj M X hG hν i L t R α haxis hvalid ht hα hball
    D q₀ q hq₀ hq
  obtain ⟨hopen, hval, hread, hsmall, hseq⟩ :=
    every_lift_of_one_moving_regular_point_converges_to_the_same_center
      S hG hν i L t R α haxis hvalid ht hα hball q₀ q hq₀ hq
  constructor
  · intro Y _inst X₀ ι m p hbase hm u hu F χ proj₀' ρ hρ V
    have htest : ∀ x z, q (α z) = u x → ∀ k, proj₀' k x = χ k z := by
      intro x z heq k
      exact congrArg (F k) heq.symm
    have himage : α '' V ⊆ D := by
      rintro _ ⟨z, hz, rfl⟩
      exact hz.2
    refine ⟨Metric.isOpen_ball.inter hopen, himage, ?_, ?_⟩
    · obtain ⟨W, hW, hbW, hbound⟩ := hsmall ρ hρ
      have hmp : m p ∈ W := by rw [hbase]; exact hbW
      have hnear : m ⁻¹' W ∈ 𝓝 p := hm.tendsto (hW.mem_nhds hmp)
      refine ⟨interior (m ⁻¹' W), isOpen_interior, mem_interior_iff_mem_nhds.mpr hnear, ?_⟩
      intro x hx
      have hxW : (u x).val ∈ W := by
        rw [hu]
        have hxpre : ι x ∈ m ⁻¹' W := interior_subset hx
        exact hxpre
      obtain ⟨⟨z, hz⟩, hsub⟩ := hbound (u x).val hxW
      obtain ⟨hzD, hzq⟩ := hread (u x) z hz
      exact ⟨z, ⟨hsub hz, hzD⟩, hzq, htest x z hzq⟩
    · intro x hx
      have hmoving : Tendsto (fun n => (u (x n)).val) atTop (𝓝 (base i)) := by
        have heq : (fun n => (u (x n)).val) = m ∘ (ι ∘ x) :=
          funext (fun n => hu (x n))
        rw [heq, ← hbase]
        exact hm.tendsto.comp hx
      obtain ⟨z, hz, he⟩ := (hseq (fun n => u (x n)) hmoving).2.2
      refine ⟨z, hz, ?_⟩
      have hballz : ∀ᶠ n in atTop, z n ∈ Metric.ball 0 ρ :=
        hz (Metric.ball_mem_nhds _ hρ)
      filter_upwards [he, hballz] with n hn hnρ
      exact ⟨⟨hnρ, hn.2.1⟩, hn.2.2, htest (x n) (z n) hn.2.2⟩
  · intro W hW hbW
    -- Recover the origin as an actual lift even when the center is on
    -- the surface. No value of the extension on the axis is used.
    let proj₀ := proj i ∘ α
    let A := α ⁻¹' valid i
    obtain ⟨Z, hbZ, _, htop, hcuts, _⟩ :=
      one_small_physical_window_retains_all_normalized_lifts_after_every_further_restriction
        S hG hν i L t R α (Metric.ball 0 (1 / 8)) haxis hvalid ht hα hball
        Metric.isOpen_ball (Metric.mem_ball_self (by norm_num)) (Set.Subset.refl _)
    have hsub : ({base i} : Set M) ⊆ Z :=
      Set.singleton_subset_iff.mpr (interior_subset hbZ)
    have hmem : base i ∈ proj₀ '' (A ∩ proj₀ ⁻¹' ({base i} : Set M)) := by
      have heq : proj₀ '' (A ∩ proj₀ ⁻¹' ({base i} : Set M)) = {base i} :=
        (hcuts {base i} isCompact_singleton hsub).2.1
      rw [heq]
      exact Set.mem_singleton _
    obtain ⟨z, hz, hzproj₀⟩ := hmem
    have hz0 : z = 0 := by
      by_contra hne
      obtain ⟨U, _, hbU, hU⟩ := hsmall (dist z 0) (dist_pos.mpr hne)
      have hlt : z ∈ Metric.ball 0 (dist z 0) :=
        (hU (base i) hbU).2 (show α z ∈ valid i ∧ proj₀ z = base i from ⟨hz.1, hzproj₀⟩)
      exact (lt_irrefl _ (Metric.mem_ball.mp hlt))
    have hzero : (0 : X) ∈ A ∩ proj₀ ⁻¹' W := by
      rw [← hz0]
      exact ⟨hz.1, show proj₀ z ∈ W by rw [hzproj₀]; exact hbW⟩
    have hopenW : IsOpen (A ∩ proj₀ ⁻¹' W) := htop W hW
    obtain ⟨δ, hδ, hin⟩ := Metric.isOpen_iff.mp hopenW 0 hzero
    refine ⟨δ, hδ, ?_⟩
    intro y hy
    rw [hval y hy.2]
    exact (hin hy.1).2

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
    let _proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((extChartAt (𝓡 4) a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s)) i
    let M := Completion.Ambient disk
    let X := Model 4
    S.GeometryConditions → 0 < ν →
    ∀ (i : I) (L : X ≃L[ℝ] X) (t R : ℝ) (α : X ≃ₜ X),
      (∀ s, i = .inr s → ASDGeometry.normalProjection (ctr i) = 0) →
      Metric.closedBall (ctr i) R ⊆ valid i →
      0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) →
      α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball (ctr i) R →
      let D := Sum.elim (fun a : P => (extChartAt (𝓡 4) a).target)
        (fun s => ASDAdjoint.OffAxisSource (G := G) ν (C s)) i
      ∀ q₀ q : X → P,
        (Sum.elim (fun a : P => q₀ = (extChartAt (𝓡 4) a).symm)
          (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (C s),
            q₀ z.val = ASDAdjoint.coverPoint ν (C s) z) i) →
        Set.EqOn q q₀ D →
        (∀ (Y : Type) [TopologicalSpace Y] (X₀ : Type) (ι : X₀ → Y)
          (m : Y → M) (p : Y), m p = base i → ContinuousAt m p →
          ∀ u : X₀ → P, (∀ x, (u x).val = m (ι x)) →
          ∀ F : ℕ → P → Model 4,
            let χ := fun n => F n ∘ q ∘ α
            let proj₀' := fun n => F n ∘ u
            ∀ ρ : ℝ, 0 < ρ →
              let V := Metric.ball (0 : X) ρ ∩ α ⁻¹' D
              IsOpen V ∧ α '' V ⊆ D ∧
              (∃ H : Set Y, IsOpen H ∧ p ∈ H ∧
                ∀ x, ι x ∈ H →
                  ∃ z ∈ V, q (α z) = u x ∧ ∀ n, proj₀' n x = χ n z) ∧
              ∀ x : ℕ → X₀, Tendsto (ι ∘ x) atTop (𝓝 p) →
                ∃ z : ℕ → X, Tendsto z atTop (𝓝 0) ∧
                  ∀ᶠ n in atTop, z n ∈ V ∧ q (α (z n)) = u (x n) ∧
                    ∀ k, proj₀' k (x n) = χ k (z n)) ∧
        ∀ W : Set M, IsOpen W → base i ∈ W →
          ∃ δ : ℝ, 0 < δ ∧
            ∀ z ∈ Metric.ball (0 : X) δ ∩ α ⁻¹' D, (q (α z)).val ∈ W := one_physical_lift_covers_all_moving_points_and_every_translated_read.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalLiftCoversAllMovingPointsAndEveryTranslatedRead
