import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalLiftCoversAllMovingPointsAndEveryTranslatedRead
import KnotHolonomy.ProofExecution20261113.OriginalOneOrthogonalSplitRemovesOnlyTheActualAffineAxisFromTheTwelveRows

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
open OriginalOnePhysicalLiftCoversAllMovingPointsAndEveryTranslatedRead
open private actual_axis_split recover_normal_coordinates from
  KnotHolonomy.ProofExecution20261113.OriginalOneOrthogonalSplitRemovesOnlyTheActualAffineAxisFromTheTwelveRows

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameCenteredSamplesReadThroughTheFullRegularWindow

universe u

/-- The normalized axis is independent of the chart, even at a regular
center where we only remove it from the test domain. -/
private theorem normalized_axis :
    let Z₀ := {z : Model 4 | ASDGeometry.normalProjection z = 0}
    ∃ split : Model 4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ),
      let Z := {z : Model 4 | (WithLp.ofLp (split z)).2 = 0}
      Z = Z₀ ∧ IsClosed Z ∧ volume Z = 0 := by
  intro Z₀
  obtain ⟨split, he⟩ :=
    actual_axis_split 0 (ContinuousLinearEquiv.refl ℝ (Model 4))
      (map_zero ASDGeometry.normalProjection)
  have he' : {z : Model 4 | (WithLp.ofLp (split z)).2 = 0} = Z₀ := by
    simpa only [ContinuousLinearEquiv.refl_apply, zero_add] using he
  refine ⟨split, ?_⟩
  intro Z
  have hZ : Z = Z₀ := he'
  refine ⟨hZ, ?_, ?_⟩
  · rw [hZ]
    exact isClosed_eq ASDGeometry.normalProjection.continuous continuous_const
  · rw [hZ]
    let K := LinearMap.ker ASDGeometry.normalProjection.toLinearMap
    have hproper : K ≠ ⊤ := by
      intro htop
      obtain ⟨y, hy⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
      have hmem : ASDGeometry.normalInclusion y ∈ K := by
        rw [htop]
        exact Submodule.mem_top
      have hz : ASDGeometry.normalProjection (ASDGeometry.normalInclusion y) = 0 := hmem
      exact hy ((recover_normal_coordinates y).symm.trans hz)
    exact Measure.addHaar_submodule volume K hproper

/-- Equality of restricted measures holds for every intermediate
window, without having to decide which kind of center is being read. -/
private theorem restrict_between
    (Z U W : Set (Model 4)) (hnull : volume Z = 0)
    (hlo : U \ Z ⊆ W) (hhi : W ⊆ U) :
    volume.restrict W = volume.restrict U := by
  apply Measure.restrict_congr_set
  filter_upwards [compl_mem_ae_iff.mpr hnull] with z hz
  exact propext ⟨fun hw => hhi hw, fun hu => hlo ⟨hu, hz⟩⟩

/-- Identify the entire read domain from the local source criterion.
A regular center remains available even when its normalized coordinate
is on the auxiliary axis. -/
private theorem identify_read_domain
    {A B : Type*} (i : A ⊕ B) (α : Model 4 ≃ₜ Model 4)
    (T D U Z : Set (Model 4)) (hUT : U ⊆ T)
    (hU : IsOpen U) (hZ : IsClosed Z) (hnull : volume Z = 0)
    (hsource : ∀ z ∈ T, α z ∈ D ↔ ((∃ a, i = .inl a) ∨ z ∉ Z)) :
    let V := U \ Z
    let W := U ∩ α ⁻¹' D
    IsOpen V ∧ IsOpen W ∧ V ⊆ W ∧ W ⊆ U ∧
      ((∃ a, i = .inl a) → W = U) ∧
      ((∃ s, i = .inr s) → W = V) ∧
      volume.restrict V = volume.restrict U ∧
      volume.restrict W = volume.restrict U ∧
      α '' W ⊆ D := by
  intro V W
  have hV : IsOpen V := hU.sdiff hZ
  have hVW : V ⊆ W := by
    intro z hz
    exact ⟨hz.1, (hsource z (hUT hz.1)).mpr (.inr hz.2)⟩
  have hWU : W ⊆ U := fun _ hz => hz.1
  have hregular : (∃ a, i = .inl a) → W = U := by
    intro ha
    refine Set.Subset.antisymm hWU ?_
    intro z hz
    exact ⟨hz, (hsource z (hUT hz)).mpr (.inl ha)⟩
  have hsingular : (∃ s, i = .inr s) → W = V := by
    rintro ⟨s, hs⟩
    refine Set.Subset.antisymm ?_ hVW
    intro z hz
    refine ⟨hz.1, ?_⟩
    rcases (hsource z (hUT hz.1)).mp hz.2 with ⟨a, ha⟩ | hoff
    · cases ha.symm.trans hs
    · exact hoff
  have hW : IsOpen W := by
    rcases i with a | s
    · exact (hregular ⟨a, rfl⟩).symm ▸ hU
    · exact (hsingular ⟨s, rfl⟩).symm ▸ hV
  refine ⟨hV, hW, hVW, hWU, hregular, hsingular,
    restrict_between Z U V hnull (Set.Subset.refl _) (fun _ hz => hz.1),
    restrict_between Z U W hnull hVW hWU, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hz.2

theorem the_same_centered_samples_read_through_the_full_regular_window :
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
        ∀ T : Set X, IsOpen T → (0 : X) ∈ T →
          let Z₀ := {z : X | ASDGeometry.normalProjection z = 0}
          (∀ z ∈ T, α z ∈ D ↔ ((∃ a, i = .inl a) ∨ z ∉ Z₀)) →
          ∀ H : Set M, IsOpen H → base i ∈ H →
            ∃ split : X ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ),
              let Z := {z : X | (WithLp.ofLp (split z)).2 = 0}
              Z = Z₀ ∧ volume Z = 0 ∧
              ∃ ρ : ℝ, 0 < ρ ∧
                let U := Metric.ball (0 : X) ρ
                let V := U \ Z
                let W := U ∩ α ⁻¹' D
                U ⊆ T ∧ IsOpen V ∧ IsOpen W ∧ V ⊆ W ∧ W ⊆ U ∧
                ((∃ a, i = .inl a) → W = U) ∧
                ((∃ s, i = .inr s) → W = V) ∧
                volume.restrict V = volume.restrict U ∧
                volume.restrict W = volume.restrict U ∧
                α '' W ⊆ D ∧ (∀ z ∈ W, (q (α z)).val ∈ H) ∧
                (∀ (Y : Type) [TopologicalSpace Y] (X₀ : Type) (ι : X₀ → Y)
                  (m : Y → M) (p : Y), m p = base i → ContinuousAt m p →
                  ∀ u : X₀ → P, (∀ x, (u x).val = m (ι x)) →
                  ∀ F : ℕ → P → Model 4,
                    let χ := fun n => F n ∘ q ∘ α
                    let proj₀' := fun n => F n ∘ u
                    (∃ H' : Set Y, IsOpen H' ∧ p ∈ H' ∧
                      ∀ x, ι x ∈ H' →
                        ∃ z ∈ W, q (α z) = u x ∧ ∀ n, proj₀' n x = χ n z) ∧
                    ∀ x : ℕ → X₀, Tendsto (ι ∘ x) atTop (𝓝 p) →
                      ∃ z : ℕ → X, Tendsto z atTop (𝓝 0) ∧
                        ∀ᶠ n in atTop, z n ∈ W ∧ q (α (z n)) = u (x n) ∧
                          ∀ k, proj₀' k (x n) = χ k (z n)) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P I C base ctr valid _proj M X hG hν i L t R α haxis hvalid ht hα hball
    D q₀ q hq₀ hq T hT hzero Z₀ hsource H hH hb
  obtain ⟨samples, shrink⟩ :=
    one_physical_lift_covers_all_moving_points_and_every_translated_read
      S hG hν i L t R α haxis hvalid ht hα hball q₀ q hq₀ hq
  obtain ⟨δ, hδ, hin⟩ := shrink H hH hb
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hT 0 hzero
  let ρ := min ε δ
  have hρ : 0 < ρ := lt_min hε hδ
  obtain ⟨split, he, hclosed, hnull⟩ := normalized_axis
  refine ⟨split, ?_⟩
  intro Z
  refine ⟨he, hnull, ρ, hρ, ?_⟩
  intro U V W
  have hUT : U ⊆ T :=
    (Metric.ball_subset_ball (min_le_left ε δ)).trans hsub
  have hUD : U ⊆ Metric.ball (0 : X) δ :=
    Metric.ball_subset_ball (min_le_right ε δ)
  have hsource' : ∀ z ∈ T, α z ∈ D ↔ ((∃ a, i = .inl a) ∨ z ∉ Z) := by
    intro z hz
    rw [show Z = Z₀ from he]
    exact hsource z hz
  obtain ⟨hv, hw, hvw, hwu, hreg, hsing, hμv, hμw, himage⟩ :=
    identify_read_domain i α T D U Z hUT Metric.isOpen_ball hclosed hnull hsource'
  refine ⟨hUT, hv, hw, hvw, hwu, hreg, hsing, hμv, hμw, himage, ?_, ?_⟩
  · intro z hz
    exact hin z ⟨hUD hz.1, hz.2⟩
  · intro Y _inst X₀ ι m p hp hm u hu F χ proj₀'
    exact (samples Y X₀ ι m p hp hm u hu F ρ hρ).2.2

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
        ∀ T : Set X, IsOpen T → (0 : X) ∈ T →
          let Z₀ := {z : X | ASDGeometry.normalProjection z = 0}
          (∀ z ∈ T, α z ∈ D ↔ ((∃ a, i = .inl a) ∨ z ∉ Z₀)) →
          ∀ H : Set M, IsOpen H → base i ∈ H →
            ∃ split : X ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ),
              let Z := {z : X | (WithLp.ofLp (split z)).2 = 0}
              Z = Z₀ ∧ volume Z = 0 ∧
              ∃ ρ : ℝ, 0 < ρ ∧
                let U := Metric.ball (0 : X) ρ
                let V := U \ Z
                let W := U ∩ α ⁻¹' D
                U ⊆ T ∧ IsOpen V ∧ IsOpen W ∧ V ⊆ W ∧ W ⊆ U ∧
                ((∃ a, i = .inl a) → W = U) ∧
                ((∃ s, i = .inr s) → W = V) ∧
                volume.restrict V = volume.restrict U ∧
                volume.restrict W = volume.restrict U ∧
                α '' W ⊆ D ∧ (∀ z ∈ W, (q (α z)).val ∈ H) ∧
                (∀ (Y : Type) [TopologicalSpace Y] (X₀ : Type) (ι : X₀ → Y)
                  (m : Y → M) (p : Y), m p = base i → ContinuousAt m p →
                  ∀ u : X₀ → P, (∀ x, (u x).val = m (ι x)) →
                  ∀ F : ℕ → P → Model 4,
                    let χ := fun n => F n ∘ q ∘ α
                    let proj₀' := fun n => F n ∘ u
                    (∃ H' : Set Y, IsOpen H' ∧ p ∈ H' ∧
                      ∀ x, ι x ∈ H' →
                        ∃ z ∈ W, q (α z) = u x ∧ ∀ n, proj₀' n x = χ n z) ∧
                    ∀ x : ℕ → X₀, Tendsto (ι ∘ x) atTop (𝓝 p) →
                      ∃ z : ℕ → X, Tendsto z atTop (𝓝 0) ∧
                        ∀ᶠ n in atTop, z n ∈ W ∧ q (α (z n)) = u (x n) ∧
                          ∀ k, proj₀' k (x n) = χ k (z n)) := the_same_centered_samples_read_through_the_full_regular_window.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameCenteredSamplesReadThroughTheFullRegularWindow
