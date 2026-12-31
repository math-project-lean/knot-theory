import KnotHolonomy.ProofExecution20261113.OriginalTheFirstTubeIndicesProjectOntoTheSameOpenCoreCover
import KnotHolonomy.ProofExecution20261113.OriginalPuncturedTubeShellsSplitIntoMeasurablePhysicalChartImages

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000

open scoped Classical
open Set Function Filter Bundle Manifold MeasureTheory
open scoped _root_.Topology ContDiff Manifold ENNReal
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalProperSourceCurrentReferenceStokes
open OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes
open CompletionOrientedNormalFrame
open ASDGeometry

open OriginalCountableTubeChartsPartitionBothTheSurfaceAndItsNormalFibers

open OriginalTheSameTubeRadiusReadsEveryPhysicalNormalVector
open OriginalTheFirstTubeIndicesProjectOntoTheSameOpenCoreCover
open private measurableCylinder closedUpperEndpoint restrictPartition onePhysicalPiece from
  KnotHolonomy.ProofExecution20261113.OriginalPuncturedTubeShellsSplitIntoMeasurablePhysicalChartImages

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameCoreCoverPartitionsEveryPuncturedPhysicalShell

/-- First restrict a chart bijection to a test on the projected base.
The two total extensions are used only at points of their inverse domains. -/
private theorem cutCylinder
    {X Y : Type*} (τ : Model 4 → X) (σ : X → Model 4)
    (baseProj : X → Y) (L : Model 2 → Y) (E : Set Y)
    (R : ℝ) (D B : Set (Model 2)) (F : Set X)
    (hB : B = D ∩ L ⁻¹' E) (hm : MeasurableSet B)
    (A : Set (Model 4))
    (hA : A = {z | baseCoordinates z ∈ D ∧ 0 < normalRadius z ∧ normalRadius z ≤ R})
    (hτ : τ '' A = F) (hl : LeftInvOn σ τ A)
    (hp : ∀ z ∈ A, baseProj (τ z) = L (baseCoordinates z)) :
    let Z := {z : Model 4 | baseCoordinates z ∈ B ∧
      0 < normalRadius z ∧ normalRadius z ≤ R}
    MeasurableSet Z ∧ Z ⊆ A ∧
    τ '' Z = F ∩ baseProj ⁻¹' E ∧ σ '' (F ∩ baseProj ⁻¹' E) = Z := by
  intro Z
  have htest (z : Model 4) : z ∈ Z ↔ z ∈ A ∧ baseProj (τ z) ∈ E := by
    constructor
    · intro hz
      have hb : baseCoordinates z ∈ D ∩ L ⁻¹' E := by
        rw [← hB]
        exact hz.1
      have ha : z ∈ A := by
        rw [hA]
        exact ⟨hb.1, hz.2⟩
      exact ⟨ha, by rw [hp z ha]; exact hb.2⟩
    · rintro ⟨ha, he⟩
      rw [hp z ha] at he
      rw [hA] at ha
      exact ⟨by rw [hB]; exact ⟨ha.1, he⟩, ha.2⟩
  have hsub : Z ⊆ A := fun z hz => ((htest z).mp hz).1
  have him : τ '' Z = F ∩ baseProj ⁻¹' E := by
    ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨?_, ((htest z).mp hz).2⟩
      rw [← hτ]
      exact ⟨z, hsub hz, rfl⟩
    · rintro ⟨hq, he⟩
      rw [← hτ] at hq
      obtain ⟨z, hz, rfl⟩ := hq
      exact ⟨z, (htest z).mpr ⟨hz, he⟩, rfl⟩
  refine ⟨measurableCylinder B hm R, hsub, him, ?_⟩
  rw [← him]
  ext z
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rwa [hl (hsub hw)]
  · intro hz
    exact ⟨τ z, ⟨z, hz, rfl⟩, hl (hsub hz)⟩

/-- A shell point over the core and its unique base point have the same
index. In particular no additional choice on the punctured tube occurs. -/
private theorem shellOverCore
    {A X Y : Type*} (b : A → Y) (baseProj : X → Y)
    (S : Set X) (F : ℕ → Set X) (C : ℕ → Set A) (V : ℕ → Set Y)
    (hF : ∀ n, F n = S ∩ baseProj ⁻¹' V n)
    (hC : ∀ n, b '' C n = V n ∩ range b)
    (hcover : (⋃ n, F n) = S)
    (hd : Pairwise (fun i k => Disjoint (F i) (F k)))
    (hu : ∀ n, ∀ q ∈ F n, baseProj q ∈ range b ↔ ∃! p, p ∈ C n ∧ b p = baseProj q) :
    (∀ n, F n ∩ baseProj ⁻¹' range b = S ∩ baseProj ⁻¹' (b '' C n)) ∧
    (⋃ n, S ∩ baseProj ⁻¹' (b '' C n)) = S ∩ baseProj ⁻¹' range b ∧
    (∀ q ∈ S, ∃! n, q ∈ F n) ∧
    ∀ q ∈ S, baseProj q ∈ range b → ∃! n, q ∈ F n ∧ ∃! p, p ∈ C n ∧ b p = baseProj q := by
  have he (n : ℕ) : F n ∩ baseProj ⁻¹' range b = S ∩ baseProj ⁻¹' (b '' C n) := by
    rw [hF, hC, preimage_inter, inter_assoc]
  have hone (q : X) (hq : q ∈ S) : ∃! n, q ∈ F n := by
    rw [← hcover] at hq
    obtain ⟨n, hn⟩ := mem_iUnion.mp hq
    refine ⟨n, hn, ?_⟩
    intro i hi
    by_contra h
    exact Set.disjoint_left.mp (hd h) hi hn
  refine ⟨he, ?_, hone, ?_⟩
  · ext q
    constructor
    · intro h
      obtain ⟨n, hn⟩ := mem_iUnion.mp h
      rw [← he] at hn
      exact ⟨by rw [← hcover]; exact mem_iUnion.mpr ⟨n, hn.1⟩, hn.2⟩
    · rintro ⟨hq, hb⟩
      obtain ⟨n, hn, _⟩ := hone q hq
      exact mem_iUnion.mpr ⟨n, by rw [← he]; exact ⟨hn, hb⟩⟩
  · intro q hq hb
    obtain ⟨n, hn, huniq⟩ := hone q hq
    exact ⟨n, ⟨hn, (hu n q hn).mp hb⟩, fun i hi => huniq i hi.1⟩

theorem theSameCoreCoverPartitionsEveryPuncturedPhysicalShell :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  let M := Completion.Ambient d
  ∀ (D' : Completion.Surface d → AdaptedNormalChart G)
    (W : Completion.Surface d → Set (Model 2)) (s : ℝ)
    (P : M → M) (O : ℝ → Set M)
    (L₀ : Completion.Surface d → Model 2 → M),
  let Ω := ⋃ t, (D' t).chart.target
  0 < s →
  (∀ t, IsOpen (W t)) →
  (∀ t, (surfaceChart d t).symm t ∈ W t ∧ W t ⊆ (surfaceChart d t).source) →
  (∀ a : ℝ, 0 < a → a < s / 2 → EqOn (P ∘ P) P (O a)) →
  (∀ t, L₀ t = Completion.surfaceMap d ∘ surfaceChart d t) →
  (∀ t, (D' t).chart.source =
    {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
  (∀ t, ∀ w ∈ (D' t).chart.source,
    P ((D' t).chart w) = L₀ t (baseCoordinates w) ∧
    (∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a))) →
  let X := ASDGeometry.Complement G
  letI : MeasurableSpace X := borel X
  let ι := fun q : X => q.val
  ∃ e : ℕ → Completion.Surface d,
    let χ := fun n => surfaceChart d (e n)
    let T := fun n => χ n '' W (e n)
    let J := fun n => (D' (e n)).chart.target
    let V := fun n => L₀ (e n) '' W (e n)
    let D := fun n => W (e n) ∩ L₀ (e n) ⁻¹' disjointed V n
    let j := Completion.surfaceCore d
    let b := Completion.surfaceMap d ∘ j
    let U := fun n => j ⁻¹' T n
    let C := disjointed U
    let θ := fun n => (χ n).symm ∘ j
    let B := fun n => D n ∩ χ n ⁻¹' range j
    let B' := fun n => D n ∩ χ n ⁻¹' (range j)ᶜ
    (∀ n, IsOpen (T n)) ∧ (⋃ n, T n) = univ ∧
    (∀ n, IsOpen (U n)) ∧ (⋃ n, U n) = univ ∧
    (⋃ n, disjointed J n) = Ω ∧
    (⋃ n, disjointed V n) = range (Completion.surfaceMap d) ∧
    range (Completion.surfaceMap d) ⊆ Ω ∧
    (∀ n, MeasurableSet (C n)) ∧
    Pairwise (fun i k => Disjoint (C i) (C k)) ∧
    (⋃ n, C n) = univ ∧
    (∀ p, ∃! n, p ∈ C n) ∧
    (∀ n,
      C n = j ⁻¹' disjointed T n ∧
      C n = b ⁻¹' disjointed V n ∧
      C n ⊆ goodCorePatch d (e n) ∧
      MeasurableSet (D n) ∧ MeasurableSet (B n) ∧ MeasurableSet (B' n) ∧
      D n ⊆ W (e n) ∧
      χ n '' D n = disjointed T n ∧
      L₀ (e n) '' D n = disjointed V n ∧
      θ n '' C n = B n ∧
      χ n '' B n = j '' C n ∧
      InjOn (θ n) (C n) ∧
      (∀ p ∈ C n, θ n p ∈ B n ∧ χ n (θ n p) = j p) ∧
      (∀ p ∈ C n, L₀ (e n) (θ n p) = b p) ∧
      (∀ x, L₀ (e n) x ∈ range b ↔ χ n x ∈ range j) ∧
      B n = D n ∩ L₀ (e n) ⁻¹' range b ∧
      B' n = D n ∩ L₀ (e n) ⁻¹' (range b)ᶜ ∧
      L₀ (e n) '' B n = disjointed V n ∩ range b ∧
      L₀ (e n) '' B' n = disjointed V n ∩ (range b)ᶜ ∧
      Disjoint (B n) (B' n) ∧ B n ∪ B' n = D n ∧
      disjointed J n = Ω ∩ P ⁻¹' disjointed V n ∧
      P '' disjointed J n = disjointed V n ∧
      disjointed J n ∩ range (Completion.surfaceMap d) = disjointed V n ∧
      b '' C n = disjointed V n ∩ range b ∧
      disjointed J n ∩ P ⁻¹' range b = Ω ∩ P ⁻¹' (b '' C n) ∧
      (∀ y ∈ disjointed J n, P y ∈ range b ↔ ∃! p, p ∈ C n ∧ b p = P y) ∧
      ∀ z ∈ (D' (e n)).chart.source,
        (D' (e n)).chart z ∈ disjointed J n ↔ baseCoordinates z ∈ D n) ∧
    ∃ R₀ : M → ℝ,
      ContinuousOn R₀ Ω ∧
      (∀ t, ∀ z ∈ (D' t).chart.source, R₀ ((D' t).chart z) = normalRadius z) ∧
      (∀ y ∈ Ω, ∀ a : ℝ, 0 < a → (y ∈ O a ↔ R₀ y < a)) ∧
      (∀ q : X, ι q ∈ Ω → 0 < R₀ (ι q)) ∧
      ∀ R : ℝ, 0 < R → R < s / 2 →
      let S := {q : X | ι q ∈ Ω ∧ 0 < R₀ (ι q) ∧ R₀ (ι q) ≤ R}
      let F := fun n => (ι ⁻¹' disjointed J n) ∩ S
      MeasurableSet S ∧
      S = (ι ⁻¹' Ω) ∩ (⋂ a : ℝ, ⋂ (_ : R < a), ι ⁻¹' O a) ∧
      (∀ n, MeasurableSet (F n)) ∧
      Pairwise (fun i j => Disjoint (F i) (F j)) ∧
      (⋃ n, F n) = S ∧
      (∀ μ : Measure X, Pairwise (fun i j => AEDisjoint μ (F i) (F j)) ∧
        (⋃ n, F n) =ᵐ[μ] S) ∧
      (∀ n, F n = S ∩ (P ∘ ι) ⁻¹' disjointed V n) ∧
      (∀ n, F n ∩ (P ∘ ι) ⁻¹' range b = S ∩ (P ∘ ι) ⁻¹' (b '' C n)) ∧
      (⋃ n, S ∩ (P ∘ ι) ⁻¹' (b '' C n)) = S ∩ (P ∘ ι) ⁻¹' range b ∧
      (∀ q ∈ S, ∃! n, q ∈ F n) ∧
      (∀ q ∈ S, P (ι q) ∈ range b →
        ∃! n, q ∈ F n ∧ ∃! p, p ∈ C n ∧ b p = P (ι q)) ∧
      ∀ (q₀ : X) (n : ℕ),
        let c := D' (e n)
        let H := {z : Model 4 | z ∈ c.chart.source ∧ ¬ (z 2 = 0 ∧ z 3 = 0)}
        let τ : Model 4 → X := fun z =>
          if h : z ∈ H then normalChartPoint G c z h.1 h.2 else q₀
        let σ := fun q : X => c.chart.symm (ι q)
        let A := {z : Model 4 | baseCoordinates z ∈ D n ∧
          0 < normalRadius z ∧ normalRadius z ≤ R}
        let Z := {z : Model 4 | baseCoordinates z ∈ B n ∧
          0 < normalRadius z ∧ normalRadius z ≤ R}
        let Z' := {z : Model 4 | baseCoordinates z ∈ B' n ∧
          0 < normalRadius z ∧ normalRadius z ≤ R}
        MeasurableSet Z ∧ Z ⊆ A ∧
        τ '' Z = F n ∩ (P ∘ ι) ⁻¹' range b ∧
        σ '' (F n ∩ (P ∘ ι) ⁻¹' range b) = Z ∧
        MeasurableSet Z' ∧ Z' ⊆ A ∧
        τ '' Z' = F n ∩ (P ∘ ι) ⁻¹' (range b)ᶜ ∧
        σ '' (F n ∩ (P ∘ ι) ⁻¹' (range b)ᶜ) = Z' ∧
        MeasurableSet A ∧ A ⊆ H ∧ τ '' A = F n ∧ σ '' F n = A ∧
        InjOn τ A ∧ InjOn σ (F n) ∧ LeftInvOn σ τ A ∧ LeftInvOn τ σ (F n) ∧
        (∀ z ∈ A, ι (τ z) = c.chart z ∧ R₀ (ι (τ z)) = normalRadius z ∧
          P (ι (τ z)) = L₀ (e n) (baseCoordinates z)) ∧
        ∀ q ∈ F n, σ q ∈ A ∧ R₀ (ι q) = normalRadius (σ q) ∧
          P (ι q) = L₀ (e n) (baseCoordinates (σ q)) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  let _ := G.surfaceT2
  let _ := G.surfaceSecondCountable
  dsimp only
  intro D' W s P O L₀ hs hopen hW hid hL hsrc hread
  let Ω := ⋃ t, (D' t).chart.target
  let X := ASDGeometry.Complement G
  let _ : MeasurableSpace X := borel X
  let ι := fun q : X => q.val
  obtain ⟨e, ht, hcov, hu, hall, hJ, hV, hsurf, hmc, hdc, hcc, huc, hpieces⟩ :=
    theFirstTubeIndicesProjectOntoTheSameOpenCoreCover
      d D' W s P O L₀ hs hopen hW hid hL hsrc hread
  let χ := fun n => surfaceChart d (e n)
  let T := fun n => χ n '' W (e n)
  let J := fun n => (D' (e n)).chart.target
  let V := fun n => L₀ (e n) '' W (e n)
  let D := fun n => W (e n) ∩ L₀ (e n) ⁻¹' disjointed V n
  let j := Completion.surfaceCore d
  let b := Completion.surfaceMap d ∘ j
  let U := fun n => j ⁻¹' T n
  let C := disjointed U
  let B := fun n => D n ∩ χ n ⁻¹' range j
  let B' := fun n => D n ∩ χ n ⁻¹' (range j)ᶜ
  have hdata (n : ℕ) :
      MeasurableSet (D n) ∧ MeasurableSet (B n) ∧ MeasurableSet (B' n) ∧
      D n ⊆ W (e n) ∧
      B n = D n ∩ L₀ (e n) ⁻¹' range b ∧
      B' n = D n ∩ L₀ (e n) ⁻¹' (range b)ᶜ ∧
      disjointed J n = Ω ∩ P ⁻¹' disjointed V n ∧
      b '' C n = disjointed V n ∩ range b ∧
      (∀ y ∈ disjointed J n, P y ∈ range b ↔ ∃! p, p ∈ C n ∧ b p = P y) ∧
      ∀ z ∈ (D' (e n)).chart.source,
        (D' (e n)).chart z ∈ disjointed J n ↔ baseCoordinates z ∈ D n := by
    obtain ⟨_, _, _, hm, hmB, hmB', hw, _, _, _, _, _, _, _, _, hin, hout,
      _, _, _, _, hp, _, _, him, _, hone, hz⟩ := hpieces n
    exact ⟨hm, hmB, hmB', hw, hin, hout, hp, him, hone, hz⟩
  obtain ⟨_, R₀, hc, _, _, htest, hradius, _, _, hpos, _⟩ :=
    theSameTubeRadiusReadsEveryPhysicalNormalVector G D' W s O hsurf hsrc
      (fun t w hw => (hread t w hw).2)
  refine ⟨e, ht, hcov, hu, hall, hJ, hV, hsurf, hmc, hdc, hcc, huc, hpieces,
    R₀, hc, hradius, htest, hpos, ?_⟩
  intro R hR hr
  let S := {q : X | ι q ∈ Ω ∧ 0 < R₀ (ι q) ∧ R₀ (ι q) ≤ R}
  let F := fun n => (ι ⁻¹' disjointed J n) ∩ S
  have hbase (n : ℕ) :
      ∀ z ∈ (D' (e n)).chart.source,
        (D' (e n)).chart z ∈ disjointed J n ↔ baseCoordinates z ∈ D n :=
    (hdata n).2.2.2.2.2.2.2.2.2
  have hpiece (q₀ : X) (n : ℕ) :=
    onePhysicalPiece G (D' (e n)) (W (e n)) (D n) s R P (L₀ (e n)) R₀
      Ω (disjointed J n) (hdata n).2.2.2.1 (hdata n).1 hr (hsrc (e n))
      (disjointed_subset J n) (subset_iUnion (fun t => (D' t).chart.target) (e n))
      (hbase n) (fun z hz => (hread (e n) z hz).1) (hradius (e n)) q₀
  have hmeas (n : ℕ) : MeasurableSet (F n) := by
    by_cases h : (F n).Nonempty
    · obtain ⟨q, _⟩ := h
      exact (hpiece q n).1
    · rw [Set.not_nonempty_iff_eq_empty.mp h]
      exact MeasurableSet.empty
  obtain ⟨hshell, hd, he, hae⟩ :=
    restrictPartition ι Ω J hJ S (fun _ hq => hq.1) F (fun _ => rfl) hmeas
  have hlevels := closedUpperEndpoint ι Ω O R₀ R hR htest hpos
  have hF (n : ℕ) : F n = S ∩ (P ∘ ι) ⁻¹' disjointed V n := by
    ext q
    change (ι q ∈ disjointed J n ∧ q ∈ S) ↔ (q ∈ S ∧ P (ι q) ∈ disjointed V n)
    have hp : disjointed J n = Ω ∩ P ⁻¹' disjointed V n := (hdata n).2.2.2.2.2.2.1
    rw [hp]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1⟩⟩
  obtain ⟨hcut, hunion, hindex, hpoint⟩ :=
    shellOverCore b (P ∘ ι) S F C (disjointed V) hF
      (fun n => (hdata n).2.2.2.2.2.2.2.1) he hd
      (fun n q hq => (hdata n).2.2.2.2.2.2.2.2.1 (ι q) hq.1)
  refine ⟨hshell, hlevels, hmeas, hd, he, hae, hF, hcut, hunion, hindex, hpoint, ?_⟩
  intro q₀ n
  let c := D' (e n)
  let H := {z : Model 4 | z ∈ c.chart.source ∧ ¬ (z 2 = 0 ∧ z 3 = 0)}
  let τ : Model 4 → X := fun z =>
    if h : z ∈ H then normalChartPoint G c z h.1 h.2 else q₀
  let σ := fun q : X => c.chart.symm (ι q)
  let A := {z : Model 4 | baseCoordinates z ∈ D n ∧
    0 < normalRadius z ∧ normalRadius z ≤ R}
  obtain ⟨_, hmB, hmB', _, hin, hout, _⟩ := hdata n
  have hfull := (hpiece q₀ n).2
  have hτ : τ '' A = F n := hfull.2.2.1
  have hl : LeftInvOn σ τ A := hfull.2.2.2.2.2.2.1
  have hp (z : Model 4) (hz : z ∈ A) :
      (P ∘ ι) (τ z) = L₀ (e n) (baseCoordinates z) :=
    (hfull.2.2.2.2.2.2.2.2.1 z hz).2.2
  obtain ⟨hmZ, hsZ, himZ, hinvZ⟩ :=
    cutCylinder τ σ (P ∘ ι) (L₀ (e n)) (range b) R (D n) (B n) (F n)
      hin hmB A rfl hτ hl hp
  obtain ⟨hmZ', hsZ', himZ', hinvZ'⟩ :=
    cutCylinder τ σ (P ∘ ι) (L₀ (e n)) (range b)ᶜ R (D n) (B' n) (F n)
      hout hmB' A rfl hτ hl hp
  exact ⟨hmZ, hsZ, himZ, hinvZ, hmZ', hsZ', himZ', hinvZ', hfull⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  let M := Completion.Ambient d
  ∀ (D' : Completion.Surface d → AdaptedNormalChart G)
    (W : Completion.Surface d → Set (Model 2)) (s : ℝ)
    (P : M → M) (O : ℝ → Set M)
    (L₀ : Completion.Surface d → Model 2 → M),
  let Ω := ⋃ t, (D' t).chart.target
  0 < s →
  (∀ t, IsOpen (W t)) →
  (∀ t, (surfaceChart d t).symm t ∈ W t ∧ W t ⊆ (surfaceChart d t).source) →
  (∀ a : ℝ, 0 < a → a < s / 2 → EqOn (P ∘ P) P (O a)) →
  (∀ t, L₀ t = Completion.surfaceMap d ∘ surfaceChart d t) →
  (∀ t, (D' t).chart.source =
    {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
  (∀ t, ∀ w ∈ (D' t).chart.source,
    P ((D' t).chart w) = L₀ t (baseCoordinates w) ∧
    (∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a))) →
  let X := ASDGeometry.Complement G
  letI : MeasurableSpace X := borel X
  let ι := fun q : X => q.val
  ∃ e : ℕ → Completion.Surface d,
    let χ := fun n => surfaceChart d (e n)
    let T := fun n => χ n '' W (e n)
    let J := fun n => (D' (e n)).chart.target
    let V := fun n => L₀ (e n) '' W (e n)
    let D := fun n => W (e n) ∩ L₀ (e n) ⁻¹' disjointed V n
    let j := Completion.surfaceCore d
    let b := Completion.surfaceMap d ∘ j
    let U := fun n => j ⁻¹' T n
    let C := disjointed U
    let θ := fun n => (χ n).symm ∘ j
    let B := fun n => D n ∩ χ n ⁻¹' range j
    let B' := fun n => D n ∩ χ n ⁻¹' (range j)ᶜ
    (∀ n, IsOpen (T n)) ∧ (⋃ n, T n) = univ ∧
    (∀ n, IsOpen (U n)) ∧ (⋃ n, U n) = univ ∧
    (⋃ n, disjointed J n) = Ω ∧
    (⋃ n, disjointed V n) = range (Completion.surfaceMap d) ∧
    range (Completion.surfaceMap d) ⊆ Ω ∧
    (∀ n, MeasurableSet (C n)) ∧
    Pairwise (fun i k => Disjoint (C i) (C k)) ∧
    (⋃ n, C n) = univ ∧
    (∀ p, ∃! n, p ∈ C n) ∧
    (∀ n,
      C n = j ⁻¹' disjointed T n ∧
      C n = b ⁻¹' disjointed V n ∧
      C n ⊆ goodCorePatch d (e n) ∧
      MeasurableSet (D n) ∧ MeasurableSet (B n) ∧ MeasurableSet (B' n) ∧
      D n ⊆ W (e n) ∧
      χ n '' D n = disjointed T n ∧
      L₀ (e n) '' D n = disjointed V n ∧
      θ n '' C n = B n ∧
      χ n '' B n = j '' C n ∧
      InjOn (θ n) (C n) ∧
      (∀ p ∈ C n, θ n p ∈ B n ∧ χ n (θ n p) = j p) ∧
      (∀ p ∈ C n, L₀ (e n) (θ n p) = b p) ∧
      (∀ x, L₀ (e n) x ∈ range b ↔ χ n x ∈ range j) ∧
      B n = D n ∩ L₀ (e n) ⁻¹' range b ∧
      B' n = D n ∩ L₀ (e n) ⁻¹' (range b)ᶜ ∧
      L₀ (e n) '' B n = disjointed V n ∩ range b ∧
      L₀ (e n) '' B' n = disjointed V n ∩ (range b)ᶜ ∧
      Disjoint (B n) (B' n) ∧ B n ∪ B' n = D n ∧
      disjointed J n = Ω ∩ P ⁻¹' disjointed V n ∧
      P '' disjointed J n = disjointed V n ∧
      disjointed J n ∩ range (Completion.surfaceMap d) = disjointed V n ∧
      b '' C n = disjointed V n ∩ range b ∧
      disjointed J n ∩ P ⁻¹' range b = Ω ∩ P ⁻¹' (b '' C n) ∧
      (∀ y ∈ disjointed J n, P y ∈ range b ↔ ∃! p, p ∈ C n ∧ b p = P y) ∧
      ∀ z ∈ (D' (e n)).chart.source,
        (D' (e n)).chart z ∈ disjointed J n ↔ baseCoordinates z ∈ D n) ∧
    ∃ R₀ : M → ℝ,
      ContinuousOn R₀ Ω ∧
      (∀ t, ∀ z ∈ (D' t).chart.source, R₀ ((D' t).chart z) = normalRadius z) ∧
      (∀ y ∈ Ω, ∀ a : ℝ, 0 < a → (y ∈ O a ↔ R₀ y < a)) ∧
      (∀ q : X, ι q ∈ Ω → 0 < R₀ (ι q)) ∧
      ∀ R : ℝ, 0 < R → R < s / 2 →
      let S := {q : X | ι q ∈ Ω ∧ 0 < R₀ (ι q) ∧ R₀ (ι q) ≤ R}
      let F := fun n => (ι ⁻¹' disjointed J n) ∩ S
      MeasurableSet S ∧
      S = (ι ⁻¹' Ω) ∩ (⋂ a : ℝ, ⋂ (_ : R < a), ι ⁻¹' O a) ∧
      (∀ n, MeasurableSet (F n)) ∧
      Pairwise (fun i j => Disjoint (F i) (F j)) ∧
      (⋃ n, F n) = S ∧
      (∀ μ : Measure X, Pairwise (fun i j => AEDisjoint μ (F i) (F j)) ∧
        (⋃ n, F n) =ᵐ[μ] S) ∧
      (∀ n, F n = S ∩ (P ∘ ι) ⁻¹' disjointed V n) ∧
      (∀ n, F n ∩ (P ∘ ι) ⁻¹' range b = S ∩ (P ∘ ι) ⁻¹' (b '' C n)) ∧
      (⋃ n, S ∩ (P ∘ ι) ⁻¹' (b '' C n)) = S ∩ (P ∘ ι) ⁻¹' range b ∧
      (∀ q ∈ S, ∃! n, q ∈ F n) ∧
      (∀ q ∈ S, P (ι q) ∈ range b →
        ∃! n, q ∈ F n ∧ ∃! p, p ∈ C n ∧ b p = P (ι q)) ∧
      ∀ (q₀ : X) (n : ℕ),
        let c := D' (e n)
        let H := {z : Model 4 | z ∈ c.chart.source ∧ ¬ (z 2 = 0 ∧ z 3 = 0)}
        let τ : Model 4 → X := fun z =>
          if h : z ∈ H then normalChartPoint G c z h.1 h.2 else q₀
        let σ := fun q : X => c.chart.symm (ι q)
        let A := {z : Model 4 | baseCoordinates z ∈ D n ∧
          0 < normalRadius z ∧ normalRadius z ≤ R}
        let Z := {z : Model 4 | baseCoordinates z ∈ B n ∧
          0 < normalRadius z ∧ normalRadius z ≤ R}
        let Z' := {z : Model 4 | baseCoordinates z ∈ B' n ∧
          0 < normalRadius z ∧ normalRadius z ≤ R}
        MeasurableSet Z ∧ Z ⊆ A ∧
        τ '' Z = F n ∩ (P ∘ ι) ⁻¹' range b ∧
        σ '' (F n ∩ (P ∘ ι) ⁻¹' range b) = Z ∧
        MeasurableSet Z' ∧ Z' ⊆ A ∧
        τ '' Z' = F n ∩ (P ∘ ι) ⁻¹' (range b)ᶜ ∧
        σ '' (F n ∩ (P ∘ ι) ⁻¹' (range b)ᶜ) = Z' ∧
        MeasurableSet A ∧ A ⊆ H ∧ τ '' A = F n ∧ σ '' F n = A ∧
        InjOn τ A ∧ InjOn σ (F n) ∧ LeftInvOn σ τ A ∧ LeftInvOn τ σ (F n) ∧
        (∀ z ∈ A, ι (τ z) = c.chart z ∧ R₀ (ι (τ z)) = normalRadius z ∧
          P (ι (τ z)) = L₀ (e n) (baseCoordinates z)) ∧
        ∀ q ∈ F n, σ q ∈ A ∧ R₀ (ι q) = normalRadius (σ q) ∧
          P (ι q) = L₀ (e n) (baseCoordinates (σ q)) := theSameCoreCoverPartitionsEveryPuncturedPhysicalShell

end KnotHolonomy.ProofExecution20261113.OriginalTheSameCoreCoverPartitionsEveryPuncturedPhysicalShell
