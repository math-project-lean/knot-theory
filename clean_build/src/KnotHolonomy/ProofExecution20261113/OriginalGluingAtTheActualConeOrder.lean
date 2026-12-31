import KnotHolonomy.ProofExecution20261113.OriginalConeChartPullsMetricAndAngularFormToTheActualComplement

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.FullContracts20261013.ASDGeometry

open OriginalConeChartPullsMetricAndAngularFormToTheActualComplement

namespace KnotHolonomy.ProofExecution20261113.OriginalGluingAtTheActualConeOrder

-- Use a default section off the union. In particular the index type
-- can be empty, and no smoothness across the frontier is required.
set_option maxHeartbeats 900000 in
private theorem extend_sections {P ι : Type} (V : ι → Set P)
    (F : P → Type) (zero : ∀ q, F q) (s : ι → ∀ q, F q)
    (agree : ∀ i j, ∀ q ∈ V i ∩ V j, s i q = s j q) :
    ∃ t : ∀ q, F q, ∀ i, ∀ q ∈ V i, t q = s i q := by
  classical
  let t : ∀ q, F q := fun q =>
    if h : ∃ i, q ∈ V i then s h.choose q else zero q
  refine ⟨t, ?_⟩
  intro i q hq
  have h : ∃ j, q ∈ V j := ⟨i, hq⟩
  dsimp only [t]
  rw [dite_eq_left h]
  exact agree h.choose i q ⟨h.choose_spec, hq⟩

-- On the tangent bundle the preimages form an open cover of the
-- relevant domain, even when the V i do not cover the whole base.
set_option maxHeartbeats 900000 in
private theorem bundle_smooth {P : Type} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    [IsManifold (𝓡 4) ∞ P] {ι : Type} (V : ι → Set P)
    (ho : ∀ i, IsOpen (V i))
    (f : TangentBundle (𝓡 4) P → ℝ)
    (g : ι → TangentBundle (𝓡 4) P → ℝ)
    (hg : ∀ i, ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞ (g i)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' V i))
    (he : ∀ i, ∀ t : TangentBundle (𝓡 4) P, t.proj ∈ V i → f t = g i t) :
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞ f
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' (⋃ i, V i)) := by
  have hπ : ContMDiff (𝓡 4).tangent (𝓡 4) ∞
      (fun t : TangentBundle (𝓡 4) P => t.proj) := contMDiff_proj _
  intro t ht
  change t.proj ∈ ⋃ i, V i at ht
  obtain ⟨i, hi⟩ := mem_iUnion.mp ht
  have hf : ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞ f
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' V i) :=
    (hg i).congr (fun x hx => he i x hx)
  have hn : (Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' V i ∈ 𝓝 t :=
    ((ho i).preimage hπ.continuous).mem_nhds hi
  exact (hf.contMDiffAt hn).contMDiffWithinAt

set_option maxHeartbeats 900000 in
private theorem base_smooth {P : Type} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    {ι : Type} (V : ι → Set P) (ho : ∀ i, IsOpen (V i))
    (r : P → ℝ) (R : ι → P → ℝ)
    (hr : ∀ i, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ (R i) (V i))
    (he : ∀ i, ∀ q ∈ V i, r q = R i q) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ r (⋃ i, V i) := by
  intro q hq
  obtain ⟨i, hi⟩ := mem_iUnion.mp hq
  have h : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ r (V i) :=
    (hr i).congr (he i)
  exact (h.contMDiffAt ((ho i).mem_nhds hi)).contMDiffWithinAt

set_option maxHeartbeats 900000 in
private theorem glue_fields :
∀ (P : Type) [TopologicalSpace P] [ChartedSpace (Model 4) P]
    [IsManifold (𝓡 4) ∞ P] (ι : Type) (V : ι → Set P),
  (∀ i, IsOpen (V i)) →
  ∀ (B : ι → ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ)
    (η : ι → ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ) (R : ι → P → ℝ),
    (∀ i, ∀ q ∈ V i, ∀ u v, B i q u v = B i q v u) →
    (∀ i, ∀ q ∈ V i, ∀ u, u ≠ 0 → 0 < B i q u u) →
    (∀ i, ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) P => B i t.proj t.2 t.2)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' V i)) →
    (∀ i, ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) P => η i t.proj t.2)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' V i)) →
    (∀ i, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ (R i) (V i)) →
    (∀ i j, ∀ q ∈ V i ∩ V j, ∀ u v, B i q u v = B j q u v) →
    (∀ i j, ∀ q ∈ V i ∩ V j, ∀ u, η i q u = η j q u) →
    (∀ i j, ∀ q ∈ V i ∩ V j, R i q = R j q) →
    let O := ⋃ i, V i
    ∃ (C : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (omegaForm : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ) (r : P → ℝ),
      (∀ q ∈ O, ∀ u v, C q u v = C q v u) ∧
      (∀ q ∈ O, ∀ u, u ≠ 0 → 0 < C q u u) ∧
      ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) P => C t.proj t.2 t.2)
        ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' O) ∧
      ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) P => omegaForm t.proj t.2)
        ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' O) ∧
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ r O ∧
      (∀ i, ∀ q ∈ V i, C q = B i q) ∧
      (∀ i, ∀ q ∈ V i, omegaForm q = η i q) ∧
      (∀ i, ∀ q ∈ V i, r q = R i q) := by
  intro P _ _ _ ι V ho B η R hsym hpos hB hη hR eB eη eR
  obtain ⟨C, hC⟩ := extend_sections V
    (fun q => TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ)
    (fun _ => 0) B (by
      intro i j q hq
      apply ContinuousLinearMap.ext
      intro u
      apply ContinuousLinearMap.ext
      intro v
      exact eB i j q hq u v)
  obtain ⟨omegaForm, homegaForm⟩ := extend_sections V
    (fun q => TangentSpace (𝓡 4) q →L[ℝ] ℝ)
    (fun _ => 0) η (by
      intro i j q hq
      apply ContinuousLinearMap.ext
      intro u
      exact eη i j q hq u)
  obtain ⟨r, hr⟩ := extend_sections V (fun _ => ℝ) (fun _ => 0) R eR
  refine ⟨C, omegaForm, r, ?_, ?_, ?_, ?_, base_smooth V ho r R hR hr, hC, homegaForm, hr⟩
  · intro q hq u v
    obtain ⟨i, hi⟩ := mem_iUnion.mp hq
    rw [hC i q hi]
    exact hsym i q hi u v
  · intro q hq u hu
    obtain ⟨i, hi⟩ := mem_iUnion.mp hq
    rw [hC i q hi]
    exact hpos i q hi u hu
  · refine bundle_smooth V ho _
      (fun i t => B i t.proj t.2 t.2) hB ?_
    intro i t ht
    rw [hC i t.proj ht]
  · refine bundle_smooth V ho _
      (fun i t => η i t.proj t.2) hη ?_
    intro i t ht
    rw [homegaForm i t.proj ht]

set_option maxHeartbeats 900000 in
private theorem glue_metric :
∀ (P : Type) [TopologicalSpace P] [ChartedSpace (Model 4) P]
    [IsManifold (𝓡 4) ∞ P] (ι : Type) (V : ι → Set P),
  (∀ i, IsOpen (V i)) →
  ∀ (B : ι → ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ i, ∀ q ∈ V i, ∀ u v, B i q u v = B i q v u) →
    (∀ i, ∀ q ∈ V i, ∀ u, u ≠ 0 → 0 < B i q u u) →
    (∀ i, ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) P => B i t.proj t.2 t.2)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' V i)) →
    (∀ i j, ∀ q ∈ V i ∩ V j, ∀ u v, B i q u v = B j q u v) →
    let O := ⋃ i, V i
    ∃ (C : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ),
      (∀ q ∈ O, ∀ u v, C q u v = C q v u) ∧
      (∀ q ∈ O, ∀ u, u ≠ 0 → 0 < C q u u) ∧
      ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) P => C t.proj t.2 t.2)
        ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' O) ∧
      (∀ i, ∀ q ∈ V i, C q = B i q) := by
  intro P _ _ _ ι V ho B hsym hpos hB eB
  let η : ι → ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ := fun _ _ => 0
  let R : ι → P → ℝ := fun _ _ => 0
  have hη : ∀ i, ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) P => η i t.proj t.2)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' V i) := by
    intro i
    change ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun _ : TangentBundle (𝓡 4) P => (0 : ℝ)) _
    exact contMDiffOn_const
  have hR : ∀ i, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ (R i) (V i) :=
    fun _ => contMDiffOn_const
  obtain ⟨C, _, _, hs, hp, hc, _, _, he, _, _⟩ :=
    glue_fields P ι V ho B η R hsym hpos hB hη hR eB
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  exact ⟨C, hs, hp, hc, he⟩

-- Use the same inverse chart for the radius on the whole target and
-- for its evaluation at each off-axis point. No compatibility between
-- charts is needed to select the family.
set_option maxHeartbeats 1200000 in
private theorem chartwise_fields :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  let P := ASDGeometry.Complement G
  ∀ (ν : ℕ), 0 < ν →
  ∀ (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ)
    (D : Completion.Surface d → AdaptedNormalChart G),
    (∀ a, ContDiff ℝ ∞ (A a)) →
    let V : Completion.Surface d → Set P := fun a => {q | q.val ∈ (D a).chart.target}
    ∃ (B : Completion.Surface d → ∀ q : P,
          TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (η : Completion.Surface d → ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (R : Completion.Surface d → P → ℝ),
      (∀ i, ∀ q ∈ V i, ∀ u v, B i q u v = B i q v u) ∧
      (∀ i, ∀ q ∈ V i, ∀ u, u ≠ 0 → 0 < B i q u u) ∧
      (∀ i, ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) P => B i t.proj t.2 t.2)
        ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' V i)) ∧
      (∀ i, ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) P => η i t.proj t.2)
        ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' V i)) ∧
      (∀ i, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ (R i) (V i)) ∧
      ∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
        Bijective (normalChartVector G (D a) x hx hn) ∧
        (∀ u v, B a (normalChartPoint G (D a) x hx hn)
          (normalChartVector G (D a) x hx hn u)
          (normalChartVector G (D a) x hx hn v) = coneTensor ν (b a) (A a) x u v) ∧
        (∀ u, η a (normalChartPoint G (D a) x hx hn)
          (normalChartVector G (D a) x hx hn u) =
            angularCoefficient x u + A a (baseCoordinates x) (baseCoordinates u)) ∧
        R a (normalChartPoint G (D a) x hx hn) = normalRadius x := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let P := ASDGeometry.Complement G
  dsimp only
  intro ν hν b A D hA
  let V : Completion.Surface d → Set P := fun a => {q | q.val ∈ (D a).chart.target}
  let R : Completion.Surface d → P → ℝ := fun a q =>
    normalRadius ((D a).chart.symm q.val)
  choose B η hlocal using fun a : Completion.Surface d =>
    cone_chart_pulls_metric_and_angular_form_to_the_actual_complement
      d (D a) ν hν (b a) (A a) (hA a)
  have heval : ∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
        Bijective (normalChartVector G (D a) x hx hn) ∧
        (∀ u v, B a (normalChartPoint G (D a) x hx hn)
          (normalChartVector G (D a) x hx hn u)
          (normalChartVector G (D a) x hx hn v) = coneTensor ν (b a) (A a) x u v) ∧
        (∀ u, η a (normalChartPoint G (D a) x hx hn)
          (normalChartVector G (D a) x hx hn u) =
            angularCoefficient x u + A a (baseCoordinates x) (baseCoordinates u)) ∧
        R a (normalChartPoint G (D a) x hx hn) = normalRadius x := by
    intro a x hx hn
    obtain ⟨hbij, hB, hη⟩ := (hlocal a).2.2.2.2.2 x hx hn
    refine ⟨hbij, hB, hη, ?_⟩
    exact congrArg normalRadius ((D a).chart.left_inv hx)
  have hsym : ∀ i, ∀ q ∈ V i, ∀ u v, B i q u v = B i q v u :=
    fun i q _ => (hlocal i).1 q
  have hpos : ∀ i, ∀ q ∈ V i, ∀ u, u ≠ 0 → 0 < B i q u u :=
    fun i => (hlocal i).2.1
  have hBs : ∀ i, ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) P => B i t.proj t.2 t.2)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' V i) :=
    fun i => (hlocal i).2.2.1
  have hηs : ∀ i, ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) P => η i t.proj t.2)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' V i) :=
    fun i => (hlocal i).2.2.2.1
  have hRs : ∀ i, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ (R i) (V i) :=
    fun i => (hlocal i).2.2.2.2.1
  exact ⟨B, η, R, hsym, hpos, hBs, hηs, hRs, heval⟩

set_option maxHeartbeats 1200000 in
theorem gluingAtConeOrder :
∀ {K : Representative} (d : ImmersedDisk K) (ν : ℕ), 0 < ν →
  let G := CompletionGeometryAssembly.geometryData d
  let P := ASDGeometry.Complement G
  ((∀ (ι : Type) (V : ι → Set P),
    (∀ i, IsOpen (V i)) →
    ∀ (B : ι → ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (η : ι → ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ) (R : ι → P → ℝ),
      (∀ i, ∀ q ∈ V i, ∀ u v, B i q u v = B i q v u) →
      (∀ i, ∀ q ∈ V i, ∀ u, u ≠ 0 → 0 < B i q u u) →
      (∀ i, ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) P => B i t.proj t.2 t.2)
        ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' V i)) →
      (∀ i, ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) P => η i t.proj t.2)
        ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' V i)) →
      (∀ i, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ (R i) (V i)) →
      (∀ i j, ∀ q ∈ V i ∩ V j, ∀ u v, B i q u v = B j q u v) →
      (∀ i j, ∀ q ∈ V i ∩ V j, ∀ u, η i q u = η j q u) →
      (∀ i j, ∀ q ∈ V i ∩ V j, R i q = R j q) →
      let O := ⋃ i, V i
      ∃ (C : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ)
        (omegaForm : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ) (r : P → ℝ),
        (∀ q ∈ O, ∀ u v, C q u v = C q v u) ∧
        (∀ q ∈ O, ∀ u, u ≠ 0 → 0 < C q u u) ∧
        ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
          (fun t : TangentBundle (𝓡 4) P => C t.proj t.2 t.2)
          ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' O) ∧
        ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
          (fun t : TangentBundle (𝓡 4) P => omegaForm t.proj t.2)
          ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' O) ∧
        ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ r O ∧
        (∀ i, ∀ q ∈ V i, C q = B i q) ∧
        (∀ i, ∀ q ∈ V i, omegaForm q = η i q) ∧
        (∀ i, ∀ q ∈ V i, r q = R i q)) ∧
  (∀ (ι : Type) (V : ι → Set P),
    (∀ i, IsOpen (V i)) →
    ∀ (B : ι → ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ),
      (∀ i, ∀ q ∈ V i, ∀ u v, B i q u v = B i q v u) →
      (∀ i, ∀ q ∈ V i, ∀ u, u ≠ 0 → 0 < B i q u u) →
      (∀ i, ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) P => B i t.proj t.2 t.2)
        ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' V i)) →
      (∀ i j, ∀ q ∈ V i ∩ V j, ∀ u v, B i q u v = B j q u v) →
      let O := ⋃ i, V i
      ∃ (C : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ),
        (∀ q ∈ O, ∀ u v, C q u v = C q v u) ∧
        (∀ q ∈ O, ∀ u, u ≠ 0 → 0 < C q u u) ∧
        ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
          (fun t : TangentBundle (𝓡 4) P => C t.proj t.2 t.2)
          ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' O) ∧
        (∀ i, ∀ q ∈ V i, C q = B i q))) ∧
  (∀ (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
      (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ)
      (D : Completion.Surface d → AdaptedNormalChart G),
      (∀ a, ContDiff ℝ ∞ (A a)) →
      let V : Completion.Surface d → Set P := fun a => {q | q.val ∈ (D a).chart.target}
      ∃ (B : Completion.Surface d → ∀ q : P,
            TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ)
        (η : Completion.Surface d → ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
        (R : Completion.Surface d → P → ℝ),
        (∀ i, ∀ q ∈ V i, ∀ u v, B i q u v = B i q v u) ∧
        (∀ i, ∀ q ∈ V i, ∀ u, u ≠ 0 → 0 < B i q u u) ∧
        (∀ i, ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
          (fun t : TangentBundle (𝓡 4) P => B i t.proj t.2 t.2)
          ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' V i)) ∧
        (∀ i, ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
          (fun t : TangentBundle (𝓡 4) P => η i t.proj t.2)
          ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' V i)) ∧
        (∀ i, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ (R i) (V i)) ∧
        ∀ (a : Completion.Surface d) (x : Model 4)
          (hx : x ∈ (D a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
          Bijective (normalChartVector G (D a) x hx hn) ∧
          (∀ u v, B a (normalChartPoint G (D a) x hx hn)
            (normalChartVector G (D a) x hx hn u)
            (normalChartVector G (D a) x hx hn v) = coneTensor ν (b a) (A a) x u v) ∧
          (∀ u, η a (normalChartPoint G (D a) x hx hn)
            (normalChartVector G (D a) x hx hn u) =
              angularCoefficient x u + A a (baseCoordinates x) (baseCoordinates u)) ∧
          R a (normalChartPoint G (D a) x hx hn) = normalRadius x) := by
  intro K d ν hν
  let G := CompletionGeometryAssembly.geometryData d
  let P := ASDGeometry.Complement G
  exact ⟨⟨glue_fields P, glue_metric P⟩, chartwise_fields d ν hν⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (ν : ℕ), 0 < ν →
  let G := CompletionGeometryAssembly.geometryData d
  let P := ASDGeometry.Complement G
  ((∀ (ι : Type) (V : ι → Set P),
    (∀ i, IsOpen (V i)) →
    ∀ (B : ι → ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (η : ι → ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ) (R : ι → P → ℝ),
      (∀ i, ∀ q ∈ V i, ∀ u v, B i q u v = B i q v u) →
      (∀ i, ∀ q ∈ V i, ∀ u, u ≠ 0 → 0 < B i q u u) →
      (∀ i, ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) P => B i t.proj t.2 t.2)
        ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' V i)) →
      (∀ i, ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) P => η i t.proj t.2)
        ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' V i)) →
      (∀ i, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ (R i) (V i)) →
      (∀ i j, ∀ q ∈ V i ∩ V j, ∀ u v, B i q u v = B j q u v) →
      (∀ i j, ∀ q ∈ V i ∩ V j, ∀ u, η i q u = η j q u) →
      (∀ i j, ∀ q ∈ V i ∩ V j, R i q = R j q) →
      let O := ⋃ i, V i
      ∃ (C : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ)
        (omegaForm : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ) (r : P → ℝ),
        (∀ q ∈ O, ∀ u v, C q u v = C q v u) ∧
        (∀ q ∈ O, ∀ u, u ≠ 0 → 0 < C q u u) ∧
        ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
          (fun t : TangentBundle (𝓡 4) P => C t.proj t.2 t.2)
          ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' O) ∧
        ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
          (fun t : TangentBundle (𝓡 4) P => omegaForm t.proj t.2)
          ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' O) ∧
        ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ r O ∧
        (∀ i, ∀ q ∈ V i, C q = B i q) ∧
        (∀ i, ∀ q ∈ V i, omegaForm q = η i q) ∧
        (∀ i, ∀ q ∈ V i, r q = R i q)) ∧
  (∀ (ι : Type) (V : ι → Set P),
    (∀ i, IsOpen (V i)) →
    ∀ (B : ι → ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ),
      (∀ i, ∀ q ∈ V i, ∀ u v, B i q u v = B i q v u) →
      (∀ i, ∀ q ∈ V i, ∀ u, u ≠ 0 → 0 < B i q u u) →
      (∀ i, ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) P => B i t.proj t.2 t.2)
        ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' V i)) →
      (∀ i j, ∀ q ∈ V i ∩ V j, ∀ u v, B i q u v = B j q u v) →
      let O := ⋃ i, V i
      ∃ (C : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ),
        (∀ q ∈ O, ∀ u v, C q u v = C q v u) ∧
        (∀ q ∈ O, ∀ u, u ≠ 0 → 0 < C q u u) ∧
        ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
          (fun t : TangentBundle (𝓡 4) P => C t.proj t.2 t.2)
          ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' O) ∧
        (∀ i, ∀ q ∈ V i, C q = B i q))) ∧
  (∀ (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
      (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ)
      (D : Completion.Surface d → AdaptedNormalChart G),
      (∀ a, ContDiff ℝ ∞ (A a)) →
      let V : Completion.Surface d → Set P := fun a => {q | q.val ∈ (D a).chart.target}
      ∃ (B : Completion.Surface d → ∀ q : P,
            TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ)
        (η : Completion.Surface d → ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
        (R : Completion.Surface d → P → ℝ),
        (∀ i, ∀ q ∈ V i, ∀ u v, B i q u v = B i q v u) ∧
        (∀ i, ∀ q ∈ V i, ∀ u, u ≠ 0 → 0 < B i q u u) ∧
        (∀ i, ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
          (fun t : TangentBundle (𝓡 4) P => B i t.proj t.2 t.2)
          ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' V i)) ∧
        (∀ i, ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
          (fun t : TangentBundle (𝓡 4) P => η i t.proj t.2)
          ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' V i)) ∧
        (∀ i, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ (R i) (V i)) ∧
        ∀ (a : Completion.Surface d) (x : Model 4)
          (hx : x ∈ (D a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
          Bijective (normalChartVector G (D a) x hx hn) ∧
          (∀ u v, B a (normalChartPoint G (D a) x hx hn)
            (normalChartVector G (D a) x hx hn u)
            (normalChartVector G (D a) x hx hn v) = coneTensor ν (b a) (A a) x u v) ∧
          (∀ u, η a (normalChartPoint G (D a) x hx hn)
            (normalChartVector G (D a) x hx hn u) =
              angularCoefficient x u + A a (baseCoordinates x) (baseCoordinates u)) ∧
          R a (normalChartPoint G (D a) x hx hn) = normalRadius x) := gluingAtConeOrder

end KnotHolonomy.ProofExecution20261113.OriginalGluingAtTheActualConeOrder
