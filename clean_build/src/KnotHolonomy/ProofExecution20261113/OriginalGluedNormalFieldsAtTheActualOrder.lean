import KnotHolonomy.ProofExecution20261113.OriginalGluingAtTheActualConeOrder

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
open OriginalGluingAtTheActualConeOrder

namespace KnotHolonomy.ProofExecution20261113.OriginalGluedNormalFieldsAtTheActualOrder

-- The vector comparison in the transition formula lives in Model 4.
-- First identify the base points. Then a single surjective parametrization
-- suffices for both slots of the metric and for the angular form.
set_option maxHeartbeats 900000 in
private theorem identify_fields {P : Type} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    (B₁ B₂ : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ)
    (η₁ η₂ : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ) (R₁ R₂ : P → ℝ)
    (p q : P) (hp : p = q)
    (X : Model 4 → TangentSpace (𝓡 4) p)
    (Y : Model 4 → TangentSpace (𝓡 4) q)
    (hY : Surjective Y)
    (hv : ∀ u, (X u : Model 4) = Y u)
    (hB : ∀ u v, B₁ p (X u) (X v) = B₂ q (Y u) (Y v))
    (hη : ∀ u, η₁ p (X u) = η₂ q (Y u))
    (hR : R₁ p = R₂ q) :
    (∀ u v, B₁ q u v = B₂ q u v) ∧
    (∀ u, η₁ q u = η₂ q u) ∧ R₁ q = R₂ q := by
  subst p
  have he : X = Y := funext hv
  subst X
  refine ⟨?_, ?_, hR⟩
  · intro u v
    obtain ⟨s, rfl⟩ := hY u
    obtain ⟨t, rfl⟩ := hY v
    exact hB s t
  · intro u
    obtain ⟨s, rfl⟩ := hY u
    exact hη s

variable {K : Representative} {d : ImmersedDisk K}
variable (G : Completion.Geometry d)

private abbrev patch (C : AdaptedNormalChart G) : Set (ASDGeometry.Complement G) :=
  {q | q.val ∈ C.chart.target}

set_option maxHeartbeats 900000 in
private theorem patch_open (C : AdaptedNormalChart G) :
    IsOpen (patch G C) := by
  have hi : Continuous (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) :=
    continuous_subtype_val
  exact C.chart.open_target.preimage hi

-- A point of the complement cannot be represented by a point on the axis.
-- Keep the equality in the subtype so it can be used for all three fields.
set_option maxHeartbeats 900000 in
private theorem recover_point (C : AdaptedNormalChart G)
    (q : ASDGeometry.Complement G) (hq : q ∈ patch G C) :
    ∃ (x : Model 4) (hx : x ∈ C.chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
      normalChartPoint G C x hx hn = q := by
  let x := C.chart.symm q.val
  have hx : x ∈ C.chart.source := C.chart.map_target hq
  have he : C.chart x = q.val := C.chart.right_inv hq
  have hn : ¬ (x 2 = 0 ∧ x 3 = 0) := by
    intro hz
    have hm := (C.surface_iff x hx).mpr hz
    rw [he] at hm
    exact q.property hm
  exact ⟨x, hx, hn, Subtype.ext he⟩

private abbrev MetricField :=
  ∀ q : ASDGeometry.Complement G,
    TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ

private abbrev AngularField :=
  ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ

-- Compare all three fields at the same point by representing it in c.
-- The transition acts only on the first parametrization, so no inverse
-- to its derivative needs to be chosen.
set_option maxHeartbeats 900000 in
private theorem compare_on_overlap
    (ν : ℕ)
    (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ)
    (D : Completion.Surface d → AdaptedNormalChart G)
    (htr : ∀ (a c : Completion.Surface d) (x : Model 4),
      ∀ hx : x ∈ (D c).chart.source,
      (D c).chart x ∈ (D a).chart.target →
      let f := (D a).chart.symm ∘ (D c).chart
      ∀ hn : ¬ (x 2 = 0 ∧ x 3 = 0),
        ∃ (hy : f x ∈ (D a).chart.source) (hm : ¬ (f x 2 = 0 ∧ f x 3 = 0)),
          normalChartPoint G (D a) (f x) hy hm = normalChartPoint G (D c) x hx hn ∧
          (∀ u : Model 4,
            (normalChartVector G (D a) (f x) hy hm (fderiv ℝ f x u) : Model 4) =
            normalChartVector G (D c) x hx hn u) ∧
          let L := fderiv ℝ f x
          normalRadius (f x) = normalRadius x ∧
          (∀ u, angularCoefficient (f x) (L u) + A a (baseCoordinates (f x)) (baseCoordinates (L u)) =
            angularCoefficient x u + A c (baseCoordinates x) (baseCoordinates u)) ∧
          ∀ (u v : Model 4), coneTensor ν (b a) (A a) (f x) (L u) (L v) =
            coneTensor ν (b c) (A c) x u v)
    (B : Completion.Surface d → MetricField G)
    (η : Completion.Surface d → AngularField G)
    (R : Completion.Surface d → ASDGeometry.Complement G → ℝ)
    (heval : ∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
        Bijective (normalChartVector G (D a) x hx hn) ∧
        (∀ u v, B a (normalChartPoint G (D a) x hx hn)
          (normalChartVector G (D a) x hx hn u)
          (normalChartVector G (D a) x hx hn v) = coneTensor ν (b a) (A a) x u v) ∧
        (∀ u, η a (normalChartPoint G (D a) x hx hn)
          (normalChartVector G (D a) x hx hn u) =
            angularCoefficient x u + A a (baseCoordinates x) (baseCoordinates u)) ∧
        R a (normalChartPoint G (D a) x hx hn) = normalRadius x)
    (a c : Completion.Surface d) (q : ASDGeometry.Complement G)
    (hq : q ∈ patch G (D a) ∩ patch G (D c)) :
    (∀ u v, B a q u v = B c q u v) ∧
    (∀ u, η a q u = η c q u) ∧ R a q = R c q := by
  obtain ⟨x, hx, hn, hpoint⟩ := recover_point G (D c) q hq.2
  have ha : (D c).chart x ∈ (D a).chart.target := by
    have h : normalChartPoint G (D c) x hx hn ∈ patch G (D a) :=
      hpoint.symm ▸ hq.1
    exact h
  let f := (D a).chart.symm ∘ (D c).chart
  let L := fderiv ℝ f x
  obtain ⟨hy, hm, hp, hv, hr, homegaForm, hg⟩ := htr a c x hx ha hn
  obtain ⟨_, hBa, hηa, hRa⟩ := heval a (f x) hy hm
  obtain ⟨hbij, hBc, hηc, hRc⟩ := heval c x hx hn
  rw [← hpoint]
  refine identify_fields (B a) (B c) (η a) (η c) (R a) (R c)
    (normalChartPoint G (D a) (f x) hy hm)
    (normalChartPoint G (D c) x hx hn) hp
    (fun u => normalChartVector G (D a) (f x) hy hm (L u))
    (normalChartVector G (D c) x hx hn) hbij.2 hv ?_ ?_ ?_
  · intro u v
    exact (hBa (L u) (L v)).trans ((hg u v).trans (hBc u v).symm)
  · intro u
    exact (hηa (L u)).trans ((homegaForm u).trans (hηc u).symm)
  · exact hRa.trans (hr.trans hRc.symm)

-- Pointwise equalities of the linear maps, obtained on the patches, give
-- the original coordinate formulas with the same proof of off-axisness.
set_option maxHeartbeats 900000 in
private theorem recover_formulas
    (ν : ℕ)
    (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ)
    (D : Completion.Surface d → AdaptedNormalChart G)
    (B : Completion.Surface d → MetricField G)
    (η : Completion.Surface d → AngularField G)
    (R : Completion.Surface d → ASDGeometry.Complement G → ℝ)
    (heval : ∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
        Bijective (normalChartVector G (D a) x hx hn) ∧
        (∀ u v, B a (normalChartPoint G (D a) x hx hn)
          (normalChartVector G (D a) x hx hn u)
          (normalChartVector G (D a) x hx hn v) = coneTensor ν (b a) (A a) x u v) ∧
        (∀ u, η a (normalChartPoint G (D a) x hx hn)
          (normalChartVector G (D a) x hx hn u) =
            angularCoefficient x u + A a (baseCoordinates x) (baseCoordinates u)) ∧
        R a (normalChartPoint G (D a) x hx hn) = normalRadius x)
    (C : MetricField G) (omegaForm : AngularField G) (r : ASDGeometry.Complement G → ℝ)
    (hC : ∀ i, ∀ q ∈ patch G (D i), C q = B i q)
    (homegaForm : ∀ i, ∀ q ∈ patch G (D i), omegaForm q = η i q)
    (hr : ∀ i, ∀ q ∈ patch G (D i), r q = R i q) :
    ∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
        Bijective (normalChartVector G (D a) x hx hn) ∧
        (∀ u v, C (normalChartPoint G (D a) x hx hn)
          (normalChartVector G (D a) x hx hn u)
          (normalChartVector G (D a) x hx hn v) = coneTensor ν (b a) (A a) x u v) ∧
        (∀ u, omegaForm (normalChartPoint G (D a) x hx hn)
          (normalChartVector G (D a) x hx hn u) =
            angularCoefficient x u + A a (baseCoordinates x) (baseCoordinates u)) ∧
        r (normalChartPoint G (D a) x hx hn) = normalRadius x := by
  intro a x hx hn
  have hq : normalChartPoint G (D a) x hx hn ∈ patch G (D a) :=
    (D a).chart.map_source hx
  rw [hC a _ hq, homegaForm a _ hq, hr a _ hq]
  exact heval a x hx hn

set_option maxHeartbeats 900000 in
theorem gluedNormalFieldsAtOrder :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  let P := ASDGeometry.Complement G
  ∀ (ν : ℕ), 0 < ν →
  ∀ (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ)
    (D : Completion.Surface d → AdaptedNormalChart G),
    (∀ a, ContDiff ℝ ∞ (A a)) →
    (∀ (a c : Completion.Surface d) (x : Model 4),
      ∀ hx : x ∈ (D c).chart.source,
      (D c).chart x ∈ (D a).chart.target →
      let f := (D a).chart.symm ∘ (D c).chart
      ∀ hn : ¬ (x 2 = 0 ∧ x 3 = 0),
        ∃ (hy : f x ∈ (D a).chart.source) (hm : ¬ (f x 2 = 0 ∧ f x 3 = 0)),
          normalChartPoint G (D a) (f x) hy hm = normalChartPoint G (D c) x hx hn ∧
          (∀ u : Model 4,
            (normalChartVector G (D a) (f x) hy hm (fderiv ℝ f x u) : Model 4) =
            normalChartVector G (D c) x hx hn u) ∧
          let L := fderiv ℝ f x
          normalRadius (f x) = normalRadius x ∧
          (∀ u, angularCoefficient (f x) (L u) + A a (baseCoordinates (f x)) (baseCoordinates (L u)) =
            angularCoefficient x u + A c (baseCoordinates x) (baseCoordinates u)) ∧
          ∀ (u v : Model 4), coneTensor ν (b a) (A a) (f x) (L u) (L v) =
            coneTensor ν (b c) (A c) x u v) →
    let O := ⋃ a, {q : P | q.val ∈ (D a).chart.target}
    ∃ (B : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (η : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ) (R : P → ℝ),
      (∀ q ∈ O, ∀ u v, B q u v = B q v u) ∧
      (∀ q ∈ O, ∀ u, u ≠ 0 → 0 < B q u u) ∧
      ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) P => B t.proj t.2 t.2)
        ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' O) ∧
      ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) P => η t.proj t.2)
        ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' O) ∧
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ R O ∧
      (∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
        Bijective (normalChartVector G (D a) x hx hn) ∧
        (∀ u v, B (normalChartPoint G (D a) x hx hn)
          (normalChartVector G (D a) x hx hn u)
          (normalChartVector G (D a) x hx hn v) = coneTensor ν (b a) (A a) x u v) ∧
        (∀ u, η (normalChartPoint G (D a) x hx hn)
          (normalChartVector G (D a) x hx hn u) =
            angularCoefficient x u + A a (baseCoordinates x) (baseCoordinates u)) ∧
        R (normalChartPoint G (D a) x hx hn) = normalRadius x) ∧
      (∀ q ∈ O, 0 < R q) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let P := ASDGeometry.Complement G
  dsimp only
  intro ν hν b A D hA htr
  let V : Completion.Surface d → Set P := fun a => patch G (D a)
  obtain ⟨B, η, R, hsym, hpos, hBs, hηs, hRs, heval⟩ :=
    (gluingAtConeOrder d ν hν).2 b A D hA
  have hover := compare_on_overlap G ν b A D htr B η R heval
  have hopen : ∀ a, IsOpen (V a) := fun a => patch_open G (D a)
  obtain ⟨C, omegaForm, r, hs, hp, hCs, homegaForms, hrs, hC, homegaForm, hr⟩ :=
    (gluingAtConeOrder d ν hν).1.1
      (Completion.Surface d) V hopen B η R hsym hpos hBs hηs hRs
      (fun i j q hq => (hover i j q hq).1)
      (fun i j q hq => (hover i j q hq).2.1)
      (fun i j q hq => (hover i j q hq).2.2)
  have hformula := recover_formulas G ν b A D B η R heval C omegaForm r hC homegaForm hr
  refine ⟨C, omegaForm, r, hs, hp, hCs, homegaForms, hrs, hformula, ?_⟩
  intro q hq
  obtain ⟨a, ha⟩ := mem_iUnion.mp hq
  obtain ⟨x, hx, hn, hpnt⟩ := recover_point G (D a) q ha
  rw [← hpnt, (hformula a x hx hn).2.2.2]
  refine Real.sqrt_pos.mpr (show 0 < (x 2)^2 + (x 3)^2 from ?_)
  by_cases h : x 2 = 0
  · have h' : x 3 ≠ 0 := fun hh => hn ⟨h, hh⟩
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h')
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  let P := ASDGeometry.Complement G
  ∀ (ν : ℕ), 0 < ν →
  ∀ (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ)
    (D : Completion.Surface d → AdaptedNormalChart G),
    (∀ a, ContDiff ℝ ∞ (A a)) →
    (∀ (a c : Completion.Surface d) (x : Model 4),
      ∀ hx : x ∈ (D c).chart.source,
      (D c).chart x ∈ (D a).chart.target →
      let f := (D a).chart.symm ∘ (D c).chart
      ∀ hn : ¬ (x 2 = 0 ∧ x 3 = 0),
        ∃ (hy : f x ∈ (D a).chart.source) (hm : ¬ (f x 2 = 0 ∧ f x 3 = 0)),
          normalChartPoint G (D a) (f x) hy hm = normalChartPoint G (D c) x hx hn ∧
          (∀ u : Model 4,
            (normalChartVector G (D a) (f x) hy hm (fderiv ℝ f x u) : Model 4) =
            normalChartVector G (D c) x hx hn u) ∧
          let L := fderiv ℝ f x
          normalRadius (f x) = normalRadius x ∧
          (∀ u, angularCoefficient (f x) (L u) + A a (baseCoordinates (f x)) (baseCoordinates (L u)) =
            angularCoefficient x u + A c (baseCoordinates x) (baseCoordinates u)) ∧
          ∀ (u v : Model 4), coneTensor ν (b a) (A a) (f x) (L u) (L v) =
            coneTensor ν (b c) (A c) x u v) →
    let O := ⋃ a, {q : P | q.val ∈ (D a).chart.target}
    ∃ (B : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (η : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ) (R : P → ℝ),
      (∀ q ∈ O, ∀ u v, B q u v = B q v u) ∧
      (∀ q ∈ O, ∀ u, u ≠ 0 → 0 < B q u u) ∧
      ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) P => B t.proj t.2 t.2)
        ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' O) ∧
      ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) P => η t.proj t.2)
        ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' O) ∧
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ R O ∧
      (∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
        Bijective (normalChartVector G (D a) x hx hn) ∧
        (∀ u v, B (normalChartPoint G (D a) x hx hn)
          (normalChartVector G (D a) x hx hn u)
          (normalChartVector G (D a) x hx hn v) = coneTensor ν (b a) (A a) x u v) ∧
        (∀ u, η (normalChartPoint G (D a) x hx hn)
          (normalChartVector G (D a) x hx hn u) =
            angularCoefficient x u + A a (baseCoordinates x) (baseCoordinates u)) ∧
        R (normalChartPoint G (D a) x hx hn) = normalRadius x) ∧
      (∀ q ∈ O, 0 < R q) := gluedNormalFieldsAtOrder

end KnotHolonomy.ProofExecution20261113.OriginalGluedNormalFieldsAtTheActualOrder
