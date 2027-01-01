import KnotHolonomy.ContractRevision20261025.NativePaperTransportExistence

/-! Literal small meridians in the original four-dimensional normal charts. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDNormalConventions ASDGeometry
namespace KnotHolonomy.ContractRevision20261025.NativeNormalMeridianPaths

theorem coordinates_formula (x : Model 2) (r t : ℝ) :
    nativeMeridianCoordinates x r t = axisCoordinates x +
      (r * Real.cos t) • EuclideanSpace.basisFun (Fin 4) ℝ 2 +
      (r * Real.sin t) • EuclideanSpace.basisFun (Fin 4) ℝ 3 := rfl

theorem axis_formula (x : Model 2) : axisCoordinates x =
    x 0 • EuclideanSpace.basisFun (Fin 4) ℝ 0 +
    x 1 • EuclideanSpace.basisFun (Fin 4) ℝ 1 := rfl

theorem base_formula (z : Model 4) : baseCoordinates z =
    z 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
    z 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1 := rfl

theorem coordinate_two (x : Model 2) (r t : ℝ) :
    nativeMeridianCoordinates x r t 2 = r * Real.cos t := by
  simp [coordinates_formula, axis_formula, EuclideanSpace.basisFun_apply]

theorem coordinate_three (x : Model 2) (r t : ℝ) :
    nativeMeridianCoordinates x r t 3 = r * Real.sin t := by
  simp [coordinates_formula, axis_formula, EuclideanSpace.basisFun_apply]

theorem axis_base (z : Model 4) (h2 : z 2 = 0) (h3 : z 3 = 0) :
    axisCoordinates (baseCoordinates z) = z := by
  ext i
  fin_cases i <;>
    simp [axis_formula, base_formula, EuclideanSpace.basisFun_apply, h2, h3]

theorem coordinates_smooth (x : Model 2) (r : ℝ) :
    ContDiff ℝ ∞ (nativeMeridianCoordinates x r) := by
  change ContDiff ℝ ∞ (fun t : ℝ => axisCoordinates x +
    (r * Real.cos t) • EuclideanSpace.basisFun (Fin 4) ℝ 2 +
    (r * Real.sin t) • EuclideanSpace.basisFun (Fin 4) ℝ 3)
  fun_prop

theorem coordinates_loop (x : Model 2) (r : ℝ) :
    nativeMeridianCoordinates x r 0 = nativeMeridianCoordinates x r (2 * Real.pi) := by
  simp [coordinates_formula]

theorem coordinates_off_axis (x : Model 2) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ¬ (nativeMeridianCoordinates x r t 2 = 0 ∧ nativeMeridianCoordinates x r t 3 = 0) := by
  rintro ⟨h2,h3⟩
  rw [coordinate_two] at h2
  rw [coordinate_three] at h3
  have hc : Real.cos t = 0 := (mul_eq_zero.mp h2).resolve_left hr.ne'
  have hs : Real.sin t = 0 := (mul_eq_zero.mp h3).resolve_left hr.ne'
  have h := Real.sin_sq_add_cos_sq t
  simp [hs,hc] at h

theorem displacement_bound (x : Model 2) (r t : ℝ) :
    ‖nativeMeridianCoordinates x r t - axisCoordinates x‖ ≤
      |r| * (‖EuclideanSpace.basisFun (Fin 4) ℝ 2‖ + ‖EuclideanSpace.basisFun (Fin 4) ℝ 3‖) := by
  have hc := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (abs_nonneg r))
    (norm_nonneg (EuclideanSpace.basisFun (Fin 4) ℝ 2))
  have hs := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one t) (abs_nonneg r))
    (norm_nonneg (EuclideanSpace.basisFun (Fin 4) ℝ 3))
  have he : nativeMeridianCoordinates x r t - axisCoordinates x =
      (r * Real.cos t) • EuclideanSpace.basisFun (Fin 4) ℝ 2 +
      (r * Real.sin t) • EuclideanSpace.basisFun (Fin 4) ℝ 3 := by
    rw [coordinates_formula]
    abel
  rw [he]
  calc
    _ ≤ ‖(r * Real.cos t) • EuclideanSpace.basisFun (Fin 4) ℝ 2‖ +
      ‖(r * Real.sin t) • EuclideanSpace.basisFun (Fin 4) ℝ 3‖ := norm_add_le _ _
    _ ≤ |r| * (‖EuclideanSpace.basisFun (Fin 4) ℝ 2‖ +
      ‖EuclideanSpace.basisFun (Fin 4) ℝ 3‖) := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
        nlinarith

universe u
variable {K : Representative} {d : ImmersedDisk K}

/-- Every actual adapted chart supplies the literal positive normal circles
inside any specified ambient neighborhood of the surface point. -/
theorem exists_small_meridians (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (p : Completion.Surface d) (hp : Completion.surfaceMap d p ∈ C.chart.target)
    (U : TopologicalSpace.Opens (Completion.Ambient d)) (hU : Completion.surfaceMap d p ∈ U) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let x := baseCoordinates (C.chart.symm (Completion.surfaceMap d p))
    ∃ r0 : ℝ, 0 < r0 ∧ ∀ r : ℝ, 0 < r → r < r0 →
      ∃ gamma : ℝ → Complement G,
        (∀ t, nativeMeridianCoordinates x r t ∈ C.chart.source ∧
          (gamma t).val = C.chart (nativeMeridianCoordinates x r t) ∧ (gamma t).val ∈ U) ∧
        ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ gamma ∧ gamma 0 = gamma (2 * Real.pi) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let z : Model 4 := C.chart.symm (Completion.surfaceMap d p)
  let x : Model 2 := baseCoordinates z
  have hz : z ∈ C.chart.source := C.chart.map_target hp
  have hzp : C.chart z = Completion.surfaceMap d p := C.chart.right_inv hp
  have haxis : z 2 = 0 ∧ z 3 = 0 := (C.surface_iff z hz).mp (by rw [hzp]; exact ⟨p,rfl⟩)
  have hcenter : axisCoordinates x = z := axis_base z haxis.1 haxis.2
  have hpre : C.chart ⁻¹' (U : Set (Completion.Ambient d)) ∈ 𝓝 z :=
    (C.chart.continuousAt hz).preimage_mem_nhds (U.isOpen.mem_nhds (hzp.symm ▸ hU))
  have hnbhd : C.chart.source ∩ C.chart ⁻¹' (U : Set (Completion.Ambient d)) ∈ 𝓝 z :=
    inter_mem (C.chart.open_source.mem_nhds hz) hpre
  obtain ⟨epsilon, hepsilon, hball⟩ := Metric.mem_nhds_iff.mp hnbhd
  let N : ℝ := ‖EuclideanSpace.basisFun (Fin 4) ℝ 2‖ + ‖EuclideanSpace.basisFun (Fin 4) ℝ 3‖
  have hN : 0 ≤ N := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hN1 : 0 < N + 1 := by linarith
  refine ⟨epsilon / (N + 1), div_pos hepsilon hN1, ?_⟩
  intro r hr hr0
  have hcoords : ∀ t : ℝ, nativeMeridianCoordinates x r t ∈ C.chart.source ∧
      C.chart (nativeMeridianCoordinates x r t) ∈ U := by
    intro t
    apply hball
    change ‖nativeMeridianCoordinates x r t - z‖ < epsilon
    rw [← hcenter]
    have hbound := displacement_bound x r t
    rw [abs_of_pos hr] at hbound
    have hlt : r * (N + 1) < epsilon := (lt_div_iff₀ hN1).mp hr0
    exact hbound.trans_lt (by dsimp [N] at hlt ⊢; nlinarith)
  let gamma : ℝ → Complement G := fun t => normalChartPoint G C
    (nativeMeridianCoordinates x r t) (hcoords t).1 (coordinates_off_axis x hr t)
  refine ⟨gamma, ?_, ?_, ?_⟩
  · intro t
    exact ⟨(hcoords t).1, rfl, (hcoords t).2⟩
  · apply (ContMDiff.subtypeVal_comp_iff G.complementOpen gamma).mp
    intro t
    exact (C.smooth.contMDiffAt (C.chart.open_source.mem_nhds (hcoords t).1)).comp t
      (coordinates_smooth x r).contMDiff.contMDiffAt
  · apply Subtype.ext
    change C.chart (nativeMeridianCoordinates x r 0) = C.chart (nativeMeridianCoordinates x r (2 * Real.pi))
    rw [coordinates_loop]

/-- The original geometry conditions supply the actual chart target premise;
the chart, point, curve and radius in this conclusion are the original ones. -/
theorem original_small_meridians {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (p : Completion.Surface d)
    (U : TopologicalSpace.Opens (Completion.Ambient d)) (hU : Completion.surfaceMap d p ∈ U) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let C := S.metricData.normalCharts p
    let x := baseCoordinates (C.chart.symm (Completion.surfaceMap d p))
    ∃ r0 : ℝ, 0 < r0 ∧ ∀ r : ℝ, 0 < r → r < r0 →
      ∃ gamma : ℝ → Complement S.completion,
        (∀ t, nativeMeridianCoordinates x r t ∈ C.chart.source ∧
          (gamma t).val = C.chart (nativeMeridianCoordinates x r t) ∧ (gamma t).val ∈ U) ∧
        ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ gamma ∧ gamma 0 = gamma (2 * Real.pi) :=
  exists_small_meridians S.completion (S.metricData.normalCharts p) p (hS.metric.2.1.1 p) U hU

/-- In particular the original normal-reduction neighborhood admits actual
small meridians at every surface point, without a new neighborhood assumption. -/
theorem original_reduction_meridians {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (p : Completion.Surface d) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let C := S.metricData.normalCharts p
    let x := baseCoordinates (C.chart.symm (Completion.surfaceMap d p))
    ∃ r0 : ℝ, 0 < r0 ∧ ∀ r : ℝ, 0 < r → r < r0 →
      ∃ gamma : ℝ → Complement S.completion,
        (∀ t, nativeMeridianCoordinates x r t ∈ C.chart.source ∧
          (gamma t).val = C.chart (nativeMeridianCoordinates x r t) ∧
          (gamma t).val ∈ S.normalReduction.neighborhood) ∧
        ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ gamma ∧ gamma 0 = gamma (2 * Real.pi) :=
  original_small_meridians S hS p S.normalReduction.neighborhood
    (S.normalReduction.contains_surface ⟨p,rfl⟩)

/-- A given actual frame covering an ambient neighborhood receives the exact
original meridian paths and their constructed transports. This proves the
pre-limit transport clause only; frame existence and the limit stay separate. -/
theorem original_framed_transport_family {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (A : ASDConfiguration.SmoothSU2Connection S.bundle)
    (p : Completion.Surface d) (F : NativeLocalFrame S)
    (U : TopologicalSpace.Opens (Completion.Ambient d)) (hpU : Completion.surfaceMap d p ∈ U)
    (hframe : ∀ q : Complement S.completion, q.val ∈ U → q ∈ F.domain) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∃ (r0 : ℝ) (H : ℝ → KnotHolonomy.Analysis.SU2AngularConnection.Matrix2), 0 < r0 ∧
      ∀ r : ℝ, 0 < r → r < r0 →
        ∃ (gamma : ℝ → Complement S.completion) (hgamma : ∀ t, gamma t ∈ F.domain),
          NativeMeridianRealizes S F p r gamma ∧
          ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ gamma ∧ gamma 0 = gamma (2 * Real.pi) ∧
          ParallelTransportRelation (connectionPathCoefficient S A F gamma hgamma) (H r) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  obtain ⟨r0,hr0,hpaths⟩ := original_small_meridians S hS p U hpU
  have hpoint : ∀ r : ℝ, ∃ H : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2,
      ∀ hr : 0 < r, ∀ hrR : r < r0,
        ∃ (gamma : ℝ → Complement S.completion) (hgamma : ∀ t, gamma t ∈ F.domain),
          NativeMeridianRealizes S F p r gamma ∧
          ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ gamma ∧ gamma 0 = gamma (2 * Real.pi) ∧
          ParallelTransportRelation (connectionPathCoefficient S A F gamma hgamma) H := by
    intro r
    by_cases hv : 0 < r ∧ r < r0
    · obtain ⟨gamma,hcoords,hsmooth,hloop⟩ := hpaths r hv.1 hv.2
      have hgamma : ∀ t, gamma t ∈ F.domain := fun t => hframe (gamma t) (hcoords t).2.2
      obtain ⟨H,hH⟩ := NativePaperTransportExistence.connection_transport_exists S A F gamma hgamma hsmooth
      refine ⟨H,fun _ _ => ⟨gamma,hgamma,?_,hsmooth,hloop,hH⟩⟩
      intro t
      exact ⟨(hcoords t).1,(hcoords t).2.1,hgamma t⟩
    · exact ⟨0,fun hr hrR => False.elim (hv ⟨hr,hrR⟩)⟩
  obtain ⟨H,hH⟩ := Classical.axiom_of_choice hpoint
  exact ⟨r0,H,hr0,hH⟩

end KnotHolonomy.ContractRevision20261025.NativeNormalMeridianPaths
