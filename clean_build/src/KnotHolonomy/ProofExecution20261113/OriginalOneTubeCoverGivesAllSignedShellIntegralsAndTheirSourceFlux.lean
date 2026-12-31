import KnotHolonomy.ProofExecution20261113.OriginalEachSelectedTubePieceHasItsProperSourceRadialIntegral
import KnotHolonomy.ProofExecution20261113.OriginalTheSameCoreCoverPartitionsEveryPuncturedPhysicalShell
import KnotHolonomy.ProofExecution20261113.OriginalTheCompositeCoreBaselineHasItsSignedRadialFlux
import KnotHolonomy.ProofExecution20261113.OriginalNormalFibresKeepTheActualSurfaceChartSign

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
open Set Function Filter Bundle Manifold MeasureTheory
open scoped _root_.Topology ContDiff Manifold MeasureTheory
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalOneBaselineSuppliesItsTwoCollaredCompletedSurfaceForms (LongitudeForm)
open OriginalProperSourceCurrentReferenceStokes
open OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes
open KnotHolonomy.Family.DoubleTwistCanonicalPeripheral (correctionInteger)

local notation "G₀" => CompletionGeometryAssembly.geometryData
local notation "IC" => 𝓡∂ 2
local notation "IS" => 𝓡 2
local notation "IA" => 𝓡 4
local notation "I₃" => 𝓡 3

open scoped Classical
open CompletionOrientedNormalFrame ASDGeometry
open OriginalNativeAngularCurvatureSquareHasItsActualNormalFiberChernCoefficient (normalCurvatureRead)
open ASDNormalConventions
open OriginalEachSelectedTubePieceHasItsProperSourceRadialIntegral
open OriginalTheSameCoreCoverPartitionsEveryPuncturedPhysicalShell
open OriginalTheCompositeCoreBaselineHasItsSignedRadialFlux
open OriginalNormalFibresKeepTheActualSurfaceChartSign

namespace KnotHolonomy.ProofExecution20261113.OriginalOneTubeCoverGivesAllSignedShellIntegralsAndTheirSourceFlux

-- No division by the holonomy weight enters either normalization.
private theorem normalize_flux (omega m a v : ℝ)
    (h : v = -(omega * (2 * Real.pi)) * m - omega * a) :
    let P₀ := m / 4 + a / (8 * Real.pi)
    v = -(8 * Real.pi) * omega * P₀ ∧
    omega / (2 * Real.pi) * v = -(4 * P₀ * omega ^ 2) := by
  intro P₀
  have hπ := Real.pi_ne_zero
  subst v
  unfold P₀
  constructor <;> field_simp <;> ring

private theorem recover_shell
    {X : Type*} [MeasurableSpace X] (ν : Measure X) (j : X → ℝ)
    (Shell : Set X) (F : ℕ → Set X)
    (hm : ∀ n, MeasurableSet (F n))
    (hd : Pairwise (fun i k => AEDisjoint ν (F i) (F k)))
    (hu : (⋃ n, F n) = Shell)
    (I V : ℕ → ℝ) (a b : ℝ)
    (hs : HasSum I a) (ht : HasSum V b)
    (hi : ∀ n, IntegrableOn j (F n) ν)
    (he : ∀ n, (∫ q in F n, |j q| ∂ν) = V n) :
    IntegrableOn j Shell ν ∧
    (∫ q in Shell, |j q| ∂ν) = b ∧
    ((∀ n, (∫ q in F n, j q ∂ν) = I n) → (∫ q in Shell, j q ∂ν) = a) := by
  have hmass : HasSum (fun n => ∫ q in F n, |j q| ∂ν) b := by
    rw [funext he]
    exact ht
  have hnorm : Summable (fun n => ∫ q in F n, ‖j q‖ ∂ν) := by
    simpa only [Real.norm_eq_abs] using hmass.summable
  have hall : IntegrableOn j (⋃ n, F n) ν :=
    integrableOn_iUnion_of_summable_integral_norm hi hnorm
  have habs : IntegrableOn (fun q => |j q|) (⋃ n, F n) ν := hall.integrable.abs
  have hsum := hasSum_integral_iUnion_ae (fun n => (hm n).nullMeasurableSet) hd hall
  have habssum := hasSum_integral_iUnion_ae (fun n => (hm n).nullMeasurableSet) hd habs
  rw [hu] at hall hsum habssum
  refine ⟨hall, habssum.unique hmass, ?_⟩
  intro hv
  rw [funext hv] at hsum
  exact hsum.unique hs

theorem one_tube_cover_gives_all_signed_shell_integrals_and_their_source_flux :
    ∀ {K : Representative} (d : ImmersedDisk K)
    (β : Bool → LongitudeForm) (ρ : ℝ)
    (Fs : Bool → (p : UnitS3) → TangentSpace I₃ p →L[ℝ] ℝ),
    let G := G₀ d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    letI := G.ambientT2
    letI := G.surfaceT2; letI := G.surfaceSecondCountable
    ∀ b₀ : (p : Completion.Ambient d) → TangentSpace IA p →L[ℝ] ℝ,
    0 < ρ →
    (∀ e, ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => β e z.proj z.2)) →
    (∀ e : Bool, let k := ASDGeometry.endKnot (K := K) e
      ∀ p : Source, ‖p.2‖ < ρ / 2 → ∀ v : TangentSpace sourceModel p,
        Fs e (tubeMap k p) (mfderiv sourceModel I₃ (tubeMap k) p v) = β e p.1 v.1) →
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle IA (Completion.Ambient d) => b₀ z.proj z.2) →
    (∀ e (p : UnitS3 × Completion.PositiveTime)
        (v : TangentSpace Completion.ambientEndModel p),
      b₀ (ASDGeometry.openEndMap (d := d) e p)
        (mfderiv Completion.ambientEndModel IA (ASDGeometry.openEndMap (d := d) e) p v) =
          Fs e p.1 v.1) →
    let period := fun (e : Bool) (θ : ℝ) => β e (Circle.exp θ)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1))
    let per := fun e : Bool => ∫ θ in Icc (-Real.pi) Real.pi, period e θ
    ∀ (m : ℕ) (omega : ℝ),
    per true = -(omega * (2 * Real.pi)) * (correctionInteger m : ℝ) →
    per false = 0 →
    let M := Completion.Ambient d
    ∀ (D' : Completion.Surface d → AdaptedNormalChart G)
      (W : Completion.Surface d → Set (Model 2)) (s : ℝ)
      (P : M → M) (O : ℝ → Set M)
      (L₀ : Completion.Surface d → Model 2 → M),
    let Tube := ⋃ t, (D' t).chart.target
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
    (∀ t, PositiveNormalChartCondition G (D' t)) →
    (∀ t, ∀ x ∈ W t,
      (D' t).chart (axisCoordinates x) = Completion.surfaceMap d (surfaceChart d t x)) →
    ∀ A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ,
    (∀ t, EqOn (A t) (CompletionScalarNormalReadout.chartConnection d t) (W t)) →
    let X := ASDGeometry.Complement G
    letI : MeasurableSpace X := borel X
    let ι := fun q : X => q.val
    ∃ (Ω : ∀ q : Completion.Surface d,
        TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
      (α : ProperSourceTwoForm d),
    readsActualCurvature d Ω α ∧ ProperSourceFormIntegrable d α ∧
    (∀ (e : Bool) (q : Completion.Surface d),
      q ∈ range (CompletionNativeEndNormalMetric.endSurface d e) → Ω q = 0) ∧
    let Fcore := Completion.surfaceMap d ∘ Completion.surfaceCore d
    let bS := fun p : PuncturedSource d => (b₀ (Fcore p)).comp (mfderiv (𝓡∂ 2) (𝓡 4) Fcore p)
    let Db := properSourceIntrinsicExteriorDerivative d bS
    let f := fun p => properSourceFormRatio d p (Db p) -
      omega * properSourceFormRatio d p (α p)
    let μ := properSourceAreaMeasure d
    let L := fun t => Completion.surfaceMap d ∘ surfaceChart d t
    let b := fun t (x : Model 2) => (b₀ (L t x)).comp
      ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) (L t) x).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)
    let b' := fun t x => b t x - omega • A t x
    let K₀ := fun t => normalCurvatureRead (b t)
    let k := fun t x => K₀ t x - omega * normalCurvatureRead (A t) x
    let P₀ := (correctionInteger m : ℝ) / 4 +
      properSourceIntrinsicIntegral d α / (8 * Real.pi)
    Integrable f μ ∧
    (∫ p, f p ∂μ) = -(omega * (2 * Real.pi)) * (correctionInteger m : ℝ) -
      omega * properSourceIntrinsicIntegral d α ∧
    (∫ p, f p ∂μ) = -(8 * Real.pi) * omega * P₀ ∧
    (∀ t, ContDiffOn ℝ ∞ (b' t) (W t) ∧ EqOn (normalCurvatureRead (b' t)) (k t) (W t)) ∧
    ∃ (e : ℕ → Completion.Surface d) (R₀ : M → ℝ),
    let χ := fun n => surfaceChart d (e n)
    let V := fun n => L₀ (e n) '' W (e n)
    let D := fun n => W (e n) ∩ L₀ (e n) ⁻¹' disjointed V n
    let Ubase := fun n => Completion.surfaceCore d ⁻¹' (χ n '' W (e n))
    let C := disjointed Ubase
    let θ := fun n => (χ n).symm ∘ Completion.surfaceCore d
    let B := fun n => D n ∩ χ n ⁻¹' range (Completion.surfaceCore d)
    let T := fun n x =>
      let χ := surfaceChart d (e n)
      G.surfaceOrientation.topForm (χ x)
        (fun i => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
          (EuclideanSpace.basisFun (Fin 2) ℝ i))
    let J := fun n => (D' (e n)).chart.target
    (∀ n, IsOpen (Ubase n)) ∧ (⋃ n, Ubase n) = univ ∧
    (∀ n, MeasurableSet (C n)) ∧ Pairwise (fun i j => Disjoint (C i) (C j)) ∧
    (⋃ n, C n) = univ ∧ (∀ n, IntegrableOn f (C n) μ) ∧
    (∀ n, C n ⊆ goodCorePatch d (e n) ∧ MeasurableSet (D n) ∧ θ n '' C n = B n) ∧
    (∀ n, ∀ x ∈ D n, T n x ≠ 0) ∧
    ContinuousOn R₀ Tube ∧
    (∀ t, ∀ z ∈ (D' t).chart.source, R₀ ((D' t).chart z) = normalRadius z) ∧
    (∀ y ∈ Tube, ∀ a : ℝ, 0 < a → (y ∈ O a ↔ R₀ y < a)) ∧
    (∀ q : X, ι q ∈ Tube → 0 < R₀ (ι q)) ∧
    ∀ (R : ℝ) (ψ₀ : ℝ → ℝ), 0 < R → R < s / 2 →
    let Shell := {q : X | ι q ∈ Tube ∧ 0 < R₀ (ι q) ∧ R₀ (ι q) ≤ R}
    let F := fun n => (ι ⁻¹' disjointed J n) ∩ Shell
    let Z := fun n => {z : Model 4 | z ∈ (D' (e n)).chart.source ∧
      ¬ (z 2 = 0 ∧ z 3 = 0)}
    let U := fun n => {z : Model 4 | baseCoordinates z ∈ D n ∧
      0 < normalRadius z ∧ normalRadius z ≤ R}
    let c := fun n (z : Model 4) => omega / (4 * Real.pi ^ 2) *
      (deriv ψ₀ (normalRadius z) / normalRadius z) * k (e n) (baseCoordinates z)
    let ε := fun n (z : Model 4) => Real.sign (T n (baseCoordinates z))
    let unitDisk := Metric.closedBall (0 : ℂ) 1
    let μ₀ := μ.prod (volume : Measure ℂ)
    let radial := fun z : ℂ => R ^ 2 * (deriv ψ₀ (R * ‖z‖) / (R * ‖z‖))
    let g := fun x : PuncturedSource d × ℂ => f x.1 * omega / (4 * Real.pi ^ 2) * radial x.2
    let δ := (volume : Measure ℂ).restrict unitDisk
    let I := fun n => ∫ z in U n, c n z * ε n z
    let Vabs := fun n => ∫ z in U n, |c n z|
    MeasurableSet Shell ∧
    Shell = (ι ⁻¹' Tube) ∩ (⋂ a : ℝ, ⋂ (_ : R < a), ι ⁻¹' O a) ∧
    (∀ n, MeasurableSet (F n)) ∧ Pairwise (fun i j => Disjoint (F i) (F j)) ∧
    (∀ ν : Measure X, Pairwise (fun i j => AEDisjoint ν (F i) (F j))) ∧
    (⋃ n, F n) = Shell ∧
    (∀ n, MeasurableSet (U n)) ∧
    (∀ q₀ : X,
      let τ := fun (n : ℕ) (z : Model 4) =>
        if h : z ∈ Z n then normalChartPoint G (D' (e n)) z h.1 h.2 else q₀
      let σ := fun n (q : X) => (D' (e n)).chart.symm (ι q)
      (∀ n, τ n '' U n = F n) ∧ (∀ n, U n ⊆ Z n) ∧
      (∀ n, InjOn (τ n) (U n) ∧ LeftInvOn (σ n) (τ n) (U n) ∧
        LeftInvOn (τ n) (σ n) (F n)) ∧
      (∀ n, ∀ z ∈ U n, ι (τ n z) = (D' (e n)).chart z ∧
        R₀ (ι (τ n z)) = normalRadius z ∧ P (ι (τ n z)) = L₀ (e n) (baseCoordinates z))) ∧
    (∀ n, (∫ z in U n, c n z * ε n z) = ∫ x in C n ×ˢ unitDisk, g x ∂μ₀) ∧
    (∀ n, (∫ z in U n, |c n z|) = ∫ x in C n ×ˢ unitDisk, |g x| ∂μ₀) ∧
    (∀ n, |I n| ≤ Vabs n) ∧
    (∀ n, ∀ z ∈ U n, baseCoordinates z ∉ B n → c n z = 0) ∧
    (∀ n, IntegrableOn (fun z => c n z * ε n z) (U n) ↔
      IntegrableOn g (C n ×ˢ unitDisk) μ₀) ∧
    (∀ n, IntegrableOn (fun z => |c n z|) (U n) ↔
      IntegrableOn (fun x => |g x|) (C n ×ˢ unitDisk) μ₀) ∧
    (ContDiff ℝ ∞ ψ₀ → (∀ᶠ t in 𝓝 (0 : ℝ), ψ₀ t = 0) → ψ₀ R = 1 →
      Integrable g (μ.prod δ) ∧
      (∀ n, IntegrableOn g (C n ×ˢ unitDisk) μ₀ ∧
        IntegrableOn (fun z => c n z * ε n z) (U n) ∧
        IntegrableOn (fun z => |c n z|) (U n)) ∧
      HasSum I (omega / (2 * Real.pi) * (∫ p, f p ∂μ)) ∧
      HasSum I (-(4 * P₀ * omega ^ 2)) ∧
      HasSum Vabs (∫ x, |g x| ∂μ.prod δ) ∧
      ∀ (ν : Measure X) (j : X → ℝ),
        (∀ n, IntegrableOn j (F n) ν) →
        (∀ n, (∫ q in F n, |j q| ∂ν) = Vabs n) →
        IntegrableOn j Shell ν ∧
        (∫ q in Shell, |j q| ∂ν) = (∫ x, |g x| ∂μ.prod δ) ∧
        ((∀ n, (∫ q in F n, j q ∂ν) = I n) →
          (∫ q in Shell, j q ∂ν) = -(4 * P₀ * omega ^ 2))) := by
  intro K d β ρ Fs G b₀ hρ hβ hFs hb hend period per m omega hout hin
    M D' W s P O L₀ Tube hs ho hw hid hL hsrc hproj hpos haxis A hA X ι
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  let _ := G.surfaceT2
  let _ := G.surfaceSecondCountable
  let _ : MeasurableSpace X := borel X
  obtain ⟨Ω, α, hread, hα, hends, htransfer⟩ :=
    each_selected_tube_piece_has_its_proper_source_radial_integral
      d β ρ Fs b₀ hρ hβ hFs hb hend
  obtain ⟨e, _, _, hu, hall, _, _, _, hm, hd, hc, _, hp,
      R₀, hcont, hradius, htest, hpunct, hpartition⟩ :=
    theSameCoreCoverPartitionsEveryPuncturedPhysicalShell
      d D' W s P O L₀ hs ho hw hid hL hsrc hproj
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hf, hflux, _, hsums⟩ :=
    the_composite_core_baseline_has_its_signed_radial_flux
      d β ρ Fs b₀ hρ hβ hFs hb hend m omega α hout hin hα
  refine ⟨Ω, α, hread, hα, hends, ?_⟩
  intro Fcore bS Db f μ L b b' K₀ k P₀
  let χ := fun n => surfaceChart d (e n)
  let V := fun n => L₀ (e n) '' W (e n)
  let D := fun n => W (e n) ∩ L₀ (e n) ⁻¹' disjointed V n
  let Ubase := fun n => Completion.surfaceCore d ⁻¹' (χ n '' W (e n))
  let C := disjointed Ubase
  let θ := fun n => (χ n).symm ∘ Completion.surfaceCore d
  let B := fun n => D n ∩ χ n ⁻¹' range (Completion.surfaceCore d)
  let T := fun n x => G.surfaceOrientation.topForm (χ n x)
    (fun i => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) (χ n) x
      (EuclideanSpace.basisFun (Fin 2) ℝ i))
  have hdata (n : ℕ) :
      C n ⊆ goodCorePatch d (e n) ∧ MeasurableSet (D n) ∧ θ n '' C n = B n := by
    obtain ⟨_, _, hsub, hmeas, _, _, _, _, _, hθ, _⟩ := hp n
    exact ⟨hsub, hmeas, hθ⟩
  have hT (n : ℕ) (x : Model 2) (hx : x ∈ D n) : T n x ≠ 0 := by
    have hsign := normal_fibres_keep_the_actual_surface_chart_sign
      d (D' (e n)) (e n) (W (e n)) (s / 2) (hpos _) (ho _) (hw _).2
        (half_pos hs) (hsrc _) (haxis _)
    exact hsign.2.2.1 x hx.1
  obtain ⟨hcurl, hi, hpieces⟩ :=
    htransfer W L₀ A omega e ho (fun t => (hw t).2) hA hm hdata hT
  obtain ⟨hvalue, hnorm⟩ := normalize_flux omega (correctionInteger m : ℝ)
    (properSourceIntrinsicIntegral d α) (∫ p, f p ∂μ) hflux
  refine ⟨hf, hflux, hvalue, hcurl, e, R₀, hu, hall, hm, hd, hc, hi,
    hdata, hT, hcont, hradius, htest, hpunct, ?_⟩
  intro R ψ₀ hR hr Shell F Z U c ε unitDisk μ₀ radial g δ I Vabs
  obtain ⟨hShell, hlevel, hF, hdisj, heq, hae, _, _, _, _, _, hcharts⟩ :=
    hpartition R hR hr
  obtain ⟨hsigned, habsolute, hU, his, hia, hzero, _, _, hbound, _, _⟩ :=
    hpieces R ψ₀ hR
  refine ⟨hShell, hlevel, hF, hdisj, fun ν => (hae ν).1, heq, hU, ?_,
    hsigned, habsolute, hbound, hzero, his, hia, ?_⟩
  · intro q₀ τ σ
    have hchart (n : ℕ) :
        τ n '' U n = F n ∧ U n ⊆ Z n ∧
        (InjOn (τ n) (U n) ∧ LeftInvOn (σ n) (τ n) (U n) ∧
          LeftInvOn (τ n) (σ n) (F n)) ∧
        ∀ z ∈ U n, ι (τ n z) = (D' (e n)).chart z ∧
          R₀ (ι (τ n z)) = normalRadius z ∧
          P (ι (τ n z)) = L₀ (e n) (baseCoordinates z) := by
      obtain ⟨_, _, _, _, _, _, _, _, _, hsub, him, _, hinj, _, hl, hr', hz, _⟩ :=
        hcharts q₀ n
      exact ⟨him, hsub, ⟨hinj, hl, hr'⟩, hz⟩
    exact ⟨fun n => (hchart n).1, fun n => (hchart n).2.1,
      fun n => (hchart n).2.2.1, fun n => (hchart n).2.2.2⟩
  intro hψ hz htop
  obtain ⟨hg, hgi, _, hsum, hmass, htotal, _⟩ :=
    hsums Ubase ψ₀ R hu hall hψ hz hR htop
  have hlocal (n : ℕ) :
      IntegrableOn g (C n ×ˢ unitDisk) μ₀ ∧
      IntegrableOn (fun z => c n z * ε n z) (U n) ∧
      IntegrableOn (fun z => |c n z|) (U n) := by
    have hgn : IntegrableOn g (C n ×ˢ unitDisk) μ₀ := (hgi n).2.2
    exact ⟨hgn, (his n).mpr hgn, (hia n).mpr hgn.integrable.abs⟩
  have hsI : HasSum I (omega / (2 * Real.pi) * (∫ p, f p ∂μ)) := by
    have he : I = (fun n => ∫ x in C n ×ˢ unitDisk, g x ∂μ₀) := funext hsigned
    rw [he]
    have hpair : (∫ x, g x ∂μ.prod δ) = omega / (2 * Real.pi) * (∫ p, f p ∂μ) :=
      htotal
    rw [← hpair]
    exact hsum
  have hsV : HasSum Vabs (∫ x, |g x| ∂μ.prod δ) := by
    have he : Vabs = (fun n => ∫ x in C n ×ˢ unitDisk, |g x| ∂μ₀) := funext habsolute
    rw [he]
    exact hmass
  have hsP : HasSum I (-(4 * P₀ * omega ^ 2)) := by
    have he : omega / (2 * Real.pi) * (∫ p, f p ∂μ) = -(4 * P₀ * omega ^ 2) := hnorm
    rw [← he]
    exact hsI
  refine ⟨hg, hlocal, hsI, hsP, hsV, ?_⟩
  intro ν j
  exact recover_shell ν j Shell F hF (hae ν).1 heq I Vabs _ _ hsP hsV

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K)
    (β : Bool → LongitudeForm) (ρ : ℝ)
    (Fs : Bool → (p : UnitS3) → TangentSpace I₃ p →L[ℝ] ℝ),
    let G := G₀ d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    letI := G.ambientT2
    letI := G.surfaceT2; letI := G.surfaceSecondCountable
    ∀ b₀ : (p : Completion.Ambient d) → TangentSpace IA p →L[ℝ] ℝ,
    0 < ρ →
    (∀ e, ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => β e z.proj z.2)) →
    (∀ e : Bool, let k := ASDGeometry.endKnot (K := K) e
      ∀ p : Source, ‖p.2‖ < ρ / 2 → ∀ v : TangentSpace sourceModel p,
        Fs e (tubeMap k p) (mfderiv sourceModel I₃ (tubeMap k) p v) = β e p.1 v.1) →
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle IA (Completion.Ambient d) => b₀ z.proj z.2) →
    (∀ e (p : UnitS3 × Completion.PositiveTime)
        (v : TangentSpace Completion.ambientEndModel p),
      b₀ (ASDGeometry.openEndMap (d := d) e p)
        (mfderiv Completion.ambientEndModel IA (ASDGeometry.openEndMap (d := d) e) p v) =
          Fs e p.1 v.1) →
    let period := fun (e : Bool) (θ : ℝ) => β e (Circle.exp θ)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1))
    let per := fun e : Bool => ∫ θ in Icc (-Real.pi) Real.pi, period e θ
    ∀ (m : ℕ) (omega : ℝ),
    per true = -(omega * (2 * Real.pi)) * (correctionInteger m : ℝ) →
    per false = 0 →
    let M := Completion.Ambient d
    ∀ (D' : Completion.Surface d → AdaptedNormalChart G)
      (W : Completion.Surface d → Set (Model 2)) (s : ℝ)
      (P : M → M) (O : ℝ → Set M)
      (L₀ : Completion.Surface d → Model 2 → M),
    let Tube := ⋃ t, (D' t).chart.target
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
    (∀ t, PositiveNormalChartCondition G (D' t)) →
    (∀ t, ∀ x ∈ W t,
      (D' t).chart (axisCoordinates x) = Completion.surfaceMap d (surfaceChart d t x)) →
    ∀ A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ,
    (∀ t, EqOn (A t) (CompletionScalarNormalReadout.chartConnection d t) (W t)) →
    let X := ASDGeometry.Complement G
    letI : MeasurableSpace X := borel X
    let ι := fun q : X => q.val
    ∃ (Ω : ∀ q : Completion.Surface d,
        TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
      (α : ProperSourceTwoForm d),
    readsActualCurvature d Ω α ∧ ProperSourceFormIntegrable d α ∧
    (∀ (e : Bool) (q : Completion.Surface d),
      q ∈ range (CompletionNativeEndNormalMetric.endSurface d e) → Ω q = 0) ∧
    let Fcore := Completion.surfaceMap d ∘ Completion.surfaceCore d
    let bS := fun p : PuncturedSource d => (b₀ (Fcore p)).comp (mfderiv (𝓡∂ 2) (𝓡 4) Fcore p)
    let Db := properSourceIntrinsicExteriorDerivative d bS
    let f := fun p => properSourceFormRatio d p (Db p) -
      omega * properSourceFormRatio d p (α p)
    let μ := properSourceAreaMeasure d
    let L := fun t => Completion.surfaceMap d ∘ surfaceChart d t
    let b := fun t (x : Model 2) => (b₀ (L t x)).comp
      ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) (L t) x).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)
    let b' := fun t x => b t x - omega • A t x
    let K₀ := fun t => normalCurvatureRead (b t)
    let k := fun t x => K₀ t x - omega * normalCurvatureRead (A t) x
    let P₀ := (correctionInteger m : ℝ) / 4 +
      properSourceIntrinsicIntegral d α / (8 * Real.pi)
    Integrable f μ ∧
    (∫ p, f p ∂μ) = -(omega * (2 * Real.pi)) * (correctionInteger m : ℝ) -
      omega * properSourceIntrinsicIntegral d α ∧
    (∫ p, f p ∂μ) = -(8 * Real.pi) * omega * P₀ ∧
    (∀ t, ContDiffOn ℝ ∞ (b' t) (W t) ∧ EqOn (normalCurvatureRead (b' t)) (k t) (W t)) ∧
    ∃ (e : ℕ → Completion.Surface d) (R₀ : M → ℝ),
    let χ := fun n => surfaceChart d (e n)
    let V := fun n => L₀ (e n) '' W (e n)
    let D := fun n => W (e n) ∩ L₀ (e n) ⁻¹' disjointed V n
    let Ubase := fun n => Completion.surfaceCore d ⁻¹' (χ n '' W (e n))
    let C := disjointed Ubase
    let θ := fun n => (χ n).symm ∘ Completion.surfaceCore d
    let B := fun n => D n ∩ χ n ⁻¹' range (Completion.surfaceCore d)
    let T := fun n x =>
      let χ := surfaceChart d (e n)
      G.surfaceOrientation.topForm (χ x)
        (fun i => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
          (EuclideanSpace.basisFun (Fin 2) ℝ i))
    let J := fun n => (D' (e n)).chart.target
    (∀ n, IsOpen (Ubase n)) ∧ (⋃ n, Ubase n) = univ ∧
    (∀ n, MeasurableSet (C n)) ∧ Pairwise (fun i j => Disjoint (C i) (C j)) ∧
    (⋃ n, C n) = univ ∧ (∀ n, IntegrableOn f (C n) μ) ∧
    (∀ n, C n ⊆ goodCorePatch d (e n) ∧ MeasurableSet (D n) ∧ θ n '' C n = B n) ∧
    (∀ n, ∀ x ∈ D n, T n x ≠ 0) ∧
    ContinuousOn R₀ Tube ∧
    (∀ t, ∀ z ∈ (D' t).chart.source, R₀ ((D' t).chart z) = normalRadius z) ∧
    (∀ y ∈ Tube, ∀ a : ℝ, 0 < a → (y ∈ O a ↔ R₀ y < a)) ∧
    (∀ q : X, ι q ∈ Tube → 0 < R₀ (ι q)) ∧
    ∀ (R : ℝ) (ψ₀ : ℝ → ℝ), 0 < R → R < s / 2 →
    let Shell := {q : X | ι q ∈ Tube ∧ 0 < R₀ (ι q) ∧ R₀ (ι q) ≤ R}
    let F := fun n => (ι ⁻¹' disjointed J n) ∩ Shell
    let Z := fun n => {z : Model 4 | z ∈ (D' (e n)).chart.source ∧
      ¬ (z 2 = 0 ∧ z 3 = 0)}
    let U := fun n => {z : Model 4 | baseCoordinates z ∈ D n ∧
      0 < normalRadius z ∧ normalRadius z ≤ R}
    let c := fun n (z : Model 4) => omega / (4 * Real.pi ^ 2) *
      (deriv ψ₀ (normalRadius z) / normalRadius z) * k (e n) (baseCoordinates z)
    let ε := fun n (z : Model 4) => Real.sign (T n (baseCoordinates z))
    let unitDisk := Metric.closedBall (0 : ℂ) 1
    let μ₀ := μ.prod (volume : Measure ℂ)
    let radial := fun z : ℂ => R ^ 2 * (deriv ψ₀ (R * ‖z‖) / (R * ‖z‖))
    let g := fun x : PuncturedSource d × ℂ => f x.1 * omega / (4 * Real.pi ^ 2) * radial x.2
    let δ := (volume : Measure ℂ).restrict unitDisk
    let I := fun n => ∫ z in U n, c n z * ε n z
    let Vabs := fun n => ∫ z in U n, |c n z|
    MeasurableSet Shell ∧
    Shell = (ι ⁻¹' Tube) ∩ (⋂ a : ℝ, ⋂ (_ : R < a), ι ⁻¹' O a) ∧
    (∀ n, MeasurableSet (F n)) ∧ Pairwise (fun i j => Disjoint (F i) (F j)) ∧
    (∀ ν : Measure X, Pairwise (fun i j => AEDisjoint ν (F i) (F j))) ∧
    (⋃ n, F n) = Shell ∧
    (∀ n, MeasurableSet (U n)) ∧
    (∀ q₀ : X,
      let τ := fun (n : ℕ) (z : Model 4) =>
        if h : z ∈ Z n then normalChartPoint G (D' (e n)) z h.1 h.2 else q₀
      let σ := fun n (q : X) => (D' (e n)).chart.symm (ι q)
      (∀ n, τ n '' U n = F n) ∧ (∀ n, U n ⊆ Z n) ∧
      (∀ n, InjOn (τ n) (U n) ∧ LeftInvOn (σ n) (τ n) (U n) ∧
        LeftInvOn (τ n) (σ n) (F n)) ∧
      (∀ n, ∀ z ∈ U n, ι (τ n z) = (D' (e n)).chart z ∧
        R₀ (ι (τ n z)) = normalRadius z ∧ P (ι (τ n z)) = L₀ (e n) (baseCoordinates z))) ∧
    (∀ n, (∫ z in U n, c n z * ε n z) = ∫ x in C n ×ˢ unitDisk, g x ∂μ₀) ∧
    (∀ n, (∫ z in U n, |c n z|) = ∫ x in C n ×ˢ unitDisk, |g x| ∂μ₀) ∧
    (∀ n, |I n| ≤ Vabs n) ∧
    (∀ n, ∀ z ∈ U n, baseCoordinates z ∉ B n → c n z = 0) ∧
    (∀ n, IntegrableOn (fun z => c n z * ε n z) (U n) ↔
      IntegrableOn g (C n ×ˢ unitDisk) μ₀) ∧
    (∀ n, IntegrableOn (fun z => |c n z|) (U n) ↔
      IntegrableOn (fun x => |g x|) (C n ×ˢ unitDisk) μ₀) ∧
    (ContDiff ℝ ∞ ψ₀ → (∀ᶠ t in 𝓝 (0 : ℝ), ψ₀ t = 0) → ψ₀ R = 1 →
      Integrable g (μ.prod δ) ∧
      (∀ n, IntegrableOn g (C n ×ˢ unitDisk) μ₀ ∧
        IntegrableOn (fun z => c n z * ε n z) (U n) ∧
        IntegrableOn (fun z => |c n z|) (U n)) ∧
      HasSum I (omega / (2 * Real.pi) * (∫ p, f p ∂μ)) ∧
      HasSum I (-(4 * P₀ * omega ^ 2)) ∧
      HasSum Vabs (∫ x, |g x| ∂μ.prod δ) ∧
      ∀ (ν : Measure X) (j : X → ℝ),
        (∀ n, IntegrableOn j (F n) ν) →
        (∀ n, (∫ q in F n, |j q| ∂ν) = Vabs n) →
        IntegrableOn j Shell ν ∧
        (∫ q in Shell, |j q| ∂ν) = (∫ x, |g x| ∂μ.prod δ) ∧
        ((∀ n, (∫ q in F n, j q ∂ν) = I n) →
          (∫ q in Shell, j q ∂ν) = -(4 * P₀ * omega ^ 2))) := one_tube_cover_gives_all_signed_shell_integrals_and_their_source_flux

end KnotHolonomy.ProofExecution20261113.OriginalOneTubeCoverGivesAllSignedShellIntegralsAndTheirSourceFlux
