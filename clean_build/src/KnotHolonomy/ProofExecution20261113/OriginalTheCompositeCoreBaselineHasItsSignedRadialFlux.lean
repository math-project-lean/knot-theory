import KnotHolonomy.ProofExecution20261113.OriginalTheUncutSurfaceBaselineHasItsExactSignedSourceFlux
import KnotHolonomy.ProofExecution20261113.OriginalRadialProductSplitsOverBorelCorePieces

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

open OriginalTheUncutSurfaceBaselineHasItsExactSignedSourceFlux
open OriginalRadialCurlPairsWithTheProperSourceMeasure
open OriginalRadialProductSplitsOverBorelCorePieces

namespace KnotHolonomy.ProofExecution20261113.OriginalTheCompositeCoreBaselineHasItsSignedRadialFlux

/-- Identify the pullbacks before differentiating the covectors. In particular the
boundary density sees exactly the same tangent vector, including at both seams. -/
private theorem pullback_chain {K : Representative} (d : ImmersedDisk K) :
    let G := G₀ d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    ∀ b₀ : (p : Completion.Ambient d) → TangentSpace IA p →L[ℝ] ℝ,
    let bS := fun s : Completion.Surface d =>
      (b₀ (Completion.surfaceMap d s)).comp (mfderiv IS IA (Completion.surfaceMap d) s)
    let A : (p : PuncturedSource d) → TangentSpace IC p →L[ℝ] ℝ :=
      fun p => (bS (Completion.surfaceCore d p)).comp
        (mfderiv IC IS (Completion.surfaceCore d) p)
    let F := Completion.surfaceMap d ∘ Completion.surfaceCore d
    let b := fun p : PuncturedSource d => (b₀ (F p)).comp (mfderiv IC IA F p)
    (∀ p : PuncturedSource d, mfderiv IC IA F p =
      (mfderiv IS IA (Completion.surfaceMap d) (Completion.surfaceCore d p)).comp
        (mfderiv IC IS (Completion.surfaceCore d) p)) ∧
    A = b ∧
    properSourceIntrinsicExteriorDerivative d A = properSourceIntrinsicExteriorDerivative d b ∧
    (∀ e θ, properSourceIntrinsicBoundaryCovectorDensity d A e θ =
      properSourceIntrinsicBoundaryCovectorDensity d b e θ) := by
  intro G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  intro b₀ bS A F b
  have hMap : ContMDiff IS IA ∞ (Completion.surfaceMap d) :=
    CompletionSurfaceSmoothEmbedding.surfaceMap_smooth d
  have hchain (p : PuncturedSource d) : mfderiv IC IA F p =
      (mfderiv IS IA (Completion.surfaceMap d) (Completion.surfaceCore d p)).comp
        (mfderiv IC IS (Completion.surfaceCore d) p) := by
    have hc := (G.surfaceCore_smooth p).mdifferentiableAt (by simp)
    have hs := (hMap (Completion.surfaceCore d p)).mdifferentiableAt (by simp)
    exact mfderiv_comp p hs hc
  have he : A = b := by
    funext p
    apply ContinuousLinearMap.ext
    intro v
    change b₀ (F p)
      (mfderiv IS IA (Completion.surfaceMap d) (Completion.surfaceCore d p)
        (mfderiv IC IS (Completion.surfaceCore d) p v)) =
      b₀ (F p) (mfderiv IC IA F p v)
    rw [hchain p]; rfl
  refine ⟨hchain, he, congrArg (properSourceIntrinsicExteriorDerivative d) he, ?_⟩
  intro e θ
  exact congrArg (fun B => properSourceIntrinsicBoundaryCovectorDensity d B e θ) he

/-- Transport both the scalar density and its integral along equality of the
entire alternating form. The change of representative takes place pointwise. -/
private theorem transport_flux {K : Representative} (d : ImmersedDisk K)
    (D₁ D₂ α : ProperSourceTwoForm d) (omega c : ℝ)
    (he : D₁ = D₂) :
    let μ := properSourceAreaMeasure d
    let f₁ := fun p => properSourceFormRatio d p (D₁ p) - omega * properSourceFormRatio d p (α p)
    let f₂ := fun p => properSourceFormRatio d p (D₂ p) - omega * properSourceFormRatio d p (α p)
    let γ₁ : ProperSourceTwoForm d := fun p => D₁ p - omega • α p
    let γ₂ : ProperSourceTwoForm d := fun p => D₂ p - omega • α p
    ProperSourceFormIntegrable d D₁ →
    properSourceIntrinsicIntegral d D₁ = c →
    (∀ p, properSourceFormRatio d p (γ₁ p) = f₁ p) →
    ProperSourceFormIntegrable d γ₁ →
    Integrable f₁ μ →
    (∫ p, f₁ p ∂μ) = c - omega * properSourceIntrinsicIntegral d α →
    ProperSourceFormIntegrable d D₂ ∧
    properSourceIntrinsicIntegral d D₂ = c ∧
    (∀ p, properSourceFormRatio d p (γ₂ p) = f₂ p) ∧
    ProperSourceFormIntegrable d γ₂ ∧
    properSourceIntrinsicIntegral d γ₂ = (∫ p, f₂ p ∂μ) ∧
    Integrable f₂ μ ∧
    (∫ p, f₂ p ∂μ) = c - omega * properSourceIntrinsicIntegral d α := by
  subst D₂
  intro μ f₁ f₂ γ₁ γ₂ hD hvalue hratio hγ hf hflux
  refine ⟨hD, hvalue, hratio, hγ, ?_, hf, hflux⟩
  change (∫ p, properSourceFormRatio d p (γ₁ p) ∂μ) = ∫ p, f₁ p ∂μ
  exact integral_congr_ae (Filter.Eventually.of_forall hratio)

/-- A transfer of absolute integrals suffices to construct integrability on the
union. The argument still applies when the native pieces cover only almost everywhere. -/
private theorem lift_absolute_sum {Y : Type} [MeasurableSpace Y]
    (τ : Measure Y) (j : Y → ℝ) (W : Set Y) (Wn : ℕ → Set Y)
    (hu : (⋃ n, Wn n) =ᵐ[τ] W)
    (hi : ∀ n, IntegrableOn j (Wn n) τ)
    (a : ℕ → ℝ) (s : ℝ) (hs : HasSum a s)
    (he : ∀ n, (∫ y in Wn n, |j y| ∂τ) = a n) :
    IntegrableOn j W τ ∧ HasSum (fun n => ∫ y in Wn n, |j y| ∂τ) s := by
  have hAbs : HasSum (fun n => ∫ y in Wn n, |j y| ∂τ) s := by
    rw [funext he]
    exact hs
  have hNorm : Summable (fun n => ∫ y in Wn n, ‖j y‖ ∂τ) := by
    simpa only [Real.norm_eq_abs] using hAbs.summable
  have hall : IntegrableOn j (⋃ n, Wn n) τ :=
    integrableOn_iUnion_of_summable_integral_norm hi hNorm
  exact ⟨(integrableOn_congr_set_ae hu).mp hall, hAbs⟩

/-- The absolute integrals control summation on the native side even when the
pieces carry unrelated normal frames. No measurability of the rotations is needed. -/
private theorem radial_sums {K : Representative} (d : ImmersedDisk K)
    (f : PuncturedSource d → ℝ) (omega : ℝ)
    (hf : Integrable f (properSourceAreaMeasure d)) :
    let μ := properSourceAreaMeasure d
    ∀ (U : ℕ → Set (PuncturedSource d)) (ψ₀ : ℝ → ℝ) (R : ℝ),
    (∀ n, IsOpen (U n)) → (⋃ n, U n) = univ →
    ContDiff ℝ ∞ ψ₀ → (∀ᶠ t in 𝓝 (0 : ℝ), ψ₀ t = 0) → 0 < R → ψ₀ R = 1 →
    let C := disjointed U
    let D := Metric.closedBall (0 : ℂ) 1
    let δ := (volume : Measure ℂ).restrict D
    let μ₀ := μ.prod (volume : Measure ℂ)
    let k := fun z : ℂ => R ^ 2 * (deriv ψ₀ (R * ‖z‖) / (R * ‖z‖))
    let H := fun x : PuncturedSource d × ℂ => f x.1 * omega / (4 * Real.pi ^ 2) * k x.2
    Integrable H (μ.prod δ) ∧
    (∀ n, MeasurableSet (C n) ∧ C n ⊆ U n ∧ IntegrableOn H (C n ×ˢ D) μ₀) ∧
    (∀ p, Integrable (fun z => H (p,z)) δ ∧ (∫ z, H (p,z) ∂δ) = omega / (2 * Real.pi) * f p) ∧
    HasSum (fun n => ∫ x in C n ×ˢ D, H x ∂μ₀) (∫ x, H x ∂μ.prod δ) ∧
    HasSum (fun n => ∫ x in C n ×ˢ D, |H x| ∂μ₀) (∫ x, |H x| ∂μ.prod δ) ∧
    (∫ x, H x ∂μ.prod δ) = omega / (2 * Real.pi) * (∫ p, f p ∂μ) ∧
    (∀ (Y : Type) [MeasurableSpace Y] (τ : Measure Y)
      (j : Y → ℝ) (W : Set Y) (Wn : ℕ → Set Y),
      (⋃ n, Wn n) =ᵐ[τ] W →
      (∀ n, IntegrableOn H (C n ×ˢ D) μ₀ → IntegrableOn j (Wn n) τ) →
      (∀ n, (∫ y in Wn n, |j y| ∂τ) = ∫ x in C n ×ˢ D, |H x| ∂μ₀) →
      IntegrableOn j W τ ∧
      HasSum (fun n => ∫ y in Wn n, |j y| ∂τ) (∫ x, |H x| ∂μ.prod δ)) ∧
    ∀ O : ℕ → PuncturedSource d → ℂ ≃ₗᵢ[ℝ] ℂ,
      let T := fun (n : ℕ) (x : PuncturedSource d × ℂ) => H (x.1, O n x.1 x.2)
      (∀ n, T n = H) ∧
      HasSum (fun n => ∫ x in C n ×ˢ D, T n x ∂μ₀) (∫ x, H x ∂μ.prod δ) ∧
      HasSum (fun n => ∫ x in C n ×ˢ D, |T n x| ∂μ₀) (∫ x, |H x| ∂μ.prod δ) := by
  intro μ U ψ₀ R ho hc hψ hz hR ht C D δ μ₀ k H
  obtain ⟨hm, _, _, hsplit, _⟩ :=
    the_actual_radial_product_splits_over_borel_core_pieces d U ho hc
  obtain ⟨_, hrot, hfibre, hH, htotal, _⟩ :=
    the_radial_curl_pairs_with_the_actual_proper_source_measure d f omega ψ₀ R hf hψ hz hR ht
  have hi : Integrable H (μ.prod δ) := hH
  obtain ⟨hpiece, hs, _⟩ := hsplit H hi
  have ha : Integrable (fun x => |H x|) (μ.prod δ) := hi.abs
  have hsa := (hsplit (fun x => |H x|) ha).2.1
  refine ⟨hi, ?_, hfibre, hs, hsa, htotal, ?_, ?_⟩
  · intro n
    exact ⟨(hm n).1, (hm n).2, hpiece n⟩
  · intro Y inst τ j W Wn hu hj he
    exact lift_absolute_sum τ j W Wn hu (fun n => hj n (hpiece n))
      (fun n => ∫ x in C n ×ˢ D, |H x| ∂μ₀) (∫ x, |H x| ∂μ.prod δ) hsa he
  · intro O T
    have he (n : ℕ) : T n = H := funext fun x => hrot (O n) x.1 x.2
    refine ⟨he, ?_, ?_⟩
    · simp_rw [he]
      exact hs
    · simp_rw [he]
      exact hsa

/-- The direct core density used in the physical charts inherits Stokes from
the iterated pullback of the ambient baseline. The two prescribed longitude
periods enter before the subtraction of the normal curvature. -/
theorem the_composite_core_baseline_has_its_signed_radial_flux :
∀ {K : Representative} (d : ImmersedDisk K)
    (β : Bool → LongitudeForm) (ρ : ℝ)
    (Fs : Bool → (p : UnitS3) → TangentSpace I₃ p →L[ℝ] ℝ),
    let G := G₀ d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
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
    let P := fun e : Bool => ∫ θ in Icc (-Real.pi) Real.pi, period e θ
    ∀ (m : ℕ) (omega : ℝ) (α : ProperSourceTwoForm d),
    P true = -(omega * (2 * Real.pi)) * (correctionInteger m : ℝ) →
    P false = 0 → ProperSourceFormIntegrable d α →
    let bS := fun s : Completion.Surface d =>
      (b₀ (Completion.surfaceMap d s)).comp (mfderiv IS IA (Completion.surfaceMap d) s)
    let A : (p : PuncturedSource d) → TangentSpace IC p →L[ℝ] ℝ :=
      fun p => (bS (Completion.surfaceCore d p)).comp
        (mfderiv IC IS (Completion.surfaceCore d) p)
    let F := Completion.surfaceMap d ∘ Completion.surfaceCore d
    let b := fun p : PuncturedSource d => (b₀ (F p)).comp (mfderiv IC IA F p)
    let Db := properSourceIntrinsicExteriorDerivative d b
    let f := fun p => properSourceFormRatio d p (Db p) - omega * properSourceFormRatio d p (α p)
    let μ := properSourceAreaMeasure d
    let γ : ProperSourceTwoForm d := fun p => Db p - omega • α p
    (∀ p : PuncturedSource d, mfderiv IC IA F p =
      (mfderiv IS IA (Completion.surfaceMap d) (Completion.surfaceCore d p)).comp
        (mfderiv IC IS (Completion.surfaceCore d) p)) ∧
    A = b ∧
    properSourceIntrinsicExteriorDerivative d A = properSourceIntrinsicExteriorDerivative d b ∧
    (∀ e θ, properSourceIntrinsicBoundaryCovectorDensity d A e θ =
      properSourceIntrinsicBoundaryCovectorDensity d b e θ) ∧
    (∀ e, properSourceIntrinsicBoundaryCovectorDensity d b e = period e) ∧
    (∀ e, IntegrableOn (properSourceIntrinsicBoundaryCovectorDensity d b e)
      (Icc (-Real.pi) Real.pi) volume) ∧
    ProperSourceFormIntegrable d Db ∧
    properSourceIntrinsicIntegral d Db = -(omega * (2 * Real.pi)) * (correctionInteger m : ℝ) ∧
    (∀ p, properSourceFormRatio d p (γ p) = f p) ∧
    ProperSourceFormIntegrable d γ ∧
    properSourceIntrinsicIntegral d γ = (∫ p, f p ∂μ) ∧
    Integrable f μ ∧
    (∫ p, f p ∂μ) = -(omega * (2 * Real.pi)) * (correctionInteger m : ℝ) -
      omega * properSourceIntrinsicIntegral d α ∧
    (∀ V : Set (PuncturedSource d),
      IntegrableOn f V μ ∧
      IntegrableOn (fun p => |f p|) V μ ∧
      (∫ p in V, properSourceFormRatio d p (γ p) ∂μ) = (∫ p in V, f p ∂μ) ∧
      (∫ p in V, |properSourceFormRatio d p (γ p)| ∂μ) = (∫ p in V, |f p| ∂μ)) ∧
    ∀ (U : ℕ → Set (PuncturedSource d)) (ψ₀ : ℝ → ℝ) (R : ℝ),
    (∀ n, IsOpen (U n)) → (⋃ n, U n) = univ →
    ContDiff ℝ ∞ ψ₀ → (∀ᶠ t in 𝓝 (0 : ℝ), ψ₀ t = 0) → 0 < R → ψ₀ R = 1 →
    let C := disjointed U
    let D := Metric.closedBall (0 : ℂ) 1
    let δ := (volume : Measure ℂ).restrict D
    let μ₀ := μ.prod (volume : Measure ℂ)
    let k := fun z : ℂ => R ^ 2 * (deriv ψ₀ (R * ‖z‖) / (R * ‖z‖))
    let H := fun x : PuncturedSource d × ℂ => f x.1 * omega / (4 * Real.pi ^ 2) * k x.2
    Integrable H (μ.prod δ) ∧
    (∀ n, MeasurableSet (C n) ∧ C n ⊆ U n ∧ IntegrableOn H (C n ×ˢ D) μ₀) ∧
    (∀ p, Integrable (fun z => H (p,z)) δ ∧ (∫ z, H (p,z) ∂δ) = omega / (2 * Real.pi) * f p) ∧
    HasSum (fun n => ∫ x in C n ×ˢ D, H x ∂μ₀) (∫ x, H x ∂μ.prod δ) ∧
    HasSum (fun n => ∫ x in C n ×ˢ D, |H x| ∂μ₀) (∫ x, |H x| ∂μ.prod δ) ∧
    (∫ x, H x ∂μ.prod δ) = omega / (2 * Real.pi) * (∫ p, f p ∂μ) ∧
    (∀ (Y : Type) [MeasurableSpace Y] (τ : Measure Y)
      (j : Y → ℝ) (W : Set Y) (Wn : ℕ → Set Y),
      (⋃ n, Wn n) =ᵐ[τ] W →
      (∀ n, IntegrableOn H (C n ×ˢ D) μ₀ → IntegrableOn j (Wn n) τ) →
      (∀ n, (∫ y in Wn n, |j y| ∂τ) = ∫ x in C n ×ˢ D, |H x| ∂μ₀) →
      IntegrableOn j W τ ∧
      HasSum (fun n => ∫ y in Wn n, |j y| ∂τ) (∫ x, |H x| ∂μ.prod δ)) ∧
    ∀ O : ℕ → PuncturedSource d → ℂ ≃ₗᵢ[ℝ] ℂ,
      let T := fun (n : ℕ) (x : PuncturedSource d × ℂ) => H (x.1, O n x.1 x.2)
      (∀ n, T n = H) ∧
      HasSum (fun n => ∫ x in C n ×ˢ D, T n x ∂μ₀) (∫ x, H x ∂μ.prod δ) ∧
      HasSum (fun n => ∫ x in C n ×ˢ D, |T n x| ∂μ₀) (∫ x, |H x| ∂μ.prod δ) := by
  intro K d β ρ Fs G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  intro b₀ hρ hβ hFs hb₀ hend period P m omega α hout hin hα bS A F b Db f μ γ
  obtain ⟨hchain, he, hderiv, hbound⟩ := pullback_chain d b₀
  obtain ⟨_, _, hdensity, hperiod, hA, _, hdiff⟩ :=
    the_uncut_surface_baseline_has_its_exact_signed_source_flux d β ρ Fs b₀
      hρ hβ hFs hb₀ hend
  have hread (e : Bool) : properSourceIntrinsicBoundaryCovectorDensity d b e = period e := by
    funext θ
    exact (hbound e θ).symm.trans (hdensity e θ)
  have hboundary (e : Bool) : IntegrableOn (properSourceIntrinsicBoundaryCovectorDensity d b e)
      (Icc (-Real.pi) Real.pi) volume := by
    rw [hread e]
    exact hperiod e
  obtain ⟨hratio, hf₁, hγ₁, _, _, _, hchoose⟩ := hdiff omega α hα
  obtain ⟨hbase, hflux, _⟩ := hchoose m hout hin
  obtain ⟨hDb, hv, hr, hγ, hi, hf, heval⟩ :=
    transport_flux d (properSourceIntrinsicExteriorDerivative d A) Db α omega
      (-(omega * (2 * Real.pi)) * (correctionInteger m : ℝ))
      hderiv hA hbase hratio hγ₁ hf₁ hflux
  have hlocal (V : Set (PuncturedSource d)) :
      IntegrableOn f V μ ∧
      IntegrableOn (fun p => |f p|) V μ ∧
      (∫ p in V, properSourceFormRatio d p (γ p) ∂μ) = (∫ p in V, f p ∂μ) ∧
      (∫ p in V, |properSourceFormRatio d p (γ p)| ∂μ) = (∫ p in V, |f p| ∂μ) := by
    have hiV : IntegrableOn f V μ := hf.integrableOn
    have hpoint (p : PuncturedSource d) : properSourceFormRatio d p (γ p) = f p := hr p
    refine ⟨hiV, Integrable.abs hiV, ?_, ?_⟩
    · exact integral_congr_ae (Filter.Eventually.of_forall hpoint)
    · exact integral_congr_ae (Filter.Eventually.of_forall fun p => congrArg abs (hpoint p))
  exact ⟨hchain, he, hderiv, hbound, hread, hboundary, hDb, hv, hr, hγ, hi,
    hf, heval, hlocal, radial_sums d f omega hf⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K)
    (β : Bool → LongitudeForm) (ρ : ℝ)
    (Fs : Bool → (p : UnitS3) → TangentSpace I₃ p →L[ℝ] ℝ),
    let G := G₀ d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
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
    let P := fun e : Bool => ∫ θ in Icc (-Real.pi) Real.pi, period e θ
    ∀ (m : ℕ) (omega : ℝ) (α : ProperSourceTwoForm d),
    P true = -(omega * (2 * Real.pi)) * (correctionInteger m : ℝ) →
    P false = 0 → ProperSourceFormIntegrable d α →
    let bS := fun s : Completion.Surface d =>
      (b₀ (Completion.surfaceMap d s)).comp (mfderiv IS IA (Completion.surfaceMap d) s)
    let A : (p : PuncturedSource d) → TangentSpace IC p →L[ℝ] ℝ :=
      fun p => (bS (Completion.surfaceCore d p)).comp
        (mfderiv IC IS (Completion.surfaceCore d) p)
    let F := Completion.surfaceMap d ∘ Completion.surfaceCore d
    let b := fun p : PuncturedSource d => (b₀ (F p)).comp (mfderiv IC IA F p)
    let Db := properSourceIntrinsicExteriorDerivative d b
    let f := fun p => properSourceFormRatio d p (Db p) - omega * properSourceFormRatio d p (α p)
    let μ := properSourceAreaMeasure d
    let γ : ProperSourceTwoForm d := fun p => Db p - omega • α p
    (∀ p : PuncturedSource d, mfderiv IC IA F p =
      (mfderiv IS IA (Completion.surfaceMap d) (Completion.surfaceCore d p)).comp
        (mfderiv IC IS (Completion.surfaceCore d) p)) ∧
    A = b ∧
    properSourceIntrinsicExteriorDerivative d A = properSourceIntrinsicExteriorDerivative d b ∧
    (∀ e θ, properSourceIntrinsicBoundaryCovectorDensity d A e θ =
      properSourceIntrinsicBoundaryCovectorDensity d b e θ) ∧
    (∀ e, properSourceIntrinsicBoundaryCovectorDensity d b e = period e) ∧
    (∀ e, IntegrableOn (properSourceIntrinsicBoundaryCovectorDensity d b e)
      (Icc (-Real.pi) Real.pi) volume) ∧
    ProperSourceFormIntegrable d Db ∧
    properSourceIntrinsicIntegral d Db = -(omega * (2 * Real.pi)) * (correctionInteger m : ℝ) ∧
    (∀ p, properSourceFormRatio d p (γ p) = f p) ∧
    ProperSourceFormIntegrable d γ ∧
    properSourceIntrinsicIntegral d γ = (∫ p, f p ∂μ) ∧
    Integrable f μ ∧
    (∫ p, f p ∂μ) = -(omega * (2 * Real.pi)) * (correctionInteger m : ℝ) -
      omega * properSourceIntrinsicIntegral d α ∧
    (∀ V : Set (PuncturedSource d),
      IntegrableOn f V μ ∧
      IntegrableOn (fun p => |f p|) V μ ∧
      (∫ p in V, properSourceFormRatio d p (γ p) ∂μ) = (∫ p in V, f p ∂μ) ∧
      (∫ p in V, |properSourceFormRatio d p (γ p)| ∂μ) = (∫ p in V, |f p| ∂μ)) ∧
    ∀ (U : ℕ → Set (PuncturedSource d)) (ψ₀ : ℝ → ℝ) (R : ℝ),
    (∀ n, IsOpen (U n)) → (⋃ n, U n) = univ →
    ContDiff ℝ ∞ ψ₀ → (∀ᶠ t in 𝓝 (0 : ℝ), ψ₀ t = 0) → 0 < R → ψ₀ R = 1 →
    let C := disjointed U
    let D := Metric.closedBall (0 : ℂ) 1
    let δ := (volume : Measure ℂ).restrict D
    let μ₀ := μ.prod (volume : Measure ℂ)
    let k := fun z : ℂ => R ^ 2 * (deriv ψ₀ (R * ‖z‖) / (R * ‖z‖))
    let H := fun x : PuncturedSource d × ℂ => f x.1 * omega / (4 * Real.pi ^ 2) * k x.2
    Integrable H (μ.prod δ) ∧
    (∀ n, MeasurableSet (C n) ∧ C n ⊆ U n ∧ IntegrableOn H (C n ×ˢ D) μ₀) ∧
    (∀ p, Integrable (fun z => H (p,z)) δ ∧ (∫ z, H (p,z) ∂δ) = omega / (2 * Real.pi) * f p) ∧
    HasSum (fun n => ∫ x in C n ×ˢ D, H x ∂μ₀) (∫ x, H x ∂μ.prod δ) ∧
    HasSum (fun n => ∫ x in C n ×ˢ D, |H x| ∂μ₀) (∫ x, |H x| ∂μ.prod δ) ∧
    (∫ x, H x ∂μ.prod δ) = omega / (2 * Real.pi) * (∫ p, f p ∂μ) ∧
    (∀ (Y : Type) [MeasurableSpace Y] (τ : Measure Y)
      (j : Y → ℝ) (W : Set Y) (Wn : ℕ → Set Y),
      (⋃ n, Wn n) =ᵐ[τ] W →
      (∀ n, IntegrableOn H (C n ×ˢ D) μ₀ → IntegrableOn j (Wn n) τ) →
      (∀ n, (∫ y in Wn n, |j y| ∂τ) = ∫ x in C n ×ˢ D, |H x| ∂μ₀) →
      IntegrableOn j W τ ∧
      HasSum (fun n => ∫ y in Wn n, |j y| ∂τ) (∫ x, |H x| ∂μ.prod δ)) ∧
    ∀ O : ℕ → PuncturedSource d → ℂ ≃ₗᵢ[ℝ] ℂ,
      let T := fun (n : ℕ) (x : PuncturedSource d × ℂ) => H (x.1, O n x.1 x.2)
      (∀ n, T n = H) ∧
      HasSum (fun n => ∫ x in C n ×ˢ D, T n x ∂μ₀) (∫ x, H x ∂μ.prod δ) ∧
      HasSum (fun n => ∫ x in C n ×ˢ D, |T n x| ∂μ₀) (∫ x, |H x| ∂μ.prod δ) := the_composite_core_baseline_has_its_signed_radial_flux

end KnotHolonomy.ProofExecution20261113.OriginalTheCompositeCoreBaselineHasItsSignedRadialFlux
