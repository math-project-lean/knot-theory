import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ProofExecution20261113.OriginalOneTubeCoverGivesAllSignedShellIntegralsAndTheirSourceFlux

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 82000000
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

open scoped Bundle
open KnotHolonomy.FullContracts20261013.ASDSectors
open ASDNormalConventions
open OriginalOneTubeCoverGivesAllSignedShellIntegralsAndTheirSourceFlux
namespace KnotHolonomy.ProofExecution20261113.OriginalOneLiteralRawTubeReadsTheSignedDoublePointFluxOnAllShells

universe u

private theorem outerPoint {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) : Nonempty (ASDGeometry.Complement G) := by
  let q := KnotHolonomy.Family.KnotComplement.chosenPoint K
  let p : UnitS3 × Completion.PositiveTime := (q.val, ⟨1, by
    change (0 : ℝ) < 1
    exact zero_lt_one⟩)
  refine ⟨⟨Completion.outerOpenEnd d p, ?_⟩⟩
  change p ∉ Completion.outerOpenEnd d ⁻¹' range (Completion.surfaceMap d)
  rw [G.outerOpenEnd_surface_preimage]
  exact q.property

private theorem countedFlux (omega correction value points integral : ℝ)
    (hcurv : value = 2 * Real.pi * (4 * points - correction))
    (hflux : integral = -(omega * (2 * Real.pi)) * correction - omega * value) :
    integral = -(8 * Real.pi) * omega * points ∧
    omega / (2 * Real.pi) * integral = -(4 * points * omega ^ 2) := by
  have hi : integral = -(8 * Real.pi) * omega * points := by
    rw [hflux, hcurv]
    ring
  refine ⟨hi, ?_⟩
  rw [hi]
  have hπ := Real.pi_ne_zero
  field_simp
  ring

private theorem signedShell {X : Type} [MeasurableSpace X]
    (ν : Measure X) (j : X → ℝ) (Shell : Set X) (F : ℕ → Set X)
    (I : ℕ → ℝ) (v : ℝ)
    (hm : ∀ n, MeasurableSet (F n))
    (hd : Pairwise (fun i j => AEDisjoint ν (F i) (F j)))
    (he : (⋃ n, F n) = Shell)
    (hi : IntegrableOn j Shell ν)
    (hread : ∀ n, (∫ q in F n, j q ∂ν) = I n)
    (hsum : HasSum I v) :
    (∫ q in Shell, j q ∂ν) = v := by
  subst Shell
  have ht := hasSum_integral_iUnion_ae (fun n => (hm n).nullMeasurableSet) hd hi
  rw [show (fun n => ∫ q in F n, j q ∂ν) = I from funext hread] at ht
  exact ht.unique hsum


private theorem recoverBaseRegularity
    (a A : Model 2 → Model 2 →L[ℝ] ℝ) (omega : ℝ) (W : Set (Model 2))
    (ho : IsOpen W)
    (hb : ContDiffOn ℝ ∞ (fun x => a x - omega • A x) W)
    (hA : ContDiff ℝ ∞ A) (x : Model 2) (hx : x ∈ W) :
    ContDiffAt ℝ ∞ a x := by
  have hscaled : ContDiff ℝ ∞ (fun y => omega • A y) :=
    (contDiff_const (c := omega)).smul hA
  have hsum : ContDiffAt ℝ ∞
      (fun y => (a y - omega • A y) + omega • A y) x :=
    (hb.contDiffAt (ho.mem_nhds hx)).add hscaled.contDiffAt
  simpa only [sub_add_cancel] using hsum

theorem oneLiteralRawTubeReadsTheSignedDoublePointFluxOnAllShells :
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
    (∀ (Ω : ∀ q : Completion.Surface d,
        TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
        (α : ProperSourceTwoForm d), readsActualCurvature d Ω α →
      properSourceIntrinsicIntegral d α =
        2 * Real.pi * (4 * (positiveDoublePointCount d : ℝ) - (correctionInteger m : ℝ))) →
    ∀ (ν : ℕ) (E : ASDSectors.FramedSU2Bundle.{u} d G)
      (J : ASDAdjoint.Geometry E)
      (H : ASDWeightedGauge.EndGeometry E)
      (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (data : ASDGeometry.MetricData G)
      (vol : ASDGeometry.VolumeMeasure G)
      (ref : ASDConfiguration.SmoothSU2Connection E)
      (adj : ASDAdjoint.NativeAdjointConnection E J ref.val.val)
      (endConn : ASDWeightedGauge.NativeEndConnection E H ref.val.val)
      (order : ℕ) (weight : ASDGeometry.Complement G → ℝ)
      (delta : Bool → ℝ) (Red : ASDReference.NormalReduction E)
      (cut : ℝ → ℝ)
      (η : (q : ASDGeometry.Complement G) → TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (Abar : ASDReference.AmbientConnection E)
      (bd : ASDReference.BoundaryConnections (K := K)),
    let S : ASDSetup.Raw.{u} d ν omega :=
      ⟨G, E, J, H, atlas, data, vol, ref, adj, endConn, order, weight, delta,
       Red, cut, η, Abar, bd⟩
    let D' := S.metricData.normalCharts
    let A := S.metricData.normalConnections
    let M := Completion.Ambient d
    ∀ (W : Completion.Surface d → Set (Model 2)) (s : ℝ)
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
    (∀ t, EqOn (A t) (CompletionScalarNormalReadout.chartConnection d t) (W t)) →
    let X := ASDGeometry.Complement G
    letI : MeasurableSpace X := borel X
    let ι := fun q : X => q.val
    let L := fun t => Completion.surfaceMap d ∘ surfaceChart d t
    let b := fun t (x : Model 2) => (b₀ (L t x)).comp
      ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) (L t) x).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)
    let b' := fun t x => b t x - omega • A t x
    let K₀ := fun t => normalCurvatureRead (b t)
    let k := fun t x => K₀ t x - omega * normalCurvatureRead (A t) x
    ∃ (e : ℕ → Completion.Surface d) (R₀ : M → ℝ)
      (f : PuncturedSource d → ℝ) (q₀ : X),
    let μ := properSourceAreaMeasure d
    Integrable f μ ∧
    (∫ p, f p ∂μ) = -(8 * Real.pi) * omega * (positiveDoublePointCount d : ℝ) ∧
    (∀ t, ContDiffOn ℝ ∞ (b' t) (W t) ∧ EqOn (normalCurvatureRead (b' t)) (k t) (W t)) ∧
    (∀ t, ContDiff ℝ ∞ (A t) → ∀ z ∈ (D' t).chart.source,
      ContDiffAt ℝ ∞ (b t) (baseCoordinates z)) ∧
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
    let targets := fun n => (D' (e n)).chart.target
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
    let F := fun n => (ι ⁻¹' disjointed targets n) ∩ Shell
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
    Pairwise (AEDisjoint S.measure on F) ∧
    (⋃ n, F n) = Shell ∧
    (∀ n, MeasurableSet (U n)) ∧
    let τ := fun (n : ℕ) (z : Model 4) =>
      if h : z ∈ Z n then normalChartPoint G (D' (e n)) z h.1 h.2 else q₀
    let σ := fun n (q : X) => (D' (e n)).chart.symm (ι q)
    (∀ n, τ n '' U n = F n) ∧ (∀ n, U n ⊆ Z n) ∧
    (∀ n, InjOn (τ n) (U n) ∧ LeftInvOn (σ n) (τ n) (U n) ∧
      LeftInvOn (τ n) (σ n) (F n)) ∧
    (∀ n, ∀ z ∈ U n, ι (τ n z) = (D' (e n)).chart z ∧
      R₀ (ι (τ n z)) = normalRadius z ∧ P (ι (τ n z)) = L₀ (e n) (baseCoordinates z)) ∧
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
      HasSum I (-(4 * (positiveDoublePointCount d : ℝ) * omega ^ 2)) ∧
      HasSum Vabs (∫ x, |g x| ∂μ.prod δ) ∧
      ∀ j : X → ℝ,
        (∀ n, IntegrableOn j (F n) S.measure) →
        (∀ n, (∫ q in F n, |j q| ∂S.measure) = Vabs n) →
        (∀ n, (∫ q in F n, j q ∂S.measure) = I n) →
        IntegrableOn j Shell S.measure ∧
        (∫ q in Shell, |j q| ∂S.measure) = (∫ x, |g x| ∂μ.prod δ) ∧
        (∫ q in Shell, j q ∂S.measure) = -(4 * (positiveDoublePointCount d : ℝ) * omega ^ 2)) := by
  intro K d β ρ Fs G b₀ hρ hβ hFs hb hend period per m omega hout hin
    hcurv ν E J H atlas data vol ref adj endConn order weight delta Red cut η Abar bd
    S D' A M W s P O L₀ Tube hs ho hw hid hL hsrc hproj hpos haxis hA X ι
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  let _ := G.surfaceT2
  let _ := G.surfaceSecondCountable
  let _ : MeasurableSpace X := borel X
  intro L b b' K₀ k
  obtain ⟨Ω, α, hread, _, _, hf, hflux, _, hcurl, e, R₀,
      hbase, hcov, hC, hdC, heC, hiC, hpatch, hT, hcont, hradius, htest, hpunct,
      hparts⟩ :=
    one_tube_cover_gives_all_signed_shell_integrals_and_their_source_flux
      d β ρ Fs b₀ hρ hβ hFs hb hend m omega hout hin D' W s P O L₀
      hs ho hw hid hL hsrc hproj hpos haxis A hA
  let Fcore := Completion.surfaceMap d ∘ Completion.surfaceCore d
  let bS := fun p : PuncturedSource d => (b₀ (Fcore p)).comp (mfderiv (𝓡∂ 2) (𝓡 4) Fcore p)
  let Db := properSourceIntrinsicExteriorDerivative d bS
  let f := fun p => properSourceFormRatio d p (Db p) -
      omega * properSourceFormRatio d p (α p)
  let μ := properSourceAreaMeasure d
  obtain ⟨hcount, hnorm⟩ := countedFlux omega (correctionInteger m : ℝ)
    (properSourceIntrinsicIntegral d α) (positiveDoublePointCount d : ℝ)
    (∫ p, f p ∂μ) (hcurv Ω α hread) hflux
  obtain ⟨q₀⟩ := outerPoint G
  have hreg (t : Completion.Surface d) (ha : ContDiff ℝ ∞ (A t))
      (z : Model 4) (hz : z ∈ (D' t).chart.source) :
      ContDiffAt ℝ ∞ (b t) (baseCoordinates z) := by
    rw [hsrc t] at hz
    exact recoverBaseRegularity (b t) (A t) omega (W t) (ho t)
      (hcurl t).1 ha (baseCoordinates z) hz.1
  refine ⟨e, R₀, f, q₀, hf, hcount, hcurl, hreg, ?_⟩
  intro χ V D Ubase C θ B T Jtarget
  refine ⟨hbase, hcov, hC, hdC, heC, hiC, hpatch, hT, hcont, hradius, htest, hpunct, ?_⟩
  intro R ψ₀ hR hrs Shell F Z U c ε unitDisk μ₀ radial g δ I Vabs
  obtain ⟨hm, hlevel, hF, hd, hae, hall, hU, hchart, hsigned, habs,
      hbound, hzero, his, hia, hcut⟩ := hparts R ψ₀ hR hrs
  have hpair : Pairwise (AEDisjoint S.measure on F) := hae S.measure
  refine ⟨hm, hlevel, hF, hd, hpair, hall, hU, ?_⟩
  intro τ σ
  obtain ⟨him, hsub, hinv, hpoint⟩ := hchart q₀
  refine ⟨him, hsub, hinv, hpoint, hsigned, habs, hbound, hzero, his, hia, ?_⟩
  intro hψ hz htop
  obtain ⟨hg, hlocal, hsum, _, hmass, hreconstruct⟩ := hcut hψ hz htop
  have hvalue : HasSum I (-(4 * (positiveDoublePointCount d : ℝ) * omega ^ 2)) := by
    rw [← hnorm]
    exact hsum
  refine ⟨hg, hlocal, hsum, hvalue, hmass, ?_⟩
  intro j hj hjabs hjval
  obtain ⟨hi, habsolute, _⟩ := hreconstruct S.measure j hj hjabs
  exact ⟨hi, habsolute, signedShell S.measure j Shell F I _ hF hpair hall hi hjval hvalue⟩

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
    (∀ (Ω : ∀ q : Completion.Surface d,
        TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
        (α : ProperSourceTwoForm d), readsActualCurvature d Ω α →
      properSourceIntrinsicIntegral d α =
        2 * Real.pi * (4 * (positiveDoublePointCount d : ℝ) - (correctionInteger m : ℝ))) →
    ∀ (ν : ℕ) (E : ASDSectors.FramedSU2Bundle.{u} d G)
      (J : ASDAdjoint.Geometry E)
      (H : ASDWeightedGauge.EndGeometry E)
      (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (data : ASDGeometry.MetricData G)
      (vol : ASDGeometry.VolumeMeasure G)
      (ref : ASDConfiguration.SmoothSU2Connection E)
      (adj : ASDAdjoint.NativeAdjointConnection E J ref.val.val)
      (endConn : ASDWeightedGauge.NativeEndConnection E H ref.val.val)
      (order : ℕ) (weight : ASDGeometry.Complement G → ℝ)
      (delta : Bool → ℝ) (Red : ASDReference.NormalReduction E)
      (cut : ℝ → ℝ)
      (η : (q : ASDGeometry.Complement G) → TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (Abar : ASDReference.AmbientConnection E)
      (bd : ASDReference.BoundaryConnections (K := K)),
    let S : ASDSetup.Raw.{u} d ν omega :=
      ⟨G, E, J, H, atlas, data, vol, ref, adj, endConn, order, weight, delta,
       Red, cut, η, Abar, bd⟩
    let D' := S.metricData.normalCharts
    let A := S.metricData.normalConnections
    let M := Completion.Ambient d
    ∀ (W : Completion.Surface d → Set (Model 2)) (s : ℝ)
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
    (∀ t, EqOn (A t) (CompletionScalarNormalReadout.chartConnection d t) (W t)) →
    let X := ASDGeometry.Complement G
    letI : MeasurableSpace X := borel X
    let ι := fun q : X => q.val
    let L := fun t => Completion.surfaceMap d ∘ surfaceChart d t
    let b := fun t (x : Model 2) => (b₀ (L t x)).comp
      ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) (L t) x).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)
    let b' := fun t x => b t x - omega • A t x
    let K₀ := fun t => normalCurvatureRead (b t)
    let k := fun t x => K₀ t x - omega * normalCurvatureRead (A t) x
    ∃ (e : ℕ → Completion.Surface d) (R₀ : M → ℝ)
      (f : PuncturedSource d → ℝ) (q₀ : X),
    let μ := properSourceAreaMeasure d
    Integrable f μ ∧
    (∫ p, f p ∂μ) = -(8 * Real.pi) * omega * (positiveDoublePointCount d : ℝ) ∧
    (∀ t, ContDiffOn ℝ ∞ (b' t) (W t) ∧ EqOn (normalCurvatureRead (b' t)) (k t) (W t)) ∧
    (∀ t, ContDiff ℝ ∞ (A t) → ∀ z ∈ (D' t).chart.source,
      ContDiffAt ℝ ∞ (b t) (baseCoordinates z)) ∧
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
    let targets := fun n => (D' (e n)).chart.target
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
    let F := fun n => (ι ⁻¹' disjointed targets n) ∩ Shell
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
    Pairwise (AEDisjoint S.measure on F) ∧
    (⋃ n, F n) = Shell ∧
    (∀ n, MeasurableSet (U n)) ∧
    let τ := fun (n : ℕ) (z : Model 4) =>
      if h : z ∈ Z n then normalChartPoint G (D' (e n)) z h.1 h.2 else q₀
    let σ := fun n (q : X) => (D' (e n)).chart.symm (ι q)
    (∀ n, τ n '' U n = F n) ∧ (∀ n, U n ⊆ Z n) ∧
    (∀ n, InjOn (τ n) (U n) ∧ LeftInvOn (σ n) (τ n) (U n) ∧
      LeftInvOn (τ n) (σ n) (F n)) ∧
    (∀ n, ∀ z ∈ U n, ι (τ n z) = (D' (e n)).chart z ∧
      R₀ (ι (τ n z)) = normalRadius z ∧ P (ι (τ n z)) = L₀ (e n) (baseCoordinates z)) ∧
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
      HasSum I (-(4 * (positiveDoublePointCount d : ℝ) * omega ^ 2)) ∧
      HasSum Vabs (∫ x, |g x| ∂μ.prod δ) ∧
      ∀ j : X → ℝ,
        (∀ n, IntegrableOn j (F n) S.measure) →
        (∀ n, (∫ q in F n, |j q| ∂S.measure) = Vabs n) →
        (∀ n, (∫ q in F n, j q ∂S.measure) = I n) →
        IntegrableOn j Shell S.measure ∧
        (∫ q in Shell, |j q| ∂S.measure) = (∫ x, |g x| ∂μ.prod δ) ∧
        (∫ q in Shell, j q ∂S.measure) = -(4 * (positiveDoublePointCount d : ℝ) * omega ^ 2)) := oneLiteralRawTubeReadsTheSignedDoublePointFluxOnAllShells.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneLiteralRawTubeReadsTheSignedDoublePointFluxOnAllShells
