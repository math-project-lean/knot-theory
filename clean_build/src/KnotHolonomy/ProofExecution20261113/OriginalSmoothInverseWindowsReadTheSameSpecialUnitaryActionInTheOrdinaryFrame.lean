import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryInverseWindowsSupplyEveryActualLiftAndCanonicalFiberFrame
import KnotHolonomy.ProofExecution20261113.OriginalInverseSectionChangeOnAnOrdinaryWindowCarriesTheSamePhysicalAction

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry hiding E4
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalAffineLiftPairsKeepTheirActualValueAndGaugeLawAtEveryScale
open scoped Matrix Matrix.Norms.Elementwise Classical
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 21000
set_option maxHeartbeats 37000000
set_option synthInstance.maxHeartbeats 1500000
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
open OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover
open OriginalSmoothFourDimensionalOverlapTransfersAllActualCompactTests
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (Ball ClosedBall)
open OriginalNormalizedOverlapKeepsTheActualPhysicalUnitaryAndReferenceDifference

open OriginalSectionReadsAreSurjectiveAlmostEverywhereOnEverySelectedPhysicalCore
set_option maxRecDepth 38000
set_option maxHeartbeats 98000000
open OriginalEveryLiftOverAnOrdinaryPointHasASmoothSectionReadingAndExactNullTransport OriginalPhysicalChartsRealizeAllSectionReadingsInOneGenuineUnitaryFrame
set_option maxHeartbeats 110000000
open OriginalOrdinaryInverseWindowsSupplyEveryActualLiftAndCanonicalFiberFrame OriginalInverseSectionChangeOnAnOrdinaryWindowCarriesTheSamePhysicalAction
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
set_option maxHeartbeats 117000000
set_option maxRecDepth 52000

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothInverseWindowsReadTheSameSpecialUnitaryActionInTheOrdinaryFrame

universe u

/-- Null transport is applied before comparing representatives. Projection
injectivity then identifies the dependent fiber without choosing a global frame. -/
private theorem inverse_preserves_common_reading
    {P M : Type} (baseProj : P → M) (hinj : Function.Injective baseProj)
    (q : E4 → M) (r : E4 → P) (D X : Set E4) (H : E4 → E4)
    (A F : P → Type u)
    (Frame : E4 → ∀ p, A p → Prop)
    (Ready : P → Prop) (canonical : ∀ p, Ready p → A p)
    (Reads : ∀ p, A p → Matrix2 → F p → Prop)
    (Y N : E4 → Matrix2) (g : ∀ p, F p)
    (hD : IsOpen D)
    (hnull : ∀ U : E4 → Prop,
      (∀ᵐ w ∂(volume : Measure E4).restrict X, U w) →
      ∀ᵐ z ∂(volume : Measure E4).restrict D, U (H z))
    (hpoint : ∀ z ∈ D, q (H z) = baseProj (r z))
    (hex : ∀ z ∈ D, ∃ B : A (r z), Frame (H z) (r z) B)
    (hchange : ∀ z ∈ D, ∀ B : A (r z), Frame (H z) (r z) B →
      ∀ h : Ready (r z), ∀ f : F (r z),
        Reads (r z) B (Y (H z)) f ↔
          Reads (r z) (canonical (r z) h) (N z) f)
    (hae : ∀ᵐ w ∂(volume : Measure E4).restrict X,
      ∃ p, q w = baseProj p ∧ ∀ B : A p, Frame w p B → Reads p B (Y w) (g p)) :
    ∀ᵐ z ∂(volume : Measure E4).restrict D,
      ∀ h : Ready (r z), Reads (r z) (canonical (r z) h) (N z) (g (r z)) := by
  let U := fun w : E4 =>
    ∃ p, q w = baseProj p ∧ ∀ B : A p, Frame w p B → Reads p B (Y w) (g p)
  have hpull : ∀ᵐ z ∂(volume : Measure E4).restrict D, U (H z) :=
    hnull U hae
  have hmem : ∀ᵐ z ∂(volume : Measure E4).restrict D, z ∈ D :=
    ae_restrict_mem hD.measurableSet
  filter_upwards [hmem, hpull] with z hz hu
  obtain ⟨p, hp, hread⟩ := hu
  have heq : p = r z := hinj (hp.symm.trans (hpoint z hz))
  subst p
  obtain ⟨B, hB⟩ := hex z hz
  have hs := hread B hB
  intro h
  exact (hchange z hz B hB h (g (r z))).mp hs

/-- The prescribed lift, including its physical frame, is unchanged at the
center. This specialization uses no almost-everywhere assertion. -/
private theorem center_in_the_prescribed_frame
    {P M : Type} (baseProj : P → M) (q : E4 → M)
    (D : Set E4) (H : E4 → E4) (c y : E4) (a : P)
    (A F : P → Type u)
    (Frame : E4 → ∀ p, A p → Prop)
    (Ready : P → Prop) (canonical : ∀ p, Ready p → A p)
    (Reads : ∀ p, A p → Matrix2 → F p → Prop)
    (Y N : E4 → Matrix2)
    (hc : c ∈ D) (hy : H c = y) (ha : q y = baseProj a)
    (hchange : ∀ z ∈ D, ∀ p, q (H z) = baseProj p →
      ∀ B : A p, Frame (H z) p B →
      ∀ h : Ready p, ∀ f : F p,
        Reads p B (Y (H z)) f ↔ Reads p (canonical p h) (N z) f) :
    ∀ B : A a, Frame y a B →
      ∀ h : Ready a, ∀ f : F a,
        Reads a B (Y y) f ↔ Reads a (canonical a h) (N c) f := by
  have hbase : q (H c) = baseProj a := (congrArg q hy).trans ha
  have hcenter := hchange c hc a hbase
  rw [hy] at hcenter
  exact hcenter

/-- Produce an actual source prescription at each point of the ordinary
window, with one source frame working for all target readings. -/
private theorem supply_prescriptions_on_the_inverse
    {P M : Type} (baseProj : P → M) (q : E4 → M) (r : E4 → P)
    (D X : Set E4) (H : E4 → E4)
    (A F : P → Type u)
    (Frame : E4 → ∀ p, A p → Prop)
    (Ready : P → Prop) (canonical : ∀ p, Ready p → A p)
    (Reads : ∀ p, A p → Matrix2 → F p → Prop)
    (Y N : E4 → Matrix2)
    (hmap : Set.MapsTo H D X)
    (hpoint : ∀ z ∈ D, q (H z) = baseProj (r z))
    (hready : ∀ z ∈ D, Ready (r z))
    (hex : ∀ z ∈ D, ∃ B : A (r z), Frame (H z) (r z) B)
    (hchange : ∀ z ∈ D, ∀ B : A (r z), Frame (H z) (r z) B →
      ∀ h : Ready (r z),
        N z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
        ∀ f : F (r z), Reads (r z) B (Y (H z)) f ↔
          Reads (r z) (canonical (r z) h) (N z) f) :
    ∀ z ∈ D, N z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      ∃ w ∈ X, q w = baseProj (r z) ∧
        ∃ B : A (r z), Frame w (r z) B ∧
          ∀ h : Ready (r z), ∀ f : F (r z),
            Reads (r z) B (Y w) f ↔
              Reads (r z) (canonical (r z) h) (N z) f := by
  intro z hz
  obtain ⟨B, hB⟩ := hex z hz
  have hcompare := hchange z hz B hB
  have hunitary := (hcompare (hready z hz)).1
  refine ⟨hunitary, H z, hmap hz, hpoint z hz, B, hB, ?_⟩
  intro h
  exact (hcompare h).2

theorem each_prescribed_physical_lift_realizes_the_actual_comparison_in_a_continuous_canonical_ordinary_germ :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let valid := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let M := Completion.Ambient disk
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Reads := fun (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model)
      (Y : Matrix2) (f : E.Fiber p ≃L[ℂ] E.Fiber p) => ∀ v, op Y (A v) = A (f v)
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (i : I) (R : ℝ) (A₀ : ℕ → Fin 4 → Model 4 → V)
      (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ) (α : Model 4 ≃ₜ Model 4)
      (O : Set M) (X : Set (Model 4)) (y : Model 4) (a : P) (R' : ℝ) (A' : ℕ → Fin 4 → Model 4 → V),
      let q := proj i ∘ α
      let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
      let lifts := fun K : Set M => (α ⁻¹' valid i) ∩ q ⁻¹' K
      SameOriginalChartRows S x i R A₀ → SameOriginalChartRows S x (.inl a) R' A' →
      0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) →
      α '' ClosedBall ⊆ Metric.ball (ctr i) R →
      (∀ K : Set M, IsCompact K → K ⊆ closure O →
        lifts K ⊆ B₂ ∧ q '' lifts K = K) →
      IsOpen X → X ⊆ B₂ → y ∈ X → q y = a.val →
      ∀ (g : ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) (Y : E4 → Matrix2),
        ContDiffOn ℝ 1 Y X → (∀ z ∈ X, Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
        (∀ᵐ z ∂(volume : Measure E4).restrict X,
          ∃ p : P, q z = p.val ∧
            ∀ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p A → Reads p A (Y z) (g p)) →
        ∃ (D : Set E4) (N : E4 → Matrix2),
          IsOpen D ∧ χ a a ∈ D ∧ D ⊆ (χ a).target ∧
          (∀ z ∈ D, (χ a).symm z ∈ (T a).baseSet) ∧ ContinuousOn N D ∧
          (∀ᵐ z ∂(volume : Measure E4).restrict D,
            let p := (χ a).symm z
            ∀ h : p ∈ (T a).baseSet, Reads p (J.unitaryFrame a p h) (N z) (g p)) ∧
          (∀ A : E.Fiber a ≃ₗᵢ[ℂ] SU2Model, Frame i (α y) a A →
            ∀ h : a ∈ (T a).baseSet, ∀ f,
              Reads a A (Y y) f ↔ Reads a (J.unitaryFrame a a h) (N (χ a a)) f) ∧
          ∀ z ∈ D, N z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
            let p := (χ a).symm z
            ∃ u ∈ X, q u = p.val ∧
              ∃ B : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α u) p B ∧
                ∀ h : p ∈ (T a).baseSet, ∀ f, Reads p B (Y u) f ↔
                  Reads p (J.unitaryFrame a p h) (N z) f := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  let : MeasurableSpace P := borel _
  intro I C χ T ctr proj obs valid M Frame op Reads hG
  intro x i R A₀ L t α O X y a R' A' q B₂ lifts
  intro hi ha ht hα hball hlifts hX hsmall hy hbase
  intro g Y hY hSU hae
  obtain ⟨D, H, τ, hD, hc, htarget, hready, hHy, hmap, hH, hτ, hnull, hdata⟩ :=
    each_chosen_lift_transports_all_readings_to_the_canonical_unitary_frame_on_a_full_ordinary_patch
      S hG x i R A₀ L t α O X y a R' A' hi ha ht hα hball hlifts hX hsmall hy hbase
  obtain ⟨N, hN, htransport⟩ :=
    the_continuous_pullback_in_the_inverse_adjoint_frame_reads_the_same_action_in_every_ordinary_fiber.{u,u}
      D X H τ Y hD hH hmap hτ hY hSU
  let baseProj := fun p : P => p.val
  let r := fun z : E4 => (χ a).symm z
  let A := fun p : P => E.Fiber p ≃ₗᵢ[ℂ] SU2Model
  let F := fun p : P => E.Fiber p ≃L[ℂ] E.Fiber p
  let source := fun w : E4 => Frame i (α w)
  let ready := fun p : P => p ∈ (T a).baseSet
  let canonical := fun (p : P) (h : ready p) => J.unitaryFrame a p h
  have hpoint : ∀ z ∈ D, q (H z) = baseProj (r z) :=
    fun z hz => (hdata z hz).1
  have hex : ∀ z ∈ D, ∃ B : A (r z), source (H z) (r z) B := by
    intro z hz
    exact ((hdata z hz).2.2.2 (r z) (hpoint z hz)).1
  have hall :
      ∀ z ∈ D, ∀ p : P, q (H z) = baseProj p →
        ∀ B : A p, source (H z) p B →
          ∀ h : ready p,
            N z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
            ∀ f : F p, Reads p B (Y (H z)) f ↔
              Reads p (canonical p h) (N z) f := by
    intro z hz p hp B hB h
    obtain ⟨_, hsurj, hsections, hframes⟩ := hdata z hz
    have hcanonical : Frame (.inl a) z p (canonical p h) :=
      (hframes p hp).2.2 h
    let left := fun γ : ASDAdjoint.Section E => obs i γ (α (H z))
    let right := fun γ : ASDAdjoint.Section E => obs (.inl a) γ z
    let Z := fun γ : ASDAdjoint.Section E =>
      ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p)
    exact htransport z hz B (canonical p h) left right Z
      hsurj hsections hB hcanonical
  have hchange :
      ∀ z ∈ D, ∀ p : P, q (H z) = baseProj p →
        ∀ B : A p, source (H z) p B →
          ∀ h : ready p, ∀ f : F p,
            Reads p B (Y (H z)) f ↔ Reads p (canonical p h) (N z) f :=
    fun z hz p hp B hB h => (hall z hz p hp B hB h).2
  refine ⟨D, N, hD, hc, htarget, hready, hN.continuousOn, ?_, ?_, ?_⟩
  · have hinj : Function.Injective baseProj := fun _ _ h => Subtype.ext h
    exact inverse_preserves_common_reading baseProj hinj q r D X H A F source ready
      canonical Reads Y N g hD hnull hpoint hex
      (fun z hz => hchange z hz (r z) (hpoint z hz)) hae
  · exact center_in_the_prescribed_frame baseProj q D H (χ a a) y a A F source ready
      canonical Reads Y N hc hHy hbase hchange
  · exact supply_prescriptions_on_the_inverse baseProj q r D X H A F source ready
      canonical Reads Y N hmap hpoint hready hex
      (fun z hz => hall z hz (r z) (hpoint z hz))

end KnotHolonomy.ProofExecution20261113.OriginalSmoothInverseWindowsReadTheSameSpecialUnitaryActionInTheOrdinaryFrame
