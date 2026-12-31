import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedReferenceAxisJetsHaveTheirActualLimit
import KnotHolonomy.ProofExecution20261113.OriginalChosenBoundarySeriesIsItsActualNativeGradient
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyChoiceSuppliesItsActualSpatialSeries
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientKeepsItsActualFiniteLinearity
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbationHasItsActualSignedEndLift
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedStagesHaveTheirActualFixedCutoffs
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalUniformizerIsTheSameOpenDeckQuotient
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactDeckTensorDescendsThroughItsActualAtlas

noncomputable section
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise BigOperators
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.BoundaryTransport KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.ProofExecution20261113.OriginalASDFinitePerturbedReferenceHasItsActualCanonicalAxisJets
open KnotHolonomy.ProofExecution20261113.OriginalASDFinitePerturbedReferenceSuppliesItsActualOrbifoldCore
open KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedReferenceAxisJetsHaveTheirActualLimit
open KnotHolonomy.ProofExecution20261113.OriginalChosenBoundarySeriesIsItsActualNativeGradient
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 650000

namespace KnotHolonomy.ProofExecution20261113.OriginalChosenEndSeriesSuppliesItsActualFullAxisJets
universe u
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
local notation "E₃" => EuclideanSpace ℝ (Fin 3)

structure NativeEndCatalogue (K : Representative) where
  openCoordinates : ℕ → Set E₃
  physical : ℕ → E₃ → Complement K
  compactCoordinates : ℕ → ℕ → Set E₃
  openPhysical : ℕ → Set (Complement K)
  coordinate : ℕ → Complement K → E₃
  coordinates_open : ∀ c, IsOpen (openCoordinates c)
  physical_open : ∀ c, IsOpen (openPhysical c)
  physical_smooth : ∀ c, ContMDiffOn 𝓘(ℝ, E₃) (𝓡 3) ∞ (physical c) (openCoordinates c)
  coordinate_smooth : ∀ c, ContMDiffOn (𝓡 3) 𝓘(ℝ, E₃) ∞ (coordinate c) (openPhysical c)
  physical_mem : ∀ c, MapsTo (physical c) (openCoordinates c) (openPhysical c)
  coordinate_mem : ∀ c, MapsTo (coordinate c) (openPhysical c) (openCoordinates c)
  coordinate_left : ∀ c, LeftInvOn (coordinate c) (physical c) (openCoordinates c)
  coordinate_right : ∀ c, RightInvOn (coordinate c) (physical c) (openPhysical c)
  compact_sub : ∀ c n, IsCompact (compactCoordinates c n) ∧ compactCoordinates c n ⊆ openCoordinates c
  compact_cofinal : ∀ c (J : Set E₃), IsCompact J → J ⊆ openCoordinates c →
    ∃ n, J ⊆ compactCoordinates c n
  covers : ∀ p : Complement K, ∃ (c : ℕ) (x : E₃), x ∈ openCoordinates c ∧ physical c x = p

def OriginalBoundaryTame {K : Representative} (P : WeightedFamily K) (tame : ℕ → ℕ → ℝ) : Prop :=
  (∀ k i, 0 ≤ tame k i) ∧
  (∀ i, IntrinsicGeneratorBasicGoal (P.generator i)) ∧
  (∀ A : SmoothConnection K, ∃ k : ℕ, ∀ i, |intrinsicValue (P.generator i) A| ≤ tame k i) ∧
  (∀ (m : ℕ) (A : SmoothConnection K) (B : Fin m → SmoothConnection K) (j : ℕ), ∃ k : ℕ,
    ∀ (i : ℕ) (x : Fin m → ℝ),
      ‖iteratedFDeriv ℝ j (fun y : Fin m → ℝ =>
        intrinsicValue (P.generator i) (affineConnection A B y)) x‖ ≤ tame k i)

def nativeStageCoefficients (p : Bool → Perturbation) : ℕ → Bool → Perturbation
  | 0, e => p e
  | n + 1, e => originalCoefficientPrefix (p e) n

def TrueNativeBoundaryRows {K : Representative} (ν : ℕ)
    (C : NativeEndCatalogue K) (Q : WeightedFamily K) (VQ : SmoothGradientOutput ν Q)
    (A : SmoothConnection K) : Prop :=
  ∀ (c : ℕ) (i : Fin 3) (p : Perturbation),
    let read := fun (a : Perturbation) (x : E₃) =>
      (VQ.gradient a A).val (C.physical c x) (patchedConeFrame K (ν : ℝ) 1 (C.physical c x) i)
    let atom := fun n : ℕ => read (lp.single 1 n (Q.weight n))
    let row := fun x => ∑' n : ℕ, coefficient Q p n • atom n x
    let prefixRead := fun n : ℕ => read (originalCoefficientPrefix p n)
    EqOn row (read p) (C.openCoordinates c) ∧ ContDiffOn ℝ ∞ (read p) (C.openCoordinates c) ∧
    TendstoLocallyUniformlyOn prefixRead (read p) atTop (C.openCoordinates c) ∧
    (∀ j : ℕ, TendstoLocallyUniformlyOn
      (fun n => iteratedFDerivWithin ℝ j (prefixRead n) (C.openCoordinates c))
      (iteratedFDerivWithin ℝ j (read p) (C.openCoordinates c)) atTop (C.openCoordinates c)) ∧
    ∀ (n j m : ℕ), Encodable.encode (c,n,j) ≤ m → ∀ x ∈ C.compactCoordinates c n,
      ‖iteratedFDerivWithin ℝ j (prefixRead m) (C.openCoordinates c) x -
        iteratedFDerivWithin ℝ j (read p) (C.openCoordinates c) x‖ ≤ (1 / 2 : ℝ) ^ m * ‖p‖

def ExpectedWholeB2792 : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega), 0 < ν → S.GeometryConditions →
    ∀ (P : ∀ e : Bool, WeightedFamily (ASDGeometry.endKnot (K := K) e))
      (VP : ∀ e : Bool, SmoothGradientOutput ν (P e)) (tame : Bool → ℕ → ℕ → ℝ),
      (∀ e : Bool, OriginalBoundaryTame (P e) (tame e)) →
    ∃ (C : ∀ e : Bool, NativeEndCatalogue (ASDGeometry.endKnot (K := K) e))
      (Q : ∀ e : Bool, WeightedFamily (ASDGeometry.endKnot (K := K) e))
      (T : Bool → Perturbation →L[ℝ] Perturbation)
      (VQ : ∀ e : Bool, SmoothGradientOutput ν (Q e))
      (R₀ : EndRestrictionOutput S S.reference.val.val),
      (∀ e : Bool,
        (Q e).generator = (P e).generator ∧ SeriesAnalyticGoal (Q e) ∧
        (∀ i, (P e).weight i ≤ (Q e).weight i) ∧ ‖T e‖ ≤ 1 ∧
        (∀ p i, T e p i = p i * ((P e).weight i / (Q e).weight i)) ∧
        (∀ p A, (VQ e).gradient p A = (VP e).gradient (T e p) A) ∧
        (∀ i A, (VQ e).gradient (lp.single 1 i ((Q e).weight i)) A =
          (VP e).gradient (lp.single 1 i ((P e).weight i)) A) ∧
        TrueNativeBoundaryRows ν (C e) (Q e) (VQ e) (S.boundary e)) ∧
      (∀ (e : Bool) (r : Completion.PositiveTime) (hr : 1 < r.val),
        R₀.connection e r hr = S.boundary e) ∧
      ∀ fixed transition : Bool → Perturbation,
        ∃ q : FixedEndSequenceData K,
          q.transition = nativeStageCoefficients transition ∧
          (∀ e r, q.cutoff e r = Real.smoothTransition ((r - 1) / 2)) ∧
          (∀ e r, q.bump e r =
            Real.smoothTransition (4 * (r - 3 / 2)) *
            Real.smoothTransition (4 * (5 / 2 - r))) ∧
          let P₀ := q.stage Q (nativeStageCoefficients fixed) 0
          let Pₙ := fun n : ℕ => q.stage Q (nativeStageCoefficients fixed) (n + 1)
          let G := S.completion
          let J := S.adjoint
          letI := G.ambientCharts
          letI := G.ambientManifold
          letI := J.fiberBundle
          letI := J.vectorBundle
          letI := J.smoothBundle
          P₀.CutoffConditions ∧ (∀ n, (Pₙ n).CutoffConditions) ∧
          ∃ (W₀ : ASDClosedGraph.TwoForm S.bundle)
            (Wₙ : ℕ → ASDClosedGraph.TwoForm S.bundle)
            (L : ∀ (_s : Completion.Surface d) (j : ℕ), Model 4 → ReferenceAxisJet j),
            LiftRepresents S P₀ VQ S.reference.val.val R₀ W₀ ∧
            (∀ n, LiftRepresents S (Pₙ n) VQ S.reference.val.val R₀ (Wₙ n)) ∧
            (∀ (s : Completion.Surface d) (j : ℕ),
              TendstoLocallyUniformlyOn
                (fun n => iteratedFDeriv ℝ j (canonicalFiniteAxisRead S (Wₙ n) s))
                (L s j) atTop (ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart)) ∧
            (∀ s : Completion.Surface d,
              let Cₛ := S.atlas.charts s
              let Uₛ := ASDGeometry.uniformizingSource G ν Cₛ.chart
              let F := canonicalFiniteAxisRead S W₀ s
              EqOn (fun z => L s 0 z (fun _ : Fin 0 => 0)) F Uₛ ∧ ContDiffOn ℝ ∞ F Uₛ ∧
              (∀ j : ℕ, EqOn (L s j) (iteratedFDeriv ℝ j F) Uₛ) ∧
              (∀ (y : ASDAdjoint.OffAxisSource ν Cₛ.chart) (v : Fin 2 → Model 4),
                F y.val v = Cₛ.fiberIsometry y
                  (W₀ (ASDAdjoint.coverPoint ν Cₛ.chart y)
                    (fun i => ASDAdjoint.coverTangent ν Cₛ.chart y (v i)))) ∧
              (∀ z ∈ Uₛ, ASDGeometry.normalProjection z = 0 →
                ∀ j : ℕ, iteratedFDeriv ℝ j F z = 0) ∧
              ∀ z ∈ Uₛ, LocalChartRead S W₀ s z) ∧
            LocalReferenceRead S P₀ VQ

def IndependentExactB2792 : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega), 0 < ν → S.GeometryConditions →
    ∀ (P : ∀ e : Bool, WeightedFamily (ASDGeometry.endKnot (K := K) e))
      (VP : ∀ e : Bool, SmoothGradientOutput ν (P e)) (tame : Bool → ℕ → ℕ → ℝ),
      (∀ e : Bool, OriginalBoundaryTame (P e) (tame e)) →
    ∃ (C : ∀ e : Bool, NativeEndCatalogue (ASDGeometry.endKnot (K := K) e))
      (Q : ∀ e : Bool, WeightedFamily (ASDGeometry.endKnot (K := K) e))
      (T : Bool → Perturbation →L[ℝ] Perturbation)
      (VQ : ∀ e : Bool, SmoothGradientOutput ν (Q e))
      (R₀ : EndRestrictionOutput S S.reference.val.val),
      (∀ e : Bool,
        (Q e).generator = (P e).generator ∧ SeriesAnalyticGoal (Q e) ∧
        (∀ i, (P e).weight i ≤ (Q e).weight i) ∧ ‖T e‖ ≤ 1 ∧
        (∀ p i, T e p i = p i * ((P e).weight i / (Q e).weight i)) ∧
        (∀ p A, (VQ e).gradient p A = (VP e).gradient (T e p) A) ∧
        (∀ i A, (VQ e).gradient (lp.single 1 i ((Q e).weight i)) A =
          (VP e).gradient (lp.single 1 i ((P e).weight i)) A) ∧
        TrueNativeBoundaryRows ν (C e) (Q e) (VQ e) (S.boundary e)) ∧
      (∀ (e : Bool) (r : Completion.PositiveTime) (hr : 1 < r.val),
        R₀.connection e r hr = S.boundary e) ∧
      ∀ fixed transition : Bool → Perturbation,
        ∃ q : FixedEndSequenceData K,
          q.transition = nativeStageCoefficients transition ∧
          (∀ e r, q.cutoff e r = Real.smoothTransition ((r - 1) / 2)) ∧
          (∀ e r, q.bump e r =
            Real.smoothTransition (4 * (r - 3 / 2)) *
            Real.smoothTransition (4 * (5 / 2 - r))) ∧
          let P₀ := q.stage Q (nativeStageCoefficients fixed) 0
          let Pₙ := fun n : ℕ => q.stage Q (nativeStageCoefficients fixed) (n + 1)
          let G := S.completion
          let J := S.adjoint
          letI := G.ambientCharts
          letI := G.ambientManifold
          letI := J.fiberBundle
          letI := J.vectorBundle
          letI := J.smoothBundle
          P₀.CutoffConditions ∧ (∀ n, (Pₙ n).CutoffConditions) ∧
          ∃ (W₀ : ASDClosedGraph.TwoForm S.bundle)
            (Wₙ : ℕ → ASDClosedGraph.TwoForm S.bundle)
            (L : ∀ (_s : Completion.Surface d) (j : ℕ), Model 4 → ReferenceAxisJet j),
            LiftRepresents S P₀ VQ S.reference.val.val R₀ W₀ ∧
            (∀ n, LiftRepresents S (Pₙ n) VQ S.reference.val.val R₀ (Wₙ n)) ∧
            (∀ (s : Completion.Surface d) (j : ℕ),
              TendstoLocallyUniformlyOn
                (fun n => iteratedFDeriv ℝ j (canonicalFiniteAxisRead S (Wₙ n) s))
                (L s j) atTop (ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart)) ∧
            (∀ s : Completion.Surface d,
              let Cₛ := S.atlas.charts s
              let Uₛ := ASDGeometry.uniformizingSource G ν Cₛ.chart
              let F := canonicalFiniteAxisRead S W₀ s
              EqOn (fun z => L s 0 z (fun _ : Fin 0 => 0)) F Uₛ ∧ ContDiffOn ℝ ∞ F Uₛ ∧
              (∀ j : ℕ, EqOn (L s j) (iteratedFDeriv ℝ j F) Uₛ) ∧
              (∀ (y : ASDAdjoint.OffAxisSource ν Cₛ.chart) (v : Fin 2 → Model 4),
                F y.val v = Cₛ.fiberIsometry y
                  (W₀ (ASDAdjoint.coverPoint ν Cₛ.chart y)
                    (fun i => ASDAdjoint.coverTangent ν Cₛ.chart y (v i)))) ∧
              (∀ z ∈ Uₛ, ASDGeometry.normalProjection z = 0 →
                ∀ j : ℕ, iteratedFDeriv ℝ j F z = 0) ∧
              ∀ z ∈ Uₛ, LocalChartRead S W₀ s z) ∧
            LocalReferenceRead S P₀ VQ


example : ExpectedWholeB2792.{u} = IndependentExactB2792.{u} := rfl


set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 650000
set_option linter.style.haveILetI false

open private original_local_native_series_reads_the_actual_gradient locally_uniform_native_limit_congr_on_chart
  from KnotHolonomy.ProofExecution20261113.OriginalChosenBoundarySeriesIsItsActualNativeGradient
open private tensor_atlas_transition
  from KnotHolonomy.ProofExecution20261113.OriginalASDCompactDeckTensorDescendsThroughItsActualAtlas
open private originalAxisTensorLift_value
  from KnotHolonomy.ProofExecution20261113.OriginalASDActualAxisTensorDescentHasNativeSmoothness
open private liftedGradient liftedGradient_value endCoefficient_injective pair_eta
  from KnotHolonomy.ProofExecution20261113.OriginalASDPerturbationHasItsActualSignedEndLift

#check original_local_native_series_reads_the_actual_gradient
#print axioms original_local_native_series_reads_the_actual_gradient

theorem fixed_native_B2792_literal_is_original :
    ExpectedWholeB2792.{u} = IndependentExactB2792.{u} := rfl
#print axioms fixed_native_B2792_literal_is_original

/-- An actual open chart target has a compact exhaustion cofinal among its compact subsets. -/
private theorem actual_open_chart_compacts {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [LocallyCompactSpace X] (U : Set X) (hU : IsOpen U) :
    ∃ D : ℕ → Set X, (∀ n, IsCompact (D n) ∧ D n ⊆ U) ∧
      (∀ x ∈ U, ∃ n, x ∈ interior (D n)) ∧
      ∀ J : Set X, IsCompact J → J ⊆ U → ∃ n, J ⊆ D n := by
  classical
  let _ : LocallyCompactSpace U := hU.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let C := CompactExhaustion.choice U
  let D (n : ℕ) : Set X := Subtype.val '' C n
  have hImage (n : ℕ) : (Subtype.val : U → X) '' interior (C n) ⊆ interior (D n) :=
    interior_maximal (image_mono interior_subset) (hU.isOpenMap_subtype_val _ isOpen_interior)
  have hStep (n : ℕ) : D n ⊆ interior (D (n+1)) :=
    (image_mono (C.subset_interior_succ n)).trans (hImage (n+1))
  have hMono : Monotone D :=
    monotone_nat_of_le_succ (fun n => (hStep n).trans interior_subset)
  have hCover (x : X) (hx : x ∈ U) : ∃ n, x ∈ interior (D n) := by
    obtain ⟨n, hn⟩ := C.exists_mem ⟨x, hx⟩
    exact ⟨n+1, hImage (n+1) ⟨⟨x, hx⟩, C.subset_interior_succ n hn, rfl⟩⟩
  refine ⟨D, fun n => ⟨(C.isCompact n).image continuous_subtype_val, ?_⟩, hCover, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact x.property
  · intro J hJ hJU
    have hOpenCover : J ⊆ ⋃ n, interior (D n) := by
      intro x hx
      exact mem_iUnion.mpr (hCover x (hJU hx))
    obtain ⟨F, hF⟩ :=
      hJ.elim_finite_subcover (fun n => interior (D n)) (fun _ => isOpen_interior) hOpenCover
    refine ⟨F.sup id, fun x hx => ?_⟩
    obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.mp (hF hx)
    exact hMono (Finset.le_sup (f := id) hn) (interior_subset hxn)

/-- Countably many original extChartAt charts cover the actual knot complement. -/
private theorem actual_native_end_catalogue (K : Representative) :
    Nonempty (NativeEndCatalogue K) := by
  classical
  let Y := Complement K
  let _ : Nonempty Y := KnotHolonomy.Family.KnotComplement.complement_nonempty K
  let B : Y → Set Y := fun p => (extChartAt (𝓡 3) p).source
  have hOpen (p : Y) : IsOpen (B p) := by
    change IsOpen ((extChartAt (𝓡 3) p).source)
    rw [extChartAt_source]
    exact (chartAt E₃ p).open_source
  have hCover : (univ : Set Y) ⊆ ⋃ p, B p := by
    intro p _
    exact mem_iUnion.mpr ⟨p, mem_extChartAt_source p⟩
  obtain ⟨A, hA, hACover⟩ := isLindelof_univ.elim_countable_subcover B hOpen hCover
  obtain ⟨a, ha⟩ := Set.countable_iff_exists_subset_range.mp hA
  let e := fun c : ℕ => extChartAt (𝓡 3) (a c)
  have hTarget (c : ℕ) : IsOpen (e c).target := (chartAt E₃ (a c)).isOpen_extend_target
  have hExh (c : ℕ) := actual_open_chart_compacts ((e c).target) (hTarget c)
  choose D hD hInterior hCofinal using hExh
  refine ⟨{
    openCoordinates := fun c => (e c).target
    physical := fun c => (e c).symm
    compactCoordinates := D
    openPhysical := fun c => (e c).source
    coordinate := fun c => e c
    coordinates_open := hTarget
    physical_open := fun c => hOpen (a c)
    physical_smooth := fun c => contMDiffOn_extChartAt_symm (a c)
    coordinate_smooth := fun c => by
      simpa only [e,extChartAt_source] using
        (contMDiffOn_extChartAt (I := 𝓡 3) (x := a c) (n := ∞))
    physical_mem := fun c _ hx => (e c).map_target hx
    coordinate_mem := fun c _ hx => (e c).map_source hx
    coordinate_left := fun c _ hx => (e c).right_inv hx
    coordinate_right := fun c _ hx => (e c).left_inv hx
    compact_sub := hD
    compact_cofinal := hCofinal
    covers := ?_ }⟩
  intro p
  obtain ⟨b, hb, hpb⟩ := mem_iUnion₂.mp (hACover (mem_univ p))
  obtain ⟨c, rfl⟩ := ha hb
  exact ⟨c, e c p, (e c).map_source hpb, (e c).left_inv hpb⟩

/-- A second-countable ambient space suffices to select a countable subcover of any
family of original open images, even if the indexing family is empty. -/
private theorem actual_countable_open_image_cover {X I : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] (V : I → Set X) (hV : ∀ i, IsOpen (V i)) :
    ∃ A : Set I, A.Countable ∧ ∀ (i : I) (x : X), x ∈ V i → ∃ b ∈ A, x ∈ V b := by
  let Y : Set X := ⋃ i, V i
  let W (i : I) : Set Y := Subtype.val ⁻¹' V i
  have hW (i : I) : IsOpen (W i) := (hV i).preimage continuous_subtype_val
  have hAll : (univ : Set Y) ⊆ ⋃ i, W i := by
    intro x _
    obtain ⟨i,hi⟩ := mem_iUnion.mp x.property
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨A,hA,hCover⟩ := isLindelof_univ.elim_countable_subcover W hW hAll
  refine ⟨A,hA,?_⟩
  intro i x hx
  let y : Y := ⟨x,mem_iUnion.mpr ⟨i,hx⟩⟩
  obtain ⟨j,hjA,hjy⟩ := mem_iUnion₂.mp (hCover (mem_univ y))
  change x ∈ V j at hjy
  exact ⟨j,hjA,hjy⟩

/-- The reference output required by the old local graph allows any admissible
end restriction.  Its W is nevertheless the same as the actual R₀ lift, since
only the original active restrictions occur in the matrix equation. -/
private theorem local_reference_of_same_active_lift
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (P : Data K)
    (V : ∀ e, SmoothGradientOutput ν (P.family e))
    (R₀ : EndRestrictionOutput S S.reference.val.val)
    (W : ASDClosedGraph.TwoForm S.bundle)
    (hR₀ : ∀ e (r : Completion.PositiveTime) (hr : 1 < r.val),
      R₀.connection e r hr = S.boundary e)
    (hW : LiftRepresents S P V S.reference.val.val R₀ W)
    (hLocal : ∀ (s : Completion.Surface d) (z : Model 4),
      z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
        LocalChartRead S W s z) :
    LocalReferenceRead S P V := by
  classical
  intro R' W' hR' hW' s z hz
  have hW'₀ : LiftRepresents S P V S.reference.val.val R₀ W' := by
    refine ⟨hW'.1, ?_⟩
    intro e p ht hp v w x
    have hEq : R'.connection e p.2 ht = R₀.connection e p.2 ht :=
      (hR' e p.2 ht).trans (hR₀ e p.2 ht).symm
    rw [← hEq]
    exact hW'.2 e p ht hp v w x
  obtain ⟨w₀, _, hUniq⟩ :=
    OriginalASDPerturbationHasItsActualSignedEndLift.the_original_perturbation_has_its_actual_signed_end_lift
      S P V S.reference.val.val R₀
  have hSame : W' = W := (hUniq W' hW'₀).trans (hUniq W hW).symm
  subst W'
  exact hLocal s z hz

/-- Work in the union of images of the actual uniformizing charts, not in
an assumed globally invertible or surjective Euclidean chart. -/
private theorem actual_axis_images_have_their_countable_subcover
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (hOpenNormal : IsOpenMap (ASDGeometry.normalUniformizingCoordinates ν)) :
    ∃ A : Set (Completion.Surface d), A.Countable ∧
      ∀ (s : Completion.Surface d) (z : Model 4),
        z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
        ∃ (t : A) (w : Model 4),
          w ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts t.val).chart ∧
          ASDGeometry.uniformizingMap S.completion ν (S.atlas.charts t.val).chart w =
            ASDGeometry.uniformizingMap S.completion ν (S.atlas.charts s).chart z := by
  let G := S.completion
  let _ := G.ambientSecondCountable
  let U (s : Completion.Surface d) := ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart
  let Φ (s : Completion.Surface d) := ASDGeometry.uniformizingMap G ν (S.atlas.charts s).chart
  let O (s : Completion.Surface d) := Φ s '' U s
  have hO (s : Completion.Surface d) : IsOpen (O s) := by
    let B := (S.atlas.charts s).chart.chart
    let f := ASDGeometry.normalUniformizingCoordinates ν
    have himage : O s = B '' (f '' U s) := by
      ext q
      change q ∈ (B ∘ f) '' U s ↔ q ∈ B '' (f '' U s)
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨f z,⟨z,hz,rfl⟩,rfl⟩
      · rintro ⟨_ ,⟨z,hz,rfl⟩,rfl⟩
        exact ⟨z,hz,rfl⟩
    rw [himage]
    apply B.isOpen_image_of_subset_source
    · exact hOpenNormal _ (ASDGeometry.uniformizingSource_isOpen G ν (S.atlas.charts s).chart)
    · rintro _ ⟨z,hz,rfl⟩
      exact hz
  obtain ⟨A,hCount,hCover⟩ := actual_countable_open_image_cover O hO
  refine ⟨A,hCount,?_⟩
  intro s z hz
  obtain ⟨t,htA,hzt⟩ := hCover s (Φ s z) ⟨z,hz,rfl⟩
  obtain ⟨w,hw,rflw⟩ := hzt
  exact ⟨⟨t,htA⟩,w,hw,rflw⟩

/-- Use the maximum of the two actual singleton-color jet bounds on each
original selected compact.  This choice is made before any ℓ¹ coefficients. -/
private theorem actual_finite_atom_chart_bounds {X Y I : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U : I → Set X) (D : I → ℕ → Set X)
    (hD : ∀ c n, IsCompact (D c n) ∧ D c n ⊆ U c)
    (a : Bool → Bool → ℕ → I → X → Y)
    (hA : ∀ e b i c j, ContinuousOn (iteratedFDeriv ℝ j (a e b i c)) (U c)) :
    ∃ M : Bool → (I × ℕ × ℕ) → ℕ → ℝ,
      (∀ e k i, 0 ≤ M e k i) ∧
      ∀ e b k i x, x ∈ D k.1 k.2.1 →
        ‖iteratedFDeriv ℝ k.2.2 (a e b i k.1) x‖ ≤ M e k i := by
  classical
  have hOne (e b : Bool) (k : I × ℕ × ℕ) (i : ℕ) :
      ∃ M : ℝ, ∀ x ∈ D k.1 k.2.1, ‖iteratedFDeriv ℝ k.2.2 (a e b i k.1) x‖ ≤ M :=
    (hD k.1 k.2.1).1.exists_bound_of_continuousOn
      ((hA e b i k.1 k.2.2).mono (hD k.1 k.2.1).2)
  choose M hM using hOne
  refine ⟨fun e k i => max 0 (max (M e false k i) (M e true k i)), fun _ _ _ => le_max_left _ _, ?_⟩
  intro e b k i x hx
  cases b with
  | false =>
    exact (hM e false k i x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  | true =>
    exact (hM e true k i x hx).trans ((le_max_right _ _).trans (le_max_right _ _))

private def chosenEndAtomCoefficient {K : Representative}
    (P : ∀ e : Bool, WeightedFamily (ASDGeometry.endKnot (K := K) e))
    (e : Bool) (i : ℕ) (side : Bool) : Perturbation :=
  if side = e then lp.single 1 i ((P e).weight i) else 0

private def nativeAtomPerturbation {K : Representative}
    (P : ∀ e : Bool, WeightedFamily (ASDGeometry.endKnot (K := K) e))
    (e b : Bool) (i : ℕ) : Data K where
  family := P
  fixed c := if b = false then chosenEndAtomCoefficient P e i c else 0
  transition c := if b = true then chosenEndAtomCoefficient P e i c else 0
  cutoff _ r := Real.smoothTransition ((r - 1) / 2)
  bump _ r := Real.smoothTransition (4 * (r - 3 / 2)) *
    Real.smoothTransition (4 * (5 / 2 - r))

private theorem native_atom_cutoff_conditions {K : Representative}
    (P : ∀ e : Bool, WeightedFamily (ASDGeometry.endKnot (K := K) e))
    (e b : Bool) (i : ℕ) : (nativeAtomPerturbation P e b i).CutoffConditions := by
  let D := nativeAtomPerturbation P e b i
  obtain ⟨q,hTrans,hCut,hBump,_,hStages,_⟩ :=
    OriginalASDPerturbedStagesHaveTheirActualFixedCutoffs.the_original_perturbed_stages_have_their_actual_fixed_cutoffs
      P (fun _ => D.fixed) (fun _ => D.transition)
  have hg : q.stage P (fun _ => D.fixed) 0 = D := by
    cases q with
    | mk tr cut bump =>
      have hc : cut = D.cutoff := funext (fun c => funext (hCut c))
      have hb : bump = D.bump := funext (fun c => funext (hBump c))
      change tr = (fun _ => D.transition) at hTrans
      subst tr cut bump
      rfl
  change D.CutoffConditions
  rw [← hg]
  exact (hStages 0).2.2.2.2.2

private theorem actual_atom_native_forms
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (hν : (ν : ℝ) ≠ 0) (hGeom : S.GeometryConditions)
    (P : ∀ e : Bool, WeightedFamily (ASDGeometry.endKnot (K := K) e))
    (V : ∀ e, SmoothGradientOutput ν (P e))
    (R₀ : EndRestrictionOutput S S.reference.val.val)
    (hR : ∀ e (r : Completion.PositiveTime) (hr : 1 < r.val),
      R₀.connection e r hr = S.boundary e) :
    ∃ W : Bool → Bool → ℕ → ASDClosedGraph.TwoForm S.bundle,
      (∀ e b i, LiftRepresents S (nativeAtomPerturbation P e b i) V S.reference.val.val R₀ (W e b i)) ∧
      ∀ e b i (s : Completion.Surface d),
        ContDiffOn ℝ ∞ (canonicalFiniteAxisRead S (W e b i) s)
          (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) ∧
        ∀ j, ContDiffOn ℝ ∞ (iteratedFDeriv ℝ j (canonicalFiniteAxisRead S (W e b i) s))
          (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) := by
  classical
  have hOne (e b : Bool) (i : ℕ) :
      ∃ W : ASDClosedGraph.TwoForm S.bundle,
        LiftRepresents S (nativeAtomPerturbation P e b i) V S.reference.val.val R₀ W ∧
        ∀ (s : Completion.Surface d),
          ContDiffOn ℝ ∞ (canonicalFiniteAxisRead S W s)
            (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) ∧
          ∀ j, ContDiffOn ℝ ∞ (iteratedFDeriv ℝ j (canonicalFiniteAxisRead S W s))
            (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) := by
    let D := nativeAtomPerturbation P e b i
    have hSupp (c : Bool) (j : ℕ) (hij : i + 1 ≤ j) :
        (chosenEndAtomCoefficient P e i c) j = 0 := by
      have hne : j ≠ i := by omega
      by_cases h : c = e
      · simp only [chosenEndAtomCoefficient,ite_eq_left h]
        exact lp.single_apply_ne (E := fun _ : ℕ => ℝ) 1 i ((P e).weight i) hne
      · simp [chosenEndAtomCoefficient,h]
    have hFix (c : Bool) (j : ℕ) (hij : i+1 ≤ j) : D.fixed c j = 0 := by
      cases b <;> simp [D,nativeAtomPerturbation,hSupp c j hij]
    have hTr (c : Bool) (j : ℕ) (hij : i+1 ≤ j) : D.transition c j = 0 := by
      cases b <;> simp [D,nativeAtomPerturbation,hSupp c j hij]
    obtain ⟨W,hW,_⟩ :=
      OriginalASDPerturbationHasItsActualSignedEndLift.the_original_perturbation_has_its_actual_signed_end_lift
        S D V S.reference.val.val R₀
    refine ⟨W,hW,?_⟩
    intro s
    have hh := finiteReferenceHasItsActualCanonicalAxisJets S D V (fun _ => i+1) hν hFix hTr
      hGeom (native_atom_cutoff_conditions P e b i) R₀ W hR hW s
    exact ⟨hh.1,hh.2.2.2⟩
  choose W hW hSmooth using hOne
  exact ⟨W,hW,hSmooth⟩

private theorem native_singleton_smul {K : Representative}
    (Q : WeightedFamily K) (p : Perturbation) (i : ℕ) :
    coefficient Q p i • (lp.single 1 i (Q.weight i) : Perturbation) =
      lp.single 1 i (p i) := by
  apply lp.ext
  funext j
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases h : j = i
  · subst j
    rw [lp.single_apply_self,lp.single_apply_self]
    exact div_mul_cancel₀ _ (ne_of_gt (Q.weight_pos i))
  · rw [lp.single_apply_ne _ _ _ h,lp.single_apply_ne _ _ _ h,mul_zero]

private theorem native_prefix_spatial_gradient
    {K : Representative} {ν : ℕ} (hν : (ν : ℝ) ≠ 0)
    (Q : WeightedFamily K) (hQ : SeriesAnalyticGoal Q)
    (VQ : SmoothGradientOutput ν Q) (A : SmoothConnection K)
    (p : Perturbation) (n : ℕ) (x : Complement K) (v : TangentSpace (𝓡 3) x) :
    (VQ.gradient (originalCoefficientPrefix p n) A).val x v =
      ∑ i ∈ Finset.range n, coefficient Q p i •
        (VQ.gradient (lp.single 1 i (Q.weight i)) A).val x v := by
  obtain ⟨_,_,hSmul,_,hPre⟩ :=
    OriginalBoundaryHolonomyGradientKeepsItsActualFiniteLinearity.actualGradientKeepsItsActualFiniteLinearity.{0}
      Q hQ hν VQ A
  rw [(hPre n p (originalCoefficientPrefix p n) (originalCoefficientPrefix_apply p n)).2]
  simp only [Finset.sum_apply,sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [← native_singleton_smul Q p i, hSmul]
  rfl

private def actualAxisReadLinear {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (s : Completion.Surface d) (z : Model 4) :
    ASDClosedGraph.TwoForm S.bundle →ₗ[ℝ] ReferenceAxisTensor where
  toFun W := canonicalFiniteAxisRead S W s z
  map_add' W V := by
    classical
    by_cases h : z ∈ (ASDAdjoint.OffAxisSource ν (S.atlas.charts s).chart : Set (Model 4))
    · simp only [canonicalFiniteAxisRead,dite_eq_left h]
      ext1 v
      simp only [add_apply,originalAxisTensorLift_value,Pi.add_apply]
      let C := S.atlas.charts s
      let y : ASDAdjoint.OffAxisSource ν C.chart := ⟨z,h⟩
      let q := ASDAdjoint.coverPoint ν C.chart y
      let u := fun i : Fin 2 => ASDAdjoint.coverTangent ν C.chart y (v i)
      change C.fiberIsometry y ((W q + V q) u) =
        C.fiberIsometry y (W q u) + C.fiberIsometry y (V q u)
      simp
    · simp [canonicalFiniteAxisRead,h]
  map_smul' a W := by
    classical
    by_cases h : z ∈ (ASDAdjoint.OffAxisSource ν (S.atlas.charts s).chart : Set (Model 4))
    · simp only [canonicalFiniteAxisRead,dite_eq_left h]
      ext1 v
      simp only [smul_apply,originalAxisTensorLift_value,Pi.smul_apply]
      let C := S.atlas.charts s
      let y : ASDAdjoint.OffAxisSource ν C.chart := ⟨z,h⟩
      let q := ASDAdjoint.coverPoint ν C.chart y
      let u := fun i : Fin 2 => ASDAdjoint.coverTangent ν C.chart y (v i)
      change C.fiberIsometry y ((a • W q) u) = a • C.fiberIsometry y (W q u)
      simp
    · simp [canonicalFiniteAxisRead,h]

/-- The scalar majorants annotated by the original compact chart and the jet order
are fed into the very same choice of Q that supplies its real 3D gradient rows. -/
private theorem choose_boundary_family_with_its_actual_atom_majorants
    {K : Representative} {ν : ℕ} {I : Type*} [Encodable I]
    (hν : 0 < (ν : ℝ)) (P : WeightedFamily K) (VP : SmoothGradientOutput ν P)
    (A : SmoothConnection K) (C : NativeEndCatalogue K)
    (tame : ℕ → ℕ → ℝ) (hTame : OriginalBoundaryTame P tame)
    (M₄ : I → ℕ → ℝ) (hM₄ : ∀ a i, 0 ≤ M₄ a i) :
    ∃ (Q : WeightedFamily K) (T : Perturbation →L[ℝ] Perturbation)
      (VQ : SmoothGradientOutput ν Q),
      Q.generator = P.generator ∧ SeriesAnalyticGoal Q ∧
      (∀ i, P.weight i ≤ Q.weight i) ∧ ‖T‖ ≤ 1 ∧
      (∀ p i, T p i = p i * (P.weight i / Q.weight i)) ∧
      (∀ p A', VQ.gradient p A' = VP.gradient (T p) A') ∧
      (∀ i A', VQ.gradient (lp.single 1 i (Q.weight i)) A' =
        VP.gradient (lp.single 1 i (P.weight i)) A') ∧
      TrueNativeBoundaryRows ν C Q VQ A ∧
      (∀ a i, Encodable.encode a ≤ i → M₄ a i / Q.weight i ≤ (1 / 2 : ℝ)^i) ∧
      (∀ p a, Summable (fun i => |coefficient Q p i| * M₄ a i)) ∧
      (∀ p a N, Encodable.encode a ≤ N →
        (∑' i, |coefficient Q p (i+N)| * M₄ a (i+N)) ≤ (1 / 2 : ℝ)^N * ‖p‖) := by
  classical
  let E : ℕ → ℕ → ℝ := fun k i => max (tame k i) (((Encodable.decode k : Option I)).elim 0 (fun a => M₄ a i))
  have hE (a : I) (i : ℕ) : M₄ a i ≤ E (Encodable.encode a) i := by
    simp only [E, Encodable.encodek, Option.elim_some]
    exact le_max_right _ _
  obtain ⟨Q, M, hGen, hAnalytic, hWeight, hTameDecay, hTameSum, hTameTail, _hSingleton,
      _hDense, _hNonneg, _hBound, _hDecay, _hSum, _hTail, _hComp,
      T, VQ, hNorm, hCoord, hGradient, hSame, _hAtom, _hBoundQ, hSeries⟩ :=
    OriginalBoundaryHolonomyChoiceSuppliesItsActualSpatialSeries.the_same_boundary_holonomy_choice_supplies_its_actual_spatial_series
      K ν hν P VP E (fun k i => (hTame.1 k i).trans (le_max_left _ _)) hTame.2.1
      (fun A' => by
        obtain ⟨k, hk⟩ := hTame.2.2.1 A'
        exact ⟨k, fun i => (hk i).trans (le_max_left _ _)⟩)
      (fun m A' B j => by
        obtain ⟨k, hk⟩ := hTame.2.2.2 m A' B j
        exact ⟨k, fun i x => (hk i x).trans (le_max_left _ _)⟩)
      C.openCoordinates C.physical (fun _ => A) C.compactCoordinates
      C.coordinates_open C.physical_smooth C.compact_sub C.compact_cofinal
  have hSummable (p : Perturbation) (a : I) :
      Summable (fun i => |coefficient Q p i| * M₄ a i) := by
    apply Summable.of_nonneg_of_le (fun i => mul_nonneg (abs_nonneg _) (hM₄ a i))
      (fun i => mul_le_mul_of_nonneg_left (hE a i) (abs_nonneg _))
    exact hTameSum p (Encodable.encode a)
  refine ⟨Q, T, VQ, hGen, hAnalytic, hWeight, hNorm, hCoord, hGradient, hSame, ?_, ?_,
    hSummable, ?_⟩
  · intro c s p
    let rows := fun (j : Fin 3) (x : E₃) =>
      ∑' i : ℕ, coefficient Q p i • (VQ.gradient (lp.single 1 i (Q.weight i)) A).val
        (C.physical c x) (patchedConeFrame K (ν : ℝ) 1 (C.physical c x) j)
    have hRows (j : Fin 3) :=
      hSeries c j p (originalCoefficientPrefix p) (originalCoefficientPrefix_apply p)
    have hEq (j : Fin 3) := original_local_native_series_reads_the_actual_gradient (ne_of_gt hν)
      Q hAnalytic VQ A p (C.openCoordinates c) (C.openPhysical c) (C.physical c) (C.coordinate c)
      (C.coordinates_open c) (C.physical_open c) (C.coordinate_smooth c) (C.physical_mem c)
      (C.coordinate_mem c) (C.coordinate_left c) (C.coordinate_right c) rows
      (fun j => (hRows j).2.2.2.2.1) (fun j => (hRows j).2.2.2.2.2.2.1) j
    obtain ⟨_,_,_,_,_,_,hLocal,hJet,_,_,hGeom⟩ := hRows s
    let actual : E₃ → Matrix2 := fun x => (VQ.gradient p A).val
      (C.physical c x) (patchedConeFrame K (ν : ℝ) 1 (C.physical c x) s)
    have hAct : ContDiffOn ℝ ∞ actual (C.openCoordinates c) :=
      (((VQ.gradient p A).2.2.comp (patchedConeFrame_contMDiff K (ne_of_gt hν) 1 s)
        ).comp_contMDiffOn (C.physical_smooth c)).contDiffOn
    have hJetEq (j : ℕ) : EqOn (iteratedFDerivWithin ℝ j (rows s) (C.openCoordinates c))
        (iteratedFDerivWithin ℝ j actual (C.openCoordinates c)) (C.openCoordinates c) :=
      fun _ hx => iteratedFDerivWithin_congr (hEq s) hx j
    refine ⟨hEq s, hAct,
      locally_uniform_native_limit_congr_on_chart (C.coordinates_open c) hLocal (hEq s),
      fun j => locally_uniform_native_limit_congr_on_chart (C.coordinates_open c) (hJet j) (hJetEq j), ?_⟩
    intro n j m hm x hx
    rw [← hJetEq j ((C.compact_sub c n).2 hx)]
    exact hGeom n j m hm x hx
  · intro a i hi
    exact (div_le_div_of_nonneg_right (hE a i) (le_of_lt (Q.weight_pos i))).trans
      (hTameDecay (Encodable.encode a) i hi)
  · intro p a N hN
    refine (((summable_nat_add_iff N).2 (hSummable p a)).tsum_le_tsum ?_
      ((summable_nat_add_iff N).2 (hTameSum p (Encodable.encode a)))).trans
      (hTameTail p (Encodable.encode a) N hN)
    intro i
    exact mul_le_mul_of_nonneg_left (hE a (i+N)) (abs_nonneg _)

/-- A compact derivative envelope for the genuine coordinate map; the same
constant bounds order l by its l-th power for every positive l ≤ m. -/
private theorem smooth_inner_chart_compact_envelope {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U : Set X} (hU : IsOpen U) {g : X → Y} (hg : ContDiffOn ℝ ∞ g U)
    {J : Set X} (hJ : IsCompact J) (hJU : J ⊆ U) (m : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ x ∈ J, ∀ l : ℕ, 1 ≤ l → l ≤ m →
      ‖iteratedFDeriv ℝ l g x‖ ≤ A^l := by
  classical
  have hBound (l : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ J, ‖iteratedFDeriv ℝ l g x‖ ≤ B := by
    have hC : ContinuousOn (iteratedFDeriv ℝ l g) U :=
      (hg.continuousOn_iteratedFDerivWithin (by simp) hU.uniqueDiffOn).congr
        (fun x hx => (iteratedFDerivWithin_of_isOpen l hU hx).symm)
    obtain ⟨B,hB⟩ := hJ.exists_bound_of_continuousOn (hC.mono hJU)
    exact ⟨max B 0, le_max_right _ _, fun x hx => (hB x hx).trans (le_max_left _ _)⟩
  choose B hB₀ hB using hBound
  let A := 1 + ∑ l ∈ Finset.range (m+1), B l
  have hA : 1 ≤ A := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hB₀ i)
  refine ⟨A,hA,?_⟩
  intro x hx l h₁ hm
  exact (hB l x hx).trans ((Finset.single_le_sum (f := B) (fun j _ => hB₀ j)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).trans
      ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ hA (by omega))))

/-- Local chain estimate on a genuine atlas overlap, without assuming a
globally smooth extension of the outer read. -/
private theorem smooth_open_chart_chain_estimate {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {U : Set X} {V : Set Y}
    (hU : IsOpen U) (hV : IsOpen V) {g : X → Y} (hg : ContDiffOn ℝ ∞ g U)
    (hUV : MapsTo g U V) {f : Y → Z} (hf : ContDiffOn ℝ ∞ f V)
    {x : X} (hx : x ∈ U) {k m : ℕ} (hk : k ≤ m)
    {A : ℝ} (hA : ∀ l : ℕ, 1 ≤ l → l ≤ k → ‖iteratedFDeriv ℝ l g x‖ ≤ A^l) :
    ‖iteratedFDeriv ℝ k (f ∘ g) x‖ ≤
      (k.factorial : ℝ) * A^k *
        (∑ l ∈ Finset.range (m+1), ‖iteratedFDeriv ℝ l f (g x)‖) := by
  have hout (l : ℕ) (hl : l ≤ k) :
      ‖iteratedFDerivWithin ℝ l f V (g x)‖ ≤
        ∑ j ∈ Finset.range (m+1), ‖iteratedFDeriv ℝ j f (g x)‖ := by
    rw [iteratedFDerivWithin_of_isOpen l hV (hUV hx)]
    exact Finset.single_le_sum (fun j _ => norm_nonneg (iteratedFDeriv ℝ j f (g x)))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (hl.trans hk)))
  have hin (l : ℕ) (hl : 1 ≤ l) (hlk : l ≤ k) :
      ‖iteratedFDerivWithin ℝ l g U x‖ ≤ A^l := by
    rw [iteratedFDerivWithin_of_isOpen l hU hx]
    exact hA l hl hlk
  have hh := norm_iteratedFDerivWithin_comp_le hf hg (by simp : k ≤ (∞ : ℕ∞ω))
    hV.uniqueDiffOn hU.uniqueDiffOn hUV hx hout hin
  rw [iteratedFDerivWithin_of_isOpen k hU hx] at hh
  exact hh.trans_eq (mul_right_comm _ _ _)

open KnotHolonomy.FullContracts20261013.ASDSectors (FramedSU2Bundle)

noncomputable local instance (priority := 2000) nativeAxisReadNorm :
    NormedAddCommGroup ReferenceAxisTensor :=
  inferInstanceAs (NormedAddCommGroup
    (ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) ASDAdjoint.AdjointModel))

noncomputable local instance (priority := 2000) nativeAxisReadSpace :
    NormedSpace ℝ ReferenceAxisTensor :=
  inferInstanceAs (NormedSpace ℝ
    (ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) ASDAdjoint.AdjointModel))

/-- The actual native change of tangent slots and the original gauge frame
rotation are one smooth family of bounded operators, even at the axis. -/
private theorem smooth_actual_axis_transfer_operator
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G)
    (C C' : ASDAdjoint.OrbifoldChart E ν omega) (F : ASDAdjoint.OrbifoldTransition E C C') :
    ∃ A : Model 4 → ReferenceAxisTensor →L[ℝ] ReferenceAxisTensor,
      ContDiffOn ℝ ∞ A F.change.source ∧
      ∀ z f, A z f =
        (F.linear z).symm.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
          (f.compContinuousLinearMap (fun _ => fderiv ℝ (F.change : Model 4 → Model 4) z)) := by
  let P :=
    ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
      (fun _ : Fin 2 => Model 4) (fun _ : Fin 2 => Model 4) ASDAdjoint.AdjointModel
  let L := fun z : Model 4 =>
    (F.linear z).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let M := fun z : Model 4 => P (fun _ : Fin 2 => fderiv ℝ (F.change : Model 4 → Model 4) z)
  have hPost : IsBoundedBilinearMap ℝ
      (fun p : (ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel) × ReferenceAxisTensor =>
        p.1.compContinuousMultilinearMap p.2) := isBoundedBilinearMap_compMultilinear
  let post := hPost.toContinuousLinearMap
  have hDf := F.smooth.fderiv_of_isOpen (m := ∞) F.change.open_source (by simp)
  have hM : ContDiffOn ℝ ∞ M F.change.source :=
    P.contDiff.comp_contDiffOn (contDiffOn_pi.mpr (fun _ => hDf))
  refine ⟨fun z => (post (L z)).comp (M z), ?_, fun _ _ => rfl⟩
  exact (post.contDiff.comp_contDiffOn F.linear_inverse_smooth).clm_comp hM

/-- Linear tensor transition on the entire original overlap, not merely off
axis. At a surface point both literal canonical reads have the zero branch. -/
private theorem actual_canonical_native_read_transports
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (hν : ν ≠ 0)
    (s t : Completion.Surface d)
    (F : ASDAdjoint.OrbifoldTransition S.bundle (S.atlas.charts s) (S.atlas.charts t))
    (W : ASDClosedGraph.TwoForm S.bundle) :
    EqOn (canonicalFiniteAxisRead S W s)
      (fun z => (F.linear z).symm.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
        ((canonicalFiniteAxisRead S W t (F.change z)).compContinuousLinearMap
          (fun _ => fderiv ℝ (F.change : Model 4 → Model 4) z))) F.change.source := by
  classical
  intro z hz
  have hOff :
      z ∈ (ASDAdjoint.OffAxisSource ν (S.atlas.charts s).chart : Set (Model 4)) ↔
        F.change z ∈ (ASDAdjoint.OffAxisSource ν (S.atlas.charts t).chart : Set (Model 4)) := by
    have hs := F.source_subset hz
    have ht := F.target_subset (F.change.map_source hz)
    change (_ ∧ _) ↔ (_ ∧ _)
    rw [F.base_agreement z hz]
    exact ⟨fun a => ⟨ht,a.2⟩, fun a => ⟨hs,a.2⟩⟩
  by_cases h : z ∈ (ASDAdjoint.OffAxisSource ν (S.atlas.charts s).chart : Set (Model 4))
  · have h' := hOff.mp h
    simp only [canonicalFiniteAxisRead, dite_eq_left h, dite_eq_left h']
    exact tensor_atlas_transition S.bundle hν (S.atlas.charts s) (S.atlas.charts t) F
      (fun q => (W q).toContinuousMultilinearMap) ⟨z,h⟩ ⟨F.change z,h'⟩ hz rfl
  · have ht : F.change z ∉ (ASDAdjoint.OffAxisSource ν (S.atlas.charts t).chart : Set (Model 4)) :=
      fun h' => h (hOff.mpr h')
    simp only [canonicalFiniteAxisRead,dite_eq_right h,dite_eq_right ht]
    apply ContinuousMultilinearMap.ext
    intro v
    change (0 : ASDAdjoint.AdjointModel) =
      (F.linear z).symm.toContinuousLinearEquiv.toContinuousLinearMap 0
    exact (map_zero _).symm

/-- Continuity of each operator jet on a compact part of the genuine overlap
gives a common bound including its order zero. -/
private theorem smooth_operator_jet_compact_bound {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U J : Set X} (hU : IsOpen U) (hJ : IsCompact J) (hJU : J ⊆ U)
    {A : X → Y} (hA : ContDiffOn ℝ ∞ A U) (j : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x ∈ J, ∀ l ≤ j, ‖iteratedFDeriv ℝ l A x‖ ≤ B := by
  classical
  have hB (l : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ J, ‖iteratedFDeriv ℝ l A x‖ ≤ C := by
    have hCont : ContinuousOn (iteratedFDeriv ℝ l A) U :=
      (hA.continuousOn_iteratedFDerivWithin (by simp) hU.uniqueDiffOn).congr
        (fun x hx => (iteratedFDerivWithin_of_isOpen l hU hx).symm)
    obtain ⟨C,hC⟩ := hJ.exists_bound_of_continuousOn (hCont.mono hJU)
    exact ⟨max C 0, le_max_right _ _, fun x hx => (hC x hx).trans (le_max_left _ _)⟩
  choose B hB₀ hB using hB
  let C := 1 + ∑ l ∈ Finset.range (j+1), B l
  refine ⟨C, le_add_of_nonneg_right (Finset.sum_nonneg fun l _ => hB₀ l), ?_⟩
  intro x hx l hl
  exact (hB l x hx).trans ((Finset.single_le_sum (f := B) (fun i _ => hB₀ i)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))).trans (le_add_of_nonneg_left zero_le_one))

/-- Pulling a smooth tensor through a genuine atlas overlap costs a finite
constant times the sum of its old jets on the image compact. The constant
is independent of the atom and of all the coefficients. -/
private theorem native_pullback_has_compact_jet_bound {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {U : Set X} {V : Set Y} (hU : IsOpen U)
    (hV : IsOpen V) {g : X → Y} (hg : ContDiffOn ℝ ∞ g U) (hUV : MapsTo g U V)
    {A : X → Z →L[ℝ] Z} (hA : ContDiffOn ℝ ∞ A U)
    {J : Set X} (hJ : IsCompact J) (hJU : J ⊆ U) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Y → Z), ContDiffOn ℝ ∞ f V →
      ∀ x ∈ J, ‖iteratedFDeriv ℝ j (fun z => A z (f (g z))) x‖ ≤
        C * ∑ l ∈ Finset.range (j+1), ‖iteratedFDeriv ℝ l f (g x)‖ := by
  classical
  obtain ⟨B,hB,hBg⟩ := smooth_inner_chart_compact_envelope hU hg hJ hJU j
  obtain ⟨D,hD,hDA⟩ := smooth_operator_jet_compact_bound hU hJ hJU hA j
  let C := (2:ℝ)^j * D * ((j.factorial : ℝ) * B^j)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro f hf x hx
  let S := ∑ l ∈ Finset.range (j+1), ‖iteratedFDeriv ℝ l f (g x)‖
  let G := (j.factorial : ℝ) * B^j
  have hK : ∀ k ≤ j, ‖iteratedFDeriv ℝ k (f ∘ g) x‖ ≤ G*S := by
    intro k hk
    have hc := smooth_open_chart_chain_estimate hU hV hg hUV hf (hJU hx) hk
      (fun l h₁ hl => hBg x hx l h₁ (hl.trans hk))
    have hG : (k.factorial : ℝ) * B^k ≤ G := by
      exact mul_le_mul
        (by exact_mod_cast Nat.factorial_le hk)
        (pow_le_pow_right₀ hB hk) (by positivity) (by positivity)
    exact hc.trans (mul_le_mul_of_nonneg_right hG (by positivity))
  have hComp : ContDiffOn ℝ ∞ (f ∘ g) U := hf.comp hg hUV
  have hProd := norm_iteratedFDerivWithin_clm_apply hA hComp
    hU.uniqueDiffOn (hJU hx) (by simp : j ≤ (∞ : ℕ∞ω))
  simp_rw [iteratedFDerivWithin_of_isOpen _ hU (hJU hx)] at hProd
  refine hProd.trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * D * (G*S) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hDA x hx i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
          (by positivity)) (hK (j-i) (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)
    _ = C*S := by
      simp_rw [← Finset.sum_mul]
      have hh : (∑ i ∈ Finset.range (j+1), (j.choose i : ℝ)) = (2:ℝ)^j := by
        exact_mod_cast Nat.sum_range_choose j
      rw [hh]
      dsimp [C,G]
      ring

private abbrev NativeEndParameter := UnitS3 × Completion.PositiveTime

/-- The exact same B1749 signed matrix represented by an actual lift, as an
element of the real su(2) subspace. -/
private def nativeSignedMatrix {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (P : Data K)
    (V : ∀ e, SmoothGradientOutput ν (P.family e))
    (R : EndRestrictionOutput S S.reference.val.val)
    (e : Bool) (p : NativeEndParameter) (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
    (v w : TangentSpace Completion.ambientEndModel p) : su2 :=
  ASDGeometry.signedEndVelocity e v • liftedGradient S P V S.reference.val.val R e p ht hp w -
    ASDGeometry.signedEndVelocity e w • liftedGradient S P V S.reference.val.val R e p ht hp v

private theorem nativeSignedMatrix_coe {K : Representative} {d : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d ν omega) (P : Data K)
    (V : ∀ e, SmoothGradientOutput ν (P.family e)) (R : EndRestrictionOutput S S.reference.val.val)
    (e : Bool) (p : NativeEndParameter) (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
    (v w : TangentSpace Completion.ambientEndModel p) :
    (nativeSignedMatrix S P V R e p ht hp v w : Matrix2) =
      ASDGeometry.signedEndVelocity e v •
        P.normalizedGradient ν V e p.2.val (R.connection e p.2 ht)
          (ASDGeometry.endBoundaryPoint S.completion e p hp)
          (ASDGeometry.endSpatialVector S.completion e p hp w) -
      ASDGeometry.signedEndVelocity e w •
        P.normalizedGradient ν V e p.2.val (R.connection e p.2 ht)
          (ASDGeometry.endBoundaryPoint S.completion e p hp)
          (ASDGeometry.endSpatialVector S.completion e p hp v) := by
  change ASDGeometry.signedEndVelocity e v •
      (liftedGradient S P V S.reference.val.val R e p ht hp w : Matrix2) -
    ASDGeometry.signedEndVelocity e w •
      (liftedGradient S P V S.reference.val.val R e p ht hp v : Matrix2) = _
  rw [liftedGradient_value,liftedGradient_value]

/-- One bounded physical coordinate map L works for every original
perturbation on this actual end point; independent of atom and of prefix. -/
private theorem native_lift_eval_via_original_end_linear_map
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (e : Bool) (p : NativeEndParameter) (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let q := ASDGeometry.endPoint G e p hp
    ∃ L : su2 →L[ℝ] ASDAdjoint.Fiber S.bundle q,
      ∀ (P : Data K) (V : ∀ e, SmoothGradientOutput ν (P.family e))
        (R : EndRestrictionOutput S S.reference.val.val) (W : ASDClosedGraph.TwoForm S.bundle),
        LiftRepresents S P V S.reference.val.val R W →
        ∀ v w : TangentSpace Completion.ambientEndModel p,
          W q ![ASDGeometry.endVector G e p hp v,ASDGeometry.endVector G e p hp w] =
            L (nativeSignedMatrix S P V R e p ht hp v w) := by
  intro G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro q
  obtain ⟨L,hL⟩ :=
    OriginalASDPerturbedEndMatricesActOnTheirActualAdjointFibers.the_original_perturbed_end_matrices_act_on_their_actual_adjoint_fibers
      S e p hp
  refine ⟨L,?_⟩
  intro P V R W hW v w
  apply Subtype.ext
  change ASDAdjoint.AdjointFiber.toEnd _ (W q _) =
    ASDAdjoint.AdjointFiber.toEnd _ (L (nativeSignedMatrix S P V R e p ht hp v w))
  apply ContinuousLinearMap.ext
  intro z
  apply endCoefficient_injective S.bundle e p hp
  rw [hL, nativeSignedMatrix_coe]
  exact hW.2 e p ht hp v w z

/-- The three B2787 native limits on a genuine chart imply the value limit
on every original tangent, by the actual patched cone coframe. -/
private theorem chosen_prefix_gradient_tends_on_actual_tangent
    {K : Representative} {ν : ℕ} (hν : (ν : ℝ) ≠ 0)
    (C : NativeEndCatalogue K) (Q : WeightedFamily K) (VQ : SmoothGradientOutput ν Q)
    (A : SmoothConnection K) (hRows : TrueNativeBoundaryRows ν C Q VQ A)
    (pi : Perturbation) (p : Complement K) (v : TangentSpace (𝓡 3) p) :
    Tendsto (fun n => (VQ.gradient (originalCoefficientPrefix pi n) A).val p v) atTop
      (𝓝 ((VQ.gradient pi A).val p v)) := by
  obtain ⟨c,x,hx,hxp⟩ := C.covers p
  subst p
  let y := C.physical c x
  let m : Fin 3 → ℝ := fun i => patchedConeCoframe K (ν : ℝ) 1 y i v
  have hRow (i : Fin 3) :=
    ((hRows c i pi).2.2.1).tendsto_at hx
  have hExpansion (B : SmoothConnection K) :
      B.val y v = ∑ i : Fin 3, m i • B.val y (patchedConeFrame K (ν : ℝ) 1 y i) := by
    calc
      B.val y v = B.val y (∑ i : Fin 3, m i • patchedConeFrame K (ν : ℝ) 1 y i) := by
        rw [show (∑ i : Fin 3, m i • patchedConeFrame K (ν : ℝ) 1 y i) = v from
          patchedConeFrame_expansion K hν 1 y v]
      _ = _ := by simp only [map_sum,map_smul]
  have hEq :
      (fun n => (VQ.gradient (originalCoefficientPrefix pi n) A).val y v) =
        (fun n => ∑ i : Fin 3, m i •
          (VQ.gradient (originalCoefficientPrefix pi n) A).val y (patchedConeFrame K (ν : ℝ) 1 y i)) :=
    funext (fun n => hExpansion (VQ.gradient (originalCoefficientPrefix pi n) A))
  change Tendsto (fun n => (VQ.gradient (originalCoefficientPrefix pi n) A).val y v) atTop
    (𝓝 ((VQ.gradient pi A).val y v))
  rw [hEq,hExpansion (VQ.gradient pi A)]
  apply tendsto_finsetSum
  intro i _
  exact tendsto_const_nhds.smul (hRow i)

/-- At an active physical point an actual prefix uses all and only the
weighted pure singleton atoms from the two original sides and two colors. -/
private theorem actual_prefix_signed_matrix_sum
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (hν : (ν : ℝ) ≠ 0)
    (P Q : ∀ e : Bool, WeightedFamily (ASDGeometry.endKnot (K := K) e))
    (VP : ∀ e, SmoothGradientOutput ν (P e)) (VQ : ∀ e, SmoothGradientOutput ν (Q e))
    (hQ : ∀ e, SeriesAnalyticGoal (Q e))
    (hZeroVP : ∀ e A, ((VP e).gradient 0 A).val = 0)
    (hAtom : ∀ e i A, (VQ e).gradient (lp.single 1 i ((Q e).weight i)) A =
        (VP e).gradient (lp.single 1 i ((P e).weight i)) A)
    (q : FixedEndSequenceData K) (fixed transition : Bool → Perturbation)
    (hTr : q.transition = nativeStageCoefficients transition)
    (hCut : ∀ e r, q.cutoff e r = Real.smoothTransition ((r - 1) / 2))
    (hBump : ∀ e r, q.bump e r = Real.smoothTransition (4 * (r - 3 / 2)) *
      Real.smoothTransition (4 * (5 / 2 - r)))
    (R : EndRestrictionOutput S S.reference.val.val)
    (e : Bool) (p : NativeEndParameter) (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
    (v w : TangentSpace Completion.ambientEndModel p) (n : ℕ) :
    let a : Bool → Bool → Perturbation := fun e b => if b = false then fixed e else transition e
    let W := fun (c b : Bool) i => nativeSignedMatrix S (nativeAtomPerturbation P c b i) VP R e p ht hp v w
    nativeSignedMatrix S (q.stage Q (nativeStageCoefficients fixed) (n+1)) VQ R e p ht hp v w =
      ∑ i ∈ Finset.range n, ∑ c : Bool, ∑ b : Bool, coefficient (Q c) (a c b) i • W c b i := by
  classical
  intro a W
  let B := R.connection e p.2 ht
  let y := ASDGeometry.endBoundaryPoint S.completion e p hp
  let cut := Real.smoothTransition ((p.2.val - 1) / 2)
  let bump := Real.smoothTransition (4 * (p.2.val - 3 / 2)) *
    Real.smoothTransition (4 * (5 / 2 - p.2.val))
  let G := fun (i : ℕ) (z : TangentSpace (𝓡 3) y) =>
    ((VP e).gradient (lp.single 1 i ((P e).weight i)) B).val y z
  have hZero : ((VP e).gradient 0 B).val = 0 := hZeroVP e B
  have hPre (f : Perturbation) (z : TangentSpace (𝓡 3) y) :
      ((VQ e).gradient (originalCoefficientPrefix f n) B).val y z =
        ∑ i ∈ Finset.range n, coefficient (Q e) f i • G i z := by
    rw [native_prefix_spatial_gradient hν (Q e) (hQ e)]
    apply Finset.sum_congr rfl
    intro i _
    rw [hAtom e i B]
  have hNorm (z : TangentSpace (𝓡 3) y) :
      (q.stage Q (nativeStageCoefficients fixed) (n+1)).normalizedGradient ν VQ e p.2.val B y z =
        ∑ i ∈ Finset.range n, ((2*Real.pi^2 : ℝ) •
          (cut • (coefficient (Q e) (fixed e) i • G i z)) +
          (2*Real.pi^2 : ℝ) • (bump • (coefficient (Q e) (transition e) i • G i z))) := by
    simp only [Data.normalizedGradient,FixedEndSequenceData.stage,nativeStageCoefficients,
      hTr,hCut,hBump]
    rw [hPre (fixed e),hPre (transition e)]
    simp only [cut,bump,Finset.smul_sum,Finset.sum_add_distrib]
  have hPure (c b : Bool) (i : ℕ) (z : TangentSpace (𝓡 3) y) :
      (nativeAtomPerturbation P c b i).normalizedGradient ν VP e p.2.val B y z =
        if c = e then (2*Real.pi^2 : ℝ) • (if b = false then cut else bump) • G i z else 0 := by
    by_cases h : c = e
    · subst c
      cases b <;> simp [Data.normalizedGradient,nativeAtomPerturbation,chosenEndAtomCoefficient,
        hZero,cut,bump,G]
    · cases b <;> simp [Data.normalizedGradient,nativeAtomPerturbation,chosenEndAtomCoefficient,
        Ne.symm h,h,hZero]
  apply Subtype.ext
  let incl : su2 →ₗ[ℝ] Matrix2 :=
    { toFun := fun x => (x : Matrix2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change ((nativeSignedMatrix S (q.stage Q (nativeStageCoefficients fixed) (n+1))
      VQ R e p ht hp v w : su2) : Matrix2) =
        incl (∑ i ∈ Finset.range n, ∑ c : Bool, ∑ b : Bool,
          coefficient (Q c) (a c b) i • W c b i)
  simp only [map_sum,map_smul]
  change ((nativeSignedMatrix S (q.stage Q (nativeStageCoefficients fixed) (n+1))
      VQ R e p ht hp v w : su2) : Matrix2) =
        ∑ i ∈ Finset.range n, ∑ c : Bool, ∑ b : Bool,
          coefficient (Q c) (a c b) i • (W c b i : Matrix2)
  rw [nativeSignedMatrix_coe]
  change ASDGeometry.signedEndVelocity e v •
      (q.stage Q (nativeStageCoefficients fixed) (n+1)).normalizedGradient ν VQ e p.2.val B y
        (ASDGeometry.endSpatialVector S.completion e p hp w) -
    ASDGeometry.signedEndVelocity e w •
      (q.stage Q (nativeStageCoefficients fixed) (n+1)).normalizedGradient ν VQ e p.2.val B y
        (ASDGeometry.endSpatialVector S.completion e p hp v) = _
  rw [hNorm,hNorm]
  -- Real scalar distributivity holds on the original Matrix2 coefficient type.
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [W]
  simp only [nativeSignedMatrix_coe]
  change _ =
    ∑ c : Bool, ∑ b : Bool, coefficient (Q c) (a c b) i •
      (ASDGeometry.signedEndVelocity e v •
        (nativeAtomPerturbation P c b i).normalizedGradient ν VP e p.2.val B y
          (ASDGeometry.endSpatialVector S.completion e p hp w) -
        ASDGeometry.signedEndVelocity e w •
        (nativeAtomPerturbation P c b i).normalizedGradient ν VP e p.2.val B y
          (ASDGeometry.endSpatialVector S.completion e p hp v))
  simp only [hPure]
  cases e <;> simp [a,smul_add,smul_sub,smul_smul] <;> module

/-- Combine actual pointwise matrix identities into an equality of the physical
two-forms.  This uses original inverse ambient tangents, not a frame change. -/
private theorem physical_lift_matches_actual_finite_atoms
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (P Q : ∀ e : Bool, WeightedFamily (ASDGeometry.endKnot (K := K) e))
    (VP : ∀ e, SmoothGradientOutput ν (P e)) (VQ : ∀ e, SmoothGradientOutput ν (Q e))
    (q : FixedEndSequenceData K) (fixed transition : Bool → Perturbation)
    (R : EndRestrictionOutput S S.reference.val.val)
    (A : Bool → Bool → ℕ → ASDClosedGraph.TwoForm S.bundle)
    (hA : ∀ e b i, LiftRepresents S (nativeAtomPerturbation P e b i) VP S.reference.val.val R (A e b i))
    (n : ℕ) (W : ASDClosedGraph.TwoForm S.bundle)
    (hW : LiftRepresents S (q.stage Q (nativeStageCoefficients fixed) (n+1)) VQ S.reference.val.val R W)
    (hMat : ∀ (e : Bool) (p : NativeEndParameter) (ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
      (v w : TangentSpace Completion.ambientEndModel p),
      nativeSignedMatrix S (q.stage Q (nativeStageCoefficients fixed) (n+1)) VQ R e p ht hp v w =
        ∑ i ∈ Finset.range n, ∑ c : Bool, ∑ b : Bool,
          coefficient (Q c) (if b = false then fixed c else transition c) i •
            nativeSignedMatrix S (nativeAtomPerturbation P c b i) VP R e p ht hp v w) :
    W = ∑ i ∈ Finset.range n, ∑ c : Bool, ∑ b : Bool,
      coefficient (Q c) (if b = false then fixed c else transition c) i • A c b i := by
  classical
  let G := S.completion
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  obtain ⟨⟨D,hD⟩,_⟩ :=
    OriginalASDPerturbedOpenEndsHaveTheirActualInverseTangents.the_original_perturbed_open_ends_have_their_actual_inverse_tangents S
  funext y
  by_cases hy : ActiveEnd S y
  · obtain ⟨e,p,ht,hp,rfl⟩ := hy
    apply ContinuousAlternatingMap.ext
    intro x
    let v := (D e p hp).symm (x 0)
    let w := (D e p hp).symm (x 1)
    have hPair : ![ASDGeometry.endVector G e p hp v, ASDGeometry.endVector G e p hp w] = x := by
      rw [← hD e p hp v, ← hD e p hp w,
        show D e p hp v = x 0 from (D e p hp).apply_symm_apply (x 0),
        show D e p hp w = x 1 from (D e p hp).apply_symm_apply (x 1)]
      exact pair_eta x
    rw [← hPair]
    obtain ⟨L,hL⟩ := native_lift_eval_via_original_end_linear_map S e p ht hp
    rw [hL _ _ R W hW v w, hMat e p ht hp v w]
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,
      ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smul_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro b _
    rw [hL _ _ R (A c b i) (hA c b i) v w]
  · rw [hW.1 y hy]
    have hZero (c b : Bool) (i : ℕ) : A c b i y = 0 := (hA c b i).1 y hy
    simp only [Finset.sum_apply,Pi.smul_apply,hZero]
    symm
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro c _
    apply Finset.sum_eq_zero
    intro b _
    let r : ℝ := coefficient (Q c) (if b = false then fixed c else transition c) i
    change r • (0 : TangentSpace (𝓡 4) y [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle y) = 0
    first
    | exact smul_zero r
    | apply ContinuousAlternatingMap.ext
      intro x
      rw [ContinuousAlternatingMap.smul_apply]
      change r • (0 : ASDAdjoint.Fiber S.bundle y) = 0
      exact smul_zero r

/-- Order zero is independently identified by the exact actual lift itself:
original native prefix gradient, same frame and the same signed physical map. -/
private theorem actual_prefix_axis_values_converge
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (hν : (ν : ℝ) ≠ 0)
    (C : ∀ e, NativeEndCatalogue (ASDGeometry.endKnot (K := K) e))
    (Q : ∀ e : Bool, WeightedFamily (ASDGeometry.endKnot (K := K) e))
    (V : ∀ e, SmoothGradientOutput ν (Q e))
    (hRows : ∀ e, TrueNativeBoundaryRows ν (C e) (Q e) (V e) (S.boundary e))
    (q : FixedEndSequenceData K) (fixed transition : Bool → Perturbation)
    (hTr : q.transition = nativeStageCoefficients transition)
    (R : EndRestrictionOutput S S.reference.val.val)
    (hR : ∀ e (r : Completion.PositiveTime) (hr : 1 < r.val), R.connection e r hr = S.boundary e)
    (W₀ : ASDClosedGraph.TwoForm S.bundle) (Wₙ : ℕ → ASDClosedGraph.TwoForm S.bundle)
    (hW₀ : LiftRepresents S (q.stage Q (nativeStageCoefficients fixed) 0) V S.reference.val.val R W₀)
    (hWₙ : ∀ n, LiftRepresents S (q.stage Q (nativeStageCoefficients fixed) (n+1)) V
      S.reference.val.val R (Wₙ n)) :
    ∀ (s : Completion.Surface d) (z : Model 4) (v : Fin 2 → Model 4),
      Tendsto (fun n => canonicalFiniteAxisRead S (Wₙ n) s z v) atTop
        (𝓝 (canonicalFiniteAxisRead S W₀ s z v)) := by
  classical
  let G := S.completion
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  obtain ⟨⟨D,hD⟩,_⟩ :=
    OriginalASDPerturbedOpenEndsHaveTheirActualInverseTangents.the_original_perturbed_open_ends_have_their_actual_inverse_tangents S
  have hValue (y : ASDGeometry.Complement G) (x : Fin 2 → TangentSpace (𝓡 4) y) :
      Tendsto (fun n => Wₙ n y x) atTop (𝓝 (W₀ y x)) := by
    by_cases hy : ActiveEnd S y
    · obtain ⟨e,p,ht,hp,rfl⟩ := hy
      let v := (D e p hp).symm (x 0)
      let w := (D e p hp).symm (x 1)
      have hPair : ![ASDGeometry.endVector G e p hp v, ASDGeometry.endVector G e p hp w] = x := by
        rw [← hD e p hp v, ← hD e p hp w,
          show D e p hp v = x 0 from (D e p hp).apply_symm_apply (x 0),
          show D e p hp w = x 1 from (D e p hp).apply_symm_apply (x 1)]
        exact pair_eta x
      obtain ⟨L,hL⟩ := native_lift_eval_via_original_end_linear_map S e p ht hp
      rw [← hPair]
      have hEq :
          (fun n => Wₙ n (ASDGeometry.endPoint G e p hp)
            ![ASDGeometry.endVector G e p hp v,ASDGeometry.endVector G e p hp w]) =
          (fun n => L (nativeSignedMatrix S (q.stage Q (nativeStageCoefficients fixed) (n+1))
            V R e p ht hp v w)) :=
        funext (fun n => hL _ _ R (Wₙ n) (hWₙ n) v w)
      rw [hEq,hL _ _ R W₀ hW₀ v w]
      apply (L.continuous.tendsto _).comp
      apply tendsto_subtype_rng.mpr
      simp only [nativeSignedMatrix_coe,hR e p.2 ht]
      have hNorm (a : TangentSpace Completion.ambientEndModel p) :
          Tendsto (fun n => (q.stage Q (nativeStageCoefficients fixed) (n+1)).normalizedGradient ν V e
            p.2.val (S.boundary e) (ASDGeometry.endBoundaryPoint G e p hp)
              (ASDGeometry.endSpatialVector G e p hp a)) atTop
            (𝓝 ((q.stage Q (nativeStageCoefficients fixed) 0).normalizedGradient ν V e
              p.2.val (S.boundary e) (ASDGeometry.endBoundaryPoint G e p hp)
                (ASDGeometry.endSpatialVector G e p hp a))) := by
        simp only [Data.normalizedGradient,FixedEndSequenceData.stage,hTr,nativeStageCoefficients]
        have hFix := chosen_prefix_gradient_tends_on_actual_tangent hν (C e) (Q e) (V e)
          (S.boundary e) (hRows e) (fixed e) (ASDGeometry.endBoundaryPoint G e p hp)
            (ASDGeometry.endSpatialVector G e p hp a)
        have hTransition := chosen_prefix_gradient_tends_on_actual_tangent hν (C e) (Q e) (V e)
          (S.boundary e) (hRows e) (transition e) (ASDGeometry.endBoundaryPoint G e p hp)
            (ASDGeometry.endSpatialVector G e p hp a)
        exact (tendsto_const_nhds.smul (tendsto_const_nhds.smul hFix)).add
          (tendsto_const_nhds.smul (tendsto_const_nhds.smul hTransition))
      exact (tendsto_const_nhds.smul (hNorm w)).sub (tendsto_const_nhds.smul (hNorm v))
    · have hn (n : ℕ) : Wₙ n y = 0 := (hWₙ n).1 y hy
      simp only [hW₀.1 y hy,hn]
      exact tendsto_const_nhds
  intro s z v
  let B := S.atlas.charts s
  by_cases hz : z ∈ (ASDAdjoint.OffAxisSource ν (S.atlas.charts s).chart : Set (Model 4))
  · let zz : ASDAdjoint.OffAxisSource ν B.chart := ⟨z,hz⟩
    have hv := hValue (ASDAdjoint.coverPoint ν B.chart zz)
      (fun i => ASDAdjoint.coverTangent ν B.chart zz (v i))
    simp only [canonicalFiniteAxisRead,dite_eq_left hz,originalAxisTensorLift_value]
    exact (B.fiberIsometry zz).continuous.tendsto _ |>.comp hv
  · simp only [canonicalFiniteAxisRead,dite_eq_right hz,zero_apply]
    exact tendsto_const_nhds

private theorem actual_native_atoms_have_summable_majorant_on_any_chart_compact
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (hν : ν ≠ 0)
    (A : Set (Completion.Surface d))
    (cover : ∀ (s : Completion.Surface d) (z : Model 4),
      z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
      ∃ (t : A) (w : Model 4),
        w ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts t.val).chart ∧
        ASDGeometry.uniformizingMap S.completion ν (S.atlas.charts t.val).chart w =
          ASDGeometry.uniformizingMap S.completion ν (S.atlas.charts s).chart z)
    (D : A → ℕ → Set (Model 4))
    (hD : ∀ t (J : Set (Model 4)), IsCompact J →
      J ⊆ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts t.val).chart →
        ∃ n, J ⊆ D t n)
    (W : Bool → Bool → ℕ → ASDClosedGraph.TwoForm S.bundle)
    (hAtom : ∀ e b i s, ContDiffOn ℝ ∞ (canonicalFiniteAxisRead S (W e b i) s)
      (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart))
    (M : Bool → (A × ℕ × ℕ) → ℕ → ℝ)
    (hM₀ : ∀ e k i, 0 ≤ M e k i)
    (hM : ∀ e b k i x, x ∈ D k.1 k.2.1 →
      ‖iteratedFDeriv ℝ k.2.2 (canonicalFiniteAxisRead S (W e b i) k.1.val) x‖ ≤ M e k i)
    (c : Bool → Bool → ℕ → ℝ)
    (hSum : ∀ e b k, Summable (fun i => |c e b i| * M e k i))
    (s : Completion.Surface d) (j : ℕ)
    (J : Set (Model 4)) (hJ : IsCompact J)
    (hJU : J ⊆ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) :
    ∃ B : ℕ → ℝ, Summable B ∧ ∀ i x, x ∈ J →
      ‖∑ e : Bool, ∑ b : Bool, c e b i •
          iteratedFDeriv ℝ j (canonicalFiniteAxisRead S (W e b i) s) x‖ ≤ B i := by
  classical
  let U (s : Completion.Surface d) :=
    ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart
  have hLocal (x : J) : ∃ (r : ℝ) (B : ℕ → ℝ), 0 < r ∧ Summable B ∧
      (∀ i, 0 ≤ B i) ∧
      ∀ i y, y ∈ Metric.ball x.val r →
        ‖∑ e : Bool, ∑ b : Bool, c e b i •
          iteratedFDeriv ℝ j (canonicalFiniteAxisRead S (W e b i) s) y‖ ≤ B i := by
    obtain ⟨t,w,hw,heq⟩ := cover s x.val (hJU x.property)
    obtain ⟨F,hxF,_⟩ := S.atlas.overlap s t.val x.val w (hJU x.property) hw heq.symm
    have hTarget : MapsTo F.change F.change.source (U t.val) :=
      fun _ hy => F.target_subset (F.change.map_source hy)
    obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp F.change.open_source x.val hxF
    have hr₂ : 0 < r/2 := by positivity
    let Kx := Metric.closedBall x.val (r/2)
    have hKx : IsCompact Kx := isCompact_closedBall _ _
    have hKF : Kx ⊆ F.change.source :=
      (Metric.closedBall_subset_ball (by linarith)).trans hBall
    have hImage : IsCompact (F.change '' Kx) := hKx.image_of_continuousOn (F.smooth.continuousOn.mono hKF)
    obtain ⟨N,hN⟩ := hD t _ hImage (image_subset_iff.mpr (fun y hy => hTarget (hKF hy)))
    obtain ⟨A₀,hA₀,hEval⟩ := smooth_actual_axis_transfer_operator S.bundle
      (S.atlas.charts s) (S.atlas.charts t.val) F
    obtain ⟨E,hE,hBound⟩ := native_pullback_has_compact_jet_bound F.change.open_source
      (S.atlas.charts t.val).uniformizing_open F.smooth hTarget hA₀ hKx hKF j
    let B (i : ℕ) := E * ∑ e : Bool, ∑ b : Bool, ∑ l ∈ Finset.range (j+1),
      |c e b i| * M e (t,N,l) i
    refine ⟨r/2,B,hr₂,?_,fun i => ?_,?_⟩
    · apply Summable.mul_left
      apply summable_sum
      intro e _
      apply summable_sum
      intro b _
      apply summable_sum
      intro l _
      exact hSum e b (t,N,l)
    · dsimp [B]
      exact mul_nonneg hE (Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun b _ =>
        Finset.sum_nonneg fun l _ => mul_nonneg (abs_nonneg _) (hM₀ e (t,N,l) i))
    · intro i y hy
      have hyK : y ∈ Kx := Metric.ball_subset_closedBall hy
      have hyF := hKF hyK
      have hyN : F.change y ∈ D t N := hN ⟨y,hyK,rfl⟩
      have hJet (e b : Bool) :
          ‖iteratedFDeriv ℝ j (canonicalFiniteAxisRead S (W e b i) s) y‖ ≤
            E * ∑ l ∈ Finset.range (j+1), M e (t,N,l) i := by
        have hExact :
            EqOn (canonicalFiniteAxisRead S (W e b i) s)
              (fun z => A₀ z (canonicalFiniteAxisRead S (W e b i) t.val (F.change z))) F.change.source :=
          (actual_canonical_native_read_transports S hν s t.val F (W e b i)).trans
            (fun z _ => (hEval z _).symm)
        have he :
            iteratedFDeriv ℝ j (canonicalFiniteAxisRead S (W e b i) s) y =
              iteratedFDeriv ℝ j
                (fun z => A₀ z (canonicalFiniteAxisRead S (W e b i) t.val (F.change z))) y :=
          by
            rw [← iteratedFDerivWithin_of_isOpen j F.change.open_source hyF,
              ← iteratedFDerivWithin_of_isOpen j F.change.open_source hyF]
            exact iteratedFDerivWithin_congr hExact hyF j
        rw [he]
        refine (hBound _ (hAtom e b i t.val) _ hyK).trans
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun l _ => ?_)) hE)
        exact hM e b (t,N,l) i _ hyN
      refine (norm_sum_le _ _).trans ?_
      dsimp [B]
      simp only [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro e _
      refine (norm_sum_le _ _).trans ?_
      apply Finset.sum_le_sum
      intro b _
      rw [norm_smul,Real.norm_eq_abs]
      calc
        _ ≤ |c e b i| * (E * ∑ l ∈ Finset.range (j+1), M e (t,N,l) i) :=
          mul_le_mul_of_nonneg_left (hJet e b) (abs_nonneg _)
        _ = ∑ l ∈ Finset.range (j+1), E * (|c e b i| * M e (t,N,l) i) := by
          simp_rw [Finset.mul_sum,mul_left_comm]
  choose r B hr hSumB hB₀ hB using hLocal
  let O (x : J) := Metric.ball x.val (r x)
  have hCover : J ⊆ ⋃ x : J, O x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩, Metric.mem_ball_self (hr ⟨x,hx⟩)⟩
  obtain ⟨I,hCoverI⟩ := hJ.elim_finite_subcover O (fun _ => Metric.isOpen_ball) hCover
  refine ⟨fun i => ∑ x ∈ I, B x i, summable_sum (s := I) (fun x _ => hSumB x),?_⟩
  intro i x hx
  obtain ⟨y,hyI,hy⟩ := mem_iUnion₂.mp (hCoverI hx)
  exact (hB y i x hy).trans (Finset.single_le_sum (fun z _ => hB₀ z i) hyI)

/-- An exact finite prefix of four smooth native atom families supplies the
locally uniform limit of every actual mixed derivative, in the given chart. -/
private theorem native_prefix_full_jet_limit {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (U : Set X) (hU : IsOpen U) (F : ℕ → X → Y)
    (a : Bool → Bool → ℕ → X → Y) (c : Bool → Bool → ℕ → ℝ)
    (hA : ∀ e b i, ContDiffOn ℝ ∞ (a e b i) U)
    (hEq : ∀ n x, F n x = ∑ i ∈ Finset.range n, ∑ e : Bool, ∑ b : Bool, c e b i • a e b i x)
    (j : ℕ)
    (hMajorant : ∀ J : Set X, IsCompact J → J ⊆ U →
      ∃ B : ℕ → ℝ, Summable B ∧ ∀ i x, x ∈ J →
        ‖∑ e : Bool, ∑ b : Bool, c e b i • iteratedFDeriv ℝ j (a e b i) x‖ ≤ B i) :
    TendstoLocallyUniformlyOn
        (fun n => iteratedFDeriv ℝ j (F n))
        (fun x => ∑' i : ℕ, ∑ e : Bool, ∑ b : Bool,
          c e b i • iteratedFDeriv ℝ j (a e b i) x) atTop U := by
  classical
  have hInner (i : ℕ) (e : Bool) : ContDiffOn ℝ ∞
      (fun x => ∑ b : Bool, c e b i • a e b i x) U :=
    ContDiffOn.sum (fun b _ => (hA e b i).const_smul (c e b i))
  have hMiddle (i : ℕ) : ContDiffOn ℝ ∞
      (fun x => ∑ e : Bool, ∑ b : Bool, c e b i • a e b i x) U :=
    ContDiffOn.sum (fun e _ => hInner i e)
  have hFinite (n : ℕ) (x : X) (hx : x ∈ U) :
      iteratedFDeriv ℝ j (F n) x =
        ∑ i ∈ Finset.range n, ∑ e : Bool, ∑ b : Bool,
          c e b i • iteratedFDeriv ℝ j (a e b i) x := by
    rw [← iteratedFDerivWithin_of_isOpen j hU hx, funext (hEq n)]
    rw [iteratedFDerivWithin_fun_sum_apply hU.uniqueDiffOn hx
      (fun i _ => ((hMiddle i) x hx).of_le (by simp))]
    apply Finset.sum_congr rfl
    intro i _
    rw [iteratedFDerivWithin_fun_sum_apply hU.uniqueDiffOn hx
      (fun e _ => ((hInner i e) x hx).of_le (by simp))]
    apply Finset.sum_congr rfl
    intro e _
    rw [iteratedFDerivWithin_fun_sum_apply hU.uniqueDiffOn hx
      (fun b _ => (((hA e b i).const_smul (c e b i)) x hx).of_le (by simp))]
    apply Finset.sum_congr rfl
    intro b _
    change iteratedFDerivWithin ℝ j (c e b i • a e b i) U x = _
    rw [iteratedFDerivWithin_const_smul_apply
      (a := c e b i) (((hA e b i) x hx).of_le (by simp)) hU.uniqueDiffOn hx,
      iteratedFDerivWithin_of_isOpen j hU hx]
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mpr ?_
  intro J hJU hJ
  obtain ⟨B,hB,hMajor⟩ := hMajorant J hJ hJU
  exact (tendstoUniformlyOn_tsum_nat hB hMajor).congr
    (.of_forall fun n x hx => (hFinite n x (hJU hx)).symm)

/-- The two original boundary families are chosen before the arbitrary ℓ¹
coefficients. Their very same signed reference lifts supply the original 4D
all-axis limits and the original local reference-read input. -/
theorem the_same_chosen_end_series_supplies_its_actual_full_axis_jets : ExpectedWholeB2792.{u} := by
  classical
  intro K d ν omega S hν hGeom P VP tame hTame
  have hνR : 0 < (ν : ℝ) := by exact_mod_cast hν
  have hνN : (ν : ℝ) ≠ 0 := ne_of_gt hνR
  let C := fun e : Bool => Classical.choice
    (actual_native_end_catalogue (ASDGeometry.endKnot (K := K) e))
  obtain ⟨R,hR⟩ :=
    OriginalASDReferenceHasItsActualPerturbedEndRestrictions.the_original_reference_has_its_actual_perturbed_end_restrictions S hGeom
  obtain ⟨A,hA,hASmooth⟩ := actual_atom_native_forms S hνN hGeom P VP R hR
  have hOpenNormal : IsOpenMap (ASDGeometry.normalUniformizingCoordinates ν) :=
    (OriginalASDNormalUniformizerIsTheSameOpenDeckQuotient.the_actual_radius_preserving_normal_uniformizer_is_the_same_open_integer_deck_quotient
      ν hν).2.2.1
  obtain ⟨I,hICount,hICover⟩ := actual_axis_images_have_their_countable_subcover S hOpenNormal
  let _ : Encodable I := hICount.toEncodable
  let U (s : Completion.Surface d) := ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart
  have hU (s : Completion.Surface d) : IsOpen (U s) := (S.atlas.charts s).uniformizing_open
  choose D hD _hInt hCofinal using (fun t : I => actual_open_chart_compacts (U t.val) (hU t.val))
  obtain ⟨M,hM₀,hM⟩ := actual_finite_atom_chart_bounds (fun t : I => U t.val) D hD
    (fun e b i (t : I) => canonicalFiniteAxisRead S (A e b i) t.val)
    (fun e b i t j => ((hASmooth e b i t.val).2 j).continuousOn)
  have hChoices (e : Bool) :
      ∃ (Q : WeightedFamily (ASDGeometry.endKnot (K := K) e))
        (T : Perturbation →L[ℝ] Perturbation) (VQ : SmoothGradientOutput ν Q),
        Q.generator = (P e).generator ∧ SeriesAnalyticGoal Q ∧
        (∀ i, (P e).weight i ≤ Q.weight i) ∧ ‖T‖ ≤ 1 ∧
        (∀ pi i, T pi i = pi i * ((P e).weight i / Q.weight i)) ∧
        (∀ pi B, VQ.gradient pi B = (VP e).gradient (T pi) B) ∧
        (∀ i B, VQ.gradient (lp.single 1 i (Q.weight i)) B =
          (VP e).gradient (lp.single 1 i ((P e).weight i)) B) ∧
        TrueNativeBoundaryRows ν (C e) Q VQ (S.boundary e) ∧
        (∀ a i, Encodable.encode a ≤ i → M e a i / Q.weight i ≤ (1 / 2 : ℝ)^i) ∧
        (∀ p a, Summable (fun i => |coefficient Q p i| * M e a i)) ∧
        (∀ p a N, Encodable.encode a ≤ N →
          (∑' i, |coefficient Q p (i+N)| * M e a (i+N)) ≤ (1 / 2 : ℝ)^N * ‖p‖) :=
    choose_boundary_family_with_its_actual_atom_majorants hνR (P e) (VP e) (S.boundary e)
      (C e) (tame e) (hTame e) (M e) (hM₀ e)
  choose Q T VQ hGen hQ hWeight hT hCoord hGrad hEqAtom hRows _hDecay hSum _hTail using hChoices
  have hZeroVP (e : Bool) (B : SmoothConnection (ASDGeometry.endKnot (K := K) e)) :
      ((VP e).gradient 0 B).val = 0 := by
    have h := hGrad e 0 B
    rw [map_zero] at h
    rw [← h]
    exact (OriginalBoundaryHolonomyGradientKeepsItsActualFiniteLinearity.actualGradientKeepsItsActualFiniteLinearity.{0}
      (Q e) (hQ e) hνN (VQ e) B).1
  refine ⟨C,Q,T,VQ,R,fun e => ⟨hGen e,hQ e,hWeight e,hT e,hCoord e,hGrad e,hEqAtom e,hRows e⟩,hR,?_⟩
  intro fixed transition
  obtain ⟨q,hTransition,hCut,hBump,_,hStages,_⟩ :=
    OriginalASDPerturbedStagesHaveTheirActualFixedCutoffs.the_original_perturbed_stages_have_their_actual_fixed_cutoffs
      Q (nativeStageCoefficients fixed) (nativeStageCoefficients transition)
  let P₀ := q.stage Q (nativeStageCoefficients fixed) 0
  let Pₙ (n : ℕ) := q.stage Q (nativeStageCoefficients fixed) (n+1)
  let G := S.completion
  let J := S.adjoint
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  have hCut₀ : P₀.CutoffConditions := (hStages 0).2.2.2.2.2
  have hCutₙ (n : ℕ) : (Pₙ n).CutoffConditions := (hStages (n+1)).2.2.2.2.2
  obtain ⟨W₀,hW₀,_⟩ :=
    OriginalASDPerturbationHasItsActualSignedEndLift.the_original_perturbation_has_its_actual_signed_end_lift
      S P₀ VQ S.reference.val.val R
  have existsW (n : ℕ) : ∃ W : ASDClosedGraph.TwoForm S.bundle,
      LiftRepresents S (Pₙ n) VQ S.reference.val.val R W :=
    (OriginalASDPerturbationHasItsActualSignedEndLift.the_original_perturbation_has_its_actual_signed_end_lift
      S (Pₙ n) VQ S.reference.val.val R).exists
  choose Wₙ hWₙ using existsW
  let c (e b : Bool) (i : ℕ) := coefficient (Q e) (if b = false then fixed e else transition e) i
  have hForm (n : ℕ) : Wₙ n =
      ∑ i ∈ Finset.range n, ∑ e : Bool, ∑ b : Bool, c e b i • A e b i :=
    physical_lift_matches_actual_finite_atoms S P Q VP VQ q fixed transition R A hA n (Wₙ n) (hWₙ n)
      (fun e p ht hp v w => actual_prefix_signed_matrix_sum S hνN P Q VP VQ hQ hZeroVP hEqAtom
        q fixed transition hTransition hCut hBump R e p ht hp v w n)
  have hAxisFinite (s : Completion.Surface d) (n : ℕ) (z : Model 4) :
      canonicalFiniteAxisRead S (Wₙ n) s z =
        ∑ i ∈ Finset.range n, ∑ e : Bool, ∑ b : Bool, c e b i • canonicalFiniteAxisRead S (A e b i) s z := by
    change actualAxisReadLinear S s z (Wₙ n) = _
    rw [hForm]
    simp only [map_sum,map_smul]
    rfl
  let L (s : Completion.Surface d) (j : ℕ) (z : Model 4) : ReferenceAxisJet j :=
    ∑' i : ℕ, ∑ e : Bool, ∑ b : Bool, c e b i •
      iteratedFDeriv ℝ j (canonicalFiniteAxisRead S (A e b i) s) z
  have hLimits (s : Completion.Surface d) (j : ℕ) :
      TendstoLocallyUniformlyOn
        (fun n => iteratedFDeriv ℝ j (canonicalFiniteAxisRead S (Wₙ n) s)) (L s j) atTop (U s) :=
    native_prefix_full_jet_limit (U s) (hU s) (fun n => canonicalFiniteAxisRead S (Wₙ n) s)
      (fun e b i => canonicalFiniteAxisRead S (A e b i) s) c
      (fun e b i => (hASmooth e b i s).1) (hAxisFinite s) j
      (actual_native_atoms_have_summable_majorant_on_any_chart_compact S hν.ne' I hICover D hCofinal
        A (fun e b i t => (hASmooth e b i t).1) M hM₀ hM c
        (fun e b k => hSum e (if b = false then fixed e else transition e) k) s j)
  have hRead (s : Completion.Surface d) :
      EqOn (fun z => L s 0 z (fun _ : Fin 0 => 0)) (canonicalFiniteAxisRead S W₀ s) (U s) := by
    intro z hz
    apply ContinuousMultilinearMap.ext
    intro w
    let eval₀ := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Model 4)
      ReferenceAxisTensor (fun _ => 0)
    let eval₂ := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Model 4) ASDAdjoint.AdjointModel w
    have hFirst := (eval₀.continuous.tendsto (L s 0 z)).comp ((hLimits s 0).tendsto_at hz)
    have hConv := (eval₂.continuous.tendsto (eval₀ (L s 0 z))).comp hFirst
    have hDesired : Tendsto (fun n => canonicalFiniteAxisRead S (Wₙ n) s z w) atTop
        (𝓝 ((L s 0 z (fun _ : Fin 0 => 0)) w)) := by
      change Tendsto (fun n =>
        ((iteratedFDeriv ℝ 0 (canonicalFiniteAxisRead S (Wₙ n) s) z) (fun _ : Fin 0 => 0)) w)
        atTop (𝓝 ((L s 0 z (fun _ : Fin 0 => 0)) w)) at hConv
      simpa only [iteratedFDeriv_zero_apply] using hConv
    exact tendsto_nhds_unique hDesired
      (actual_prefix_axis_values_converge S hνN C Q VQ hRows q fixed transition hTransition R hR
        W₀ Wₙ hW₀ hWₙ s z w)
  have hFixPrefix (n : ℕ) (e : Bool) (i : ℕ) :
      (Pₙ n).fixed e i = if i < n then P₀.fixed e i else 0 :=
    originalCoefficientPrefix_apply (fixed e) n i
  have hTransPrefix (n : ℕ) (e : Bool) (i : ℕ) :
      (Pₙ n).transition e i = if i < n then P₀.transition e i else 0 := by
    simp only [Pₙ,P₀,FixedEndSequenceData.stage,hTransition,nativeStageCoefficients]
    exact originalCoefficientPrefix_apply (transition e) n i
  have hActual :=
    the_same_reference_axis_jets_have_their_actual_limit S P₀ Pₙ VQ (fun _ => rfl)
      hFixPrefix hTransPrefix hνN hGeom hCut₀ hCutₙ R W₀ Wₙ hR hW₀ hWₙ L hLimits hRead
  refine ⟨q,hTransition,hCut,hBump,hCut₀,hCutₙ,W₀,Wₙ,L,hW₀,hWₙ,hLimits,?_ ,?_⟩
  · intro s
    exact ⟨hRead s,hActual s⟩
  · exact local_reference_of_same_active_lift S P₀ VQ R W₀ hR hW₀ (fun s => (hActual s).2.2.2.2)

#print axioms the_same_chosen_end_series_supplies_its_actual_full_axis_jets

end KnotHolonomy.ProofExecution20261113.OriginalChosenEndSeriesSuppliesItsActualFullAxisJets
