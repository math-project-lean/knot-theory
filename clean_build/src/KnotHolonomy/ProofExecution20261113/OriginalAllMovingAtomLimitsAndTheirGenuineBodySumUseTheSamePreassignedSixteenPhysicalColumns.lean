import KnotHolonomy.ProofExecution20261113.OriginalTheWholeWeightedSeriesAndItsDerivativeBoundsTransferAtOnceThroughEveryFixedFiniteSmoothReading
import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy
open B2853PhysicalInteriorBudget
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open private restrictedFrame from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open KnotHolonomy.FullContracts20261013.CobordismPerturbations (ConnectionCore coreConnection)
open B2853ActualLoopImageCutoffs
open private complementFrameDomain complementFrameDomain_open from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction



open OriginalTheWholeWeightedSeriesAndItsDerivativeBoundsTransferAtOnceThroughEveryFixedFiniteSmoothReading
open scoped Classical
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 506000000
set_option maxRecDepth 135000
set_option synthInstance.maxHeartbeats 4200000
set_option synthInstance.maxSize 6000

namespace KnotHolonomy.ProofExecution20261113.OriginalAllMovingAtomLimitsAndTheirGenuineBodySumUseTheSamePreassignedSixteenPhysicalColumns

universe u

theorem the_true_approximants_their_series_and_the_full_measured_body_limit_return_in_the_same_moving_reading :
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
    let M := Completion.Ambient disk
    let I := Fin 4 × Fin 4
    ∀ (Z : ℕ → Atom S) (c : ℕ → ℝ) (w : ℕ → ℕ → ActualCore S)
      (Ω : ℕ → ℕ → PhysicalBodyRead S),
    ∀ (O K K₀ : Set E4), IsOpen O → IsCompact K → Convex ℝ K → K ⊆ O →
    ∀ (Q : E4 → E4) (A : I → E4 → V →L[ℝ] V)
      (q q₀ : E4 → M) (entry : ℕ → E4 → ASDClosedGraph.TwoForm E → V)
      (prior : I → ℕ → E4 → ASDClosedGraph.TwoForm E → V),
      MapsTo Q K (interior K₀) → ContDiffOn ℝ ∞ Q O →
      (∀ i, ContDiffOn ℝ ∞ (fun z : E4 × V => A i z.1 z.2) (O ×ˢ Set.univ)) →
      (∀ z ∈ K, q₀ (Q z) = q z ∧
        ∀ n Y, entry n z Y = ∑ i, A i z (prior i n (Q z) Y)) →
    ∀ (p : ℝ) (nextStep : Prop), 0 < p → p ≤ 1 →
    let control := fun (Z : Set E4) (L : ℝ) (f : E4 → V) =>
      (∀ x ∈ Z, ‖f x‖ ≤ L) ∧
      (∀ x ∈ Z, ∀ y ∈ Z, ‖f x - f y‖ ≤ L * dist x y ^ p) ∧
      (nextStep →
        (∀ x ∈ Z, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ L) ∧
        ∀ x ∈ Z, ∀ y ∈ Z, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * dist x y ^ p)
    (∀ d : I, ∃ (J₁ : ℕ → E4 → ActualReadVector →L[ℝ] V)
      (A₁ : ℕ → ℕ → ASDConfiguration.SmoothSU2Connection E)
      (T₁ : ℕ → ℕ → ℕ → ASDClosedGraph.TwoForm E) (D₁ : ℕ → ℝ) (B₁ : ℝ),
      let f := fun n h z => limUnder atTop (fun m => prior d n z (T₁ n m h))
      let L₀ := fun n z => ∑' h, c h • f n h z
      (∀ z ∈ K₀, ∀ a : P, q₀ z = a.val → ∀ n Y,
        J₁ n z (readOriginalFullCurvature S Y a) = prior d n z Y) ∧
      (∀ n m, (A₁ n m).val.val = coreConnection S (w n m)) ∧
      (∀ n m h, fixedPhysicalAtomRead S (Z h) (A₁ n m) (T₁ n m h)) ∧
      0 < B₁ ∧ (∀ h, 0 ≤ D₁ h) ∧ Summable (fun h => ‖c h‖ * D₁ h) ∧
      (∀ n h, ∀ z ∈ K₀, Tendsto (fun m => prior d n z (T₁ n m h)) atTop (𝓝 (f n h z))) ∧
      (∀ n h, control (interior K₀) (D₁ h) (f n h)) ∧
      (∀ n, control (interior K₀) B₁ (L₀ n)) ∧
      ∀ᵐ a ∂S.measure, ∀ z ∈ K₀, q₀ z = a.val → ∀ n,
        Tendsto (fun m => J₁ n z (Ω n m a)) atTop (𝓝 (L₀ n z))) →
    ∃ (J₁ : ℕ → E4 → ActualReadVector →L[ℝ] V)
      (A₁ : ℕ → ℕ → ASDConfiguration.SmoothSU2Connection E)
      (T₁ : ℕ → ℕ → ℕ → ASDClosedGraph.TwoForm E) (D₁ : ℕ → ℝ) (B₁ : ℝ),
      let f := fun n h z => limUnder atTop (fun m => entry n z (T₁ n m h))
      let L₀ := fun n z => ∑' h, c h • f n h z
      (∀ z ∈ K, ∀ a : P, q z = a.val → ∀ n Y,
        J₁ n z (readOriginalFullCurvature S Y a) = entry n z Y) ∧
      (∀ n m, (A₁ n m).val.val = coreConnection S (w n m)) ∧
      (∀ n m h, fixedPhysicalAtomRead S (Z h) (A₁ n m) (T₁ n m h)) ∧
      0 < B₁ ∧ (∀ h, 0 ≤ D₁ h) ∧ Summable (fun h => ‖c h‖ * D₁ h) ∧
      (∀ n h, ∀ z ∈ K, Tendsto (fun m => entry n z (T₁ n m h)) atTop (𝓝 (f n h z))) ∧
      (∀ n h, control (interior K) (D₁ h) (f n h)) ∧
      (∀ n, control (interior K) B₁ (L₀ n)) ∧
      ∀ᵐ a ∂S.measure, ∀ z ∈ K, q z = a.val → ∀ n,
        Tendsto (fun m => J₁ n z (Ω n m a)) atTop (𝓝 (L₀ n z)) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro P
  let _ : MeasurableSpace P := borel _
  intro M I Z c w Ω O K K₀ ho hk hc hko Q A q q₀ entry prior hmap hq ha hread
    p step hp hp1 control H
  choose obs conn atom D B hobs hconn hatom hB hD hs ht hf hL hae using H
  let d₀ : I := (0, 0)
  have uniqueAtom (i : I) (n m h : ℕ) : atom d₀ n m h = atom i n m h := by
    have he : conn i n m = conn d₀ n m :=
      Subtype.ext (Subtype.ext ((hconn i n m).trans (hconn d₀ n m).symm))
    have hi := hatom i n m h
    rw [he] at hi
    obtain ⟨C, _⟩ := same_actual_compact_atom_has_a_native_transport_chart S (Z h) (conn d₀ n m)
    exact (same_fixed_physical_atom_read_descends_from_every_actual_transport_chart
      S (Z h) (conn d₀ n m) _ (hatom d₀ n m h) C).trans
      (same_fixed_physical_atom_read_descends_from_every_actual_transport_chart
        S (Z h) (conn d₀ n m) _ hi C).symm
  let F := fun i n h z => limUnder atTop (fun m => prior i n z (atom i n m h))
  let total := fun i n z => ∑' h, c h • F i n h z
  let U := fun n h z => ∑ i, A i z (F i n h (Q z))
  let W := fun n z => ∑ i, A i z (total i n (Q z))
  let Y := fun n h z => limUnder atTop (fun m => entry n z (atom d₀ n m h))
  let L := fun n z => ∑' h, c h • Y n h z
  have hsub : Q '' K ⊆ interior K₀ := by
    rintro _ ⟨x, hx, rfl⟩
    exact hmap hx
  have restrictBound {R : ℝ} {v : E4 → V} (hv : control (interior K₀) R v) :
      control (Q '' K) R v := by
    refine ⟨fun x hx => hv.1 x (hsub hx), fun x hx y hy =>
      hv.2.1 x (hsub hx) y (hsub hy), ?_⟩
    intro hstep
    obtain ⟨hd, hi⟩ := hv.2.2 hstep
    exact ⟨fun x hx => hd x (hsub hx), fun x hx y hy => hi x (hsub hx) y (hsub hy)⟩
  obtain ⟨D', B', hb, hd, hsum, hu, hw, hseries⟩ :=
    a_smooth_finite_change_of_each_local_observation_preserves_the_summable_first_derivative_budget_and_the_actual_value
      O K ho hk hc hko Q A hq ha p step hp hp1 c F D B
      (fun i => ⟨hB i, hD i, hs i, fun n h => restrictBound (hf i n h),
        fun n => restrictBound (hL i n)⟩)
  have hlimit (n h : ℕ) (z : E4) (hz : z ∈ K) :
      Tendsto (fun m => entry n z (atom d₀ n m h)) atTop (𝓝 (U n h z)) := by
    have he : (fun m => entry n z (atom d₀ n m h)) =
        fun m => ∑ i, A i z (prior i n (Q z) (atom i n m h)) := by
      funext m
      rw [(hread z hz).2]
      exact Finset.sum_congr rfl fun i _ =>
        congrArg (fun T => A i z (prior i n (Q z) T)) (uniqueAtom i n m h)
    rw [he]
    unfold U
    refine tendsto_finsetSum Finset.univ fun i _ => ?_
    exact ((A i z).continuous.tendsto (F i n h (Q z))).comp
      (ht i n h (Q z) (interior_subset (hmap hz)))
  have hy (n h : ℕ) : EqOn (Y n h) (U n h) K :=
    fun z hz => (hlimit n h z hz).limUnder_eq
  have hl (n : ℕ) : EqOn (L n) (W n) K := by
    intro z hz
    exact (tsum_congr fun h => congrArg (fun v : V => c h • v) (hy n h hz)).trans
      (hseries n z hz).tsum_eq
  have transfer {R : ℝ} {v g : E4 → V} (he : EqOn v g K)
      (hg : control (interior K) R g) : control (interior K) R v := by
    have germ (x : E4) (hx : x ∈ interior K) : v =ᶠ[𝓝 x] g :=
      Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp hx) fun _ h => he h
    have deriv (x : E4) (hx : x ∈ interior K) : fderiv ℝ v x = fderiv ℝ g x :=
      (germ x hx).fderiv_eq
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [he (interior_subset hx)]
      exact hg.1 x hx
    · intro x hx y hy'
      rw [he (interior_subset hx), he (interior_subset hy')]
      exact hg.2.1 x hx y hy'
    intro hstep
    obtain ⟨hpt, hinc⟩ := hg.2.2 hstep
    constructor
    · intro x hx
      rw [deriv x hx]
      exact ⟨(hpt x hx).1.congr_of_eventuallyEq (germ x hx), (hpt x hx).2⟩
    intro x hx y hy'
    rw [deriv x hx, deriv y hy']
    exact hinc x hx y hy'
  let J₁ : ℕ → E4 → ActualReadVector →L[ℝ] V :=
    fun n z => ∑ i, (A i z).comp (obs i n (Q z))
  have evalJ (n : ℕ) (z : E4) (v : ActualReadVector) :
      J₁ n z v = ∑ i, A i z (obs i n (Q z) v) := by
    simp only [J₁, _root_.sum_apply, ContinuousLinearMap.comp_apply]
  refine ⟨J₁, conn d₀, atom d₀, D', B', ?_, hconn d₀, hatom d₀, hb, hd, hsum, ?_,
    fun n h => transfer (hy n h) (hu n h), fun n => transfer (hl n) (hw n), ?_⟩
  · intro z hz a he n T
    rw [evalJ, (hread z hz).2]
    exact Finset.sum_congr rfl fun i _ => congrArg (A i z)
      (hobs i (Q z) (interior_subset (hmap hz)) a ((hread z hz).1.trans he) n T)
  · intro n h z hz
    change Tendsto _ _ (𝓝 (Y n h z))
    rw [hy n h hz]
    exact hlimit n h z hz
  · have hall := ae_all_iff.mpr hae
    filter_upwards [hall] with a hbody
    intro z hz he n
    change Tendsto (fun m => J₁ n z (Ω n m a)) atTop (𝓝 (L n z))
    rw [hl n hz]
    simp only [evalJ, W]
    refine tendsto_finsetSum Finset.univ fun i _ => ?_
    exact ((A i z).continuous.tendsto (total i n (Q z))).comp
      (hbody i (Q z) (interior_subset (hmap hz)) ((hread z hz).1.trans he) n)

end KnotHolonomy.ProofExecution20261113.OriginalAllMovingAtomLimitsAndTheirGenuineBodySumUseTheSamePreassignedSixteenPhysicalColumns
