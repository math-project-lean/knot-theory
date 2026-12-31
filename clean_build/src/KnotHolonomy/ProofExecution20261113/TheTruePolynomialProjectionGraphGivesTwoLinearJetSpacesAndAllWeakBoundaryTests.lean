import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport
open scoped Classical
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped unitInterval
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped ENNReal NNReal ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Geometry

namespace KnotHolonomy.ProofExecution20261113.TheTruePolynomialProjectionGraphGivesTwoLinearJetSpacesAndAllWeakBoundaryTests

universe u

local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Jet" => PiLp 2 (fun _ : Fin 4 => Space)
local notation "BallMeasure" => (Measure.restrict (volume : Measure Space) (Metric.ball 0 1))
local notation "JetL2" => Lp Jet 2 BallMeasure

private def firstJet (b : Space → Space) (p : Space) : Jet :=
  WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => Space)
    (b p) (fun i => fderiv ℝ b p (EuclideanSpace.single i (1 : ℝ))))

-- The index need not have any additive structure. A single combination with
-- coefficient -1 supplies a common zero for both coordinate images.
private theorem graphRanges {Idx : Type} (hI : Nonempty Idx) (U L : Idx → JetL2)
    (hLin : ∀ b c : Idx, ∀ t : ℝ, ∃ d : Idx,
      U d = U b + t • U c ∧ L d = L b + t • L c)
    (hFix : ∀ b : Idx, ∃ c : Idx, U c = L b) :
    ∃ W G : Submodule ℝ JetL2,
      (W : Set JetL2) = Set.range U ∧ (G : Set JetL2) = Set.range L ∧ G ≤ W := by
  obtain ⟨b⟩ := hI
  obtain ⟨z, hzU, hzL⟩ := hLin b b (-1)
  have hU0 : U z = 0 := by simpa using hzU
  have hL0 : L z = 0 := by simpa using hzL
  have build (F : Idx → JetL2) (h0 : F z = 0)
      (h : ∀ x y : Idx, ∀ t : ℝ, ∃ w, F w = F x + t • F y) :
      ∃ D : Submodule ℝ JetL2, (D : Set JetL2) = Set.range F := by
    let D : Submodule ℝ JetL2 :=
      { carrier := Set.range F
        zero_mem' := ⟨z, h0⟩
        add_mem' := by
          rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
          obtain ⟨w, hw⟩ := h x y 1
          exact ⟨w, by simpa only [one_smul] using hw⟩
        smul_mem' := by
          rintro t _ ⟨x, rfl⟩
          obtain ⟨w, hw⟩ := h z x t
          exact ⟨w, by simpa only [h0, zero_add] using hw⟩ }
    exact ⟨D, rfl⟩
  obtain ⟨W, hW⟩ := build U hU0 (by
    intro x y t
    obtain ⟨w, hw, _⟩ := hLin x y t
    exact ⟨w, hw⟩)
  obtain ⟨G, hG⟩ := build L hL0 (by
    intro x y t
    obtain ⟨w, _, hw⟩ := hLin x y t
    exact ⟨w, hw⟩)
  refine ⟨W, G, hW, hG, ?_⟩
  intro x hx
  change x ∈ (G : Set JetL2) at hx
  change x ∈ (W : Set JetL2)
  rw [hG] at hx
  rw [hW]
  obtain ⟨c, rfl⟩ := hx
  exact hFix c

-- An arbitrary representative of a polynomial jet determines precisely the
-- original L² class, including all three derivative slots.
private theorem identifyJetRange (S : Set (Space → Space)) (U : ↥S → JetL2)
    (hRep : ∀ b : ↥S, ⇑(U b) =ᵐ[BallMeasure] firstJet b.val) :
    Set.range U = {z : JetL2 | ∃ b ∈ S, ⇑z =ᵐ[BallMeasure] firstJet b} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨b, rfl⟩
    exact ⟨b.val, b.property, hRep b⟩
  · rintro z ⟨b, hb, hz⟩
    let c : ↥S := ⟨b, hb⟩
    refine ⟨c, ?_⟩
    apply Lp.ext
    exact (hRep c).trans hz.symm

private theorem residualJet {b c : Space → Space} {z w : JetL2}
    (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c)
    (hz : ⇑z =ᵐ[BallMeasure] firstJet b)
    (hw : ⇑w =ᵐ[BallMeasure] firstJet c) :
    ⇑(z - w) =ᵐ[BallMeasure] firstJet (fun p => b p - c p) := by
  filter_upwards [Lp.coeFn_sub z w, hz, hw] with p hp hbp hcp
  have hb' := (hb.differentiable (by simp) p).hasFDerivAt
  have hc' := (hc.differentiable (by simp) p).hasFDerivAt
  have hSub :
      fderiv ℝ (fun q => b q - c q) p = fderiv ℝ b p - fderiv ℝ c p :=
    (hb'.sub hc').fderiv
  calc
    (z - w) p = z p - w p := hp
    _ = firstJet b p - firstJet c p := by rw [hbp, hcp]
    _ = firstJet (fun q => b q - c q) p := by
      apply PiLp.ext
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · let v : Space := EuclideanSpace.single j (1 : ℝ)
        change fderiv ℝ b p v - fderiv ℝ c p v =
          fderiv ℝ (fun q => b q - c q) p v
        rw [hSub, sub_apply]

-- Represent the differential by its true Euclidean Riesz vector at every
-- point. The resulting function belongs to L² on the open ball by compactness
-- of the closed ball. This avoids differentiating a limit representative.
private theorem weakTestContinuous (R : JetL2 →L[ℝ] JetL2)
    (u : Space → ℝ) (hu : ContDiff ℝ ∞ u) :
    Continuous (fun z : JetL2 =>
      ∫ p, fderiv ℝ u p (z p 0 - (R z) p 0) ∂BallMeasure) := by
  let g : Space → Space := fun p => (InnerProductSpace.toDual ℝ Space).symm (fderiv ℝ u p)
  have hgc : Continuous g :=
    (InnerProductSpace.toDual ℝ Space).symm.continuous.comp
      (hu.continuous_fderiv (by simp))
  have hgm : MemLp g 2 BallMeasure := by
    refine (memLp_two_iff_integrable_sq_norm hgc.aestronglyMeasurable).2 ?_
    exact ((hgc.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Space) 1)).mono_set Metric.ball_subset_closedBall
  let a : Lp Space 2 BallMeasure := hgm.toLp g
  let value : Jet →L[ℝ] Space := PiLp.proj 2 (fun _ : Fin 4 => Space) 0
  let Q : JetL2 →L[ℝ] Lp Space 2 BallMeasure := value.compLpL 2 BallMeasure
  have hQ (z : JetL2) : ⇑(Q z) =ᵐ[BallMeasure] (fun p => z p 0) :=
    value.coeFn_compLpL z
  have hFormula (z : JetL2) :
      (∫ p, fderiv ℝ u p (z p 0 - (R z) p 0) ∂BallMeasure) =
        ⟪a, Q z - Q (R z)⟫_ℝ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hgm.coeFn_toLp, Lp.coeFn_sub (Q z) (Q (R z)), hQ z, hQ (R z)]
      with p hgp hp hz hrz
    have ha : a p = g p := hgp
    have hp' : (Q z - Q (R z)) p = Q z p - Q (R z) p := hp
    change fderiv ℝ u p (z p 0 - (R z) p 0) = ⟪a p, (Q z - Q (R z)) p⟫_ℝ
    rw [ha, hp', hz, hrz]
    exact InnerProductSpace.toDual_symm_apply.symm
  have hPair : Continuous (fun z : JetL2 => ⟪a, Q z - Q (R z)⟫_ℝ) :=
    continuous_const.inner (Q.continuous.sub (Q.continuous.comp R.continuous))
  exact hPair.congr (fun z => (hFormula z).symm)

-- Close the zero set separately for each smooth test. At polynomial inputs
-- the equality of the integrands is only needed almost everywhere.
private theorem extendTests {Idx : Type} (U L : Idx → JetL2)
    (R : JetL2 →L[ℝ] JetL2) (b c : Idx → Space → Space)
    (hU : ∀ i, ⇑(U i) =ᵐ[BallMeasure] firstJet (b i))
    (hL : ∀ i, ⇑(L i) =ᵐ[BallMeasure] firstJet (c i))
    (hR : ∀ i, R (U i) = L i)
    (hTest : ∀ i, ∀ u : Space → ℝ, ContDiff ℝ ∞ u →
      (∫ p, fderiv ℝ u p (b i p - c i p) ∂BallMeasure) = 0) :
    ∀ z ∈ closure (Set.range U), ∀ u : Space → ℝ, ContDiff ℝ ∞ u →
      (∫ p, fderiv ℝ u p (z p 0 - (R z) p 0) ∂BallMeasure) = 0 := by
  intro z hz u hu
  let F : JetL2 → ℝ :=
    fun w => ∫ p, fderiv ℝ u p (w p 0 - (R w) p 0) ∂BallMeasure
  have hClosed : IsClosed {w : JetL2 | F w = 0} :=
    isClosed_eq (weakTestContinuous R u hu) continuous_const
  have hRange : Set.range U ⊆ {w : JetL2 | F w = 0} := by
    rintro _ ⟨i, rfl⟩
    change (∫ p, fderiv ℝ u p (U i p 0 - R (U i) p 0) ∂BallMeasure) = 0
    rw [hR i]
    refine Eq.trans ?_ (hTest i u hu)
    apply integral_congr_ae
    filter_upwards [hU i, hL i] with p hp hq
    have hv : U i p 0 = b i p := congrArg (fun v : Jet => v 0) hp
    have hw : L i p 0 = c i p := congrArg (fun v : Jet => v 0) hq
    exact congrArg (fderiv ℝ u p) (congrArg₂ (· - ·) hv hw)
  exact closure_minimal hRange hClosed hz

theorem the_actual_polynomial_graph_fixes_its_dense_gradient_space_and_all_weak_neumann_tests_on_the_completion :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let div := fun (G : E → E) (p : E) =>
      ∑ i, ⟪e i, fderiv ℝ G p (e i)⟫_ℝ
    let B := Metric.ball (0 : E) 1
    let d := fun (i : Fin 3) (f : E → ℝ) (p : E) => fderiv ℝ f p (e i)
    let grad := fun (f : E → ℝ) (p : E) =>
      (WithLp.toLp 2 (fun i : Fin 3 => d i f p) : E)
    let P : ℕ → Submodule ℝ (E → ℝ) :=
      Nat.rec (motive := fun _ => Submodule ℝ (E → ℝ)) (Submodule.span ℝ ({1} : Set (E → ℝ)))
        (fun _ W => W ⊔ ⨆ i : Fin 3, W.map (LinearMap.mul ℝ (E → ℝ) (fun x : E => x i)))
    let S := {b : E → E | ∃ n : ℕ, ∀ i, (fun p => b p i) ∈ P (n+1)}
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let jet := fun (b : E → E) (p : E) =>
      (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
        (b p) (fun i => fderiv ℝ b p (e i))) : V)
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let A := {z : H | ∃ b ∈ S, ⇑z =ᵐ[μ] jet b}
    ∀ (T : ↥S → (E → ℝ)) (U L : ↥S → H) (R : H →L[ℝ] H),
      (∀ b : ↥S, let f := T b
        let a := fun p => b.val p - grad f p
        ContDiff ℝ ∞ b.val ∧ ContDiff ℝ ∞ f ∧ (∃ n, f ∈ P n) ∧
        ContDiff ℝ ∞ (grad f) ∧ ContDiff ℝ ∞ a ∧
        (∀ p ∈ Metric.closedBall (0 : E) 1, div a p = 0) ∧
        (∀ p : E, ‖p‖ = 1 → ⟪p, a p⟫_ℝ = 0) ∧
        (⇑(U b) =ᵐ[μ] jet b.val) ∧ (⇑(L b) =ᵐ[μ] jet (grad f))) →
      (∀ b c : ↥S, ∀ t : ℝ, ∃ d : ↥S, d.val = (fun p => b.val p + t • c.val p) ∧
        U d = U b + t • U c ∧ L d = L b + t • L c) →
      (∀ b : ↥S, ∃ c : ↥S, c.val = grad (T b) ∧ U c = L b ∧ L c = L b) →
      (∀ b : ↥S, ∀ u : E → ℝ, ContDiff ℝ ∞ u →
        (∫ p in B, fderiv ℝ u p (b.val p - grad (T b) p)) = 0) →
      (∀ b, R (U b) = L b) →
      ∃ W G : Submodule ℝ H, (W : Set H) = Set.range U ∧ (G : Set H) = Set.range L ∧
      G ≤ W ∧ (W : Set H) = A ∧
      (∀ z ∈ W, ∃ b : E → E, ContDiff ℝ 1 b ∧ (⇑z =ᵐ[μ] jet b)) ∧
      (∀ z ∈ G, ∃ u : E → ℝ, ContDiff ℝ 2 u ∧ (⇑z =ᵐ[μ] jet (grad u))) ∧
      (∀ z ∈ W, ∃ a : E → E, ContDiff ℝ 2 a ∧
        (∀ p ∈ B, ∑ i, ⟪e i, fderiv ℝ a p (e i)⟫_ℝ = 0) ∧
        (∀ p, ‖p‖ = 1 → ⟪p, a p⟫_ℝ = 0) ∧ (⇑(z - R z) =ᵐ[μ] jet a)) ∧
      (∀ z ∈ closure (W : Set H), ∀ u : E → ℝ, ContDiff ℝ ∞ u →
        (∫ p, fderiv ℝ u p (z p 0 - (R z) p 0) ∂μ) = 0) := by
  intro E e div B d grad P S V jet μ H A T U L R hRep hLin hFix hTest hR
  have hS : Nonempty ↥S := by
    refine ⟨⟨fun _ => 0, ⟨0, ?_⟩⟩⟩
    intro i
    have h0 : (fun _ : E => (0 : E) i) = 0 := by
      funext p
      rw [PiLp.zero_apply, Pi.zero_apply]
    change (fun _ : E => (0 : E) i) ∈ P (0 + 1)
    rw [h0]
    exact Submodule.zero_mem _
  obtain ⟨W, G, hW, hG, hGW⟩ := graphRanges hS U L
    (by
      intro x y t
      obtain ⟨w, _, hUw, hLw⟩ := hLin x y t
      exact ⟨w, hUw, hLw⟩)
    (by
      intro x
      obtain ⟨y, _, hUy, _⟩ := hFix x
      exact ⟨y, hUy⟩)
  have hU (b : ↥S) : ⇑(U b) =ᵐ[μ] jet b.val :=
    (hRep b).2.2.2.2.2.2.2.1
  have hL (b : ↥S) : ⇑(L b) =ᵐ[μ] jet (grad (T b)) :=
    (hRep b).2.2.2.2.2.2.2.2
  refine ⟨W, G, hW, hG, hGW, ?_, ?_, ?_, ?_, ?_⟩
  · exact hW.trans (identifyJetRange S U hU)
  · intro z hz
    change z ∈ (W : Set H) at hz
    rw [hW] at hz
    obtain ⟨b, rfl⟩ := hz
    exact ⟨b.val, (hRep b).1.of_le (by simp), hU b⟩
  · intro z hz
    change z ∈ (G : Set H) at hz
    rw [hG] at hz
    obtain ⟨b, rfl⟩ := hz
    exact ⟨T b, (hRep b).2.1.of_le (by simp), hL b⟩
  · intro z hz
    change z ∈ (W : Set H) at hz
    rw [hW] at hz
    obtain ⟨b, rfl⟩ := hz
    obtain ⟨hb, _, _, hg, ha, hDiv, hNormal, _, _⟩ := hRep b
    refine ⟨fun p => b.val p - grad (T b) p, ha.of_le (by simp),
      fun p hp => hDiv p (Metric.ball_subset_closedBall hp), hNormal, ?_⟩
    rw [hR b]
    exact residualJet hb hg (hU b) (hL b)
  · rw [hW]
    exact extendTests U L R (fun b => b.val) (fun b => grad (T b)) hU hL hR hTest

end KnotHolonomy.ProofExecution20261113.TheTruePolynomialProjectionGraphGivesTwoLinearJetSpacesAndAllWeakBoundaryTests
