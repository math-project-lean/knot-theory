import KnotHolonomy.ProofExecution20261113.OriginalOneBufferServesAllTheActualEndPathsWithTheirDifferentEndpointCharts
import KnotHolonomy.ProofExecution20261113.OriginalOneFixedTransportFormulaIsTheActualWeightedAtomInEveryMovingFrame
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open scoped Classical
set_option synthInstance.maxHeartbeats 1400000
set_option maxRecDepth 45000
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false
open OriginalEachTimeCoverOfAParameterizedPathHasOneBufferedSubdivisionAndSmoothRescalings
set_option maxHeartbeats 159000000
set_option maxRecDepth 63000
set_option synthInstance.maxHeartbeats 1800000
set_option maxHeartbeats 330000000
set_option maxRecDepth 95000
set_option synthInstance.maxHeartbeats 3000000
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotComplement (Complement complementOpen)
open B2900ActualCommonArcTransport
open OriginalOneFixedTransportFormulaIsTheActualWeightedAtomInEveryMovingFrame OriginalOneBufferServesAllTheActualEndPathsWithTheirDifferentEndpointCharts
open private endSlice sliceParameter slice_off_axis from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions
open private openEndImmersion from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedOpenEndsHaveTheirActualInverseTangents
attribute [local instance] LieRing.ofAssociativeRing
set_option maxHeartbeats 705000000
set_option maxRecDepth 144000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 5600

namespace KnotHolonomy.ProofExecution20261113.OriginalEachActualGradientSheetHasOneCommonTimeSubdivisionInTheCorrectOpenEnd

universe u

private theorem timeInside {n : ℕ} (u : Option (Fin n)) (s δ : ℝ)
    (hδ : 0 < δ) (hδ4 : δ ≤ 1/4)
    (h : Option.elim u (|s| < δ) (fun _ => s ∈ Ioo (0:ℝ) 1)) :
    s ∈ Ioo (-δ) 1 := by
  cases u with
  | none =>
    change |s| < δ at h
    obtain ⟨hl, hr⟩ := abs_lt.mp h
    exact ⟨hl, hr.trans (by linarith)⟩
  | some i =>
    change s ∈ Ioo (0:ℝ) 1 at h
    exact ⟨(neg_lt_zero.mpr hδ).trans h.1, h.2⟩

private theorem variableSlice
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (side : Bool)
    (V : Set (Model 4 × ℝ))
    (r : Model 4 × ℝ → Completion.PositiveTime)
    (p : Model 4 × ℝ → Complement (ASDGeometry.endKnot (K := Knot) side))
    (hr : ContMDiffOn 𝓘(ℝ, Model 4 × ℝ) 𝓘(ℝ,ℝ) ∞ r V)
    (hp : ContMDiffOn 𝓘(ℝ, Model 4 × ℝ) (𝓡 3) ∞ p V) :
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiffOn 𝓘(ℝ, Model 4 × ℝ) (𝓡 4) ∞
      (fun x => endSlice S.completion side (r x) (p x)) V := by
  let _ := S.completion.ambientT2
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  have hv := (contMDiff_subtype_val (I := 𝓡 3)
    (U := complementOpen (ASDGeometry.endKnot (K := Knot) side)) (n := ∞)).comp_contMDiffOn hp
  have hs : ContMDiffOn 𝓘(ℝ, Model 4 × ℝ) Completion.ambientEndModel ∞
      (fun x => sliceParameter (K := Knot) side (r x) (p x)) V := hv.prodMk hr
  have h := (openEndImmersion S.completion side).contMDiff.comp_contMDiffOn hs
  intro x hx
  apply (ContMDiffWithinAt.subtypeVal_comp_iff S.completion.complementOpen _ V x).mp
  exact h x hx

theorem each_fixed_gradient_sheet_has_a_single_buffer_for_its_periods_and_its_signed_open_path_on_the_true_end :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (side : Bool),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let K := ASDGeometry.endKnot (K := Knot) side
    let Z₀ := Complement K
    let loc := endSlice S.completion side
    (ν : ℝ) ≠ 0 → ∀ (G : IntrinsicGenerator K)
      (R : ℝ), 0 < R → R < 1 → ContDiff ℝ ∞ G.disk_density.density →
      (∀ z : ℂ, R ≤ ‖z‖ → G.disk_density.density z = 0) →
    let I := Option (Fin G.arity)
    let slot := fun (u : I) => u.getD ⟨0,G.arity_pos⟩
    let I₀ := Icc (0 : ℝ) 1
    let path := fun (i : Fin G.arity) (z : ℂ) (a t : ℝ) => G.tori.q i (a * t, z)
    let launch := fun (i : Fin G.arity) (z : ℂ) (a : ℝ) (A : SmoothConnection K) (J : Matrix2) =>
      ∃ U : ℝ → Matrix2, U 0 = 1 ∧ U 1 = J ∧
        ∀ t ∈ I₀, U t ∈ SU2 ∧ HasDerivWithinAt U
          (-(A.val (path i z a t) (realCurveTangent (𝓡 3) (path i z a) t) * U t)) I₀ t
    ∃ (δ : ℝ) (m : I → ℕ)
      (H : ∀ u, Fin (m u) → OpenPartialHomeomorph (ℝ × ℂ) (Complement K))
      (b : ∀ u, Fin (m u) → Complement K → ℝ)
      (Φ : I → (Fin G.arity → Matrix2) → Matrix2)
      (d : I → Fin 3 → ℝ × ℂ → ℝ),
      0 < δ ∧ δ < G.tori.eta ∧ δ ≤ 1/4 ∧
      (∀ (u : I) j, let a := G.tori.q (slot u)
        (H u j).source ⊆ {x : ℝ × ℂ | ‖x.2‖ < 1} ∧
        EqOn (H u j) a (H u j).source ∧
        ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ (H u j).symm (H u j).target ∧
        (∀ p ∈ (H u j).target, a ((H u j).symm p) = p) ∧
        ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ (b u j) ∧ HasCompactSupport (b u j) ∧
        tsupport (b u j) ⊆ (H u j).target ∧
        ∀ p ∈ tsupport (b u j), let x := (H u j).symm p
          ‖x.2‖ ≤ R ∧ Option.elim u (|x.1| < δ) (fun _ => x.1 ∈ Ioo (0:ℝ) 1)) ∧
      (∀ u, ContDiff ℝ ∞ (Φ u) ∧ (∀ Q, Φ u Q ∈ su2) ∧
        ∀ k, ContDiffOn ℝ ∞ (d u k) ((Set.univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1)) ∧
    ((∀ (i : Fin G.arity) (z : ℂ) (hz : ‖z‖ ≤ 1) (a : ℝ),
      ContMDiff 𝓘(ℝ,ℝ) (𝓡 3) ∞ (path i z a) ∧
      path i z a 0 = G.tori.q ⟨0,G.arity_pos⟩ (0,z) ∧
      path i z a 1 = G.tori.q i (a,z) ∧
      path i z 1 1 = G.tori.q ⟨0,G.arity_pos⟩ (0,z) ∧
      ∀ A : SmoothConnection K,
        launch i z 1 A (intrinsicHolonomyTuple G A z hz i : Matrix2) ∧
        (a ∈ Icc (-δ) 1 → launch i z a A (nativeSlotSeamTransport G A z hz δ i a))) ∧
    ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      (O : Set X) (a : X → ℝ) (z : X → ℂ),
      ContDiffOn ℝ ∞ a O → ContDiffOn ℝ ∞ z O → (∀ x ∈ O, ‖z x‖ < 1) →
      ∀ i, ContMDiffOn 𝓘(ℝ,X × ℝ) (𝓡 3) ∞
        (fun h => path i (z h.1) (a h.1) h.2) (O ×ˢ Set.univ)) ∧
    (∀ (P : WeightedFamily K) (i₀ : ℕ), P.generator i₀ = G →
        ∀ (V : SmoothGradientOutput ν P) (A : SmoothConnection K)
          (p : Complement K) (g : SU2) (k : Fin 3),
        let Y := V.gradient (lp.single 1 i₀ (P.weight i₀)) A
        (g : Matrix2) * Y.val p (patchedConeFrame K (ν:ℝ) 1 p k) * (g : Matrix2)ᴴ =
          ∑ u : I, ∑ j, let x := (H u j).symm p
            if hz : ‖x.2‖ < 1 then
              let U := nativeSlotSeamTransport G A x.2 hz.le δ (slot u) x.1
              let J := (g : Matrix2) * U
              b u j p • d u k x • Φ u (fun i =>
                J * (intrinsicHolonomyTuple G A x.2 hz.le i : Matrix2) * Jᴴ)
            else 0) ∧
      ∀ {J : Type u} (O : J → Set (P S)), (∀ j, IsOpen (O j)) →
      (∀ (s : Completion.PositiveTime) y, ∃ j, loc s y ∈ O j) →
      ∀ (u : I) (j : Fin (m u)) (e : J) (a : Model 4) (D : Set (Model 4))
        (r : Model 4 → Completion.PositiveTime) (y : Model 4 → Z₀),
      IsOpen D → a ∈ D → ContMDiffOn 𝓘(ℝ, Model 4) 𝓘(ℝ,ℝ) ∞ r D →
      ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 3) ∞ y D →
      loc (r a) (y a) ∈ O e → y a ∈ tsupport (b u j) →
      let X := (H u j).symm ∘ y
      let z := fun x => (X x).2
      let index := fun v : I => v.getD (slot u)
      let len := fun (v : I) x => Option.elim v (X x).1 (fun _ => (1:ℝ))
      let β := fun v x => path (index v) (z x) (len v x)
      let γ := fun v x t => loc (r x) (β v x t)
      let base := fun x => loc (r x) (G.tori.q ⟨0,G.arity_pos⟩ (0,z x))
      ∃ (W : Set (Model 4)) (b₀ : J),
        IsOpen W ∧ a ∈ W ∧ W ⊆ D ∧
        ContDiffOn ℝ ∞ X W ∧ ContDiffOn ℝ ∞ (b u j ∘ y) W ∧
        (∀ k, ContDiffOn ℝ ∞ (d u k ∘ X) W) ∧
        (∀ x ∈ W, ‖z x‖ < 1 ∧ (X x).1 ∈ Ioo (-δ) 1 ∧
          γ none x 1 = loc (r x) (y x) ∧
          (∀ v, γ v x 0 = base x ∧ ContMDiff 𝓘(ℝ,ℝ) (𝓡 3) ∞ (β v x)) ∧
          ∀ i, γ (some i) x 1 = base x) ∧
      let b₁ := fun _ : I => b₀
      let e₁ := fun v : I => Option.elim v e (fun _ => b₀)
    ∃ d : ℝ,
      let K := Metric.closedBall a (2*d)
      0 < d ∧ K ⊆ W ∧
      (∀ x ∈ Metric.closedBall a d, ∀ h : Model 4, ‖h‖ ≤ d → x+h ∈ K) ∧
      ∀ k, let path := γ k
      ∃ (N : ℕ) (t : ℕ → ℝ) (i : ℕ → J)
        (Z : ℕ → Set (Model 4 × ℝ)) (Ω : ℕ → Set (Model 4)),
        let speed := fun j => t (j+1) - t j
        let s := fun (j : ℕ) (r : ℝ) => t j + r * speed j
        let q := fun j (y : Model 4 × ℝ) => path y.1 (s j y.2)
        let left := fun j => Nat.casesOn j (b₁ k) i
        let right := fun j => if j ≤ N then i j else e₁ k
        let joint := fun j x => path x (t j)
        t 0 = 0 ∧ t (N+1) = 1 ∧
        (∀ j ≤ N, 0 ≤ speed j ∧ speed j ≤ 1 ∧ s j 0 = t j ∧ s j 1 = t (j+1) ∧
          MapsTo (s j) I₀ I₀ ∧ (∀ r, HasDerivAt (s j) (speed j) r)) ∧
        (∀ j ≤ N, IsOpen (Z j) ∧ K ×ˢ I₀ ⊆ Z j ∧
          ContMDiffOn 𝓘(ℝ, Model 4 × ℝ) (𝓡 4) ∞ (q j) (Z j) ∧ MapsTo (q j) (Z j) (O (i j))) ∧
        (∀ j ≤ N+1, IsOpen (Ω j) ∧ K ⊆ Ω j ∧
          ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ (joint j) (Ω j) ∧
          MapsTo (joint j) (Ω j) (O (left j)) ∧ MapsTo (joint j) (Ω j) (O (right j))) := by
  intro Knot disk ν omega S side K Z₀ loc hν G R hR hR1 hρ hρ0 I slot I₀ path launch
  let _ := S.completion.ambientT2
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  obtain ⟨δ, m, H, b, Φ, d, hδ, hη, hδ4, hsheets, hread, hpaths, hatom⟩ :=
    the_true_weighted_atom_is_a_smooth_finite_readout_of_signed_paths_and_whole_periods
      ν hν G R hR hR1 hρ hρ0
  refine ⟨δ, m, H, b, Φ, d, hδ, hη, hδ4, hsheets, hread, hpaths, hatom, ?_⟩
  intro J O hO hc u j e a D r y hD ha hr hy he hs X z index len β γ base
  obtain ⟨hsrc, _, hinv, hq, hb, _, htarget, hsupport⟩ := hsheets u j
  let C := D ∩ y ⁻¹' (H u j).target
  have hC : IsOpen C := hy.continuousOn.isOpen_inter_preimage hD (H u j).open_target
  have haC : a ∈ C := ⟨ha, htarget hs⟩
  have hCD : C ⊆ D := fun _ hx => hx.1
  have hyC : MapsTo y C (H u j).target := fun _ hx => hx.2
  have hX : ContDiffOn ℝ ∞ X C := (hinv.comp (hy.mono hCD) hyC).contDiffOn
  let W := C ∩ (fun x => (X x).1) ⁻¹' Ioo (-δ) 1
  have hW : IsOpen W := hX.fst.continuousOn.isOpen_inter_preimage hC isOpen_Ioo
  have haW : a ∈ W :=
    ⟨haC, timeInside u (X a).1 δ hδ hδ4 (hsupport (y a) hs).2⟩
  have hWC : W ⊆ C := fun _ hx => hx.1
  have hWD := hWC.trans hCD
  have hXW := hX.mono hWC
  have hz : ∀ x ∈ W, ‖z x‖ < 1 := fun x hx =>
    hsrc ((H u j).map_target (hyC (hWC hx)))
  have hw : ContDiffOn ℝ ∞ (b u j ∘ y) W :=
    (hb.comp_contMDiffOn (hy.mono hWD)).contDiffOn
  have hd : ∀ k, ContDiffOn ℝ ∞ (d u k ∘ X) W := by
    intro k
    apply ((hread u).2.2 k).comp hXW
    intro x hx
    exact ⟨mem_univ _, Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hz x hx)⟩
  have hpref : ∀ x ∈ W, γ none x 1 = loc (r x) (y x) := by
    intro x hx
    have h1 := (hpaths.1 (slot u) (z x) (hz x hx).le (X x).1).2.2.1
    exact congrArg (loc (r x)) (h1.trans (hq (y x) (hyC (hWC hx))))
  have hstart : ∀ x ∈ W, ∀ v, γ v x 0 = base x ∧
      ContMDiff 𝓘(ℝ,ℝ) (𝓡 3) ∞ (β v x) := by
    intro x hx v
    have h := hpaths.1 (index v) (z x) (hz x hx).le (len v x)
    exact ⟨congrArg (loc (r x)) h.2.1, h.1⟩
  have hperiod : ∀ x ∈ W, ∀ i, γ (some i) x 1 = base x := by
    intro x hx i
    exact congrArg (loc (r x)) (hpaths.1 i (z x) (hz x hx).le 1).2.2.2.1
  obtain ⟨b₀, hb₀⟩ := hc (r a) (G.tori.q ⟨0,G.arity_pos⟩ (0,z a))
  have hbase : base a ∈ O b₀ := hb₀
  refine ⟨W, b₀, hW, haW, hWD, hXW, hw, hd, ?_, ?_⟩
  · intro x hx
    exact ⟨hz x hx, hx.2, hpref x hx, hstart x hx, hperiod x hx⟩
  intro b₁ e₁
  have hγ : ∀ v, ContMDiffOn 𝓘(ℝ, Model 4 × ℝ) (𝓡 4) ∞
      (fun t => γ v t.1 t.2) (W ×ˢ Set.univ) := by
    intro v
    have hlen : ContDiffOn ℝ ∞ (len v) W := by
      cases v with
      | none => exact hXW.fst
      | some i => exact contDiffOn_const
    have hβ := hpaths.2 W (len v) z hlen hXW.snd hz (index v)
    have hfst : ContMDiffOn 𝓘(ℝ, Model 4 × ℝ) 𝓘(ℝ, Model 4) ∞
        Prod.fst (W ×ˢ (Set.univ : Set ℝ)) := contDiffOn_fst.contMDiffOn
    have hrt := hr.comp hfst (fun _ ht => hWD ht.1)
    exact variableSlice S side (W ×ˢ Set.univ) (fun t => r t.1)
      (fun t => β v t.1 t.2) hrt hβ
  refine one_buffer_serves_the_full_periods_and_the_signed_prefix_with_arbitrary_endpoint_charts
    S O b₁ e₁ a W γ hW haW hO hγ ?_ ?_
  · intro v t _
    exact hc (r a) (β v a t)
  · intro v
    refine ⟨?_, ?_⟩
    · rw [(hstart a haW v).1]
      exact hbase
    · cases v with
      | none =>
        rw [hpref a haW]
        exact he
      | some i =>
        rw [hperiod a haW i]
        exact hbase

end KnotHolonomy.ProofExecution20261113.OriginalEachActualGradientSheetHasOneCommonTimeSubdivisionInTheCorrectOpenEnd
