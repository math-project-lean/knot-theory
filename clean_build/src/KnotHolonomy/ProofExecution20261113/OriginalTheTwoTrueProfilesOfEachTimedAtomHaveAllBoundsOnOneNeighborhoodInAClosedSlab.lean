import KnotHolonomy.ProofExecution20261113.OriginalOneCorrectedEndAtlasRecoversEverySignedOrPeriodicLaunchAtBothOrders
import KnotHolonomy.ProofExecution20261113.OriginalEachActualGradientSheetHasOneCommonTimeSubdivisionInTheCorrectOpenEnd
import KnotHolonomy.ProofExecution20261113.OriginalOneNeighborhoodAndOneBoundForAllTheFinitePiecesOfTheTwoActualTimeProfiles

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
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.BoundaryTransport
open B2853ActualLoopImageCutoffs
set_option maxHeartbeats 261000000
set_option maxRecDepth 77000
set_option synthInstance.maxHeartbeats 3100000
open KnotHolonomy.Dots.Development.GaugeGeometry
open OriginalTheActualGaugeVelocityOnACompactParameterSetIsReadByTheIdenticalCutColumnLimitInEveryLift
set_option maxHeartbeats 331000000
set_option maxRecDepth 97000
set_option maxHeartbeats 530000000
set_option maxRecDepth 108000
set_option synthInstance.maxHeartbeats 3900000
open OriginalTheSameMovingChartVelocityInAnEndFrameHasOneIntrinsicLimitAtEveryJoint
open private time_direction_is_scaled_path_velocity restrict_gauge_to_time
  from KnotHolonomy.ProofExecution20261113.OriginalTimeRescalingOnThePhysicalPathReadsTheUnscaledCutColumnAtEveryActualApproximation
set_option maxHeartbeats 595000000
set_option maxRecDepth 124000
open OriginalBothOrderBoundsForOneTrueOpenPathWithDifferentEndpointCharts OriginalOneEndPatchSuppliesAllRescaledStripsAndBothSidesOfEachActualJoint
set_option maxHeartbeats 829000000
set_option maxRecDepth 163000
set_option synthInstance.maxHeartbeats 5600000
set_option synthInstance.maxSize 6400
open OriginalTheTrueSpatialTransportHasOneCommonPhysicalCoefficientOnTheWholeOpenCollar OriginalAllOrdersFollowOnTheSameActualEndPathWithTwoDifferentEndpointCharts
open KnotHolonomy.Family.KnotComplement (Complement)
open KnotHolonomy.FullContracts20261013.CobordismPerturbations (EndRestrictionOutput)
open private restrictedFrame complementFrameDomain from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
open private endSlice from KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions
set_option maxHeartbeats 892000000
set_option synthInstance.maxHeartbeats 6300000
set_option synthInstance.maxSize 7100
set_option maxRecDepth 163000
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.SphereIntegration
open B2900ActualCommonArcTransport
open OriginalOneCorrectedEndAtlasRecoversEverySignedOrPeriodicLaunchAtBothOrders OriginalEachActualGradientSheetHasOneCommonTimeSubdivisionInTheCorrectOpenEnd OriginalOneNeighborhoodAndOneBoundForAllTheFinitePiecesOfTheTwoActualTimeProfiles
open scoped Classical
set_option maxHeartbeats 893000000
set_option maxRecDepth 164000
set_option synthInstance.maxHeartbeats 6800000
set_option synthInstance.maxSize 7300

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTwoTrueProfilesOfEachTimedAtomHaveAllBoundsOnOneNeighborhoodInAClosedSlab

universe u

private theorem collect_pieces {I F : Type} [Fintype I]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (count : I → ℕ)
    (J : Matrix2 →L[ℝ] F) (w u : Bool → ℝ) (b : Fin 3 → ℝ)
    (M : Fin 3 → Matrix2) (T : Fin 3 → ∀ s, Fin (count s) → Matrix2)
    (hM : ∀ k, M k = ∑ s, ∑ j, T k s j) :
    (w false * u false + w true * u true) • J (∑ k, b k • M k) =
      ∑ i : Bool × Fin 3 × (Σ s, Fin (count s)),
        u i.1 • w i.1 • J (b i.2.1 • T i.2.1 i.2.2.1 i.2.2.2) := by
  have hw : w false * u false + w true * u true = ∑ j, u j * w j := by
    rw [Fintype.sum_bool]
    ring
  rw [hw, Finset.sum_smul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul, Fintype.sum_prod_type]
  simp only [hM, Finset.smul_sum, map_sum, Fintype.sum_sigma]

private theorem base_unit (g : SU2) : (g : Matrix2)ᴴ * (g : Matrix2) = 1 :=
  congrArg (fun x : SU2 => (x : Matrix2)) (inv_mul_cancel g)

theorem every_true_singleton_in_the_common_corrected_frames_has_one_joint_low_and_translated_estimate :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (side : Bool),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    let Z := Complement (ASDGeometry.endKnot (K := Knot) side)
    let loc := endSlice S.completion side
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let U := {p : P S | ∃ r : Completion.PositiveTime, ∃ x : Z, p = endSlice S.completion side r x}
    let cut := fun (a : P S) (χ : P S → ℝ) (p : P S) =>
      p ∈ complementFrameDomain E a ∧
      (∀ j, ASDConfiguration.SmoothSection E (cutColumn E a χ j)) ∧
      χ =ᶠ[𝓝 p] (fun _ => 1)
    ∃ T₀ : P S → P S → Matrix2,
      (∀ p : P S, ∃ (a : P S) (χ : P S → ℝ), cut a χ p) ∧
      (∀ p ∈ U, ∀ a, T₀ a p ∈ SU2 ∧
        ∀ w, op (T₀ a p) (restrictedFrame E a p w) = ASDReference.endCoefficient E side p w) ∧
    ∀ {Λ : Type u} {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H],
    ∀ (X : Λ → Atom S) (θ : Λ → P S → ℝ),
    ∀ (c : Λ → P S) (D V : Λ → Set (Model 4)) (D₀ : Λ → ℝ)
      (Y : Λ → Model 4 → Model 4)
      (P₀ : Λ → Model 4 × H → Model 4 →L[ℝ] Matrix2),
    let χ := fun j => extChartAt (𝓡 4) (c j)
    let O := fun j => (χ j).source ∩ (χ j) ⁻¹' D j
    (∀ j, IsOpen (D j) ∧ D j ⊆ (χ j).target ∧ 0 ≤ D₀ j ∧ MapsTo (Y j) (D j) (V j) ∧
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        (U : Set F) (φ : F → Model 4), IsOpen U → ContDiffOn ℝ ∞ φ U → MapsTo φ U (D j) →
        ContDiffOn ℝ ∞ (Y j ∘ φ) U ∧
        ContDiffOn ℝ ∞ (fun w : F × H =>
          (P₀ j (φ w.1, w.2)).comp (fderiv ℝ φ w.1)) (U ×ˢ Set.univ)) →
    (∀ j, ∀ p ∈ O j, p ∈ U ∧ cut (X j).frameChart (θ j) p) →
    ∀ (p : ℝ), 0 < p → p ≤ 1 →
    ∀ (a : Λ → ℕ → Model 4 → H) (nextStep lastStep : Prop),
      let control := fun (L : ℝ) (W : Set (Model 4)) (a : Model 4 → H) =>
        (∀ x ∈ W, ‖a x‖ ≤ L) ∧
        (∀ x ∈ W, ∀ y ∈ W, ‖a x - a y‖ ≤ L * dist x y ^ p) ∧
        (nextStep →
          (∀ x ∈ W, HasFDerivAt a (fderiv ℝ a x) x ∧ ‖fderiv ℝ a x‖ ≤ L) ∧
          ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ a x - fderiv ℝ a y‖ ≤ L * dist x y ^ p)
      (∀ j (U : Set (Model 4)), IsCompact U → U ⊆ V j →
        ∀ᶠ L : ℝ in atTop, ∀ n, control L U (a j n)) →
    let controlled := fun {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
        (L : ℝ) (W : Set (Model 4)) (p : ℝ) (a : Model 4 → J) =>
      (∀ x ∈ W, ‖a x‖ ≤ L) ∧
      (∀ x ∈ W, ∀ y ∈ W, ‖a x - a y‖ ≤ L * dist x y ^ p) ∧
      (∀ x ∈ W, HasFDerivAt a (fderiv ℝ a x) x ∧ ‖fderiv ℝ a x‖ ≤ L) ∧
      ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ a x - fderiv ℝ a y‖ ≤ L * dist x y ^ p
    let high := fun (L : ℝ) (W : Set (Model 4)) (a : Model 4 → H) =>
      controlled L W 1 a ∧ controlled L W (1/4) a ∧ controlled L W (1/4) (fderiv ℝ a)
    (lastStep → ∀ j (U : Set (Model 4)), IsCompact U → U ⊆ V j →
        ∀ᶠ L : ℝ in atTop, ∀ n, high L U (a j n)) →
    ∀ (g : ℕ → Λ → P S → SU2) (A : ℕ → ℕ → ASDConfiguration.SmoothSU2Connection E)
      (δ : ℕ → ℕ → ℝ) (R : ∀ m n, EndRestrictionOutput S (A m n).val.val),
    (∀ m n, 0 ≤ δ m n) → (∀ m, Tendsto (δ m) atTop (𝓝 0)) →
    (∀ m j,
      let ψ := (χ j).symm
      let G := fun w => (g m j (ψ w) : Matrix2)
      let L := fun w => P₀ j (w, a j m (Y j w))
      ∀ z ∈ D j, DifferentiableAt ℝ G z ∧
      ∀ v : Model 4,
        let u := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) ψ z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
        let F := fun n => cutColumnMatrix E (X j).frameChart (θ j) (A m n) (ψ z) u
        ∃ M : Matrix2,
          fderiv ℝ G z v = G z * M - L z v * G z ∧
          (∀ n, ‖F n - M‖ ≤ D₀ j * (∑ l : Fin 4, ‖v l‖) * δ m n) ∧
          Tendsto F atTop (𝓝 M) ∧ limUnder atTop F = M) →
    ∃ g₁ : ℕ → Λ → P S → SU2,
      (∀ m j, ∀ p ∈ O j, (g₁ m j p : Matrix2) =
        (g m j p : Matrix2) * star (T₀ (X j).frameChart p)) ∧
    ∀ (_ : lastStep → p = 1 ∧ nextStep),
    (ν : ℝ) ≠ 0 →
    ∀ (C : Set (P S)), IsClosed C → (∀ j, IsOpen (O j)) →
      (∀ q ∈ C, q ∈ U → ∃ j, q ∈ O j) →
    ∀ (e : Λ) (a₀ : Model 4) (W : Set (Model 4))
      (r : Model 4 → Completion.PositiveTime) (y : Model 4 → Z),
      IsOpen W → a₀ ∈ W → ContMDiffOn 𝓘(ℝ, Model 4) 𝓘(ℝ,ℝ) ∞ r W →
      ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 3) ∞ y W →
      (∀ x ∈ W, ∀ q : Z, loc (r x) q ∈ C) → loc (r a₀) (y a₀) ∈ O e →
    let K := ASDGeometry.endKnot (K := Knot) side
    ∀ (G : IntrinsicGenerator K) (R₀ : ℝ), 0 < R₀ → R₀ < 1 → ContDiff ℝ ∞ G.disk_density.density →
      (∀ z : ℂ, R₀ ≤ ‖z‖ → G.disk_density.density z = 0) →
    ∀ (Q : ℕ → WeightedFamily K) (i₀ : ℕ → ℕ) (grad : ∀ m, SmoothGradientOutput ν (Q m)),
      (∀ m, (Q m).generator (i₀ m) = G) →
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (J : Model 4 → Matrix2 →L[ℝ] F) (b : Fin 3 → Model 4 → ℝ)
      (w : Bool → Model 4 → ℝ) (u : Bool → ℕ → ℝ),
      ContDiffOn ℝ ∞ J W → (∀ k, ContDiffOn ℝ ∞ (b k) W) →
      (∀ j, ContDiffOn ℝ ∞ (w j) W) → (∀ j, ∀ x ∈ W, (r x).val ≤ 1 → w j x = 0) →
      (∀ j m, |u j m| ≤ 1) →
    let raw := fun m n x =>
      if hr : 1 < (r x).val then
        let B := (R m n).connection side (r x) hr
        let Y := (grad m).gradient (lp.single 1 (i₀ m) ((Q m).weight (i₀ m))) B
        let L := (g₁ m e (loc (r x) (y x)) : Matrix2)
        J x (∑ k : Fin 3, b k x • (L * Y.val (y x) (patchedConeFrame K (ν : ℝ) 1 (y x) k) * star L))
      else 0
    let entry := fun m n x =>
      (w false x * u false m + w true x * u true m) • raw m n x
    let low := fun {F₁ : Type} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
        (W : Set (Model 4)) (L : ℝ) (f : Model 4 → F₁) =>
      (∀ x ∈ W, ‖f x‖ ≤ L) ∧
      (∀ x ∈ W, ∀ y ∈ W, ‖f x - f y‖ ≤ L * dist x y ^ p) ∧
      (nextStep →
        (∀ x ∈ W, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ L) ∧
        ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * dist x y ^ p)
    let diff := fun (f : Model 4 → F) (x y h : Model 4) =>
      (f (x+h) - f x) - (f (y+h) - f y)
    let third := fun (K : Set (Model 4)) (C : ℝ) (f : Model 4 → F) =>
      ∀ x ∈ K, ∀ y ∈ K, ∀ h v : Model 4, ‖v‖ ≤ 1 →
        x+h ∈ K → y+h ∈ K → x+v ∈ K → y+v ∈ K →
        x+v+h ∈ K → y+v+h ∈ K →
        ‖diff f (x+v) (y+v) h - diff f x y h‖ ≤
          C * (‖h‖ * dist x y * ‖v‖ ^ (1/4 : ℝ))
    ∃ ρ L : ℝ, 0 < ρ ∧ 0 < L ∧ ∀ m, ∃ f : Model 4 → F,
      (∀ x ∈ Metric.ball a₀ ρ, Tendsto (fun n => entry m n x) atTop (𝓝 (f x))) ∧
      low (Metric.ball a₀ ρ) L f ∧ (lastStep → third (Metric.ball a₀ ρ) L f) := by
  intro Knot disk ν omega S side E Z loc op U cut
  let := S.completion.ambientT2
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  obtain ⟨T₀, hcut, hframe, hmain⟩ :=
    the_same_corrected_end_gauges_control_every_true_launch_including_the_inactive_range S side
  refine ⟨T₀, hcut, hframe, ?_⟩
  intro Λ H _ _ _ X θ c D V D₀ Y P₀ χ O hdata hchart p hp hp1 a nextStep lastStep
    control ha controlled high hhigh g A δ R hδ hlim hg
  obtain ⟨g₁, hcorrect, hM⟩ :=
    hmain X θ c D V D₀ Y P₀ hdata hchart p hp hp1 a nextStep lastStep ha hhigh
      g A δ R hδ hlim hg
  refine ⟨g₁, hcorrect, ?_⟩
  intro hlast hν C hC hO hcover e a₀ W r y hW ha₀ hr hy hslab he K G R₀ hR hR1
    hdens hzero Q i₀ grad hgen F _ _ J b w u hJ hb hw hoff hu raw entry low diff third
  obtain ⟨ε, count, atlas, cutD, Φ, d, hε, hη, hquarter, hatlas, hΦ, hpath, hsum, hsheet⟩ :=
    each_fixed_gradient_sheet_has_a_single_buffer_for_its_periods_and_its_signed_open_path_on_the_true_end
      S side hν G R₀ hR hR1 hdens hzero
  let I := Option (Fin G.arity)
  let slot := fun s : I => s.getD ⟨0, G.arity_pos⟩
  let ι := Bool × Fin 3 × (Σ s, Fin (count s))
  let L := fun m x => g₁ m e (loc (r x) (y x))
  let term := fun (m n : ℕ) (x : Model 4) (k : Fin 3) (s : I) (j : Fin (count s)) =>
    if ht : 1 < (r x).val then
      let B := (R m n).connection side (r x) ht
      let ξ := (atlas s j).symm (y x)
      if hz : ‖ξ.2‖ < 1 then
        let U₀ := nativeSlotSeamTransport G B ξ.2 hz.le ε (slot s) ξ.1
        let P := (L m x : Matrix2) * U₀
        cutD s j (y x) • d s k ξ • Φ s (fun i =>
          P * (intrinsicHolonomyTuple G B ξ.2 hz.le i : Matrix2) * Pᴴ)
      else (0 : Matrix2)
    else (0 : Matrix2)
  let pieces := fun (i : ι) m n x =>
    w i.1 x • J x (b i.2.1 x • term m n x i.2.1 i.2.2.1 i.2.2.2)
  have hexpand : ∀ᶠ x in 𝓝 a₀, ∀ m n, entry m n x =
      ∑ i : ι, u i.1 m • pieces i m n x := by
    refine Eventually.of_forall fun x m n => ?_
    by_cases ht : 1 < (r x).val
    · let B := (R m n).connection side (r x) ht
      let Y₀ := (grad m).gradient (lp.single 1 (i₀ m) ((Q m).weight (i₀ m))) B
      let M := fun k => (L m x : Matrix2) * Y₀.val (y x)
        (patchedConeFrame K (ν : ℝ) 1 (y x) k) * star (L m x : Matrix2)
      have hm : ∀ k, M k = ∑ s, ∑ j, term m n x k s j := by
        intro k
        simp only [term, dite_eq_left ht]
        exact hsum (Q m) (i₀ m) (hgen m) (grad m) B (y x) (L m x) k
      simp only [entry, raw, dite_eq_left ht]
      exact collect_pieces count (J x) (fun j => w j x) (fun j => u j m)
        (fun k => b k x) M (term m n x) hm
    · simp only [entry, raw, pieces, term, dite_eq_right ht, smul_zero, map_zero,
        Finset.sum_const_zero]
  refine the_same_series_entry_on_one_neighborhood_has_both_bounds_from_the_true_moving_path_limits
    p hp hp1 nextStep lastStep hlast a₀ pieces (fun i => u i.1) entry
      (fun i => hu i.1) ?_ hexpand
  rintro ⟨l, k, s, j⟩
  by_cases hsup : y a₀ ∈ tsupport (cutD s j)
  case neg =>
    have hne : y ⁻¹' (tsupport (cutD s j))ᶜ ∈ 𝓝 a₀ :=
      (hy.continuousOn.continuousAt (hW.mem_nhds ha₀)).preimage_mem_nhds
        ((isClosed_tsupport _).isOpen_compl.mem_nhds hsup)
    obtain ⟨D', hD', hopen, ha'⟩ := mem_nhds_iff.mp hne
    refine ⟨D', hopen, ha', Or.inl ?_⟩
    intro m n x hx
    have hz : cutD s j (y x) = 0 := image_eq_zero_of_notMem_tsupport (hD' hx)
    by_cases ht : 1 < (r x).val
    · by_cases hz' : ‖((atlas s j).symm (y x)).2‖ < 1
      · simp only [pieces, term, dite_eq_left ht, dite_eq_left hz', hz, zero_smul,
          smul_zero, map_zero]
      · simp only [pieces, term, dite_eq_left ht, dite_eq_right hz', smul_zero, map_zero]
    · simp only [pieces, term, dite_eq_right ht, smul_zero, map_zero]
  let O' := fun j => O j ∪ Cᶜ
  have hcov : ∀ t z, ∃ j, loc t z ∈ O' j := by
    intro t z
    by_cases h : loc t z ∈ C
    · obtain ⟨j, hj⟩ := hcover _ h ⟨t, z, rfl⟩
      exact ⟨j, Or.inl hj⟩
    · exact ⟨e, Or.inr h⟩
  obtain ⟨W', b₀, hopen, ha', hsub, hξ, hcutD, hd, hgeo, ρ, hρ, hball, hshift, hmesh⟩ :=
    hsheet O' (fun j => (hO j).union hC.isOpen_compl) hcov s j e a₀ W r y hW ha₀ hr hy
      (Or.inl he) hsup
  let ξ := (atlas s j).symm ∘ y
  let z := fun x => (ξ x).2
  let index := fun v : I => v.getD (slot s)
  let len := fun (v : I) x => Option.elim v (ξ x).1 (fun _ => (1 : ℝ))
  let β := fun v x (t : ℝ) => G.tori.q (index v) (len v x * t, z x)
  let γ := fun v x t => loc (r x) (β v x t)
  let base := fun x => loc (r x) (G.tori.q ⟨0,G.arity_pos⟩ (0,z x))
  let dst := fun v : I => Option.elim v e (fun _ => b₀)
  let K₂ := Metric.closedBall a₀ (2*ρ)
  let J₀ := Metric.ball a₀ ρ
  let I₀ := Icc (0 : ℝ) 1
  have hremove (v : I) (x : Model 4) (hx : x ∈ W') (t : ℝ) (j : Λ)
      (hj : γ v x t ∈ O' j) : γ v x t ∈ O j :=
    Or.resolve_right hj (fun hn => hn (hslab x (hsub hx) (β v x t)))
  have hrestricted (v : I) : ∃ (N : ℕ) (t : ℕ → ℝ) (i : ℕ → Λ)
          (Z : ℕ → Set (Model 4 × ℝ)) (Ω : ℕ → Set (Model 4)),
        let speed := fun j => t (j+1) - t j
        let s := fun (j : ℕ) (r : ℝ) => t j + r * speed j
        let q := fun j (y : Model 4 × ℝ) => γ v y.1 (s j y.2)
        let left := fun j => Nat.casesOn j b₀ i
        let right := fun j => if j ≤ N then i j else dst v
        let joint := fun j x => γ v x (t j)
        t 0 = 0 ∧ t (N+1) = 1 ∧
        (∀ j ≤ N, 0 ≤ speed j ∧ speed j ≤ 1 ∧ s j 0 = t j ∧ s j 1 = t (j+1) ∧
          MapsTo (s j) I₀ I₀ ∧ (∀ r, HasDerivAt (s j) (speed j) r)) ∧
        (∀ j ≤ N, IsOpen (Z j) ∧ K₂ ×ˢ I₀ ⊆ Z j ∧
          ContMDiffOn 𝓘(ℝ, Model 4 × ℝ) (𝓡 4) ∞ (q j) (Z j) ∧ MapsTo (q j) (Z j) (O (i j))) ∧
        (∀ j ≤ N+1, IsOpen (Ω j) ∧ K₂ ⊆ Ω j ∧
          ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ (joint j) (Ω j) ∧
          MapsTo (joint j) (Ω j) (O (left j)) ∧ MapsTo (joint j) (Ω j) (O (right j))) := by
    obtain ⟨N, t, i, Z₁, Ω, ht, ht', hspeed, hstrip, hjoint⟩ := hmesh v
    refine ⟨N, t, i, fun l => Z₁ l ∩ (W' ×ˢ Set.univ), fun l => Ω l ∩ W',
      ht, ht', hspeed, ?_, ?_⟩
    · intro l hl
      obtain ⟨ho, hs, hc, hm⟩ := hstrip l hl
      refine ⟨ho.inter (hopen.prod isOpen_univ),
        fun x hx => ⟨hs hx, hball hx.1, Set.mem_univ _⟩, hc.mono inter_subset_left, ?_⟩
      intro x hx
      exact hremove v x.1 hx.2.1 _ _ (hm hx.1)
    · intro l hl
      obtain ⟨ho, hs, hc, hl', hr'⟩ := hjoint l hl
      refine ⟨ho.inter hopen, fun x hx => ⟨hs hx, hball hx⟩, hc.mono inter_subset_left, ?_, ?_⟩
      · intro x hx
        exact hremove v x hx.2 (t l) _ (hl' hx.1)
      · intro x hx
        exact hremove v x hx.2 (t l) _ (hr' hx.1)
  choose P B hB hagree hbound using (fun v : I =>
    hM a₀ ρ hρ r (β v) b₀ (dst v)
      (fun x hx => ((hgeo x (hball hx)).2.2.2.1 v).2) hshift (hrestricted v))
  have hsmall : J₀ ⊆ Metric.closedBall a₀ ρ := Metric.ball_subset_closedBall
  have hdouble : J₀ ⊆ K₂ := by
    intro x hx
    simpa only [add_zero] using hshift x (hsmall hx) 0 (by rw [norm_zero]; exact hρ.le)
  have hdom : J₀ ⊆ W' := fun x hx => hball (hdouble hx)
  have hdom' : J₀ ⊆ W := fun x hx => hsub (hdom hx)
  let ζ := fun x => w l x * (b k x * (cutD s j (y x) * d s k (ξ x)))
  have hζ : ContDiffOn ℝ ∞ ζ J₀ :=
    ((hw l).mono hdom').mul (((hb k).mono hdom').mul
      ((hcutD.mono hdom).mul ((hd k).mono hdom)))
  let B₀ := fun m x => (g₁ m b₀ (base x) : Matrix2)
  refine ⟨J₀, Metric.isOpen_ball, Metric.mem_ball_self hρ, Or.inr
    ⟨G.arity, ζ, J, Φ s, K₂, hζ, hJ.mono hdom', (hΦ s).1,
      mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds a₀ (by positivity)),
      fun m x => (L m x : Matrix2), B₀, P none, fun m n x i => P (some i) m n x,
      fun m x _ => base_unit (g₁ m b₀ (base x)), ?_, ?_⟩⟩
  · intro m n x hx
    have hξx := hgeo x (hdom hx)
    have hz : ‖(ξ x).2‖ < 1 := hξx.1
    by_cases ht : 1 < (r x).val
    · let A₀ := (R m n).connection side (r x) ht
      have hlen : (ξ x).1 ∈ Icc (-ε) 1 := ⟨hξx.2.1.1.le, hξx.2.1.2.le⟩
      have hprefix : P none m n x =
          nativeSlotSeamTransport G A₀ (ξ x).2 hz.le ε (slot s) (ξ x).1 :=
        hagree none m n x (hdouble hx) ht _
          (((hpath.1 (slot s) (ξ x).2 hz.le (ξ x).1).2.2.2.2 A₀).2 hlen)
      have hperiod : (fun i => P (some i) m n x) =
          (fun i => (intrinsicHolonomyTuple G A₀ (ξ x).2 hz.le i : Matrix2)) := by
        funext i
        exact hagree (some i) m n x (hdouble hx) ht _
          (((hpath.1 i (ξ x).2 hz.le 1).2.2.2.2 A₀).1)
      have hperiod' (i : Fin G.arity) : P (some i) m n x =
          (intrinsicHolonomyTuple G A₀ (ξ x).2 hz.le i : Matrix2) := congrFun hperiod i
      have hz' : ‖((atlas s j).symm (y x)).2‖ < 1 := hz
      simp only [pieces, term, dite_eq_left ht, dite_eq_left hz', hprefix, hperiod',
        ζ, mul_smul, map_smul]
      <;> rfl
    · have hw0 := hoff l x (hdom' hx) (le_of_not_gt ht)
      simp only [pieces, ζ, hw0, zero_mul, zero_smul]
  · intro actions v
    refine ⟨B v, hB v, ?_⟩
    intro m
    obtain ⟨f, hf, hl, h3⟩ := hbound v m
    refine ⟨f, ?_, ⟨fun x hx => hl.1 x (hsmall hx),
      fun x hx y hy => hl.2.1 x (hsmall hx) y (hsmall hy), ?_⟩, h3⟩
    · intro x hx
      have ht : Tendsto (fun n => (g₁ m (dst v) (γ v x 1) : Matrix2) * P v m n x *
          star (g₁ m b₀ (γ v x 0) : Matrix2)) atTop (𝓝 (f x)) := hf x (hsmall hx)
      have hstart : γ v x 0 = base x := ((hgeo x (hdom hx)).2.2.2.1 v).1
      rw [hstart] at ht
      cases v with
      | none =>
        have hend : γ none x 1 = loc (r x) (y x) := (hgeo x (hdom hx)).2.2.1
        rw [hend] at ht
        exact ht
      | some i =>
        have hend : γ (some i) x 1 = base x := (hgeo x (hdom hx)).2.2.2.2 i
        rw [hend] at ht
        exact ht
    · intro hn
      exact ⟨fun x hx => (hl.2.2 hn).1 x (hsmall hx),
        fun x hx y hy => (hl.2.2 hn).2 x (hsmall hx) y (hsmall hy)⟩


end KnotHolonomy.ProofExecution20261113.OriginalTheTwoTrueProfilesOfEachTimedAtomHaveAllBoundsOnOneNeighborhoodInAClosedSlab
