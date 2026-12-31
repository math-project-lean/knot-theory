import KnotHolonomy.ProofExecution20261113.OriginalTheTrueSpatialTransportHasOneCommonPhysicalCoefficientOnTheWholeOpenCollar
import KnotHolonomy.ProofExecution20261113.OriginalAllOrdersFollowOnTheSameActualEndPathWithTwoDifferentEndpointCharts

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

namespace KnotHolonomy.ProofExecution20261113.OriginalOneCorrectedEndAtlasRecoversEverySignedOrPeriodicLaunchAtBothOrders

universe u

theorem the_same_corrected_end_gauges_control_every_true_launch_including_the_inactive_range :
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
    ∀ (a₀ : Model 4) (d : ℝ), 0 < d →
    let K := Metric.closedBall a₀ (2*d)
    let J := Metric.closedBall a₀ d
    ∀ (r : Model 4 → Completion.PositiveTime) (β : Model 4 → ℝ → Z)
      (b e : Λ),
      let path := fun x t => loc (r x) (β x t)
      let I₀ := Icc (0 : ℝ) 1
      (∀ x ∈ K, ContMDiff 𝓘(ℝ,ℝ) (𝓡 3) ∞ (β x)) →
      (∀ x ∈ J, ∀ h : Model 4, ‖h‖ ≤ d → x+h ∈ K) →
      (∃ (N : ℕ) (t : ℕ → ℝ) (i : ℕ → Λ)
          (Z : ℕ → Set (Model 4 × ℝ)) (Ω : ℕ → Set (Model 4)),
        let speed := fun j => t (j+1) - t j
        let s := fun (j : ℕ) (r : ℝ) => t j + r * speed j
        let q := fun j (y : Model 4 × ℝ) => path y.1 (s j y.2)
        let left := fun j => Nat.casesOn j b i
        let right := fun j => if j ≤ N then i j else e
        let joint := fun j x => path x (t j)
        t 0 = 0 ∧ t (N+1) = 1 ∧
        (∀ j ≤ N, 0 ≤ speed j ∧ speed j ≤ 1 ∧ s j 0 = t j ∧ s j 1 = t (j+1) ∧
          MapsTo (s j) I₀ I₀ ∧ (∀ r, HasDerivAt (s j) (speed j) r)) ∧
        (∀ j ≤ N, IsOpen (Z j) ∧ K ×ˢ I₀ ⊆ Z j ∧
          ContMDiffOn 𝓘(ℝ, Model 4 × ℝ) (𝓡 4) ∞ (q j) (Z j) ∧ MapsTo (q j) (Z j) (O (i j))) ∧
        (∀ j ≤ N+1, IsOpen (Ω j) ∧ K ⊆ Ω j ∧
          ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ (joint j) (Ω j) ∧
          MapsTo (joint j) (Ω j) (O (left j)) ∧ MapsTo (joint j) (Ω j) (O (right j)))) →
    let launch := fun m n x (hr : 1 < (r x).val) (M : Matrix2) =>
      let B := (R m n).connection side (r x) hr
      ∃ V : ℝ → Matrix2, V 0 = 1 ∧ V 1 = M ∧
        ∀ t ∈ I₀, V t ∈ SU2 ∧ HasDerivWithinAt V
          (-(B.val (β x t) (realCurveTangent (𝓡 3) (β x) t) * V t)) I₀ t
    let low := fun {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        (W : Set (Model 4)) (L : ℝ) (f : Model 4 → F) =>
      (∀ x ∈ W, ‖f x‖ ≤ L) ∧
      (∀ x ∈ W, ∀ y ∈ W, ‖f x - f y‖ ≤ L * dist x y ^ p) ∧
      (nextStep →
        (∀ x ∈ W, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ L) ∧
        ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * dist x y ^ p)
    let diff := fun (f : Model 4 → Matrix2) (x y h : Model 4) =>
      (f (x+h) - f x) - (f (y+h) - f y)
    let third := fun (C : ℝ) (f : Model 4 → Matrix2) =>
      ∀ x ∈ K, ∀ y ∈ K, ∀ h v : Model 4, ‖v‖ ≤ 1 →
        x+h ∈ K → y+h ∈ K → x+v ∈ K → y+v ∈ K →
        x+v+h ∈ K → y+v+h ∈ K →
        ‖diff f (x+v) (y+v) h - diff f x y h‖ ≤
          C * (‖h‖ * dist x y * ‖v‖ ^ (1/4 : ℝ))
    ∃ (Q : ℕ → ℕ → Model 4 → Matrix2) (L : ℝ),
      0 < L ∧ (∀ m n, ∀ x ∈ K, ∀ hr M, launch m n x hr M → Q m n x = M) ∧
      ∀ m, ∃ f : Model 4 → Matrix2,
        (∀ x ∈ J, Tendsto (fun n => (g₁ m e (path x 1) : Matrix2) * Q m n x *
          star (g₁ m b (path x 0) : Matrix2)) atTop (𝓝 (f x))) ∧
        low J L f ∧ (lastStep → third L f) := by
  intro Knot disk ν omega S side E Z loc op U cut
  let := S.completion.ambientT2
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  obtain ⟨T₀, C₀, hcut, hframe, hread, hscale, htransport⟩ :=
    a_single_actual_connection_reading_on_both_sides_of_the_cutoff_gives_the_required_original_transport S side
  refine ⟨T₀, hcut, fun q hq a => ⟨(hframe q hq a).1, (hframe q hq a).2.1⟩, ?_⟩
  intro Λ H _ _ _ X θ c D V D₀ Y P₀ χ O hdata hchart p hp hp1 a nextStep lastStep
    control ha controlled high hhigh g A δ R hδ hlim hg
  let T := fun j => T₀ (X j).frameChart
  have hmem (j : Λ) (q : P S) (hq : q ∈ O j) : T j q ∈ SU2 :=
    (hframe q (hchart j q hq).1 (X j).frameChart).1
  let g₁ : ℕ → Λ → P S → SU2 := fun m j q =>
    if hq : q ∈ O j then g m j q * star (⟨T j q, hmem j q hq⟩ : SU2) else 1
  have hcorrect (m : ℕ) (j : Λ) (q : P S) (hq : q ∈ O j) :
      (g₁ m j q : Matrix2) = (g m j q : Matrix2) * star (T j q) := by
    unfold g₁
    exact congrArg (fun z : SU2 => (z : Matrix2)) (dite_eq_left hq :
      (if h : q ∈ O j then g m j q * star (⟨T j q, hmem j q h⟩ : SU2) else 1) =
        g m j q * star (⟨T j q, hmem j q hq⟩ : SU2))
  refine ⟨g₁, hcorrect, ?_⟩
  intro a₀ d hd K J r β b e path I₀ hβ hstep hcover launch low diff third
  obtain ⟨N, t, i, strips, Ω, ht0, ht1, hs, hstrips, hjoints⟩ := hcover
  have estimates :=
    one_true_path_and_its_two_endpoint_actions_have_the_complete_estimates_in_the_common_end_frame
      S X θ T C₀ c D V D₀ Y P₀ hdata
      (fun j q hq => ⟨hmem j q hq,
        (hframe q (hchart j q hq).1 (X j).frameChart).2.2 (hchart j q hq).2.1,
        hread q (hchart j q hq).1 (X j).frameChart (θ j) (hchart j q hq).2⟩)
      (fun j B q hq => hscale B q (hchart j q hq).1)
      p hp hp1 a nextStep lastStep ha hhigh K path b e N t i strips Ω
      (isCompact_closedBall a₀ (2*d)) (convex_closedBall a₀ (2*d))
      (fun x hx => (htransport (r x) (β x) (hβ x hx)).1)
      ht0 ht1 hs hstrips hjoints (d/2) (half_pos hd)
  obtain ⟨C, C₃, _, _, hest⟩ := estimates
  have hstep' : ∀ x ∈ J, ∀ h : Model 4, ‖h‖ ≤ 2*(d/2) → x+h ∈ K := by
    rw [show 2*(d/2) = d by ring]
    exact hstep
  have hJK : J ⊆ K := by
    intro x hx
    simpa only [add_zero] using hstep x hx 0 (by rw [norm_zero]; exact hd.le)
  have hfull : ∀ (m n : ℕ) (x : Model 4), ∃ W : ℝ → Matrix2, x ∈ K →
      (W 0 = 1 ∧ ∀ s ∈ I₀, W s ∈ SU2 ∧ HasDerivWithinAt W
        (-(C₀ (A m n) (path x s) (realCurveTangent (𝓡 4) (path x) s) * W s)) I₀ s) ∧
      ∀ hr M, launch m n x hr M → W 1 = M := by
    intro m n x
    by_cases hx : x ∈ K
    · obtain ⟨W, hzero, hode, huniq⟩ :=
        ((htransport (r x) (β x) (hβ x hx)).2 (A m n)).2.2
      refine ⟨W, fun _ => ⟨⟨hzero, hode⟩, ?_⟩⟩
      intro hr M hlaunch
      obtain ⟨W', hzero', hone', hode'⟩ := hlaunch
      exact ((huniq hr (R m n)).2 W' hzero' (fun s hs' => (hode' s hs').2)
        1 (right_mem_Icc.mpr zero_le_one)).trans hone'
    · exact ⟨fun _ => 1, fun hx' => (hx hx').elim⟩
  choose W hW using hfull
  let L := max 1 (max C C₃)
  have h1 : 1 ≤ L := le_max_left _ _
  have hC : C ≤ L := (le_max_left C C₃).trans (le_max_right _ _)
  have hC₃ : C₃ ≤ L := (le_max_right C C₃).trans (le_max_right _ _)
  refine ⟨fun m n x => W m n x 1, L, zero_lt_one.trans_le h1,
    fun m n x hx => (hW m n x hx).2, ?_⟩
  intro m
  obtain ⟨f, hf, hnorm, hholder, hnext, hlast⟩ :=
    hest J hstep' m (g m) (g₁ m) (A m) (δ m) (W m) (hδ m) (hlim m)
      (fun n x hx => (hW m n x hx).1) (hcorrect m) (hg m)
  refine ⟨f, fun x hx => hf x (hJK hx), ⟨fun x hx => (hnorm x (hJK hx)).trans h1,
    ?_, ?_⟩, ?_⟩
  · intro x hx y hy
    exact (hholder x (hJK hx) y (hJK hy)).trans
      (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg dist_nonneg _))
  · intro hn
    obtain ⟨hder, hderHolder⟩ := hnext hn
    refine ⟨fun x hx => ⟨(hder x hx).1, (hder x hx).2.1.trans hC⟩, ?_⟩
    intro x hx y hy
    exact (hderHolder x hx y hy).trans
      (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg dist_nonneg _))
  · intro hl x hx y hy h v hv hxh hyh hxv hyv hxvh hyvh
    exact (hlast hl x hx y hy h v hv hxh hyh hxv hyv hxvh hyvh).trans
      (mul_le_mul_of_nonneg_right hC₃
        (mul_nonneg (mul_nonneg (norm_nonneg _) dist_nonneg)
          (Real.rpow_nonneg (norm_nonneg _) _)))

end KnotHolonomy.ProofExecution20261113.OriginalOneCorrectedEndAtlasRecoversEverySignedOrPeriodicLaunchAtBothOrders
