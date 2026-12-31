import KnotHolonomy.ProofExecution20261113.OriginalTheActualSelfDualAtomHasTheDerivativeOfItsSmoothAmbientReadWithTheSameGaugeAndCutoff
import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy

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
open OriginalTheActualSelfDualAtomHasTheDerivativeOfItsSmoothAmbientReadWithTheSameGaugeAndCutoff
set_option maxHeartbeats 368000000
set_option maxRecDepth 97000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalAtomHasOneLocalBoundBeforeAllGaugesFromSequentialBoundsOnEachLoop

universe u

private theorem restrict_estimates
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : ℝ) (nextStep : Prop)
    (W V : Set (Model 4)) (C L : ℝ) (f : Model 4 → F)
    (hVW : V ⊆ W) (hCL : C ≤ L)
    (hf :
      (∀ x ∈ W, ‖f x‖ ≤ C) ∧
      (∀ x ∈ W, ∀ y ∈ W, ‖f x - f y‖ ≤ C * dist x y ^ p) ∧
      (nextStep →
        (∀ x ∈ W, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ C) ∧
        ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ C * dist x y ^ p)) :
    (∀ x ∈ V, ‖f x‖ ≤ L) ∧
    (∀ x ∈ V, ∀ y ∈ V, ‖f x - f y‖ ≤ L * dist x y ^ p) ∧
    (nextStep →
      (∀ x ∈ V, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ L) ∧
      ∀ x ∈ V, ∀ y ∈ V, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * dist x y ^ p) := by
  have scale : ∀ x y : Model 4, C * dist x y ^ p ≤ L * dist x y ^ p := by
    intro x y
    have hp : 0 ≤ dist x y ^ p := Real.rpow_nonneg dist_nonneg _
    exact mul_le_mul_of_nonneg_right hCL hp
  obtain ⟨hvalue, hdiff, hnext⟩ := hf
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact (hvalue x (hVW hx)).trans hCL
  · intro x hx y hy
    exact (hdiff x (hVW hx) y (hVW hy)).trans (scale x y)
  · intro step
    obtain ⟨hderiv, hvariation⟩ := hnext step
    constructor
    · intro x hx
      obtain ⟨hD, hnorm⟩ := hderiv x (hVW hx)
      exact ⟨hD, hnorm.trans hCL⟩
    · intro x hx y hy
      exact (hvariation x (hVW hx) y (hVW hy)).trans (scale x y)

private theorem one_bound_before_the_allowed_pair
    {A B : Type*}
    (allowed : A → B → Prop)
    (good : A → B → ℝ → Prop)
    (hmono : ∀ g H C L, C ≤ L → good g H C → good g H L)
    (hseq : ∀ (g : ℕ → A) (H : ℕ → B),
      (∀ n, allowed (g n) (H n)) →
      ∃ C : ℝ, 0 < C ∧ ∀ n, good (g n) (H n) C) :
    ∃ L : ℝ, 0 < L ∧ ∀ g H, allowed g H → good g H L := by
  classical
  by_contra hfail
  have counter : ∀ n : ℕ, ∃ g H, allowed g H ∧ ¬ good g H ((n : ℝ) + 1) := by
    intro n
    by_contra hnone
    have hpos : 0 < (n : ℝ) + 1 :=
      add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) one_pos
    apply hfail
    refine ⟨(n : ℝ) + 1, hpos, ?_⟩
    intro g H hallowed
    by_contra hbad
    exact hnone ⟨g, H, hallowed, hbad⟩
  choose g H hpair using counter
  have hall : ∀ n, allowed (g n) (H n) := fun n => (hpair n).1
  obtain ⟨C, _, hC⟩ := hseq g H hall
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hle : C ≤ (n : ℝ) + 1 :=
    hn.le.trans (le_add_of_nonneg_right zero_le_one)
  exact (hpair n).2 (hmono (g n) (H n) C _ hle (hC n))

private theorem common_open_domain_and_compact_ball
    {k : ℕ} (Ω : Set (Model 4)) (a : Model 4) (ho : IsOpen Ω) (ha : a ∈ Ω)
    (d : Fin k → ℝ) (hd : ∀ i, 0 < d i) :
    ∃ W : Set (Model 4), IsOpen W ∧ W ⊆ Ω ∧
      (∀ i, W ⊆ Metric.ball a (d i)) ∧
      ∃ r : ℝ, 0 < r ∧ Metric.closedBall a r ⊆ W := by
  let V : Fin k → Set (Model 4) := fun i => Metric.ball a (d i)
  have hV : ∀ i, IsOpen (V i) := fun _ => Metric.isOpen_ball
  have hcenter : a ∈ ⋂ i, V i := by
    apply Set.mem_iInter.mpr
    intro i
    exact Metric.mem_ball_self (hd i)
  let W := Ω ∩ ⋂ i, V i
  have hW : IsOpen W := ho.inter (isOpen_iInter_of_finite hV)
  have haW : a ∈ W := ⟨ha, hcenter⟩
  have hsub : W ⊆ Ω := fun _ hx => hx.1
  have hballs : ∀ i, W ⊆ Metric.ball a (d i) := by
    intro i x hx
    exact Set.mem_iInter.mp hx.2 i
  obtain ⟨r, hr, hclosed⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (hW.mem_nhds haW)
  exact ⟨W, hW, hsub, hballs, r, hr, hclosed⟩

private theorem simultaneous_loop_bounds
    {k : ℕ} {A B : Type*}
    (allowed : A → B → Prop)
    (good : Fin k → A → B → ℝ → Prop)
    (hmono : ∀ i g H C L, C ≤ L → good i g H C → good i g H L)
    (hseq : ∀ i (g : ℕ → A) (H : ℕ → B),
      (∀ n, allowed (g n) (H n)) →
      ∃ C : ℝ, 0 < C ∧ ∀ n, good i (g n) (H n) C) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ g H, allowed g H → ∀ i, good i g H L := by
  have hsingle : ∀ i, ∃ C : ℝ, 0 < C ∧ ∀ g H, allowed g H → good i g H C := by
    intro i
    exact one_bound_before_the_allowed_pair allowed (good i) (hmono i) (hseq i)
  choose C hC using hsingle
  have hnonneg : ∀ i, 0 ≤ C i := fun i => (hC i).1.le
  let L := ∑ i, C i
  have hL : 0 ≤ L := Finset.sum_nonneg (fun i _ => hnonneg i)
  have hle : ∀ i, C i ≤ L := by
    intro i
    exact Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)
  refine ⟨L, hL, ?_⟩
  intro g H hallowed i
  have hgood := (hC i).2 g H hallowed
  exact hmono i g H (C i) L (hle i) hgood

theorem a_single_radius_and_bound_control_the_true_weighted_atom_from_sequential_estimates_on_the_finitely_many_loops :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (X : Atom S) {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G],
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let U := fun q => normalizedActualAdjointFrame S.bundle X.frameChart q
    ∀ (Ω : Set (Model 4)) (a : Model 4), IsOpen Ω → a ∈ Ω →
    ∀ (q : Model 4 → P S) (v : ∀ x, Fin 2 → TangentSpace (𝓡 4) (q x))
      (J : Model 4 → Matrix2 →L[ℝ] G),
      ContDiffOn ℝ ∞ (fun x => X.ζ (q x)) Ω →
      ContDiffOn ℝ ∞ (fun x => X.η (q x) (v x)) Ω →
      ContDiffOn ℝ ∞ J Ω →
    ∀ (p : ℝ), 0 < p → p ≤ 1 → ∀ nextStep : Prop,
    let control := fun {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (W : Set (Model 4)) (L : ℝ) (f : Model 4 → F) =>
        (∀ x ∈ W, ‖f x‖ ≤ L) ∧
        (∀ x ∈ W, ∀ y ∈ W, ‖f x - f y‖ ≤ L * dist x y ^ p) ∧
        (nextStep →
          (∀ x ∈ W, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ L) ∧
          ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * dist x y ^ p)
    ∀ allowed : (Model 4 → SU2) → (ℕ → P S → Fin X.arity → SU2) → Prop,
    (∀ i : Fin X.arity, ∃ d : ℝ, 0 < d ∧
        ∀ (g : ℕ → Model 4 → SU2) (H : ℕ → ℕ → P S → Fin X.arity → SU2),
        (∀ n, allowed (g n) (H n)) →
        ∃ C : ℝ, 0 < C ∧ ∀ n, ∃ h : Model 4 → Matrix2,
          (∀ x ∈ Metric.ball a d, X.ζ (q x) ≠ 0 →
            Tendsto (fun m => ((g n x * H n m (q x) i * (g n x)⁻¹ : SU2) : Matrix2))
              atTop (𝓝 (h x))) ∧
          control (Metric.ball a d) C h) →
    ∃ r L : ℝ, 0 < r ∧ 0 < L ∧ Metric.closedBall a r ⊆ Ω ∧
    ∀ (g : Model 4 → SU2) (H : ℕ → P S → Fin X.arity → SU2)
      (T : ℕ → ASDClosedGraph.TwoForm S.bundle),
      allowed g H →
      (∀ n, T n = localBodyAtom S X.ζ X.η (fun y => (U y).symm (X.Φ (H n y)))) →
      ∃ f : Model 4 → G,
        (∀ x ∈ Metric.ball a r, Tendsto (fun m => J x ((g x : Matrix2) *
          ASDAdjoint.modelMatrix (U (q x) (T m (q x) (v x))) * ((g x)⁻¹ : SU2)))
          atTop (𝓝 (f x))) ∧
        control (Metric.ball a r) L f := by
  intro Knot₀ disk₀ ν₀ omega₀ S X G _ _
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro U Ω a ho ha q v J hz he hJ p hp hp1 nextStep control allowed hseq
  choose d hd using hseq
  have hpos : ∀ i, 0 < d i := fun i => (hd i).1
  obtain ⟨W, hW, hWΩ, hballs, r, hr, hclosed⟩ :=
    common_open_domain_and_compact_ball Ω a ho ha d hpos
  let K := Metric.closedBall a r
  have hK : IsCompact K := isCompact_closedBall a r
  have hconvex : Convex ℝ K := convex_closedBall a r
  have hKW : K ⊆ W := hclosed
  have hKΩ : K ⊆ Ω := hKW.trans hWΩ
  have hsmall : Metric.ball a r ⊆ K := Metric.ball_subset_closedBall
  let good := fun (i : Fin X.arity) (g : Model 4 → SU2)
      (H : ℕ → P S → Fin X.arity → SU2) (C : ℝ) =>
    ∃ h : Model 4 → Matrix2,
      (∀ x ∈ Metric.ball a (d i), X.ζ (q x) ≠ 0 →
        Tendsto (fun m => ((g x * H m (q x) i * (g x)⁻¹ : SU2) : Matrix2))
          atTop (𝓝 (h x))) ∧
      control (Metric.ball a (d i)) C h
  have hmono : ∀ i g H C L, C ≤ L → good i g H C → good i g H L := by
    intro i g H C L hCL hgood
    obtain ⟨h, ht, hh⟩ := hgood
    refine ⟨h, ht, ?_⟩
    exact restrict_estimates p nextStep
      (Metric.ball a (d i)) (Metric.ball a (d i)) C L h
      (Set.Subset.refl _) hCL hh
  have hseqGood :
      ∀ i (g : ℕ → Model 4 → SU2) (H : ℕ → ℕ → P S → Fin X.arity → SU2),
        (∀ n, allowed (g n) (H n)) →
        ∃ C : ℝ, 0 < C ∧ ∀ n, good i (g n) (H n) C := by
    intro i g H hall
    exact (hd i).2 g H hall
  obtain ⟨L, hL, hall⟩ :=
    simultaneous_loop_bounds allowed good hmono hseqGood
  have hzW : ContDiffOn ℝ ∞ (fun x => X.ζ (q x)) W := hz.mono hWΩ
  have heW : ContDiffOn ℝ ∞ (fun x => X.η (q x) (v x)) W := he.mono hWΩ
  have hJW : ContDiffOn ℝ ∞ J W := hJ.mono hWΩ
  obtain ⟨C, hC, hread⟩ :=
    the_corrected_holonomy_limits_control_the_true_atom_in_the_original_determinant_frame_including_zero_cutoff
      S X W K hW hK hconvex hKW q v J hzW heW hJW L hL
  refine ⟨r, C, hr, hC, hKΩ, ?_⟩
  intro g H T hallowed hT
  have htuple : ∀ i, ∃ h : Model 4 → Matrix2,
      (∀ x ∈ Metric.ball a (d i), X.ζ (q x) ≠ 0 →
        Tendsto (fun m => ((g x * H m (q x) i * (g x)⁻¹ : SU2) : Matrix2))
          atTop (𝓝 (h x))) ∧
      control (Metric.ball a (d i)) L h :=
    hall g H hallowed
  choose h hh using htuple
  have hlimits : ∀ x ∈ W, X.ζ (q x) ≠ 0 → ∀ i,
      Tendsto (fun m => ((g x * H m (q x) i * (g x)⁻¹ : SU2) : Matrix2))
        atTop (𝓝 (h i x)) := by
    intro x hx hne i
    have hxi : x ∈ Metric.ball a (d i) := hballs i hx
    exact (hh i).1 x hxi hne
  have hcontrolled : ∀ i, control K L (h i) := by
    intro i
    have hKi : K ⊆ Metric.ball a (d i) := hKW.trans (hballs i)
    exact restrict_estimates p nextStep
      (Metric.ball a (d i)) K L L (h i) hKi le_rfl (hh i).2
  let Y : Model 4 → G := fun x =>
    X.ζ (q x) • J x (X.η (q x) (v x) •
      ASDAdjoint.modelMatrix (X.Φambient (fun i => h i x)))
  have hresult := hread p hp hp1 nextStep h hcontrolled g H T hT hlimits
  have hfull : ∀ x ∈ W, Tendsto (fun m => J x ((g x : Matrix2) *
      ASDAdjoint.modelMatrix (U (q x) (T m (q x) (v x))) * ((g x)⁻¹ : SU2)))
      atTop (𝓝 (Y x)) :=
    hresult.1
  have hbound : control K C Y := hresult.2
  refine ⟨Y, ?_, ?_⟩
  · intro x hx
    exact hfull x (hKW (hsmall hx))
  · exact restrict_estimates p nextStep K (Metric.ball a r) C C Y
      hsmall le_rfl hbound

end KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalAtomHasOneLocalBoundBeforeAllGaugesFromSequentialBoundsOnEachLoop
