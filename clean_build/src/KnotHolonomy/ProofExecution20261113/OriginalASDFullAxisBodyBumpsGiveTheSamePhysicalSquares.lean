import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmCoverApproximation
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisCutoffsDescendAcrossTheActualAtlas
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeH2CutoffIsTheSameActualCoverProduct
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalSquarePartitionAssemblesTheSameNativeParametrix

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisBodyBumpsGiveTheSamePhysicalSquares

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1202:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_8001c38dfde8_B1202_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem normalized_sum {n : ℕ} (b : ℝ) (a : Fin n → ℝ)
    (h : 0 < ∑ i, (a i)^2) :
    (∑ i, (b * a i / Real.sqrt (∑ j, (a j)^2))^2) = b^2 := by
  calc
    _ = (∑ i, b^2 * (a i)^2) / (Real.sqrt (∑ j, (a j)^2))^2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun i _ => by rw [div_pow, mul_pow])
    _ = _ := by
      rw [← Finset.mul_sum, Real.sq_sqrt h.le]
      exact mul_div_cancel_right₀ _ h.ne'

private theorem smooth_on_zero_extension
    {U Q : Set (Model 4)} {f : Model 4 → ℝ}
    (hU : IsOpen U) (hQ : IsClosed Q) (hQU : Q ⊆ U)
    (h : ContDiffOn ℝ ∞ f U) (hzero : ∀ x ∉ Q, f x = 0) :
    ContDiff ℝ ∞ f := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ U
  · exact (h x hx).contDiffAt (hU.mem_nhds hx)
  · have he : f =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [hQ.isOpen_compl.mem_nhds (show x ∉ Q from fun hx' => hx (hQU hx'))] with y hy
      exact hzero y hy
    exact contDiffAt_const.congr_of_eventuallyEq he

run_cmd recordBoundary "NORMALIZATION_ALGEBRA_AND_COMPACT_EXTENSION"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_same_full_axis_body_bumps_normalize_to_the_exact_original_square_partition :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let V := Model 4;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let C := S.atlas.charts;
  let U := fun s : Completion.Surface disk => ASDGeometry.uniformizingSource G ν (C s).chart;
  let cover := fun s : Completion.Surface disk => ASDGeometry.uniformizingMap G ν (C s).chart;
  let Lift := fun (f : P → ℝ) (s : Completion.Surface disk) (v : V → ℝ) =>
    ContDiffOn ℝ ∞ v (U s) ∧
    (∀ (k : ℤ) (x : V), x ∈ U s → v (ASDAdjoint.deckCoordinates ν k x) = v x) ∧
    ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (C s).chart,
      v z.val = f (ASDAdjoint.coverPoint ν (C s).chart z);
  ∀ (A : Set (Completion.Ambient disk)), IsCompact A →
  ∀ (β : P → ℝ) (endWeight : Bool → P → ℝ),
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ β → (∀ p, 0 ≤ β p) →
    (∀ p : P, p.val ∉ A → β p = 0) →
    (∀ p : P, β p ^ 2 + (endWeight false p)^2 + (endWeight true p)^2 = 1) →
    (∀ s : Completion.Surface disk, ∃ b : V → ℝ, Lift β s b ∧
      ∀ x ∈ U s, cover s x ∉ A → b x = 0) →
  ∀ (n : ℕ) (ψ : Fin n → P → ℝ),
    (∀ i, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (ψ i) ∧ ∀ p, 0 ≤ ψ i p) →
    (∀ p : P, p.val ∈ A → 0 < ∑ i, (ψ i p)^2) →
    (∀ s : Completion.Surface disk, ∃ lv : Fin n → V → ℝ,
      (∀ i, Lift (ψ i) s (lv i)) ∧
      ∀ x ∈ U s, cover s x ∈ A → 0 < ∑ i, (lv i x)^2) →
  ∀ (B : Fin n → Set (Completion.Ambient disk)),
    (∀ i, IsCompact (B i) ∧ ∀ p : P, p.val ∉ B i → ψ i p = 0) →
  ∀ (site : Fin n → Option (Completion.Surface disk)) (Q : Fin n → Set V)
    (v : Fin n → V → ℝ),
    (∀ i s, site i = some s → IsCompact (Q i) ∧ Q i ⊆ U s ∧ B i ⊆ cover s '' Q i ∧
      Lift (ψ i) s (v i) ∧ ContDiff ℝ ∞ (v i) ∧ tsupport (v i) ⊆ Q i) →
    let normSq := fun p : P => ∑ i, (ψ i p)^2;
    let χ := fun i p => β p * ψ i p / Real.sqrt (normSq p);
    (∀ i, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (χ i) ∧ ∀ p, 0 ≤ χ i p ∧ χ i p ≤ 1) ∧
    (∀ i (p : P), p.val ∉ A ∩ B i →
      χ i p = 0) ∧
    (∀ p : P, (∑ i, (χ i p)^2) + (endWeight false p)^2 + (endWeight true p)^2 = 1) ∧
    (∀ i s, ∃ cv : V → ℝ, Lift (χ i) s cv) ∧
    ∀ i s, site i = some s → ∃ ci : V → ℝ,
      Lift (χ i) s ci ∧ ContDiff ℝ ∞ ci ∧ tsupport ci ⊆ Q i := by
  classical
  intro K disk ν omega S G P V
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro C U cover Lift A hA β ends hβSm hβNonneg hβZero hEnds hβLift n ψ hψ hψPos hψLift
    B hB site Q v hSite normSq χ
  have hAOpen : IsOpen Aᶜ := hA.isClosed.isOpen_compl
  have hOutside : IsOpen (Subtype.val ⁻¹' Aᶜ : Set P) := hAOpen.preimage continuous_subtype_val
  have hNormSm : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ normSq := by
    change ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p : P => ∑ i, (ψ i p)^2)
    apply contMDiff_finsetSum
    intro i _
    exact (hψ i).1.pow 2
  have hMass (p : P) : (∑ i, (χ i p)^2) = (β p)^2 := by
    by_cases hp : p.val ∈ A
    · exact normalized_sum (β p) (fun i => ψ i p) (hψPos p hp)
    · simp [χ, hβZero p hp]
  have hPhysical (i : Fin n) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (χ i) := by
    intro p
    by_cases hp : p.val ∈ A
    · have hn : 0 < normSq p := hψPos p hp
      have hd : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞
          (fun q : P => Real.sqrt (normSq q)) p :=
        (Real.contDiffAt_sqrt hn.ne').contMDiffAt.comp p (hNormSm p)
      exact ((hβSm p).mul ((hψ i).1 p)).div₀ hd (Real.sqrt_pos.2 hn).ne'
    · apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hOutside.mem_nhds (show p.val ∉ A from hp)] with q hq
      simp [χ, hβZero q hq]
  have hRange (i : Fin n) (p : P) : 0 ≤ χ i p ∧ χ i p ≤ 1 := by
    have hi : 0 ≤ χ i p :=
      div_nonneg (mul_nonneg (hβNonneg p) ((hψ i).2 p)) (Real.sqrt_nonneg _)
    have hs : (χ i p)^2 ≤ (β p)^2 := by
      rw [← hMass p]
      exact Finset.single_le_sum (f := fun j => (χ j p)^2)
        (fun j _ => sq_nonneg (χ j p)) (Finset.mem_univ i)
    refine ⟨hi, ?_⟩
    by_contra! hi1
    nlinarith only [hs, hEnds p, sq_nonneg (ends false p), sq_nonneg (ends true p),
      mul_pos (sub_pos.mpr hi1) (add_pos (zero_lt_one.trans hi1) zero_lt_one)]
  have hSupp (i : Fin n) (p : P) (hp : p.val ∉ A ∩ B i) : χ i p = 0 := by
    by_cases hpa : p.val ∈ A
    · have hpb : p.val ∉ B i := fun h => hp ⟨hpa,h⟩
      simp [χ, (hB i).2 p hpb]
    · simp [χ, hβZero p hpa]
  run_tac liftM (recordBoundary "ACTUAL_PHYSICAL_SMOOTH_PARTITION_AND_SUPPORT")
  choose b hb hbZero using hβLift
  choose lv hlv hlvPos using hψLift
  let R (s : Completion.Surface disk) (x : V) : ℝ := ∑ j, (lv s j x)^2
  let normalized (s : Completion.Surface disk) (a : V → ℝ) (x : V) : ℝ :=
    b s x * a x / Real.sqrt (R s x)
  have ho (s : Completion.Surface disk) : IsOpen (U s) :=
    ASDGeometry.uniformizingSource_isOpen G ν (C s).chart
  have hOpenZero (s : Completion.Surface disk) : IsOpen (U s ∩ cover s ⁻¹' Aᶜ) := by
    change IsOpen (ASDGeometry.normalUniformizingCoordinates ν ⁻¹'
      ((C s).chart.chart.source ∩ (C s).chart.chart ⁻¹' Aᶜ))
    exact ((C s).chart.chart.isOpen_inter_preimage hAOpen).preimage
      (ASDGeometry.normalUniformizingCoordinates_continuous ν)
  have hR (s : Completion.Surface disk) : ContDiffOn ℝ ∞ (R s) (U s) := by
    change ContDiffOn ℝ ∞ (fun x : V => ∑ j, (lv s j x)^2) (U s)
    apply ContDiffOn.sum
    intro j _
    exact (hlv s j).1.pow 2
  have hSmooth (s : Completion.Surface disk) (a : V → ℝ) (ha : ContDiffOn ℝ ∞ a (U s)) :
      ContDiffOn ℝ ∞ (normalized s a) (U s) := by
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    by_cases hxA : cover s x ∈ A
    · have hp : 0 < R s x := hlvPos s x hx hxA
      have hd : ContDiffAt ℝ ∞ (fun y : V => Real.sqrt (R s y)) x :=
        ((hR s x hx).contDiffAt ((ho s).mem_nhds hx)).sqrt hp.ne'
      exact (((hb s).1 x hx).contDiffAt ((ho s).mem_nhds hx)).mul
        ((ha x hx).contDiffAt ((ho s).mem_nhds hx)) |>.div hd (Real.sqrt_pos.2 hp).ne'
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(hOpenZero s).mem_nhds ⟨hx,hxA⟩] with y hy
      exact by simp [normalized, hbZero s y hy.1 hy.2]
  have hLift (i : Fin n) (s : Completion.Surface disk) (a : V → ℝ)
      (ha : Lift (ψ i) s a) : Lift (χ i) s (normalized s a) := by
    refine ⟨hSmooth s a ha.1, ?_, ?_⟩
    · intro k x hx
      have hd : R s (ASDAdjoint.deckCoordinates ν k x) = R s x := by
        apply Finset.sum_congr rfl
        intro j _
        rw [(hlv s j).2.1 k x hx]
      change b s (ASDAdjoint.deckCoordinates ν k x) * a (ASDAdjoint.deckCoordinates ν k x) /
          Real.sqrt (R s (ASDAdjoint.deckCoordinates ν k x)) =
        b s x * a x / Real.sqrt (R s x)
      rw [(hb s).2.1 k x hx, ha.2.1 k x hx, hd]
    · intro z
      have hd : R s z.val = normSq (ASDAdjoint.coverPoint ν (C s).chart z) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [(hlv s j).2.2 z]
      change b s z.val * a z.val / Real.sqrt (R s z.val) =
        β (ASDAdjoint.coverPoint ν (C s).chart z) * ψ i (ASDAdjoint.coverPoint ν (C s).chart z) /
          Real.sqrt (normSq (ASDAdjoint.coverPoint ν (C s).chart z))
      rw [(hb s).2.2 z, ha.2.2 z, hd]
  run_tac liftM (recordBoundary "ACTUAL_FULL_AXIS_LIFTS_AND_DECK_INVARIANCE")
  refine ⟨fun i => ⟨hPhysical i, hRange i⟩, hSupp, ?_,
    fun i s => ⟨normalized s (lv s i), hLift i s (lv s i) (hlv s i)⟩, ?_⟩
  · intro p
    rw [hMass p]
    exact hEnds p
  · intro i s his
    obtain ⟨hQc,hQU,_,hvLift,_,hvSupp⟩ := hSite i s his
    have hvEq : Set.EqOn (v i) (lv s i) (U s) := by
      have hReg : Set.EqOn (v i) (lv s i) (ASDAdjoint.OffAxisSource (G := G) ν (C s).chart) := by
        intro z hz
        exact (hvLift.2.2 ⟨z,hz⟩).trans ((hlv s i).2.2 ⟨z,hz⟩).symm
      exact hReg.of_subset_closure hvLift.1.continuousOn (hlv s i).1.continuousOn
        (fun z hz => hz.1) (KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actual_full_source_subset_closure_off_axis ν (C s).chart)
    let ci := normalized s (v i)
    have hci : Set.EqOn ci (normalized s (lv s i)) (U s) := by
      intro x hx
      change b s x * v i x / Real.sqrt (R s x) = b s x * lv s i x / Real.sqrt (R s x)
      rw [hvEq hx]
    have hz : ∀ x ∉ Q i, ci x = 0 := by
      intro x hx
      have hvx : v i x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hvSupp h))
      simp [ci, normalized, hvx]
    have hsmooth : ContDiffOn ℝ ∞ ci (U s) :=
      (hLift i s (lv s i) (hlv s i)).1.congr hci
    refine ⟨ci, hLift i s (v i) hvLift,
      smooth_on_zero_extension (ho s) hQc.isClosed hQU hsmooth hz, ?_⟩
    apply closure_minimal _ hQc.isClosed
    intro x hx
    by_contra hh
    exact hx (hz x hh)
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisBodyBumpsGiveTheSamePhysicalSquares
