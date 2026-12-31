import KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisBodyBumpsGiveTheSamePhysicalSquares
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquareWeightsHaveTheSameExactTimeProfiles
import KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisScalarBumpsDescendWithTheirActualAtlasLifts

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDLocalBodyPlateausGiveTheActualFiniteNativeSquarePartition

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1213:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_db43f109870d_B1213_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem finite_plateau_cover {M I : Type*} [TopologicalSpace M]
    (A : Set M) (hA : IsCompact A) (plate : I → Set M) (hOpen : ∀ i, IsOpen (plate i))
    (hCover : A ⊆ ⋃ i, plate i) :
    ∃ (n : ℕ) (idx : Fin n → I), A ⊆ ⋃ i : Fin n, plate (idx i) := by
  classical
  obtain ⟨chosen, hChosen⟩ := hA.elim_finite_subcover plate hOpen hCover
  let e := chosen.equivFin
  let idx : Fin chosen.card → I := fun i => (e.symm i).val
  refine ⟨chosen.card, idx, ?_⟩
  intro x hx
  obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (hChosen hx)
  let j : Fin chosen.card := e ⟨i, hi⟩
  have he : idx j = i := congrArg Subtype.val (e.symm_apply_apply ⟨i, hi⟩)
  exact Set.mem_iUnion.mpr ⟨j, he.symm ▸ hxi⟩

private theorem square_sum_pos_of_one {n : ℕ} {a : Fin n → ℝ} (i : Fin n) (hi : a i = 1) :
    0 < ∑ j : Fin n, (a j) ^ 2 := by
  calc
    (0 : ℝ) < 1 := zero_lt_one
    _ = (a i) ^ 2 := by rw [hi, one_pow]
    _ ≤ ∑ j : Fin n, (a j) ^ 2 := Finset.single_le_sum
      (f := fun j => (a j) ^ 2) (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i)

run_cmd recordBoundary "ACTUAL_FINITE_SUBCOVER_AND_POSITIVE_SQUARE_TERM"

set_option linter.unusedTactic false in
theorem the_actual_compact_body_has_a_finite_native_square_partition_from_its_same_open_plateaus :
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
  ∀ (I : Type u) (plate : I → Set (Completion.Ambient disk))
    (φ : I → Completion.Ambient disk → ℝ) (Bwide : I → Set (Completion.Ambient disk)),
    (∀ i, IsOpen (plate i) ∧ ∀ x ∈ plate i, φ i x = 1) →
    A ⊆ ⋃ i, plate i →
    (∀ i, Continuous (φ i) ∧ (∀ x, 0 ≤ φ i x) ∧
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p : P => φ i p.val)) →
    (∀ i, IsCompact (Bwide i) ∧ ∀ x, x ∉ Bwide i → φ i x = 0) →
    (∀ i s, ∃ f : V → ℝ,
      Lift (fun p : P => φ i p.val) s f ∧ Set.EqOn f (φ i ∘ cover s) (U s)) →
  ∀ (site : I → Option (Completion.Surface disk)) (Q : I → Set V) (v : I → V → ℝ),
    (∀ i s, site i = some s → IsCompact (Q i) ∧ Q i ⊆ U s ∧ Bwide i ⊆ cover s '' Q i ∧
      Lift (fun p : P => φ i p.val) s (v i) ∧ ContDiff ℝ ∞ (v i) ∧ tsupport (v i) ⊆ Q i) →
    ∃ (n : ℕ) (idx : Fin n → I),
      A ⊆ (⋃ i : Fin n, plate (idx i)) ∧
      let ψ := fun (i : Fin n) (p : P) => φ (idx i) p.val;
      let B := fun i : Fin n => Bwide (idx i);
      let normSq := fun p : P => ∑ i, (ψ i p)^2;
    let χ := fun i p => β p * ψ i p / Real.sqrt (normSq p);
    (∀ i, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (χ i) ∧ ∀ p, 0 ≤ χ i p ∧ χ i p ≤ 1) ∧
    (∀ i (p : P), p.val ∉ A ∩ B i →
      χ i p = 0) ∧
    (∀ p : P, (∑ i, (χ i p)^2) + (endWeight false p)^2 + (endWeight true p)^2 = 1) ∧
    (∀ i s, ∃ cv : V → ℝ, Lift (χ i) s cv) ∧
    ∀ i s, site (idx i) = some s → ∃ ci : V → ℝ,
      Lift (χ i) s ci ∧ ContDiff ℝ ∞ ci ∧ tsupport ci ⊆ Q (idx i)

:= by
  classical
  intro K disk ν omega S G P V
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro C U cover Lift A hA β ends hβSmooth hβNonneg hβZero hEnds hβLift
    I plate φ Bwide hPlate hCover hφ hBwide hLift site Q v hSite
  run_tac liftM (recordBoundary "EXACT_ORIGINAL_BODY_AND_PLATEAU_INPUTS")
  obtain ⟨n, idx, hCoverFin⟩ :=
    finite_plateau_cover A hA plate (fun i => (hPlate i).1) hCover
  have hOne (x : Completion.Ambient disk) (hx : x ∈ A) :
      ∃ i : Fin n, φ (idx i) x = 1 := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hCoverFin hx)
    exact ⟨i, (hPlate (idx i)).2 x hi⟩
  let ψ : Fin n → P → ℝ := fun i p => φ (idx i) p.val
  let B : Fin n → Set (Completion.Ambient disk) := fun i => Bwide (idx i)
  have hψ (i : Fin n) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (ψ i) ∧ ∀ p, 0 ≤ ψ i p :=
    ⟨(hφ (idx i)).2.2, fun p => (hφ (idx i)).2.1 p.val⟩
  have hψPos (p : P) (hp : p.val ∈ A) : 0 < ∑ i : Fin n, (ψ i p) ^ 2 := by
    obtain ⟨i, hi⟩ := hOne p.val hp
    exact square_sum_pos_of_one i hi
  run_tac liftM (recordBoundary "SAME_FINITE_PHYSICAL_PLATEAUS_AND_POSITIVE_SUM")
  have hψLift (s : Completion.Surface disk) :
      ∃ lv : Fin n → V → ℝ, (∀ i, Lift (ψ i) s (lv i)) ∧
        ∀ x ∈ U s, cover s x ∈ A → 0 < ∑ i : Fin n, (lv i x) ^ 2 := by
    have hEach (i : Fin n) : ∃ f : V → ℝ, Lift (ψ i) s f ∧
        EqOn f (φ (idx i) ∘ cover s) (U s) := hLift (idx i) s
    let lv : Fin n → V → ℝ := fun i => Classical.choose (hEach i)
    have hlv (i : Fin n) : Lift (ψ i) s (lv i) ∧ EqOn (lv i) (φ (idx i) ∘ cover s) (U s) :=
      Classical.choose_spec (hEach i)
    refine ⟨lv, fun i => (hlv i).1, ?_⟩
    intro x hx hxA
    obtain ⟨i, hi⟩ := hOne (cover s x) hxA
    have hSame : lv i x = φ (idx i) (cover s x) := (hlv i).2 hx
    exact square_sum_pos_of_one i (hSame.trans hi)
  have hB (i : Fin n) : IsCompact (B i) ∧ ∀ p : P, p.val ∉ B i → ψ i p = 0 :=
    ⟨(hBwide (idx i)).1, fun p hp => (hBwide (idx i)).2 p.val hp⟩
  let siteFin : Fin n → Option (Completion.Surface disk) := fun i => site (idx i)
  let QFin : Fin n → Set V := fun i => Q (idx i)
  let vFin : Fin n → V → ℝ := fun i => v (idx i)
  have hSiteFin (i : Fin n) (s : Completion.Surface disk) (hi : siteFin i = some s) :
      IsCompact (QFin i) ∧ QFin i ⊆ U s ∧ B i ⊆ cover s '' QFin i ∧
      Lift (ψ i) s (vFin i) ∧ ContDiff ℝ ∞ (vFin i) ∧ tsupport (vFin i) ⊆ QFin i :=
    hSite (idx i) s hi
  run_tac liftM (recordBoundary "SAME_FULL_AXIS_LIFTS_POSITIVE_INCLUDING_AXIS_AND_SITES")
  refine ⟨n, idx, hCoverFin, ?_⟩
  exact OriginalASDFullAxisBodyBumpsGiveTheSamePhysicalSquares.the_same_full_axis_body_bumps_normalize_to_the_exact_original_square_partition
    S A hA β ends hβSmooth hβNonneg hβZero hEnds hβLift n ψ hψ hψPos hψLift B hB siteFin QFin vFin hSiteFin

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDLocalBodyPlateausGiveTheActualFiniteNativeSquarePartition
